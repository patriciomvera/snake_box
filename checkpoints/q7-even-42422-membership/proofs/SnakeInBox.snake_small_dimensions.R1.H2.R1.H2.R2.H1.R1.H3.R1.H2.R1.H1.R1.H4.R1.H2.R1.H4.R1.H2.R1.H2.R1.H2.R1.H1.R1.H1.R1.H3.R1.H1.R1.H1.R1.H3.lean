import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s688663 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7449944167) (lf 57349) (lf 57349)) (node (lf 13745439023113) (lf 3547567) (lf 13745439023113) (lf 13745439023113)) (lf 8781505959783715651750) (lf 1663051)) (node (node (lf 40133852209157) (lf 69826572574823) (lf 40133852209157) (lf 40133852209157)) (node (lf 10551960982613777399830) (lf 3506473) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 7986405399) (lf 8191291231262545068174)) (node (node (lf 24740957888517) (lf 139104664461493) (lf 24740957888517) (lf 24740957888517)) (node (lf 1368103) (lf 3375437) (lf 1368103) (lf 1368103)) (lf 68723839311925) (lf 14564384967)) (node (node (lf 7600842271574581174410) (lf 69827243663423) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 96218878664843) (lf 3228023) (lf 96218878664843) (lf 96218878664843)) (lf 46734143692805) (lf 53332690034767))) (node (node (node (lf 2483200005) (lf 1108016365720617126) (lf 2483200005) (lf 2483200005)) (node (lf 10268893321) (lf 3293455) (lf 10268893321) (lf 10268893321)) (lf 97318390276241) (lf 1679437)) (node (node (lf 92919001325701) (lf 132507192090799) (lf 92919001325701) (lf 92919001325701)) (node (lf 15100797085) (lf 3522863) (lf 15100797085) (lf 15100797085)) (lf 31339772715033) (lf 132505178579145)) (node (node (lf 112709673787525) (lf 140204310323383) (lf 112709673787525) (lf 112709673787525)) (node (lf 127004935774343) (lf 3424599) (lf 127004935774343) (lf 127004935774343)) (lf 69823350956087) (lf 12691792317210438565960)) (node (node (lf 97316510998665) (lf 140204578693311) (lf 97316510998665) (lf 97316510998665)) (node (lf 59926403964941) (lf 3539325) (lf 59926403964941) (lf 59926403964941)) (lf 1026937276964839556) (lf 105785658228184424664186958))) (node (node (node (lf 1543577607) (lf 7449960523) (lf 1543577607) (lf 1543577607)) (node (lf 10404369013426501148682) (lf 3227927) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 483383) (lf 112713499443340)) (node (node (lf 2885787659) (lf 8855513644349823500462) (lf 2885787659) (lf 2885787659)) (node (lf 15101075601) (lf 3178813) (lf 15101075601) (lf 15101075601)) (lf 106115288604825) (lf 745557)) (node (node (lf 43431850270731) (lf 69827377979499) (lf 43431850270731) (lf 43431850270731)) (node (lf 10920940896786378440740) (lf 3514795) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 106115691372703) (lf 14564270233)) (node (node (lf 46732801122309) (lf 141304358904001) (lf 46732801122309) (lf 46732801122309)) (node (lf 792728653582860428) (lf 1671244) (lf 792728653582860428) (lf 792728653582860428)) (lf 127008023109831) (lf 1144036915261587614))) (node (node (node (lf 13355835527) (lf 68726792478765) (lf 13355835527) (lf 13355835527)) (node (lf 4093878293) (lf 3408159) (lf 4093878293) (lf 4093878293)) (lf 12416622741) (lf 114912858300559)) (node (node (lf 13624369291) (lf 140753663541456) (lf 13624369291) (lf 13624369291)) (node (lf 55528894275589) (lf 3342661) (lf 55528894275589) (lf 55528894275589)) (lf 94905178124558541550600218) (lf 14295802005)) (node (node (lf 96216999387275) (lf 2072701) (lf 96216999387275) (lf 96216999387275)) (node (lf 828755251310133384) (lf 3244397) (lf 828755251310133384) (lf 828755251310133384)) (lf 35738356260921) (lf 6107537437)) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (lf 97318524510375) (lf 12101460469257547055112) (lf 15705358564)))) (node (node (node (node (lf 1106053) (lf 7986864231) (lf 1106053) (lf 1106053)) (node (lf 48929945346057) (lf 3457287) (lf 48929945346057) (lf 48929945346057)) (lf 8781505959233624260750) (lf 58829040082955)) (node (node (lf 40134926016521) (lf 69826572574767) (lf 40134926016521) (lf 40134926016521)) (node (lf 10671579279) (lf 3260715) (lf 10671579279) (lf 10671579279)) (lf 12416639127) (lf 8781650092016033906830)) (node (node (lf 80999653353768227677749252) (lf 69826975162455) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 30239321546759) (lf 3408207) (lf 30239321546759) (lf 30239321546759)) (lf 33538661785629) (lf 16577716439)) (node (node (lf 9346855575561) (lf 14093884496544902398014) (lf 9346855575561) (lf 9346855575561)) (node (lf 129204227498123) (lf 3342711) (lf 129204227498123) (lf 129204227498123)) (lf 117111747322053) (lf 69825498701911))) (node (node (node (lf 9463472261) (lf 62129454227529) (lf 9463472261) (lf 9463472261)) (node (lf 14563877013) (lf 3440913) (lf 14563877013) (lf 14563877013)) (lf 132503030833297) (lf 59928551710733)) (node (node (lf 110511187435657) (lf 140203907735759) (lf 110511187435657) (lf 110511187435657)) (node (lf 12953313425) (lf 3277107) (lf 12953313425) (lf 12953313425)) (lf 35737953443865) (lf 132505178579089)) (node (node (lf 95118293049477) (lf 16577896633) (lf 95118293049477) (lf 95118293049477)) (node (lf 819750800968704134) (lf 3178845) (lf 819750800968704134) (lf 819750800968704134)) (lf 34638576082975) (lf 14564384969)) (node (node (lf 14026940553) (lf 9445881521099734106302) (lf 14026940553) (lf 14026940553)) (node (lf 59927477723149) (lf 3473791) (lf 59927477723149) (lf 59927477723149)) (lf 43435608825863) (lf 140202833862871))) (node (node (node (lf 2617368583) (lf 7181262891) (lf 2617368583) (lf 2617368583)) (node (lf 102815008776331) (lf 3375385) (lf 102815008776331) (lf 102815008776331)) (lf 1532087) (lf 61029271330891)) (node (node (lf 5033287691) (lf 1974385) (lf 5033287691) (lf 5033287691)) (node (lf 1008911880251736208) (lf 3211583) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 7084382990303170461848) (lf 1753300)) (node (node (lf 25840603766799) (lf 69827243630683) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318121824421) (lf 3228003) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117023) (lf 1007707)) (node (node (lf 86321931657349) (lf 17249050817) (lf 86321931657349) (lf 86321931657349)) (node (lf 1433647) (lf 2064508) (lf 1433647) (lf 1433647)) (lf 1035945575865450695) (lf 15101321433))) (node (node (node (lf 7305658333200028598407) (lf 62129722662957) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10537361549) (lf 3522847) (lf 10537361549) (lf 10537361549)) (lf 16443154581) (lf 122609573945487)) (node (node (lf 15944059559947) (lf 1153054011731607728) (lf 15944059559947) (lf 15944059559947)) (node (lf 99517413531813) (lf 3293511) (lf 99517413531813) (lf 99517413531813)) (lf 12550758555) (lf 6376071255)) (node (node (lf 113809185431687) (lf 8389615677) (lf 113809185431687) (lf 113809185431687)) (node (lf 32438747504683) (lf 3285391) (lf 32438747504683) (lf 32438747504683)) (lf 175926223028284) (lf 6510256157)) (node (node (lf 10256777044238889312262) (lf 3285391) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 105015240155303) (lf 12101532535098123517960) (lf 7047258181)))) (node (node (node (node (lf 1089541) (lf 7986798631) (lf 1089541) (lf 1089541)) (node (lf 48932092846101) (lf 3391755) (lf 48932092846101) (lf 48932092846101)) (lf 132503030849709) (lf 12175328519692063694858)) (node (node (lf 92918464454791) (lf 61030076637231) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819095703) (lf 3457325) (lf 12819095703) (lf 12819095703)) (lf 16577454263) (lf 114912858316945)) (node (node (lf 86321394720907) (lf 1684415537855905846) (lf 86321394720907) (lf 86321394720907)) (node (lf 10847144912193109426215) (lf 3539279) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 95509714830349899919687708) (lf 1777753)) (node (node (lf 149534722342924) (lf 141304358985967) (lf 149534722342924) (lf 149534722342924)) (node (lf 837765199746654346) (lf 3219847) (lf 837765199746654346) (lf 837765199746654346)) (lf 117111478853765) (lf 69825498701855))) (node (node (node (lf 10000375941) (lf 13282160193960349040680) (lf 10000375941) (lf 10000375941)) (node (lf 1269787) (lf 3178773) (lf 1269787) (lf 1269787)) (lf 132504104607889) (lf 12249124496039062568972)) (node (node (lf 7379382255801213173892) (lf 140203773485231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953297049) (lf 3473717) (lf 12953297049) (lf 12953297049)) (lf 101717107875993) (lf 132506252353681)) (node (node (lf 6346382602072256233604) (lf 17248755897) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 22542605918217) (lf 3211615) (lf 22542605918217) (lf 22542605918217)) (lf 69823216672815) (lf 15101272277)) (node (node (lf 15944596496389) (lf 9408965512754617893054) (lf 15944596496389) (lf 15944596496389)) (node (lf 11068532865973856059404) (lf 1245208) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 12027736550504451858438) (lf 140202833862815))) (node (node (node (lf 4765048839) (lf 16040943787) (lf 4765048839) (lf 4765048839)) (node (lf 1286173) (lf 3522841) (lf 1286173) (lf 1286173)) (lf 3825639461) (lf 12322848423038629232654)) (node (node (lf 80396297311661228071944203) (lf 1657386792662171752) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 29140078370853) (lf 3440961) (lf 29140078370853) (lf 29140078370853)) (lf 4094124059) (lf 5973385237)) (node (node (lf 43432789794827) (lf 13946306040904549089338) (lf 43432789794827) (lf 43432789794827)) (node (lf 97318121824393) (lf 3391845) (lf 97318121824393) (lf 97318121824393)) (lf 105015642808479) (lf 6376087579)) (node (node (lf 117108525670533) (lf 17248952545) (lf 117108525670533) (lf 117108525670533)) (lf 61027123585063) (lf 48933166964805) (lf 1153045214564909264))) (node (node (node (lf 40133315338247) (lf 68726792429613) (lf 40133315338247) (lf 40133315338247)) (node (lf 34636696870935) (lf 3326245) (lf 34636696870935) (lf 34636696870935)) (lf 3825655847) (lf 131406606491851)) (node (node (lf 42333143932939) (lf 1675403389523623988) (lf 42333143932939) (lf 42333143932939)) (node (lf 125906229469349) (lf 3424585) (lf 125906229469349) (lf 125906229469349)) (lf 35738222026797) (lf 52232775720983)) (node (node (lf 96217938911371) (lf 14020088513050675347516) (lf 96217938911371) (lf 96217938911371)) (node (lf 58826892337163) (lf 3457393) (lf 58826892337163) (lf 58826892337163)) (lf 12953575601) (lf 8389304397)) (node (node (lf 118209782161559) (lf 3350935) (lf 118209782161559) (lf 118209782161559)) (lf 105015105904807) (lf 119310502109321) (lf 7852564517)))) (node (node (node (node (lf 4630585349) (lf 16040911015) (lf 4630585349) (lf 4630585349)) (node (lf 10330573028832560988180) (lf 3326221) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 106114751783057) (lf 129206509461643)) (node (node (lf 110512261111943) (lf 69826438094895) (lf 110512261111943) (lf 110512261111943)) (node (lf 8191210140077751713934) (lf 3408175) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9076653869361651826838) (lf 132506252353743)) (node (node (lf 112710479093899) (lf 17114783927) (lf 112710479093899) (lf 112710479093899)) (node (lf 96218610196615) (lf 3277139) (lf 96218610196615) (lf 96218610196615)) (lf 35738356244511) (lf 53332287332425)) (node (node (lf 97316511015053) (lf 140204578889967) (lf 97316511015053) (lf 97316511015053)) (node (lf 1417261) (lf 3342715) (lf 1417261) (lf 1417261)) (lf 125907840311429) (lf 69825364418639))) (node (node (node (lf 13221798021) (lf 8255283307) (lf 13221798021) (lf 13221798021)) (node (lf 32437673615371) (lf 3293461) (lf 32437673615371) (lf 32437673615371)) (lf 8855301943827497287824) (lf 114912724033677)) (node (node (lf 7379454317793767399556) (lf 131407143362735) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15101075613) (lf 3277113) (lf 15101075613) (lf 15101075613)) (lf 12953526453) (lf 8855446076609906966672)) (node (node (lf 7527046286980976582788) (lf 135256306548920) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 57728185999397) (lf 3408225) (lf 57728185999397) (lf 57728185999397)) (lf 106115691405487) (lf 14564368537)) (node (node (lf 46730922074117) (lf 17249067249) (lf 46730922074117) (lf 46730922074117)) (node (lf 95119232770189) (lf 1409068) (lf 95119232770189) (lf 95119232770189)) (lf 113812943986823) (lf 140202699514015))) (node (node (node (lf 11208302727) (lf 1126030764498567338) (lf 11208302727) (lf 11208302727)) (node (lf 1946378253) (lf 3293467) (lf 1946378253) (lf 1946378253)) (lf 4094074901) (lf 100949364644899552838074382)) (node (node (lf 10403045515) (lf 141303419363537) (lf 10403045515) (lf 10403045515)) (node (lf 55528894308389) (lf 3547567) (lf 55528894308389) (lf 55528894308389)) (lf 8254906427) (lf 14564368581)) (node (node (lf 43433863536647) (lf 140204578791611) (lf 43433863536647) (lf 43433863536647)) (node (lf 101716705222793) (lf 3309929) (lf 101716705222793) (lf 101716705222793)) (lf 7084410014100092207262) (lf 6510305357)) (node (node (lf 954862087519248516) (lf 9482770506746634698944) (lf 954862087519248516) (lf 954862087519248516)) (lf 11142328842320922066958) (lf 57729259986953) (lf 194620672491620))) (node (node (node (lf 13745036271621) (lf 1957999) (lf 13745036271621) (lf 13745036271621)) (node (lf 52231030431767) (lf 3309863) (lf 52231030431767) (lf 52231030431767)) (lf 4228309015) (lf 122609439662223)) (node (node (lf 42332338626565) (lf 16443547861) (lf 42332338626565) (lf 42332338626565)) (node (lf 125905692565637) (lf 3244363) (lf 125905692565637) (lf 125905692565637)) (lf 68723570860077) (lf 5839052823)) (node (node (lf 113810124955783) (lf 17181942010) (lf 113810124955783) (lf 113810124955783)) (node (lf 10994736874783114616842) (lf 3309941) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 1613893) (lf 12839492374438240485452)) (node (node (lf 963870386419859607) (lf 3449251) (lf 963870386419859607) (lf 963870386419859607)) (lf 131403384971407) (lf 936859236700815496) (lf 16443547813))))) (node (node (node (node (node (lf 90117) (lf 7986815079) (lf 90117) (lf 90117)) (node (lf 31337759301653) (lf 3358983) (lf 31337759301653) (lf 31337759301653)) (lf 8781442908838841073806) (lf 50033081294923)) (node (node (lf 40134925950981) (lf 62129856897103) (lf 40134925950981) (lf 40134925950981)) (node (lf 10551960982613777399822) (lf 3522857) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 93696104730989123407757334) (lf 8781587041621250719886)) (node (node (lf 42333143932933) (lf 139104664330421) (lf 42333143932933) (lf 42333143932933)) (node (lf 30239724216359) (lf 3391821) (lf 30239724216359) (lf 30239724216359)) (lf 35738221912093) (lf 16577667287)) (node (node (lf 7600842271574581174406) (lf 69826438225983) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 129204361732267) (lf 3252619) (lf 129204361732267) (lf 129204361732267)) (lf 11953940565911115726917) (lf 69825498701915))) (node (node (node (lf 4630683653) (lf 62129454243913) (lf 4630683653) (lf 4630683653)) (node (lf 12416393367) (lf 3326223) (lf 12416393367) (lf 12416393367)) (lf 132503030833321) (lf 59928551710789)) (node (node (lf 110511187370117) (lf 140203907735783) (lf 110511187370117) (lf 110511187370117)) (node (lf 10671562897) (lf 3162419) (lf 10671562897) (lf 10671562897)) (lf 35737953542185) (lf 114912724066449)) (node (node (lf 95118293082253) (lf 135805189939383) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875364007) (lf 3211609) (lf 127005875364007) (lf 127005875364007)) (lf 35738356146207) (lf 12691760790363645214744)) (node (node (lf 11879456909) (lf 140204310388959) (lf 11879456909) (lf 11879456909)) (node (lf 33538124849165) (lf 3359103) (lf 33538124849165) (lf 33538124849165)) (lf 1630279) (lf 105785658228184424664186910))) (node (node (node (lf 2617319431) (lf 7449960491) (lf 2617319431) (lf 2617319431)) (node (lf 87421711769739) (lf 3277079) (lf 87421711769739) (lf 87421711769739)) (lf 168229171806260) (lf 114362968211596)) (node (node (lf 5033271307) (lf 9372026984762365821102) (lf 5033271307) (lf 5033271307)) (node (lf 864778000343957648) (lf 3244349) (lf 864778000343957648) (lf 864778000343957648)) (lf 12953526441) (lf 745559)) (node (node (lf 17043571204103) (lf 69827377979483) (lf 17043571204103) (lf 17043571204103)) (node (lf 10920940888539839889416) (lf 3539297) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 140200686117047) (lf 8265118743802991411352)) (node (node (lf 10182836931263069331460) (lf 141304358772929) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 96768634470540) (lf 1687630) (lf 96768634470540) (lf 96768634470540)) (lf 118211393151111) (lf 1843297))) (node (node (node (lf 11208417415) (lf 59930564993069) (lf 11208417415) (lf 11208417415)) (node (lf 4093878285) (lf 3440927) (lf 4093878285) (lf 4093878285)) (lf 16443187381) (lf 131405666967751)) (node (node (lf 13624500363) (lf 140753663541424) (lf 13624500363) (lf 13624500363)) (node (lf 10773348927599370633253) (lf 3162439) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 12819325099) (lf 16443416725)) (node (node (lf 113809185431691) (lf 8389615733) (lf 113809185431691) (lf 113809185431691)) (node (lf 828759099802173576) (lf 3260781) (lf 828759099802173576) (lf 828759099802173576)) (lf 1441187619047702584) (lf 8389353501)) (node (node (lf 47832447000599) (lf 3227907) (lf 47832447000599) (lf 47832447000599)) (lf 105015240155307) (lf 12101532526851584983048) (lf 1876069)))) (node (node (node (node (lf 1138821) (lf 7449927751) (lf 1138821) (lf 1138821)) (node (lf 48932092846103) (lf 3178761) (lf 48932092846103) (lf 48932092846103)) (lf 97318524526761) (lf 50033081278475)) (node (node (lf 40134926082057) (lf 62129856700463) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819095707) (lf 3309867) (lf 12819095707) (lf 12819095707)) (lf 16577405111) (lf 114912858317001)) (node (node (lf 81000833945388945089052676) (lf 69826975162423) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 30239724199943) (lf 3440975) (lf 30239724199943) (lf 30239724199943)) (lf 68723570810925) (lf 16577650887)) (node (node (lf 1224988445433233416) (lf 14093884496544365527102) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102816082649227) (lf 3449251) (lf 102816082649227) (lf 102816082649227)) (lf 125907840344261) (lf 53332690001951))) (node (node (node (lf 10000343173) (lf 62129454227497) (lf 10000343173) (lf 10000343173)) (node (lf 12416393353) (lf 3457297) (lf 12416393353) (lf 12416393353)) (lf 106114751733905) (lf 7315497029)) (node (node (lf 110512261177481) (lf 140203907735727) (lf 110512261177481) (lf 110512261177481)) (node (lf 15100797073) (lf 3309875) (lf 15100797073) (lf 15100797073)) (lf 11511025036863824265240) (lf 132506252353737)) (node (node (lf 112710479093893) (lf 16577667257) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035927981128999046) (lf 3244381) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 69823216705583) (lf 119311441666201)) (node (node (lf 14027202705) (lf 9445881521099733975230) (lf 14027202705) (lf 14027202705)) (node (lf 11068316684945203691532) (lf 3506559) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 47833655336967) (lf 123710025162911))) (node (node (node (lf 4764852231) (lf 109412288176133265261412394) (lf 4764852231) (lf 4764852231)) (node (lf 86871888846986) (lf 3408153) (lf 86871888846986) (lf 86871888846986)) (lf 12483739828) (lf 61029271330887)) (node (node (lf 2885902347) (lf 62129856946281) (lf 2885902347) (lf 2885902347)) (node (lf 1008911880251703440) (lf 3350935) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 1531963) (lf 1744981)) (node (node (lf 43432789811215) (lf 69827243630651) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716168335525) (lf 3260771) (lf 101716168335525) (lf 101716168335525)) (lf 105015911243935) (lf 745499)) (node (node (lf 99516339658901) (lf 141304224686305) (lf 99516339658901) (lf 99516339658901)) (node (lf 61026049810471) (lf 2080894) (lf 61026049810471) (lf 61026049810471)) (lf 1035945575462789254) (lf 15101321425))) (node (node (node (lf 1122313) (lf 68727060930637) (lf 1122313) (lf 1122313)) (node (lf 10537312397) (lf 3178789) (lf 10537312397) (lf 10537312397)) (lf 1098979476296204436) (lf 122609439695047)) (node (node (lf 24740152582155) (lf 140753663295664) (lf 24740152582155) (lf 24740152582155)) (node (lf 95119098552453) (lf 3342663) (lf 95119098552453) (lf 95119098552453)) (lf 16845856939) (lf 5973401671)) (node (node (lf 96217938927759) (lf 8389566573) (lf 96217938927759) (lf 96217938927759)) (node (lf 25841543503883) (lf 3375473) (lf 25841543503883) (lf 25841543503883)) (lf 175926223028280) (lf 8389402701)) (node (node (lf 10256777044239291965446) (lf 3293443) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 97318524477583) (lf 114912455614661) (lf 7047258149)))) (node (node (node (node (lf 872488965) (lf 6912794663) (lf 872488965) (lf 872488965)) (node (lf 48932092846089) (lf 3178765) (lf 48932092846089) (lf 48932092846089)) (lf 106114751783081) (lf 129206509478091)) (node (node (lf 110510650499207) (lf 69826438291535) (lf 110510650499207) (lf 110510650499207)) (node (lf 14966579351) (lf 3506477) (lf 14966579351) (lf 14966579351)) (lf 12282290327) (lf 123709085573321)) (node (node (lf 95117487743115) (lf 1684411688424226870) (lf 95117487743115) (lf 95117487743115)) (node (lf 10847144912192706764806) (lf 3162451) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 95509714816837451367415836) (lf 53332287348809)) (node (node (lf 149534722342920) (lf 141304358953183) (lf 149534722342920) (lf 149534722342920)) (node (lf 1053937981860438154) (lf 3244411) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 125907571875973) (lf 69825364451407))) (node (node (node (lf 11074117765) (lf 13282128667113555558440) (lf 11074117765) (lf 11074117765)) (node (lf 17044376608779) (lf 3195157) (lf 17044376608779) (lf 17044376608779)) (lf 7084346957107568115856) (lf 114912724082885)) (node (node (lf 7379454313395251101828) (lf 131407411798191) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15100780697) (lf 3424567) (lf 15100780697) (lf 15100780697)) (lf 12416639145) (lf 8855446076609906966728)) (node (node (lf 7526974222789667537028) (lf 140753999134936) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 57727112241189) (lf 3244383) (lf 57727112241189) (lf 57727112241189)) (lf 69823216672799) (lf 123709622493337)) (node (node (lf 29139004497941) (lf 17249067261) (lf 29139004497941) (lf 29139004497941)) (node (lf 11068532865973856010252) (lf 1277980) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 12027736550504854511622) (lf 140202699579599))) (node (node (node (lf 79187223900077411688054791) (lf 16846250187) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15944730714125) (lf 3195163) (lf 15944730714125) (lf 15944730714125)) (lf 3825639445) (lf 12322920480632667160590)) (node (node (lf 9597722763) (lf 202317723713644) (lf 9597722763) (lf 9597722763)) (node (lf 24741763391493) (lf 3473729) (lf 24741763391493) (lf 24741763391493)) (lf 8254890043) (lf 696389)) (node (node (lf 43433863536651) (lf 140204713140459) (lf 43433863536651) (lf 43433863536651)) (node (lf 101716705222821) (lf 3539301) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833775) (lf 8255135819)) (node (node (lf 117110136348821) (lf 17248952513) (lf 117110136348821) (lf 117110136348821)) (lf 61027123585039) (lf 57729259987013) (lf 843877))) (node (node (node (lf 22541666164743) (lf 59930162339885) (lf 22541666164743) (lf 22541666164743)) (node (lf 52228882915351) (lf 3211559) (lf 52228882915351) (lf 52228882915351)) (lf 3825655831) (lf 122609439694991)) (node (node (lf 42334217674763) (lf 16980549861) (lf 42334217674763) (lf 42334217674763)) (node (lf 125905424130181) (lf 3457353) (lf 125905424130181) (lf 125905424130181)) (lf 35738222026781) (lf 6376054855)) (node (node (lf 113810124955787) (lf 141304224768245) (lf 113810124955787) (lf 113810124955787)) (node (lf 32438747488267) (lf 3482023) (lf 32438747488267) (lf 32438747488267)) (lf 12953526449) (lf 5704884253)) (node (node (lf 100615985488007) (lf 3391749) (lf 100615985488007) (lf 100615985488007)) (lf 96218744414351) (lf 119311039013001) (lf 6778560549)))) (node (node (node (node (lf 1409392645) (lf 16577781959) (lf 1409392645) (lf 1409392645)) (node (lf 10330573028832560988168) (lf 3211535) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 132504104607919) (lf 128656686547147)) (node (node (lf 84122371432581) (lf 110621361574202983892762670) (lf 84122371432581) (lf 84122371432581)) (node (lf 10671595673) (lf 3440943) (lf 10671595673) (lf 10671595673)) (lf 1515577) (lf 123709085573265)) (node (node (lf 112711552835723) (lf 16577781975) (lf 112711552835723) (lf 112711552835723)) (node (lf 127005338443943) (lf 3293523) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956091) (lf 53332287332377)) (node (node (lf 9731956873) (lf 140204578889951) (lf 9731956873) (lf 9731956873)) (node (lf 59926403964965) (lf 3391869) (lf 59926403964965) (lf 59926403964965)) (lf 954875284611965060) (lf 52232641437727))) (node (node (node (lf 7231862348606289805445) (lf 7315742795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 50029859659787) (lf 3326229) (lf 50029859659787) (lf 50029859659787)) (lf 8855301943827363070096) (lf 114362968260804)) (node (node (lf 1138699) (lf 140203773255855) (lf 1138699) (lf 1138699)) (node (lf 12953264273) (lf 3326265) (lf 12953264273) (lf 12953264273)) (lf 101716973658265) (lf 8855446076609906933904)) (node (node (lf 1171471) (lf 140753998905528) (lf 1171471) (lf 1171471)) (node (lf 57727112224777) (lf 3440993) (lf 57727112224777) (lf 57727112224777)) (lf 106115691405471) (lf 15101272265)) (node (node (lf 46732801155093) (lf 17249067233) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390243469) (lf 1425454) (lf 97318390243469) (lf 97318390243469)) (lf 127008023060679) (lf 1008928926440472734))) (node (node (node (lf 13355786375) (lf 68727060930667) (lf 13355786375) (lf 13355786375)) (node (lf 4093878299) (lf 3326235) (lf 4093878299) (lf 4093878299)) (lf 3557072917) (lf 114912858300615)) (node (node (lf 11476787339) (lf 141303419363505) (lf 11476787339) (lf 11476787339)) (node (lf 55528088969221) (lf 3178821) (lf 55528088969221) (lf 55528088969221)) (lf 3959775259) (lf 16443449557)) (node (node (lf 43433863667727) (lf 139654890217706) (lf 43433863667727) (lf 43433863667727)) (node (lf 6789194545579406164104) (lf 3342697) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751548574) (lf 8389402715)) (node (node (lf 1237015) (lf 3162371) (lf 1237015) (lf 1237015)) (lf 11142328850567594852366) (lf 57730333745221) (lf 1892581))) (node (node (node (lf 22541129293829) (lf 69826572574827) (lf 22541129293829) (lf 22541129293829)) (node (lf 52231030431759) (lf 3326247) (lf 52231030431759) (lf 52231030431759)) (lf 7986470967) (lf 131405532684431)) (node (node (lf 24740957921293) (lf 16443547829) (lf 24740957921293) (lf 24740957921293)) (node (lf 1026915284316102788) (lf 3260747) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 68723570860061) (lf 7986667543)) (node (node (lf 113811198697607) (lf 16980590836) (lf 113811198697607) (lf 113811198697607)) (node (lf 10994736881380184383498) (lf 3342709) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 46734412161093) (lf 12839492374438240485404)) (node (node (lf 963870386017198214) (lf 3482023) (lf 963870386017198214) (lf 963870386017198214)) (lf 131404458746023) (lf 972888033719779464) (lf 15369543845))))) (node (node (node (node (node (lf 90119) (lf 7047274567) (lf 90119) (lf 90119)) (node (lf 48929945346069) (lf 3383707) (lf 48929945346069) (lf 48929945346069)) (lf 8781505959783715651726) (lf 58829174317131)) (node (node (lf 22541666230281) (lf 62129856897071) (lf 22541666230281) (lf 22541666230281)) (node (lf 10551960982613777367054) (lf 3195179) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12819308727) (lf 8781650092566125297806)) (node (node (lf 42334217674757) (lf 1135041811574325428) (lf 42334217674757) (lf 42334217674757)) (node (lf 25841275035655) (lf 3539277) (lf 25841275035655) (lf 25841275035655)) (lf 68723839311917) (lf 14564384919)) (node (node (lf 7600842271574514024582) (lf 14093884496544902529118) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 102815948431499) (lf 3277175) (lf 102815948431499) (lf 102815948431499)) (lf 11953940565910847266820) (lf 53332690034719))) (node (node (node (lf 4630814725) (lf 62129454243881) (lf 4630814725) (lf 4630814725)) (node (lf 10268876937) (lf 3375377) (lf 10268876937) (lf 10268876937)) (lf 106114751766673) (lf 7315497035)) (node (node (lf 110512261111941) (lf 132507192058063) (lf 110512261111941) (lf 110512261111941)) (node (lf 12953313433) (lf 3195187) (lf 12953313433) (lf 12953313433)) (lf 35737953542169) (lf 132506252353741)) (node (node (lf 112710479126669) (lf 1144050110474928310) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005338427527) (lf 3277145) (lf 127005338427527) (lf 127005338427527)) (lf 69823350956079) (lf 123709622509769)) (node (node (lf 14026940557) (lf 140204310388927) (lf 14026940557) (lf 14026940557)) (node (lf 59927477723173) (lf 3383707) (lf 59927477723173) (lf 59927477723173)) (lf 47834058006599) (lf 105785658223678075989245982))) (node (node (node (lf 4764803079) (lf 8255266891) (lf 4764803079) (lf 4764803079)) (node (lf 102815008792731) (lf 3293463) (lf 102815008792731) (lf 102815008792731)) (lf 1499317) (lf 1695823)) (node (node (lf 1812062219) (lf 9372026984762097385646) (lf 1812062219) (lf 1812062219)) (node (lf 1008893188419813520) (lf 3277117) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 12953526425) (lf 185823505596500)) (node (node (lf 25839664226311) (lf 69827377979451) (lf 25839664226311) (lf 25839664226311)) (node (lf 10920940896786378440712) (lf 3162467) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 106115691307167) (lf 778331)) (node (node (lf 10182981059645284720644) (lf 17249050865) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 95119165653132) (lf 1835104) (lf 95119165653132) (lf 95119165653132)) (lf 127007486173319) (lf 6510338137))) (node (node (node (lf 13355901063) (lf 68727060930661) (lf 13355901063) (lf 13355901063)) (node (lf 10478020865789331144716) (lf 3473695) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12148056213) (lf 114912858267791)) (node (node (lf 7453250302387237781643) (lf 132507124760752) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10773348927599102173188) (lf 3211591) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 12819325083) (lf 1098997070629994644)) (node (node (lf 87420906365063) (lf 8389615725) (lf 87420906365063) (lf 87420906365063)) (node (lf 828759099802157192) (lf 3309933) (lf 828759099802157192) (lf 828759099802157192)) (lf 1441187619047702584) (lf 6510256205)) (node (node (lf 47830836371463) (lf 3252619) (lf 47830836371463) (lf 47830836371463)) (lf 97318524510351) (lf 99135754527523827993837576) (lf 7315726437)))) (node (node (node (node (lf 1138823) (lf 7449927719) (lf 1138823) (lf 1138823)) (node (lf 31337759285257) (lf 3211529) (lf 31337759285257) (lf 31337759285257)) (lf 106114751783085) (lf 58829174300683)) (node (node (lf 79791760605869319544422404) (lf 69826438324303) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 14966579355) (lf 3326251) (lf 14966579355) (lf 14966579355)) (lf 12819292327) (lf 123709085573325)) (node (node (lf 81000834017446539126980612) (lf 69826975031351) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 56628540203047) (lf 3457359) (lf 56628540203047) (lf 56628540203047)) (lf 68723570810909) (lf 16577650839)) (node (node (lf 1224988445433233416) (lf 14093884494345342271550) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 129205167055019) (lf 3187075) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342661) (lf 69825498701903))) (node (node (node (lf 11074084997) (lf 57731139051561) (lf 11074084997) (lf 11074084997)) (node (lf 14563877001) (lf 3490065) (lf 14563877001) (lf 14563877001)) (lf 132504104607913) (lf 5167947789)) (node (node (lf 110512261243017) (lf 132507191861423) (lf 110512261243017) (lf 110512261243017)) (node (lf 15101075615) (lf 3326259) (lf 15101075615) (lf 15101075615)) (lf 106115288719529) (lf 123709085524113)) (node (node (lf 112711552835717) (lf 17248985305) (lf 112711552835717) (lf 112711552835717)) (node (lf 1035927981531652230) (lf 3277149) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 69823216705567) (lf 14564384921)) (node (node (lf 7674638247921714299016) (lf 9445881521099197104318) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11068532865973856059428) (lf 3539327) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 56629748359175) (lf 140202833862863))) (node (node (node (lf 2617434119) (lf 16846282987) (lf 2617434119) (lf 2617434119)) (node (lf 102265051635850) (lf 3424537) (lf 102265051635850) (lf 102265051635850)) (lf 1482805) (lf 61029271330831)) (node (node (lf 5033385995) (lf 1657386792662171752) (lf 5033385995) (lf 5033385995)) (node (lf 1008911880117485712) (lf 3375425) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 4228358203) (lf 729173)) (node (node (lf 43433863553039) (lf 13946306041455445885018) (lf 43433863553039) (lf 43433863553039)) (node (lf 92919941079177) (lf 3309923) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866543) (lf 6376087627)) (node (node (lf 117108525703317) (lf 141304224686273) (lf 117108525703317) (lf 117108525703317)) (lf 61027123585067) (lf 1035945575865442438) (lf 17248821471))) (node (node (node (lf 13745036271623) (lf 68727060930605) (lf 13745036271623) (lf 13745036271623)) (node (lf 86321998758028) (lf 3260709) (lf 86321998758028) (lf 86321998758028)) (lf 1499191) (lf 131405532717255)) (node (node (lf 42332338626571) (lf 2007157) (lf 42332338626571) (lf 42332338626571)) (node (lf 125905692598437) (lf 3375433) (lf 125905692598437) (lf 125905692598437)) (lf 16845856923) (lf 7986683991)) (node (node (lf 113810124972175) (lf 8389566525) (lf 113810124972175) (lf 113810124972175)) (node (lf 58827026571307) (lf 3408241) (lf 58827026571307) (lf 58827026571307)) (lf 175926223011896) (lf 6510190621)) (node (node (lf 118208171548823) (lf 3318163) (lf 118208171548823) (lf 118208171548823)) (lf 131403519221927) (lf 110514274869385) (lf 7315693637)))) (node (node (node (node (lf 1409359877) (lf 16577847527) (lf 1409359877) (lf 1409359877)) (node (lf 10330428896601853558792) (lf 3244301) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 97318524493969) (lf 113813212455051)) (node (node (lf 92919001325703) (lf 69826438291503) (lf 92919001325703) (lf 92919001325703)) (node (lf 14966579343) (lf 3522861) (lf 14966579343) (lf 14966579343)) (lf 16577388711) (lf 132505178595529)) (node (node (lf 112709673787531) (lf 17114783975) (lf 112709673787531) (lf 112709673787531)) (node (lf 10847144912193109417990) (lf 3195219) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1564735) (lf 53332287348761)) (node (node (lf 149534722326536) (lf 141304358953151) (lf 149534722326536) (lf 149534722326536)) (node (lf 1053944578930204810) (lf 3277179) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 125908377247941) (lf 52232909873183))) (node (node (node (lf 13221601413) (lf 1925227) (lf 13221601413) (lf 13221601413)) (node (lf 32437673631771) (lf 3227925) (lf 32437673631771) (lf 32437673631771)) (lf 8855234388183685070992) (lf 114912724082829)) (node (node (lf 7379454317793297612932) (lf 140203773452495) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12953297041) (lf 3473719) (lf 12953297041) (lf 12953297041)) (lf 12416639129) (lf 8265082710607389065360)) (node (node (lf 7527046280383705464964) (lf 140753999134904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 57728185999399) (lf 3318163) (lf 57728185999399) (lf 57728185999399)) (lf 69823216607263) (lf 14564368585)) (node (node (lf 46731190542357) (lf 141304359002353) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390292645) (lf 1294366) (lf 97318390292645) (lf 97318390292645)) (lf 118211393167559) (lf 122609976598687))) (node (node (node (lf 9597689991) (lf 16846250155) (lf 9597689991) (lf 9597689991)) (node (lf 1946378261) (lf 3244315) (lf 1946378261) (lf 1946378261)) (lf 7852204085) (lf 12322920488879339945998)) (node (node (lf 11476770955) (lf 202317723713640) (lf 11476770955) (lf 11476770955)) (node (lf 55528357437477) (lf 3506497) (lf 55528357437477) (lf 55528357437477)) (lf 4228341803) (lf 696341)) (node (node (lf 25840603750407) (lf 140204713140411) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318121808009) (lf 3178857) (lf 97318121808009) (lf 97318121808009)) (lf 140200551833759) (lf 6107521051)) (node (node (lf 810733705035423876) (lf 17248821441) (lf 810733705035423876) (lf 810733705035423876)) (lf 11142112669538808283150) (lf 57730333745223) (lf 876645))) (node (node (node (lf 40133852209159) (lf 68726792233005) (lf 40133852209159) (lf 40133852209159)) (node (lf 34636696838159) (lf 3227943) (lf 34636696838159) (lf 34636696838159)) (lf 7986421815) (lf 131405532717199)) (node (node (lf 15944059559941) (lf 16980549845) (lf 15944059559941) (lf 15944059559941)) (node (lf 99517413499013) (lf 3490121) (lf 99517413499013) (lf 99517413499013)) (lf 68723839311931) (lf 6376054807)) (node (node (lf 113811198697611) (lf 140754468946164) (lf 113811198697611) (lf 113811198697611)) (node (lf 58827026554891) (lf 3506545) (lf 58827026554891) (lf 58827026554891)) (lf 17248559289) (lf 8389304349)) (node (node (lf 118208171532423) (lf 3416479) (lf 118208171532423) (lf 118208171532423)) (lf 131403384971431) (lf 972891882211819716) (lf 107598678076773038304034852)))) (node (node (node (node (lf 2483134469) (lf 16577781927) (lf 2483134469) (lf 2483134469)) (node (lf 10330573028832560971784) (lf 3244303) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 132503030849681) (lf 128656552321162)) (node (node (lf 92918464454789) (lf 140203907735787) (lf 92918464454789) (lf 92918464454789)) (node (lf 10671595665) (lf 3457327) (lf 10671595665) (lf 10671595665)) (lf 35737953558569) (lf 132505178595473)) (node (node (lf 86321394720901) (lf 16577781943) (lf 86321394720901) (lf 86321394720901)) (node (lf 100616656707719) (lf 3342675) (lf 100616656707719) (lf 100616656707719)) (lf 35738356211759) (lf 48933972287513)) (node (node (lf 11879456911) (lf 140204578889919) (lf 11879456911) (lf 11879456911)) (node (lf 33538124898317) (lf 3416479) (lf 33538124898317) (lf 33538124898317)) (lf 1026932878649892996) (lf 69825364418591))) (node (node (node (lf 1105927) (lf 7315742763) (lf 1105927) (lf 1105927)) (node (lf 50031738740763) (lf 3162391) (lf 50031738740763) (lf 50031738740763)) (lf 450613) (lf 936861435992506508)) (node (node (lf 1006739467) (lf 9372026984762366017742) (lf 1006739467) (lf 1006739467)) (node (lf 15100747921) (lf 3473723) (lf 15100747921) (lf 15100747921)) (lf 12416622761) (lf 8855446076609772716176)) (node (node (lf 17043571204107) (lf 140753864687800) (lf 17043571204107) (lf 17043571204107)) (node (lf 57728185999369) (lf 3473761) (lf 57728185999369) (lf 57728185999369)) (lf 140200686117051) (lf 123709622395033)) (node (node (lf 29139004465157) (lf 17249067201) (lf 29139004465157) (lf 29139004465157)) (node (lf 792728653582860428) (lf 1572928) (lf 792728653582860428) (lf 792728653582860428)) (lf 118210990497927) (lf 1144037465621446814))) (node (node (node (lf 10134610055) (lf 62129722712141) (lf 10134610055) (lf 10134610055)) (node (lf 33537050976269) (lf 3391773) (lf 33537050976269) (lf 33537050976269)) (lf 93091568025198314593222676) (lf 122609573945547)) (node (node (lf 13624270987) (lf 132507191877809) (lf 13624270987) (lf 13624270987)) (node (lf 55528894341157) (lf 3260741) (lf 55528894341157) (lf 55528894341157)) (lf 8254873643) (lf 14564368533)) (node (node (lf 81605370723245044522893318) (lf 138555311341754) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 828759099802173604) (lf 3391851) (lf 828759099802173604) (lf 828759099802173604)) (lf 9371810785588483047582) (lf 6510305309)) (node (node (lf 17044108140551) (lf 3187075) (lf 17044108140551) (lf 17044108140551)) (lf 11142328850567594819598) (lf 57730333745161) (lf 1925349))) (node (node (node (lf 40133315338245) (lf 62129856929871) (lf 40133315338245) (lf 40133315338245)) (node (lf 10551816850382935736334) (lf 3424553) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 3691307031) (lf 131406606491791)) (node (node (lf 42333143965709) (lf 16443416757) (lf 42333143965709) (lf 42333143965709)) (node (lf 1026919682362613892) (lf 3293515) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 35738221977645) (lf 103367511432038939215052822)) (node (node (lf 113811198828687) (lf 17181942004) (lf 113811198828687) (lf 113811198828687)) (node (lf 10994736881380318601226) (lf 3162487) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 55530505183301) (lf 12839492371139302883356)) (node (node (lf 963870386419851398) (lf 3490053) (lf 963870386419851398) (lf 963870386419851398)) (lf 131403384938639) (lf 972891882211819656) (lf 134155788124324))))) (node (node (node (node (node (lf 141837671120900) (lf 7047274535) (lf 141837671120900) (lf 141837671120900)) (node (lf 31337759301641) (lf 3424519) (lf 31337759301641) (lf 31337759301641)) (lf 8781505959783715618958) (lf 43435877294091)) (node (node (lf 40133852274697) (lf 69826572574799) (lf 40133852274697) (lf 40133852274697)) (node (lf 10671579287) (lf 3244331) (lf 10671579287) (lf 10671579287)) (lf 12416639143) (lf 8781650092566125265038)) (node (node (lf 42334217805837) (lf 2023543) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628003282983) (lf 3359055) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311901) (lf 14967038151)) (node (node (lf 1187857) (lf 14093884496544902529086) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 3309943) (lf 129205167038635) (lf 129205167038635)) (lf 11953940565911115702276) (lf 53332690001999))) (node (node (node (lf 78582687194285503361908741) (lf 57731273269289) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 12416393365) (lf 3408145) (lf 12416393365) (lf 12416393365)) (lf 132504104607917) (lf 5167996941)) (node (node (lf 92919001391241) (lf 132507192058031) (lf 92919001391241) (lf 92919001391241)) (node (lf 15100797081) (lf 3227955) (lf 15100797081) (lf 15100797081)) (lf 31339638497305) (lf 123709085556881)) (node (node (lf 112711552868493) (lf 17249001717) (lf 112711552868493) (lf 112711552868493)) (node (lf 127005875298439) (lf 3342681) (lf 127005875298439) (lf 127005875298439)) (lf 69823350956063) (lf 15101272279)) (node (node (lf 11879456905) (lf 9445881521099734106334) (lf 11879456905) (lf 11879456905)) (node (lf 59926403915789) (lf 3408255) (lf 59926403915789) (lf 59926403915789)) (lf 56630151028807) (lf 123710025162959))) (node (node (node (lf 1543626759) (lf 8255266859) (lf 1543626759) (lf 1543626759)) (node (lf 102814874558603) (lf 3326231) (lf 102814874558603) (lf 102814874558603)) (lf 1532085) (lf 61028197556295)) (node (node (lf 2885804043) (lf 9372022478413690945710) (lf 2885804043) (lf 2885804043)) (node (lf 1008911880251736216) (lf 3309885) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 12416524441) (lf 1761493)) (node (node (lf 43431850270727) (lf 68727732002875) (lf 43431850270727) (lf 43431850270727)) (node (lf 10920940896786378424328) (lf 3195235) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 140200686117039) (lf 745547)) (node (node (lf 10182981059645553156100) (lf 17249050849) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 96768634421388) (lf 1966192) (lf 96768634421388) (lf 96768634421388)) (lf 127008023044231) (lf 193520556818520))) (node (node (node (lf 13356032135) (lf 62129722662989) (lf 13356032135) (lf 13356032135)) (node (lf 10537361557) (lf 3490079) (lf 10537361557) (lf 10537361557)) (lf 16443154597) (lf 131406606508239)) (node (node (lf 1155085) (lf 1153054011731607728) (lf 1155085) (lf 1155085)) (node (lf 10773348927599370608644) (lf 3260743) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 16845889723) (lf 1761367)) (node (node (lf 96216999387271) (lf 68727732019261) (lf 96216999387271) (lf 96216999387271)) (node (lf 1400875) (lf 3244399) (lf 1400875) (lf 1400875)) (lf 1441187619047702584) (lf 8389402709)) (node (node (lf 47832447049751) (lf 3260675) (lf 47832447049751) (lf 47832447049751)) (lf 131403519221931) (lf 12101532535098123534344) (lf 7852597349)))) (node (node (node (node (lf 9262121092) (lf 7986798663) (lf 9262121092) (lf 9262121092)) (node (lf 48929945329673) (lf 3358987) (lf 48929945329673) (lf 48929945329673)) (lf 97318524526737) (lf 12175328519691929477130)) (node (node (lf 84122371432583) (lf 69826438324271) (lf 84122371432583) (lf 84122371432583)) (node (lf 10671546511) (lf 3391789) (lf 10671546511) (lf 10671546511)) (lf 12819292311) (lf 132505178595533)) (node (node (lf 81000834017453136196747268) (lf 1684415537855905878) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 56628003266567) (lf 3490127) (lf 56628003266567) (lf 56628003266567)) (lf 68723570745373) (lf 9076798002144061472918)) (node (node (lf 1224988445433233416) (lf 115457101795695841518534718) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 129204361715851) (lf 3195259) (lf 129204361715851) (lf 129204361715851)) (lf 125908377215173) (lf 53332689936415))) (node (node (node (lf 13221568645) (lf 62129453998121) (lf 13221568645) (lf 13221568645)) (node (lf 7969822186296669536392) (lf 3522833) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132503030800529) (lf 7315496973)) (node (node (lf 6198790635083801870468) (lf 140203773485263) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10537345169) (lf 3391797) (lf 10537345169) (lf 10537345169)) (lf 12953526455) (lf 132505178546321)) (node (node (lf 112711552966797) (lf 17248985273) (lf 112711552966797) (lf 112711552966797)) (node (lf 1384489) (lf 3342685) (lf 1384489) (lf 1384489)) (lf 34638307647519) (lf 123709622493385)) (node (node (lf 1220629) (lf 9445881518900173848766) (lf 1220629) (lf 1220629)) (node (lf 11068532857727317475340) (lf 1179664) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 56630151012359) (lf 123710025097375))) (node (node (node (lf 4764917767) (lf 16040943819) (lf 4764917767) (lf 4764917767)) (node (lf 102265185853578) (lf 3473689) (lf 102265185853578) (lf 102265185853578)) (lf 4094107701) (lf 12322920488879339946054)) (node (node (lf 5033517067) (lf 1657386792662171752) (lf 5033517067) (lf 5033517067)) (node (lf 1351717) (lf 3408193) (lf 1351717) (lf 1351717)) (lf 4094124075) (lf 5973385285)) (node (node (lf 25840603750411) (lf 13946297033705294348346) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716705222823) (lf 3342691) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866527) (lf 8255168603)) (node (node (lf 99516339626117) (lf 141304224555201) (lf 99516339626117) (lf 99516339626117)) (lf 61026049810447) (lf 1646665) (lf 15101272273))) (node (node (node (lf 22541129293831) (lf 62129722466349) (lf 22541129293831) (lf 22541129293831)) (node (lf 1302559) (lf 3309861) (lf 1302559) (lf 1302559)) (lf 4228325431) (lf 113813078204559)) (node (node (lf 24740957888523) (lf 68727329300533) (lf 24740957888523) (lf 24740957888523)) (node (lf 99517145063557) (lf 3408201) (lf 99517145063557) (lf 99517145063557)) (lf 1126004372998013082) (lf 5973401623)) (node (node (lf 113811198713999) (lf 8389500989) (lf 113811198713999) (lf 113811198713999)) (node (lf 58827831877675) (lf 3441009) (lf 58827831877675) (lf 58827831877675)) (lf 12953575609) (lf 8389402653)) (node (node (lf 100615582834823) (lf 3326211) (lf 100615582834823) (lf 100615582834823)) (lf 131403519221903) (lf 114912455614601) (lf 7315693605)))) (node (node (node (node (lf 2483101701) (lf 16040911047) (lf 2483101701) (lf 2483101701)) (node (lf 10330573011789929414664) (lf 3260685) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 132503030849705) (lf 129206375243915)) (node (node (lf 110511187370119) (lf 61029808201775) (lf 110511187370119) (lf 110511187370119)) (node (lf 14966841503) (lf 3359023) (lf 14966841503) (lf 14966841503)) (lf 16577388695) (lf 114912858284177)) (node (node (lf 95118293049483) (lf 17114783959) (lf 95118293049483) (lf 95118293049483)) (node (lf 100617059377319) (lf 3227987) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244527) (lf 48934106505241)) (node (node (lf 9731956877) (lf 141304358756543) (lf 9731956877) (lf 9731956877)) (node (lf 1053944579064422538) (lf 3309947) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 117111747289221) (lf 69825364451359))) (node (node (node (lf 11074183301) (lf 7449976939) (lf 11074183301) (lf 11074183301)) (node (lf 50029859676187) (lf 3277077) (lf 50029859676187) (lf 50029859676187)) (lf 8855301943827497320592) (lf 112713566560397)) (node (node (lf 7379454317793767399558) (lf 140203773452463) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15100780689) (lf 3178809) (lf 15100780689) (lf 15100780689)) (lf 106115288703145) (lf 8855378520966094717072)) (node (node (lf 7527046286980976582794) (lf 1153056760913395896) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 57727112241161) (lf 3375457) (lf 57727112241161) (lf 57727112241161)) (lf 96114251522628260181950494) (lf 119311307448473)) (node (node (lf 29138736029701) (lf 141304359002305) (lf 29138736029701) (lf 29138736029701)) (node (lf 97318390292621) (lf 1376296) (lf 97318390292621) (lf 97318390292621)) (lf 127007486189767) (lf 140202699579551))) (node (node (node (lf 10134560903) (lf 15772246187) (lf 10134560903) (lf 10134560903)) (node (lf 33537051025421) (lf 3277083) (lf 33537051025421) (lf 33537051025421)) (lf 4094074917) (lf 12322920488879339913230)) (node (node (lf 13624254603) (lf 202317723697256) (lf 13624254603) (lf 13624254603)) (node (lf 29139809902597) (lf 3522881) (lf 29139809902597) (lf 29139809902597)) (lf 4228341787) (lf 5704818709)) (node (node (lf 43432789794823) (lf 139105067163835) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716168319113) (lf 3211625) (lf 101716168319113) (lf 101716168319113)) (lf 140200551768223) (lf 8255135771)) (node (node (lf 954862087250813060) (lf 141303419248833) (lf 954862087250813060) (lf 954862087250813060)) (lf 11142328850567594852390) (lf 48933166964745) (lf 876647))) (node (node (node (lf 40134925950983) (lf 110016824868412175078228012) (lf 40134925950983) (lf 40134925950983)) (node (lf 52228882882575) (lf 3260711) (lf 52228882882575) (lf 52228882882575)) (lf 4228309031) (lf 131406606491847)) (node (node (lf 24740152582149) (lf 16980549813) (lf 24740152582149) (lf 24740152582149)) (node (lf 125906229502117) (lf 3539273) (lf 125906229502117) (lf 125906229502117)) (lf 33539064438813) (lf 7986667591)) (node (node (lf 96217938911367) (lf 140754468946164) (lf 96217938911367) (lf 96217938911367)) (node (lf 10994520702001000833034) (lf 3539313) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 1153027620231119024) (lf 8389238813)) (node (node (lf 819742003801809030) (lf 3424517) (lf 819742003801809030) (lf 819742003801809030)) (lf 131404458746027) (lf 7969930299079227113608) (lf 16443547845)))) (node (node (node (node (lf 4630618117) (lf 15503777959) (lf 4630618117) (lf 4630618117)) (node (lf 10268893333) (lf 3260687) (lf 10268893333) (lf 10268893333)) (lf 106114751766697) (lf 128656686538890)) (node (node (lf 110510650499205) (lf 132507192090831) (lf 110510650499205) (lf 110510650499205)) (node (lf 12953313437) (lf 3506479) (lf 12953313437) (lf 12953313437)) (lf 35737953558553) (lf 123709085556937)) (node (node (lf 95117487743109) (lf 16577650871) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005875314855) (lf 3359063) (lf 127005875314855) (lf 127005875314855)) (lf 35738356211743) (lf 53332287234073)) (node (node (lf 9731940489) (lf 140204578824415) (lf 9731940489) (lf 9731940489)) (node (lf 59927477723179) (lf 3473789) (lf 59927477723179) (lf 59927477723179)) (lf 1026937276696404100) (lf 69825364353055))) (node (node (node (lf 1006706695) (lf 8255299691) (lf 1006706695) (lf 1006706695)) (node (lf 10404369013426366930954) (lf 3211543) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 483381) (lf 114362968260748)) (node (node (lf 1812045835) (lf 9372026984762366017710) (lf 1812045835) (lf 1812045835)) (node (lf 15101075609) (lf 3506491) (lf 15101075609) (lf 15101075609)) (lf 12416622745) (lf 712789)) (node (node (lf 25839664226315) (lf 2056315) (lf 25839664226315) (lf 25839664226315)) (node (lf 10920724715757726105608) (lf 3490145) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691372719) (lf 15101272217)) (node (node (lf 46731190509573) (lf 141304358904033) (lf 46731190509573) (lf 46731190509573)) (node (lf 96768634470564) (lf 1638472) (lf 96768634470564) (lf 96768634470564)) (lf 127007083520135) (lf 1144037465621381278))) (node (node (node (lf 11208351879) (lf 62129722712109) (lf 11208351879) (lf 11208351879)) (node (lf 1946329101) (lf 3359007) (lf 1946329101) (lf 1946329101)) (lf 12416622757) (lf 131405666967755)) (node (node (lf 11476885643) (lf 141303419117745) (lf 11476885643) (lf 11476885643)) (node (lf 55528357404677) (lf 3293509) (lf 55528357404677) (lf 55528357404677)) (lf 8254873627) (lf 16443416773)) (node (node (lf 87420906365067) (lf 139654822969530) (lf 87420906365067) (lf 87420906365067)) (node (lf 792726454291169416) (lf 3178861) (lf 792726454291169416) (lf 792726454291169416)) (lf 1581121) (lf 8389353549)) (node (node (lf 30238650343447) (lf 3195139) (lf 30238650343447) (lf 30238650343447)) (lf 91277957943849737030778894) (lf 12101532535098123534404) (lf 1925351))) (node (node (node (lf 22541666164741) (lf 62129856929839) (lf 22541666164741) (lf 22541666164741)) (node (lf 10551960965571011592206) (lf 3457321) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 7986405415) (lf 8781650092566125297862)) (node (node (lf 42334217707533) (lf 139104664461525) (lf 42334217707533) (lf 42334217707533)) (node (lf 1026919682631049348) (lf 3342667) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 35738221977629) (lf 14967054551)) (node (node (lf 7600770206283894702214) (lf 2089087) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 102816082665643) (lf 3211639) (lf 102816082665643) (lf 102816082665643)) (lf 42336097181701) (lf 1826911)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (lf 7010555477762724118670) (lf 972891882211803272) (lf 1892455))))))
set_option maxRecDepth 524288 in
private def p688663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29946b5cb73161935a612f82ae9acf08f42214d659676358e5c58af09a83094c00d87670ed61d6c0858d410d89358623785190885312628a85230a4a31245da4d5f8816101c202831706fe112a6aec2510599356e0388d59828e064a6abc5170a362fee5fd8bba9aab1a3c5e14917922e2f2a6a2c78d131932d645388a10fc20bb46a2835c956f12ac2218cb5156d354e03885e70096064a6a8c7d3113534d669a8a309a9f340c5124d4d85362ed2624cbcb0f6e31226a5c44b0aa20ffa6a4c7d90b0e2d145c68ada9a8f110c4f88aac9a8b0fd41e04d439762126c0d787111a8608bc24983629a872ec424d81af0e2208bc0fe806306c535063c580bd050534fe2938bca9a7b1b443898d3b9972071269ccba5160d34de0038a131a6b2e344ed4d31974a2b3211ec5191a6208f43624d338dea07a2378c27d05061bc40f44d318f16079414042a397620a8c5d74d2f98ce234a696c8350fb134ae1c18bba9a531a045e14d27817a09f2157cbaf17660abc5d8409b811e026a692cbb3175e0a745da4d239112234a0b2c165001d321e0488c869a4313741d64d1f952e2e945b54beb97d62f0a68ecbcb122e24ea68dc19307b634666448a249a2f23ac5e34d15991a2382689c23f172e344659a8a589a1f021c0c94d0d8296064a685c6ab177d34261598bb09a0f2ecc15b8bae9a0b2b34681cba514bd34065028a2499ff2dfc489497591ee25d2667c23f199e1b1267ecbb7062e2eea67dc7e711e122a643c88a90caa2f0a67cc03d00d601bc0388bb7177e131c3a0893b045e125c38681fc99ef0c141ea49e393c6001a67ac19318e6158a679c9fb1456064a678ccef098615da677c53d0a86112a676cbb705d20f1a675c9cd11d533a62f485e1100a16ca666c007047e33344f14ce791c2339644f88a50fc1329665287c694b727c452d4ce383be0a14237821a99c3295411f4cdf9582144a66ecb2b0ef9336e5c18b1684a7094c5d98231035e039c1364aed960e2e945764cd9987622ac2034cd78e0e2082646c8a3191933565dc8bb719a70bac1e34cd1995e08fc667cb17199b2e0c52a4ccb89522edc4e28c189993069c4754cc798fa15aa662cb4115a91abe3578bbe99871ca449d4cc19156238a65fcaa3088532f65df86af11d532ee600800694cf27fc5334cb98d8a32de5188b8d162532d65c68aa29967229c45087e0815b02b45db4cb197222cc2657c7150e361b12656cc730ad132ae0ed821a995315a46398192994f24d4381893c994b064c651cb3d19432dcc5154c9f832632762b68c7398e628aa64dcb43193315a464bca0115ad325603983050436324e1a28c91949e29fe5b98a7e991f277458986c4991b22743f04c8b940a2e8c4c54c89974a2a5a643c09d001d321611f844314aa2e0c5534c8396e62dc2640c21b18de2cea63fcbc311522f1a63ecad518f72d0459f4c798eae08fa63bc56918eb2dc4639cb7315a531c610d8ad118df2e2c5264a8394022a0a636cba5174506ee4a28757047e29544f28aa7162e110c0dd86c498d72db4634cb9d1735027e04f8bbe98cf2dc4632cb73167926ae4d58bca8137026c0074c63923e12d4396893698c326244c588091225029e0538bb698bf16a43284a1793d2285a62ec82f11ad316e2c685fe98b3141c2b44c57891612144d54c55888e11242644c5380160bac1778395089630ec48c88b0877b0ef45dc4c2b90f2221c615840498a3080410285e88aa723d447b88f30d92112c60a87a9122e154c4d74c4f92ee23dc6208c3b8a9a30ea626c7a91859312e3d48c49922e26aa620c8f31882305448b89a8988f1ab439d85fc988b1eb445d89ac988715344aa89aa988323d43644c3f8f5a1a6c3e84c3d91e624d2458c8b112a626a2614c7271851269e4d389af12aa30ee2a9844a987323cc4be4c3792ee24f44aa8bf6986b26844cf8406986706c40da8c02986315fc2bd8c03800e300c3624c2f903624ca616c9170e1d30ae0b78bc298531cc43644c2789fe13cc221416782ce05840074c2588862a9455389e113ca29cc5438c2507ae0f6c189827710222632612c37b0fae211c189898b04ee0f72611c9df154a001c2218c2186e6053c1ed4c1f810a30765db8c1b884623aa60cc42f11d5305e4948364982b22c445b87e095232dcc5484c138bfe17f42c5858d0fc216fc0074c118d3e1c942ff85fd0fa2162438386c8981f2dd446a45478a8e2eea581cb9d160530360b781ac9817239c5e34c09969a1f62603c36907b5301600389ed13d52fce5f9800718072c64600cb6913cd12de4d38bca895b12b425b844a97ff22845dd4a5d973a29725fec7c714be2e9459b4bfb91562f2a5fcc93d127623dc48e844a97ef12f4259844a97eb17f42ff85890b161b242dd858d0b7a1f84007861701c91c96392872f0d912fce3ae87690d890aae1558bae835706ac5d74bf18f8e1da45f24bef8e761cfc5df8bb1011608725f6c11307020f025f5c6130c7d08f628c8785047a0a04141804703d10c6e5db831b17752fa6345858d0cfe2f9e30a800e97cb1e043c386c497c70d845db4be18b6a163c3644bdf8c82196c3214bdd976e2ee417683c697b71a8c2c5864297b321f444187d897af037430f4bd58c8619843204bd38cfe1a1c06e861c97a321bc46b4bcf8d0e1a24348861c979b17a42ef80450b65) (q (ReplayFast.packedGroup 6 0xd8634788e683532f145de8109030e114c24d8253003606bc07380fd01da03fc5d98bb90352330c0ff84a9041a2edc66c8bc70ed62f246c3826d0596334c146828b0486350c2058bbb1a7e03fc5dc803d028a003c0c982eb145a27fc5ba83610c5e12544698879111235364d78bca9a870f1c175800f063a0d8a66cc42306c60d9417582e905da336466982ca99b3108c18f831d0fc2003c1c483c299a7112c122826c99872ee45d984531762070c5188a3513ba27944ed8aa31586001c14d8bb51ac2050c669806f008601045db827d14be299450289fb159a2cdc54e85691986102c3b58bbb0a26133c1ea4cc3976a114c6d384530da21d6469d86e71a8506a608480fd01da061c5e28bbd04a6006c0d48cd903fe0b2c07e8bb3035e039c07f8bb9003603b4035825319b208443b58bc904da30e424d84a9176e361c143828905160914121844b1a9a2cf466189fb0c8a28ac0c9814d1776102c18b8d5f07fe126460a8383102a22f26a6c45309361f1c36a8759038e28c44ee8b130d8a1b9c3c486c9179623d448c8934998701ac07f8bb901da03f424d801b16762cf44fc89fb15e228ac0c98cc3007a05140078bbb005a102c18b835c9987114c24d800713b6277c4ee89e114622b940e386bf0d961b5c3648ce9123e330c5df4cd980d62ecc2298bb1038628c44ee89db000e3534669c453038628c44ee8aa31ac2050c0c98a25145628144fd8a5f167a0a0c3e28da68353042407f8bb901fa2ecc076818709362f145de8253003606bc07381a903fe12a45db82cb1b0a108c6c3826d11c625e41e183c705120914121884d12be0d3466c83969847300422141a980d62ecc22981af1762070c51889dd13b6001c01e81a9176e108c0508d9d001d06a622981c3146227745898aa3147a2ec45d9849d05362ed40a18193144a28ac50289fb14be2cf46b386d11b4d042e49d893d123223dc225410983522ef46b484a9176e080c24f8baf08a62f140738109178236645da8c2317861a446068bbb02162ee421081ad02d2058c669800e8217097c00d8da30215303620a8c0c9b0f23dc6a0c2e908d5349e348816d0359314e31f83cf9b1e1854309872918250a7641187d882132ef45e28baf1ad235040d48d9f178e12a45db820d0422080c24f81ff053a2ed46118bc3079e361c5d78bb90842114c24d801b035e039c5d9826d1b2e2eec0b78da7166e281452f81090a4e2f2c1b1836511760c64629410984a6349c0844da78f8e1b543ac878b1b4b32e40e34d97975e2ee421084530936094c2918109017a030413e8a6513f62a741ea830106c5042600d8d8b02110f3e5da845304a6006c08380f3079e10545dd85231b2e368c2b44d97959a281452f827d02aa34fe36a8d35800e34d40e343cf820e2ed4229849b04a6006c07383cf177605bc0d68697177e368c4378bb504a6369432f88bb1a7e365a6d2c107176621bc5da862104a606bc073836306ca0c641368c531b2e038430e824f10ae13942024c538a2a149c2028bcb01be13a4629800e879f114c24d83cf1b4713c42218aa313ba28c46c443cf8a4621bc2b48acd159e2b4c1b28a0513ea27ec1678a5f151e2dc41d6827d079e234a65bc6d517ca32dc0e34165849213ba0afc15f02c936864598bba9b3f12a45db8bc5085e23ac34e8bc3053a2ed4611c78f0422080c22982530036367c3e380bd168609fc534ca0114d127be00389f113dd06a65d78bbd1ad212a45db8c87017608441018453178a094c00d80e703522f046cc8bb51b3e308c5e14d99853a2eba6c0c5e10bce1fa42c34c238d22185431f41a9977a2f145d78d691b022f1c2548bb7190e02ec10682110406127c0ff845304a6006c14e8bb51b3e2f0c6c38baf0352308a6cbc569159a2b445698a0513f227ec52f8af116e20a04469877f10f218b46cb868898472ebc643816301562efc6cc8421082a2ee46118bba9b3f1e3c3e38b37140a297c140827f1ac2055c6004d9997662ebc64380ab177e06bc07381631b322ee46cec26d01be0f0a45ac8b517953666129886f18462eec6cc88791176234c5e58b6b0f22149c5028a5f050136665d981af01ce366428a840501be09b2611c86f0c8a094c00d85231b3221e44698b6b16de28144fc8a5f152e2bc4140827d0f1605543168c2319d2366e4f08ae49b332ecc129801b035e039c6cc856909e209b422180e115461a1434189dd0e0e28c436486cb038d36665668ad1140a27e452f8af105021dfc31686871b2f168c2f0429d853a35d26cac8190fc1352e1a682e91a9515462a8844a9b27110c3ec8aa91b232da45a54d8f8c2a184c6098d8d8e6a1b22085cbaf04a6006c5d9829d176a148c2b48acd140a297c13e80bd02aa34dc0854d41978a35a412f8bbd17920844229801b1b1e2ed43b3875b038e28c451a89dd13ca2a8c5898a151ac21b146c68d409b1f2ecc14e8bae9a6334c454b4d8d8f162ff26c5ca1513ca28d46c4c6d5038d2bce4fd8af29b0f09441634d85978a1dac5e44c01800e30045544d83880a2eea6c0c4a9176e10bc0d488ea9aff1f8417683c083f7125c0fd4d7d911623524d4c9a9179535ee4f58b35169935e651a8b83142935de4fc8af10bd12fae5f58bc0983330645db4d7584be2eca6b9cca70d9135c669c8acc9adf1ce447a893c97f7149c2918bfa9adb) (ReplayFast.packedGroup 6 0x29ec5dd4dab8822100c45388a10fc21fe469ec35d1a7929ee1598029022e003c02d81230db61b7c53d8d3c9b532f2c5e4895312f1350e23382fc94f727b40148117001e01640918baf01ce1b6c035842314f60bb415c82a1177a2ed42918195144a28145d189d1127623ac4718907102a1a6443c87e1178622745e5879f131929ee211835c93db0acc0148117001e016c02a805902461b6c36f806b1a7a0d5c6a149eb93da17844f5857f000d27c64f88a7a9b3f110c0f58d9d954a2e4451f4d99831a28945028b070cae19542d38d918b4a2e6a6a1c4230572350c0918baf01ce0a845da8bf7177a126c6ba8bbb0a4635826bac37f07fd358651981949a87118c242844b09c60efa69ec0b90d5617d2699c5230505340642a895e99f7195467cc18f1a022c1a66cc411178d331618a8cc1888629cc5c88aa497cb00a400740a1812a02840074b9b8c061814589c6c50fb2364458c4aef93a224ca561c88b11a12a8e4d68bca947b141c2b64a359a1a149c519ca2d198a15aa50ac0e701fe28361e38bb893eb204c40385e693cb21d428583b28a630c0c29883dc93bb20b41a3452b86d214ac1ed46f196961f62347cb490fb110163d78bc284bf169432b420d86022082101c7910a4e0a0a051c0970146003a0e1c1c7035327b451c4109977a070c10181a9178a04242028bc704be08341088bc108a6006c07386f10326329451489f915e21b543a281c7146228dc4ee89e916262b745f286c517861bcc34746f1841a084424f84530036039c05e86d5038e28c451a8a3913ba27944f68aa3142a2cac5bc8443021e13c43788aef15e227d44fc8b9b15a22cec5b785690f8e13643a2877d10da25c467d88d693c316cc0038ae51722277a378cbc1038e28c451b89dd13d2276c5898add000e36740258bc30d1f36046298bbe880b097c5de81c309522edc0ff820303522f140848187093606bc0738bb319b22ee407584a9176e0834108849f1782114c00d86d5038e28c44ee89db15462c4c00384431b3a13c45e1868f1a8623aa0e1c1a9178a2ef40848187080a2f1c6ba8cc1176a114c129801b035e039c5d981c3146228cc51a89dd13c2279451e8aa3162628345618d611b3e1bc400280bb01d633e452f8a63140a27e45128acd16d62c840c985690daa09b469984430a2611cc23a849d0eb625bc04686c511ae34f42ec878b0df91bc66cf84530036070c51889dd1546358451a89e5165628cc4f08b2313b6094c3788d99000e01c402086d504fa297c5028acd166e15a4282877d0d861e1439187c69b3f02f40c48d989b17112c6c4cda91791314e3458c529acf2f246aec8f512f910165de8bc5021206a46ba8187080a330612882c8880b2f045da8cc1177208f42298253003606bc07381c30de228c400280bb0182277451e8aa31ac233e453289fb153a2ed46b08bb3093609b4699844308e212741ea8bb71776108c2024d338996093a67cc27d050611cc699423d8292052c11e4cc1976a2ec42298253003606bc07d80eb038628c44ee89db147a2a8c589800702861b546608a5f140a289467c81929983358413e84731acd284e044819291cf05345dd84111981101665a88e2847b2f0c5dd868f115a1044473420383522f145de810908a6094c035823d040608442028bb51426064c6528a250f161e145028a5f04fa358436a8aad955a1b144f88b1c9427114c00d80bd0286001c4ed89dd142628c46ae825f021d357600d80fb1b110d864568360880b2ef45e28109035208f40ff81871aba2f142548bb70422127c2298405177201ac00d80e71b1602f465286d50e8a071c5188a3513ba27945518b131656110c5f286c50efa2f0c3c484f5179632a428a85171776102c0be88bb080e0d341e34d8b8036362a65bcaa9088510160758399178a32dc5e384a9176e084424f81ff00d62f040c384530036039c36a81c7146227744ed8aa31626001c221803d1b3a132c2788bc317ce1a2c058800b005e2f54320865f0c260e546cf8ca90a2a145c2028bba9b3f05146cf8bbb15e227e456885690a2a10162028351081136a647b897c9b4f001c0ae89df1722286a6cfc06b178200f40258be70d162efc2f388290bc21b5c2c38d85838e361456e4cb789522edc108806b1782114c00d8d9f01d203ac05e8bb9084623ac3478bc3196e32926cfc25f1b3d32d62118cb49b17362c0874da3882e33026cfc21100d62f04229801b01ce1b540e38a3113ba276c5898007007a36746c74d43882e350c5dd4d9d97ca051c652423d80d62ef45d88d75176a08f45db80950142003c05d825f1b33114c129801b03861bc45188d9913ba11cc23789db000e050c0c98d799a9e09f211ec06b08a6094c00d849d047a35e400280e9017a070c0c98ca5146228943c589dd140a28f45518a5f03d2358413e4d7980d612742298d791b33114c00d80fb038628c44ee89db1546001c6b08443028613c46544d7984be1bc600d810f1af2070a11ec49d08a6094c00d86d1038a28c44ee89db147a2a8c5898d6108861bc400381431b2e08f2378c005017a1bc46cbcd4f0325363e5e1868f17cd35fe21183811142229c6bf4d7597620a6c6ba4d8593d228da6b4c82f0bd12f9e321863f005e2f9a6a1c1450a2e32a2085cbc902162f2a69fc68f11c1334e0a385a903261784661cd631451))) (q (q (ReplayFast.packedGroup 6 0x35ea340c6150d0128065008aa09bb7149c6ecc14b0f3e0a126ebc6130d0137562da86809ba72dd46e8cb4114592f960698be4955b2ab42214dcf829214d468d49d593aa2f1252fcd1f07b528161bf8539080127e659b8b3b140a27e452f8a4d04fe094c10b4317862e11146af84011b9b015406d800e9b970d8c1ae802d05fd371614a87cb0f7d36f61d883b306d20db416882d51b2536de2c4858b0d921f8438488209b6b18ec2f686829b6700a40994d759aea2eea528ca0114a136ae11a8233184523ae0f088ea96fb2e345be4d9196321b1215ec2bd175d357622f82fc9143149c62c40ad815a2ec2059c9d101650e0e45083829a7f03f464ecc9d0329345665681949a0328bc0ca4ce788961f84664c491104125de0058976996325044a18b1295eb27fc57a49fb8a4a0534201ccad03190e0e1c184028e4b1a6460d40b3985202ca1e3c525131502e65e58915104102ce059842311c633243528bc101722ecc3588baf01fa1a645e180b30e4a2efc21186cb00d621e44fd87e305da32c45dd8da3179629ec5da82a7078e00a44bb8132996302cc4fd82ed0fba1f6c66488790d4a2f0405c8bb30d622ebc07e869917861c945df842300d60f240a688c7031a25fc5128a05152e32c411582a7057e0d745da8bbd0602148c1ee4cb197662ebc07e814d031a28a44fc8a4d144a281458386cb0fc636643e18bb10cfa0b0c1378cb10ca61d343d187170dea086c47c84e4996316943a287a38d8a1e8c6588b148cfb130c33e49fb99921a945e080b917661ac45d780fd0d322f0c059806b191a32cc5dd89fb177a130c49e88f50eee2f224fdcbcb029a14940c68a2b13f62b4c62c8d669993306c0594977801a02c2392c4230e4923ae3628b1916d207744f380068e67195c57685e68d5708dc1198c308b3b19546c886568aa31694601441192ee2f22059c0b9176601ac0598bc30aa22ebc2ce87330d5602dc11582a7057e2ed45de814b032628ac4fd8ad311c610445dd852311d5276e5568c2691d735bc62c8bc88f5f01540bf47338b3a2382321c643178116762a8859d177a0afc21380b70e4b1aac475459d8aa21ccc5d780b3176e02e45d9806b0e4a2ed41538bb1016e12a435587d10f6235745e48507147a2b4c4fd8a2b0f5e16242ce47af97962f0c3d789db1b56231a4edc8a11a7a2eea3d7c8170be91c965d7855f178602e45d9806b04de052c5fd82c304561c946b78bc88e4b064c51589fb15a6316233ec8f91279101e2038bba8aa3069c35888ea8a97276c00342b79a620f6a059c69919921a6405c87330fa21ebc15b80b30cfa238215bc2c3084e23aa059c6990e661f4415f8bbd01660adc33888e0856f36cc47086770be902ce34c87330fa202cc3d68bcb0f5e2ed42938baf0d3202e45d9806b056e35745e48c5915a627ec515854b0aa216765e080fd032915466da86711a7d152e5d780e7026608f40c542b780d600bc01680290c862f0407e8195145627ec5698c59179225e41e284eb1a0102ce005800d016502e615b89d10e4a02e434c8c1b1b790f065dd854b0aa102e61e0826b0b3a02e46db459d97861c944e883c1025e2f0401480e7056e1b2c2ce87e30ff6339c1508bb5175e052c4718879177e01ac1df836705720acc53d818d177a02dc5e58a2517f6368c5028bbb152e0f6a684c4b5097e112a673c4231b791c964e883c101721b1c39286ab0fa20a8413586e50b1e339c68a87c0945f280451743c193a2342415b83c10d5607fc05b8dc506ae108c1e34dc5817237126e4c14d193d371e2918a331a193716614893c9b87029404c800e9b83111422484851abe0e5a6dfc4031775139624d893c878313941e04db993a224f2272c9d118350f0615b83c10e6613940e681d10dc202dc007805b0be913966dc82b70e662ebc1e080b900d61b94017800f00b236fc6e08bc31b8626fc3e882b905421dfc5de8bb5029634345128a0514be09b4118824f05061394274852317f610262048bba9b871b1c4e887d105421f026e0c58f078200bc007805b1b72339434387cd11c136fe15b8dbd856602da6ddc6010ca91cce3928733016d36e61e080b900aa003c017802b1b6f30a437243c1856e045c159800d001602bc1e0842301b60f0a4f6c2850506077466648e983ba308a1e0c00d001602e405880af07820e2447487e105da163c3fe48e98016003405880af0e4a1aac05c88e9102a2bba474c42311c90f0621186ab0e4a27b408b80e5078216242c785ed1b6e186c3f088a511d21f345e94db7909e23921e0c4230bea0f0447282ed102e213c3f04db58d4a18fa6d9c58f0bda339434149ed81be045c006800b056e0acc6d980ae93d320843f040b9856602e2378c9e90de102e64f686e30db62ec413682b7054236d4127800b001a02c435580b89b6b0adc1368bb109d202e435580b71b67108c1e14c1d9a9e0a0a05cc2b9177a27443e88dab177602e42548c1c9b57104447540b98efe0a845da82b9177a0adc5d7826d0462148c0a4828314be2814566856b0a4636aa05bc0b9001202da6d8c1eb1b5f1b1451f8dad97222c526bdc7d91af6001a6d5c2a1176934f60a6852519e929ee0a5879f1b3127b636d86df0052045c091800f00b2016c15989ed14f60edc1dc8d3c94f727b41598029022e003c02d805500b2048c36d86df1b56) (ReplayFast.packedGroup 6 0x9b45d9438d871a2eea1cac39907290e1e1c38bb8989b34ac5dc43f987f22eea1f3c3e717750ed61da8bb887ef0fdc5dd43e387c62eea1f2c3e517750e261c48bb887032ee41c08bba87170e2c5dd438f871e2eea1c2c38517710e461e4839907210e4e1e4839907250e5e1e4839692f725ec5e443fd87fa2eea1fdc3fb17750fce1f98bba87eb0fd45dd43f187e22eea1a5c34b176d0d361a68bb687c30f845dd431997760c645db432b865e0caa1a4c349176d0fae1f58bba864b0c945dd43ed87da2eea190c321176d0fa61f48bba865b0f24196432386462eea18fc31f176d0c7618e8bb686a30d445db434f869e2eda194c3c9065e0ca20fec26f03f907e60ff826f03f107de0ff826f03ed30ee5e58c3b177513260ff855f065e13221bfcbbb06fe2ee2621cbcb1792310c5dd4543977a150c5e5454d979615345dd455b8abe25fc137855a8a7b2ef429e8bca8a732eec29c8bbc8a7f2ef429f8bba85230a445da428b85162ed22b8c571177915be2b78bbc8abb0f24137897f0abe15722acc3c90abe09bc2ac455797962ed42ab8bba8a9f2f2c2a78bb48a932ef45da85491795151e5de8547179515165de8bb50a8a2eea2a0cbbd0a822ed229dcbbd0a762ed2161c2510abe07fc0c3826f0585311e5e58c4d178919fe33f8bc28d0f1a1c5e146898d122f0a2ccc5991781162e5e0858b177d2fa65e08bc317d22efa2cac595178117ae2f58bbe8b132f042c48bbe8b2f165c5e046398c722f022c8c591177d16365e0858d177d163e2c78bbe8b27164c5df459b8c42173c2cd4c2b975e30ac5dd436586ca2eda117c22f17610af65d882bd178917ee2fd8bbe97f32fe45e445f98bf22efa2ffc5ff177d17f62fe8bbe98732efc5d78c47178917d62fa8bbe986f2edc5e48c37179530a65e58bbb189e2f221dfc3bf17710f161e28bb892fb25f45e4497992f22f221e1c3c317712fbe61c8bc88aef15dc5de40b583fe173c19780b48d6f191446485cf0c42061c35b46b38f86191431088c90b9e1aca35dc7c3030e191446485cf0d751ad63e181870c42173c32286b48d7b1f0c46485cf0c42061c35e45ed8bda2efa04ccbbf01322eda055cbbf175e02ac5db435786ae2eda116c22d176102a65df8baf01522ec204fc09f175d02965df80a5176d06860d08bae86ab0d545db419b83362eba056c0ad177d02765db809d175d02465d78091176d069e0d38bae815f0cbc0ff8187015d02de19781ff030e173c05b40b1830e07fc2e780b0886b0f244648187065e0e6421a42fd865e0bf217dc32f07320bea5f6cbef178918de31b8bc08c6b18d45e046618cc22f0a30cc6191785185e30b8bc08cb7196c5e1461d8c42187230fc6450c3d186e32286210c3518565e08615178518ce3198bc0826309441cc8187026104d61cc8621030e04d20bfc645030e09bc0bf4181879209bc0c3864503010a6614c8bb48d0b1a145e145a18c4216820ecc25103b1075e0ff81d68b3f173c2cf47298e522efa393c727178907d60fa8bb483db2ed40f68bb0876f0edc5dc43bb87762ee2094cbb902522eca091c1231765049e5e08baf024e2ee2210cbb9176e10845d7440b97762ee42058bb6884f2ee45de8427178d10965de8baf084a2ee2206cbb9177a10345dd412d977204b45e0411f975e047c5dc440f97722ebc2078bba8f8319144bf826f0f8106161e4864504de06120c1c3c904de19140c38182886f0f24464855f030e0e6421b44338792157c1978187073210ca21cc3c9065e061c464855f087106b60d68bae82572f040958bb28d232f045d7869117851a365e08bc50d1a2f0a08dcbc102362ee208acbc1022a2eba090cbc102422eba351cbbf175e1a8c5e046a797822f143538bae8d432f1c5df86a117811a965e08bc70d4a2f12354cbc7175e1aa45e049d998522f123d9cbcb0f662f0a3d3cbc30f4e2f123d4cbcb0f522f123dbcbcb0f6e2ed232ec65d17851f263e48bc48f771f0c13786450f751efe32287c312fe09bc3df47bd8f8625fc13787bc8f6b2ed43da8bc28f732f0c5e587b91769265e4cb8bca851b0a345da4297852e2ed214ac29517691f363e68bc48f632f145e587b1176910165e2840517691eae5da87ab17891f463e88bc493ab2eec5d78bed177123864708bc691cb23945e348e391c62f1a4dec9610f86157c464897f13b1106e5dd8bbd08362f1a209c413177910665de8baf08322eea156cbbd176a0ab45e249af979626f45de49ad93aa2ef2216cbbd178e10b45db4431978e2ebc2188bbc85832ebc5e282c117791f2e34187cb0d1122ce45988b90fc1048e5d7812317711b7624d84a9176e26cc6fc88f7135a26bc3818953122a1f8436482f10dba11aa6fcc9b311ee24f26fbc945088537d63c887c69b1b254c6c688f311ea1f84364872917f136366538d8d186d37ce0ca8191010a05242094df18f5a22ec627895517ee154c6148937133a37b26f7c195032202140a68413976e104c5dd473d8e7a2ec26f6c9ad12aa2fdc2a9893c9bd7021c0ca4de992a622bc4d64de79bce1ecc3644de78d0e26bc38586c8838b116c0e24de58e761cfc5df80871761378e0a581909bc305342954cf999f2195a6efc4b9095e112a6d6c6c51b5a2b92507c13d141d27fe516834513fe2a02507c0e90466062c0688a25174a283a6eec307060a)) (q (ReplayFast.packedGroup 6 0xffe1ff8bba923324645e541f383e62ed247bc8f71791240e4818bc8849f09bc12741c9976207245d941cd976207345d941cb9766072c5d841f183e22ec2111c223176108861108bb089632edc2588bb08cf719ec5e146778cee2f0a331c663178516ee2dd8bbe8b6f2efc2db8bc28b8317045e14c4197962f246208bba91772f0c5dd88bb1795154e5e58bbb178a154c5e44c35979630d45dd49a193422f2a4aacbcb12aa2f222aacbcb0aaa2ed2260cbb1177a13045db44b389662eda25ac4b5176112f625e8bb689772ec425d8bb6897f12fc5d844c7976e131c5d844b989722ef2257c4af177913165d884c517792fd65df8bf517811d065df874117610be617c8bb885db2ee41768bb685e70bcc5db42f785ee2ee2178c2f1176d0bd617a8bb886a70d4c5db45f78bee2efa61ecc3d17910d761ae8bb686bf0d7c5db435b86b62eda174cbb705d22ee2175cbb905d62eda1b1c363176d0bbe1778bb6895b2edc2568bbc97ef2fdc5db40a79762029c5d744c3976e130c5de4c19978e30645d746418c822f020f7c1ef176116f62de8bbe8b7f16fc5df45c58b8a2f0a049cbbf01262eba04bcbbf012e2ec204acbb1012a2eda047cbb1011e2eba123c247176509261248bb484872ecc1218bb487df0fbc5dd466f8cde2f0a33cc679178505865dd8161175d2f565e18bd5178105a65e18169175d058e5e18163175d05ee5e1817b177505d65dd8175178505c65dd8171176905de5dd8177176905e65e1817917690a261448bb482e72ed40b98bc2851f0a3c5da416b976a2eec0b58bae85270a4c5da48f591ea2f2239bcbbf0e6e2ec239cc73917611eb65e28bcb0f5a2f0a2dacbc30b6a2efa309cbc30c262f02336c66d178519ae3358bc28ce319c45e146738ce62f0a33ac6751785197e32f8bc297c32f0c5f08bbe97bf2f0c5ef8bc08b732efc2dc8bc28b87170c5e1416f97862eec0b78bae914b2f0c4528bc698ff31fc5e548ad97862f1c4568bba82fb2f0c5dd817d176905b65e18baf02da2ed2455cbcb177622ac5e3435986b22eda0cec19d175d10565dd8bb7082a2eba214cbb9175e10a45e3441f97722ef420f8bb6989f2ee466c8bba882f2eec5e38417176d10be5e38bb7085e2eba46dc8db178d10765dd8bc7083a2eba215cbbd175e10ac5db442397722f1c2118bb68ae715cc5de463f8c7e2f0231dc63b178118f631e8bc097b72efc5d78bdb178130465e08bc518222efa61fcbc517962ebc61f8bc2985b30b45e5473d977e1cf45e2422984522ec2395cbb10e562efa396c72d176117ce2f98bbe8be317c45df473f978a1cfc5d847358e6a2efa398c73117891cbe5e2872f177d1cee5df873b17891d0e3e181ff0b9e1d0a097cbb3178204bc5dc412597662f040928bae87730ee45dc41179772045c5d941139772044c5d7426b84d62eca08ecbb3023a2eba0ccc199175d068e0d18bae82232ecc0888bae82332f0408c8bb28ccb19945e148dd91ba2f1a34bcbbf175e1a5c5e14693978a2f0c3498bbe8bdf17bc5df46678cce2f0a334c66917851a2e5e08bbf0d162f0a34fcbc1178a1a7c5df46ad978a2efc3568bae982b2f146858bc68d2b2f1c5df86951785237e5e38d5517811a665e38bc50d322f0a358cbc7178a1ac45d7469b978a2f0c34d8bae8d5f2f1c3578bae8d3b2f1c5d7869d1785232646f8bc68d731f0c0c386210c8a232435c429f977a2ed414f8bb285532ed45d782a917790a965de8bb5054a2ec2153cbb517620a9c5e242a385462ed2150cbb517660a845e2429b97662ed414d8bb085732ecc5de82b917890ac65d98bb105622ef215acbb3175e0ad45de42bb975e2ec415d8bbc857f2ec45de82bf17890aae5e282ab17691f3e3e78bc4844f089c5d84225844a2ec20cfc19f175d065e0cb8bae84d309a45d9422b84562ec2159cbb317620acc5e249d79a0e2f120d2c1a5175d26564ca8bca9327264c5e548d991b22f1a4c8c991179526e65e389b9179526ee5e289bb1795271e5e489c71789274e5e389d3177927465e389d1178927165e389c5179126ce5e589b3179127265e489c9177926de5de8bcb136e2f224dacbc7179626d45e449cd978e2f244e68bbc93832f1c5e589c1177926fe5e38bcb137e2f124e5cbc7178a272c5e449cf977a2f244e78bc48aeb15d45de49c3977a2f144eb8bc6924b2ef45e289c317950bfe1cc82fe82730e6412881870c4204e2099c2510c42061c09941679776059c5d7443b87320cbc0c388c90abe10ea09bc251073218840c38136859309443e1826f030e157c16442cb83fe1f0c2af818704de0b2a162c2510f8607fc137818705890b3612887c3030e07fc2af82cc917b1914464897f117923064bf89248b97173c2e545c98b9e19142e445cd8c8a17321e4c3c91192191446048c5879219144bf88c9118922fe1e488c912fe22fa4b0cbcb182a2eea482c96112091a0e3418bc2880310045dd4c13977e304c5e04bd38c422f4c5e1495d92c225724adc96112fe256a5ebc64517ad231e1e4864512fe231a461c3c90c8a25fc46488c2979f2ebc5e78bc292bf25fc4af49b193622f2a625cbcb18962f12622cbcb17762f0c6228bc4849b0944126424b84de094412541d584a207fc0ea42c78f8609440ff855f04de0b1a4d3cbc91796269c5dd48b197762f244588bca84db) (ReplayFast.packedGroup 6 0x20946968c1297b3235c46a885f10d221e45ec87d90b7222046fd4e318b7217f2710c2ab0ede388256bcad915ae15b2717c9b91a2d38b62de86c89c5718dc2fc4dfd97ee0d9214ec29d0346067c25e83649bf71ee4343429d85561dbc14e49918f721a1236ec5250ad10f364d984108683022c417834711aa0bee53e8b8b16dd0a7614e8467088e25f44bd8991109a257a14ec2a90556388423382cf0346057c151819f034a039c22682fb05d20bc428183410e3e1db408a800f0dba217c4348dfd173a2a3c1d583671bf62d0c59e8ad916e62b5c5b8856d0ad2127c28a84d50886360c55483cd16d223545a5829c9bf71c7c3e3897d13661e346fd8df91c53184c712c5c50fc137f65678b390ad21f1c4be89b31bf2019c6fe46dd87662a3c5ce8acf16722db42b685690f8e234c28a877f13061b72711cb9d151d0d0615481a5033e0aac151815f0346388417d82e90a06119c22f84451c4615a428a8dcb0682003406a8d83065a149448a89b31269388e17482cf033e06940738acf173a2a3c1d9886f022a0d060078bc31c450bee1a087110e3e389417d87fb0bfd3896089800f1c47119c22f844512722efc2fe870b0b7e23021a0c4a9068220bc71182fb1c49388e23382cf01ce0bdc281856d159e2b545ce8b41151e2cfc1d9886f0f8e0454007897d1c4626ca1a0c4a9059e039c712850305f615b43f18acf15a22e745c58a8f14fa0ecc1d583470682217c1b3807f060236fc713c36b1bb938963b681269c471e342dc8df89c43068c0d28db49c3f1cfc49e4e1d927e25ea70dca2b043a2dcc5274e1986020f7270bc12b001d3856309867e98cb28ac63287c69c2327147084e1385d20d72708c445088e23dc5fb8ca7126a3844460881511c528b651683b316822a4a708c8f7088e2fdc49a88e313321042707c5150a461ee46a64e0d805e166a705c14d032138261748df09c0f0d94702c0590659380e34a8d169c03118c233835c9bff140c2b64dfd8a2a1494293816b080d37ee3bf878d0f2205b43424df98f1a1e440b6811c97a71bfc5e94df38c261a0a08ec77f0f1a1a1a088c111023a003a6f8cc4d077d37be3098684878f22641e34ded88c6119c1ad4de98a4615a26f3c78d0a4a331e66387c69bcb2d0c50083dc9bbf2ed44714dd798fa15b26eac99d0821372e1af845f06c51186230846506b937164e58d169b8732cc4714dc1996623926dcc8ad11c936de2dc86869b6b271468b4b618eda272c4be4b498fb22d845c18b48984f22ac471420183b6080403485a30bcd30066008c269b67328c0c64da386360c643f0800f006a1ff26d0c11f175e003c18c835e9b3b26d46834d8f92be10426c6c51b0a42149c6cf4aa597222a942214d878b4a16a46bfc1e91b3a110a6bac319001d35be63d87c697970bc41b24bc990aa10425e2c81511812f0e39487350d912eee31088e088d311a437181d68f972f143e58bc291672f0c4598bba8dbb2f2436e8bca977f2f246fc8bca976f2efc5db8bc91b1a2f2a5decdf31779357e5e58bc9178a2edc5dd8df1178535766f78bbc9a872f2c5dd8bb7179237b45e24d0997862f246f48bca99cb2f2c6f38bc2978f37945e24bc19bbe2ef2340cbc10d022f0a197c32f1a852ee61978d5c81672f1c5dc80b3178932ce5e38cb317752ec66848bb08cfb2edc33e8bbc991b2f1c6dc8bc492ff2efc6e18bb692ef2f0c6ea8bbe8c8b2efc5e08db5178518865e18ce5178d173e5e08db7177d0946322897f1b89061e12881870c4236ca0ffc1ff030e173c4bb4bb5979632345e34aef978a2bbc5e343c187822ed26a0cbb71a822ee20b2c165176928165dd8bbd140a2ee26abcd7517710c5e5db8bbb062e2ee260dcbc7176e306c5dc4725978e2ee45db8bc30e4a2f126aacbb91b822eda1c1cbc717720e0c5dd40a3977e028c5d843998732372c5db40a1976202845db47af9782375c5e1426f830e09bc32287ae99db33b45dc4d4b97722eec5e38d7f176d32d65dc8bbb178e32d45db4d2b97722eec6af8bb6990f2edc5e48d871771239e5e38bcb11ce2ee211ecbc1177208f45e34bfb97f62f1a5f3cbc317ce2f02629cbc11b1e2f1a5d7cbaf190e2eda04dcbaf01362ec23e1cbc1177e314c5e1455f9aae2f1a084c7c30abe0422693cbc3176a2f046938bae86c32f1c5dd8bc306c22f02685cbc91ade2ec21e7cbc1177e0f3c5e141fb83fe07ea606cbc3176e2ebc6068bba9a0f2f1c5dd8bcb1b462eda65ecbc7197a2eba4bac975179133c65db8bbb1772352c5da415f975e057c5da4ccb978e2ebc6658bc898b72f0462d8bbe99df2ef46778bca91532f2c4548bc698c7318c5d84ceb977a2f2c6788bb699b32f1c5e48ceb1779315e62b8bca98ab0cbc0ff855f18a9307e5e38c1f177122d645a8bc291732f0c45c8bba916f2f2c45b8bba91472f1c4518bca914f2f1c4538bba97ff36845e148af978622bc5e54bb397fe2f1a44fcbc3113e2f1a44ecbcb113a2f1a4acc9591795255e4ab8bc8933f267c5e549539792254c5e541cf839e2eca0e9c1d3176507460e88bb2933326645e5499b93362f2a4d1c9a3179526964d28bca933b26745e5492192422f2a48ac915179509165d982451769099e1338bb291ff23fc5e44c17982e2eda480c901179123ce4798bc892e725cc5e4421f843e2ec2143c2871769)))) (q (q (ReplayFast.packedGroup 6 0x1a0a51ccc1f010e305214ec2e7053a28e26fec7f31d3937de1748dfc9553126c483893a93cf077c0ee81e1000e277c4f38b9116d22dfc5548df718c1384e18d8e129db724d476ccca711812966120837d14b22cd45454ed78d3222b46054ed5810a062a54acad915293b4e1d88ed19c46289a767c3070689389e71383da9d9b1eac3644ecb8c06181c6674ec98e7617fa763c6d70046071a762c0cd19a11d363aa874d04fd3b0e27c8ec186d20ec24f2c2d113c92aae55584429d7f17d42ff805b0b993af64f78afe9d771e447594eb981fe065275bc14d19493ad625b8d4d09ce2572759c14919493ac62508344997f2e3465f454b971a152a757c5491a993ab65e186c91d5716242fa4ea98c22336e3628cdb15f13a9e6808b429d4b05240c84e2787ba0db47134ea382e61a122a0c53b0a813a8648a84b68e8724d449d88f50e8515062a0844a9d2b17d474a85fc9d3f25544d44e9d8fd20d1a74bc0af0bfd3a5601785a09d171e4429a81490505395e10e821b0daa07840ef87590d8a2c6c59a8aab0886116416883b29c8f23dc6774cd98d42345a371ce471cae1b8c74a8cd9141a3a5c4e28d1711c625e43108e6f0d6a3a2a74dc3011d33126c1b14e97938a3a62749c34715a229f65c58a7c99b33a543718e571c8e0d9c66c876d1d263a5c4da8e531d3328344be82ed05f20cba74bc14d0a4a22641ed8a2b152e098c5d28a2503213a5672b8e951c8d1b8e72b8e470dc63a5606a8e6f1cbd1b8e72b86e30eda1a846da46e39cae391c5068e9512f225f473784eb0ff2119c00580df08960bf41368e3f0dc6075c112822706c53a5672b89c49adf1dfc6b74e579c7a1dac72b8e9391be3a3e32188e51d2a188272bce571c7a1dbc3b58e47029a3a3c3ee83870712215c3208a0d0072167c370826d049e0a6c043871f194a1e346ef4e8f9c7a1dac7238e8f1d26190474ac7fb14193a4e071861e9d1f395c71e876f0ed6391c5068e8f1d163a4630f86409d1f28347458039072e167c2748e8d8dc209b2744c7fb0b3d395e71e876f0ed6391c1b38cd90d4218fc32188e510ae038c2c5858d0b1221e45da83970c421f84292844709d2053440b8d1b04da01ac0eb8d2c953b2dcc54e4b3f8caa2c1e300863e9457053429288990f1a15a45668ad315aa2e945b98b41160e28ac59f86570326175c3e34ddf9372377a723c3bf078600cc71e8e47065e27144be4e4787860efc1768e3d01ce33647238e531cae18843c689c5032225e4515893f16e62ea41e34e579c7a3982729c9b51bbd124e1b18493045d391e1768e3d029a18847304d9594562dcc5d44cd99c8e27344be8cd9077e0f0c019832f1c76395c1df89cd12fa0f0c019832f12f2119c729876d1b29394e256844b139a04bc08d800f063a394a66cce47139a25e44be8cd91cde002c06a832f1419391e3b5876f1c7a0f0c5068cd91d123a2c1cb87dd10ae190401c8e469d17002c07180df0c7e190413686a10ff61b842cf4e89888e13a41c3838504da0ac401b81d705fa165432186410c3e237a72bccd9078638f44e6897909ce390626185769c7b1dac3b7812e99b338ec4288cd90ed61dbc0978e3d11b218fc07183970aea390271ece3b10a233643b5876f025e283417687e11032345c3508e57095a0e5c71e83629caf130c7204cd9939a33644be89791cde002c06a80e31d1228343b682ed1cad3a1e09783c29b2b0efc176884d19b236547434e899cde037c08b826d08d20ac2743c3bf07860bb408b86210d6a25fc7274e8586320dfc1fb84ad06ba0ba4176844b1c721f82741c4670ff20bfa73fc5391cfd3a0630e86829cff14fc2254e7d92fe0d7a73dc547080d39e65f78cb29cef36fc20384e3072939d626183649cb339644be4e739766238a738c0db078539be42a84eb072d39b662683c29cd739ac1758e65001d39ae5068129822e04a40074e678632399a734c37f077212b41ad4e67895a0d8a732c1171c95398e0948cd49cc327144714e5f938a25e25f2c05517c939761cc87f906b9396e06983fe9cb3238c4798cb29caf19043508e558dbe167a729c57706c6139c04a844b058a1502728c4ad0a7e15da727c4c306c5355618c8cb30fc2332402a806106c6122c4104cc99b7e355466483b906b9393608d8e4b87020f0a724c12d19a90cbe3fc832e9c8f0bf4232826d049e0a7a6d7cdaf03d1332650683c305d20bac176837f189a0e04225800f0fc233f41b18dcd00b63322722cbdd1965390e38786c89c83111c0978a0d07860bac27184e90aee09b446c82b103ae1b843214e3f863a0c7c00783890fc138f60ff82b09c77274c4714dcd880237342034e39902a0d8c71bc057093138860a586549b6f07341174d2d8e8217f2615c81906552fc60ca8bd99ba623525b8c4b911ee272449e420185561db4100424d849a0a625a6c9b312f92bc636282e716360a7659a8a6e84030aa415582a3053a12a4710815f033e069409381150a0615b40078ad115a62b545c58b731682293453e8af116e22cfc3ae8b4d1a5a08025a5c88918552c660ed830100d1080658c808b043608741a2830104012c6646a88790f8e1dfc5ec8b4b16d22c645f88db69a5b20ac41788251a5a1f645a58b6916322fc471ac5b91c672f0c2fe4d2d906a32be5e18c12969b1c4438f8caf16362cd45a68bd91056) (q (ReplayFast.packedGroup 6 0x3e063e3871f1eff1dbc1584f7d923224ea7bdc5890e763de636487a90fa13dde2038b1f963e0ffa7bac05f00ba126271bc0591c6d38b62fe8e2d001d3dce04385fc9e6301547984f7187fe360c40c88bc9ad301ac04980910e3e35a242bcd8301c6360c42b861e9edf23d4479859e9edb1a347a34f6b910a21fc6044f6992aa25e27b3c7690eba1b127b2c68b1ec7162c31d46458146035c3224f6182f6025c5c1c68b0b722e0a7afc009001a04c27aec121022a003a7adc17b0632101a7acc2d10366129c5018a7f068d3d5e54a8b769eab22d445787e09ea72c5c5c389129ea30a0c1428233046a077c6114e479392391c7a7c97912aa2f027a6c16902c6003a7a5cc6711a93d2660289ef181225243624f4793b23d163e887a71e87359c3644f4191361a3c5b34e47939215dc723897c8bef1a3431f86151dfe2e744bf85f7176d1c0e345867f0d0e18544bf870297231a2c5c84f3f922e1ecc25b4f3d9052208c3784f3b90be3ce643f88d29e6f130c4e4893b16e224f479988f3092a20741968e0500120bfc1b24f35832a064c07580f7028632ea799ce0112793cc6017800e9e5f027c00745f18c7e17c43e14f2d82923cae46a8f299ba6064a71ac66d0b6a38d2793c73b135a1f42792c66d1c553bfe31f85f11d1318fc5f586150e76304a728cbc30be917c6338866d109e190c5f3858b0b1217c402b87e10d9220543874be9905e39d2339c6731ca217dc31f863b01a600d400745f79ca219bc39d8be90bed39460308e508ce71e9c3398e349d0b162431d4e518e7617f26d0cda10b7216d471a80d7001e1cec62d4e359e1e18ea6d0c6830c6e3bfa6aacb171b22302416d8cba99931b242cb8642976f2e7434386850b7218540078ba58b1a190a5cec7a717231b245c7c5890c852e3631b8b8b8e8217fa5c1c6830c6e1d042fb4b81823604b40074b7380723a22381c66f0ce61c0c5f485f88e07017c2dc870316d3162c2fc47038c261f842fe85f91042162438186c88e6f162439b85f696c726bc2bb4b5d82f6101c033868696a7185431f4b5185e223ec2354b4f8e6a3aaa5a3c3250646003c17a844a968b0c6c6e683629683102c6644b3588463552590c9b3176d2c7e2068e8491cf26e44734b1d8d1638d258dc1131b412b2e2098e5095772b2c55d4a239596288a50ccacb143128ee5658a3a94e32b2c5384a8d95962a32523cacb148d2c5e59a8b1a95fb2cd457e4ae9966a2ba256fcb3515bd288659a8a20948b2cd45224b1596d22d8a57dcb6915f52b9e5b48ae694db2da45364a1f96d2287a544cb69151129de5b48a768d1f2e0c3474aa797062a9a221cb830885278e5c189e2961f2e0c5c04a75970629d2559cb91156528465c88a10800f2e440034ae397222e3a529cb9114a52ac65c68ab0957f2e3457149f7968227da55ecb41161d014e5b980528dfb2e2c37e4a079716281a4fecb8b13f9277e5c589de90972e7442547f5973a1fd222ecb9d08b903465ce80d0804f2e740134aaf974a2aba4f9cba513e5212e5ae884a8feb2d443fa4ab596a61fd23eccb4f0fb12ace5a387d895632d143ec46fd96421bf2557cb1f0df91b1658e86c4954f2c5c3624a11962a1b12270cabf09c1282655e84e089072ad42414a079566120a22ecaaf08b9280e558845c88872a9c22140d194220342029ca0900a527f6503805293e7280c029402793e6009a4fbc9fd004d277e4fb8026800f277c0034183884638420c0c183001a0602612c5351849332667e8cc89aab00346aa4bb797ee2eda675c9b719d5350e4d98d4295b31f6c56c4e8590a23a1261bc9b3186d1916345864499a701c46694cf1881633c2788c14b1e21154e4d985529abf26ec6af4f23936625e271cc31f1c7137564ca8dd49bc322646f04c4193663102614c9b31851368620a8da0862f102c18b4bed8e222fb277bc5f31ded3af60648ebc9c27102c70943cf8d160f3a790c50717dd383e2928e0e9cbb141c2084e0988163822665c6af199538067008e5c9ca311247284b618eee2d82699c1491a6530862948c20940b10345024c478e4e311a78fcc4f1a2d0e0e6278382990f105c68b4c19936a3062625c4bd190d27564dd8c4a8cd3103c4ea41c580420712128c2510cd107ee38681fa9e3b15146c141e383c6086a757c77f0f1a3aba78dc0a318253c660bb800e9c2f046470b4f1782e6003a78ac6150d053c4e57c860e9e231e3c6524f0f8b121b22786c95508213c2e16983ae9d8313dc7604f0985a20d1a783c1e10f160a12782c1e505093c0e17f835e9e0301ac0c64a8597222a1277fc73b0bed2e8e5d28ba29dfb16a42f34efb843608740ef81dd036606c46114ef9974a241c5d1cba313193bde049809f0be2003c08a863c961b0d9c1d74ad986360d741b1839905de3732526ca4d1716298a550c60f03d22be4520cb831481083644c8b43167a2cdc56c8b73174a2a845868ba307ba195c106898c9deb05d40074ef3812a0c641b14ef199460642777c90713193bb62c685f89b371f642d88d9b168d3bae18383031b253ba62d185f895bb151c2004a9796d22b72547ced5144e28945ce8ba5151e2a5c6dec5311b793af60a581431d7a1842773c085032908362d1890704193b9637f87bc9dc7047c0074b1b96361b12770ccef0aed3b7e3d686869dbb077c10d4e9d81c6) (ReplayFast.packedGroup 6 0x412282bd0110309414e823905320ab271472c5053a08e36e40c289a50a0a0a6c0a585271951414612180e4a0231e343e38ca516862cf40a38141145e2bcc0ca80f70a962b6c8084db991be36e2823c185134a41048219047209f1dbc8275047a08e1c7c0c289a52082410c0a68ca50f0e1e04825904f9372377c47188f3082225544cc904d97ee24d2825c14d0326328456985050ece15a46e48b170a3a145c824c4a51555411e0c289a52082410c0a6819319422b4c263829b137206146f48f110a0a1c4472990459e66381e3ed893b1c0e24f2821c14d032632845698a2518da34e4292878d11320f1c75b856b0cae26343a487130e32169c23a8f52a083061446f8e2f1a2e14944e285050dba34545698ad501d603dc6508c7b0326051481fc9ef207b3fcc81dc7131fed3fce7f987c6a00f185431e49a5830a274c2618d1711c6237c43c89a500d6021c1b283630602206415890071a0e32cc67e87f91db5401e07d807d00e2021c0a68191144a322469c82a50f1e401a4d2c9a516a3274c4718cb309862b2c2bb853907f6112c1ae846516a126964e988e31a2e237c0c2814d1349381e3fc89191c0d336e66d860e934b21e426185770a2a064c5128c8907ba0c047008935194e26942488bc487730ee41af5039877a40de1c080a0a06b355c225503387820ffa818c01f1a6d405e2b68ad115a62b546378ca118f608740c987c70036050480b4b35878628348178c4d06fe0ba41768b34a05f3924726800ea05b14742b5502b8a9e15542254e679c9239341e1800f06fe399a814c5470a7e363c233844aa04f39945068e6307860bb40078c4d06fe2cd659a844a9a6f34dc0875025a012195a811c3131f9f3f3c0f45021801e02847d8501f8fda17a280ec51f0ad5406e28c8cb6a0231d9c8088d80a0331b2c36450178f021e1c3b390111fee36444f78a97028e40566c08cc30325404e07b89eea02316942d48f9ea0171f1c3c6876f136a402a807c5170f0e351c7b34ef18f1e052c77887c6a01b1dfc3e3500b8f1a341a804c87911c5401e32b83d90b4a0dac5f950058756400e1b686f0a00316640074fff8f6a1b227fec6010c793fee71183b29ff31f743ed88c69fef1d9c3ad86c49feb270468b4ff38ece1d6c7f8c7890d893fbe57985e69fdb161c54b8d909fd70c640bb84069fd31e243c18aac9d6f1e3475b4fe795ca33a27f2c0eb18093f8e65b8a6d05c93b4e09f8ed29fc31e1c6c84ed381d60dac76981909fbf001c5394fdd8b4a2c4a7edc617001d3f663b3878b162d326e6fa852719353f5e30a86849fab2a445694fd380ce0d8a7e8c6c70b993a3e40b85cc96d316e45b44185830a3a3c1554fcf94ee290a7e6ca971b013f2e3c687c69f93031432b4f9b86ca0bac0af4e8f8d52061468b89c51ce31dbc692439589d20e52629c75d162d06166298185024a336474789d09b832c8c391418598a637040c289d1197937064e98cd8830b314c0c28dc083772f0c7e4418598a61aa40c280a90e8234b40d6806198b6018400780dd0c7d061616386a91f36149c3c88c5319b223944e28879030a01ac04980ab013e003c25480bb0ad62b345688d03191231b4637898b12862514587815b04063c1c29881ba961f1854310858b0c79061643c81ad02763f2c5878e71030a01847194b0f8a4e1e442828569159a340c6448c6d04063c1c142852b07ba0f6c4c5898d03be20441b58b0e9f973d3433d8eec837706ec668821c961f250c11f8913161e29527e4c1ad1f8f316c0b34fc591ca2ecc6094dc18d522f6c6e04b6996d218827e1c89902b614d43c88f8f159a340c6448c6d04060a141ed83dd0a560f1c4c687570df601341b6847d129e07a45238b989f8308fc2d88ae714ad3ee60a88fb784660a0a629cc530d52274468b4fab8362020410e4fa986d603bc1d84c539f72314c3b7812498a71aa46298fa29f4f06cc10e4c538d5236d47d38fa518a63e6c3548fa90f221f1c59b8c6d167a2bcc5a18a51192e06b40358fab0a4e0b1c7db8567043a086c282850109ea07840ef8e65154a32fc5d78b7f14623b1c47285e910f2209c7dfc91313193ede59b8c6d167a35ac7cd86a9093e12942548baf11ca02ec43c8cb313161f8c4a18941128a110c65b8af90de2183c2d3864e9f57314c0ad86a91f363edc7d54fbd9a2e3a3e3b789c498a71aa47d186a91b72314c3548e8e98a7314c7dcc6a91b69314e3548fa9035a314c38f808f17cd314e7cd85050dba2b4453e8c6f159a31b4293806b0f221aa47d2876718a6024447284a910f2188410d898d13161f8c0f08cb110063b3a7d6c4df047d3eae3c88fab0f8d3ea67d68fa902763e6c3c886a91f723eac0b081670d520f0c5068c4d00723eee30f863c9f731aa43e38fb78e3e345c7d289c49f572cf46b58faa9f5b1aa47d64fb5898e0d927d9c49b1f630bac1b24faf895215aa7d6c63f0cea23927d4c6a91f523e8a7d5c899167d3ea63548db51f36149c3c885050ad22b5463d87c71f4f1c7c7d2c76f055d3e8e4e98d169f4312a46634f9f99761d9c7cec75b1b213e6e3548e2e9e070b4c1d94dcb9b963c0a7cccae9170d3e5e0168a0c9f2b05b44c84f938b162ed27c8c0111c4d3e3e2818de89f1b1ea43644f8b81122fc27c4cafd15153e1e29c8d569f0b27bc7c1caff0c1d16be34785af13c5))) (q (q (ReplayFast.packedGroup 6 0x5343cf85350caa195c1ee8dd905061d5406685a70b5211f43078da1862627c457f41ef9fbe0c4a0c2c18513a207ba339c6731b422eda855c7a70d9142a604282be83df06143528d16830b07bc35081851c5d429e2838e869bf742946fd806f00f627ba852c0eb028206426fdc195032603ac07b814713dd36e60be8dfa9a9705f44c84cd9827605244c847a58f4a2cce5538b3296a3039c0c8418583de1a8468b8185138924c67b08b80830b07bc3508cd9030a24c46dc88e519662ecc453858b214a2d4471e863d0c3e41d46a54b518b1617e42ff87290b9a00345a850a583de336449886a111ca32cc2c587410bfe3934051405f9b06017c20050a3823625fa83ac00b001a02ba77ac17b1de924c60f786a11262239256bc4a915ad3e0e0c98ca115a6289469c878d0eb61d9c652850520ea1bac32b865120de22347c14fc5980a41b2498c1ef19b21a8468b89d30a0a32cc2c5909f0ede190c3508d1713a606140738e17023242844bf83191f8a24c41b150a18952021464e509f8e8217d42ff805b0ede385c321509d8efe1e440be868499b3061466c86e2a1372bac2d85097a12e18f284ccca10315425e3368e50a12b14d44c650939a8e3fda846cc89211942461a3834505aa3772847ca67175508ee3788c091b2208ec602508d98da0f6c4c58367127e2162845c2d305a2308a844c2d31809420e09d81491baf3ffc3434cd9830a07bc3508cd911ca274c4e288790a4a14142b48acd15a62b5469c8ca118f6375c3c6814d0cae064c3e385a320ff01ac38885fc9baf18842c586a10ede375c83cce171e4b16e47284dd78d4217c2631c66d1ec92d1e1ee8b35953a29924d2c6a1012e2da24bbc7b512ed23662c58f650baf190c792861512fd07be0f789b920f2309a2e4c5170ad107be0f78e6120f207bc4e28e7886c31c7c2548dd70f8d0bde1bf83c283df236447185d720f232cc83f88a711b20d843c689a5030a393459a8e3d078628341bf83f907ea0be43fc82f70896003c236803d03de1c7c2549017194a1f1c28084f502822d0c5558a51145e301410e801b032907be6318bb103de172449e822d00d12cd62eb90791c7a2cd246cc8d9168d3a461e08d2a968f175c83c8db9030a2d1c0448e599cb240ba5a3c5d720f239343c689a5030a38f459a83c3141a31341bf8e910fc22d1c8418193194a32843b3875b0e262b4c3628b1720de140427a8aab210f1274842c5210ad5420e3c6813b0296101c28a876f05363e0638f8fa09d2338f41e18c4d141a39343fd8e9091b341e46598bb311b23e02840c37f17ed41fe0c28087011239642638b811969405e38f84a9202e32727ddc0f518093e062eb90791b7239345a8ce3d16a139660438089098e3bca5a8ca0d0ff63eea4d2d0791cb206142eb9079134a274c471878d13a63e045a18a2f16a2022443c907f0296063407383f787860fdc83e507f8f1a3e0459b8c6d168628bc52882a50a8a0a7c83f818d01ce41f283fc71f0f1a051c0a0857709362f0410e821b1f56132c0d98cbb196e11e4240898ca0fb0f0c2bb837f178141ee70c8362a0f306142eb86e2a0e70f0c1b383da98bf1e340448193144a328469c8ad320de41b43628c050e8e317a836c56d0ad2128c24e90658a362aaa75bc0fb0a0632722ebceb70bae415282bcca11fee2b4c2b4856d0a32147c83645d79d6e175c4dc8c268baf41cc83281850bae022482b90778e261c6483ac5050eb63fdc6c8907120de03ac07b8ad3197632846ac50739d6e36e2837c56920de15b2838cd15193a41be290851b20db128c6a3506b8c2a39da834cfb70c1d419e2d385a918120b541a3834308e20c52832c1850bae3adc4d290651cb3274c72c506593a60224613878d1f022d0c5178195032603ec831c14b053d41863db905f8d92417647a8410a0b323cc6ef504f9b62323c00085a915b636027d3c4a71f4d410611f8fbd94b62bfa75bc1850bae022475b904120863ef4823c9b920172fbc7294fbd811205340c98ca115a614146e485690946127428b8d471f4640ec6524fa38f0e3fda75bc1850bae02244d28eb71f461dbc7234fa385620a7c38f8eb38f1e3aca75bc185134a05342eb80890f1a226476c82b101f6065467c8cfb1d6e28942d287470e32340c6c882a51d162bec6e7823306da183a76cc71f1d6d269646f8fa28baf0614805806b010e131c1b185d7134a33f418d8d07098e1dbc4e28e61196623cc76c8c3c934b175c82789a50bae140c0c28a2b11be3ef22ebd0471a0e26940c2900b010e411c6dc806b098e0d8c18d8ef306ca01f403890550f1a141482c87e1106a0a6c0a58527193615a42eb8acd1a0634e410186510e9603347c250599c2e33f417882f30896003c123838b017627bc82c905b2076326a82dc3c102e2360a82cc78d10f20ff407286010536149c7108d710ad1411e82389b9201601ac0c28087098e0d941b18ddf0ff2381c65387398e721b22823d00b00d6061404384c706c6411c4e28d171cc2237c40c88c720a721344bc5047934a14940c2900b010e01ac2828a2b0dba2b3464488df098e0d8c180818511ca21e41ee81490535402e0c289a5208e414c07d8503032a32746508b3d09361dbc4e28e6106c232cc80588f30e2224f2829d04720a6341e4dc8d06a0a7411c6dc90530e3e415c82a50498a36) (ReplayFast.packedGroup 6 0x61446e8bb5113a42ec6b9811903321fdc87e4bf98302039c5b4814d032232845698a2518da0c9c097819911323d425b4c19911be43fc46f8181064e04bc1dd819901ce434488043278302039c0c28b69029a06446508ad3064e108c28186dd0ede06647c98bf921933da45fb4bf992fa23d447b88f312f225544a9844b0fc21b2448c831f17f21c044104f9383324462193c3bb0302061421980891c7a410c5c0819917de2ed46c4897912fa25544a988f5064e112a5b4c19911be43fc0c0819911be2da460d83bb01ce43448824b6991be066487f818101ce0eec2928b6921c93d8e7b7897c96d3237c0cc88e11e4218821ddc1810332039c0c286a1077604bc70b84330132238443c8b69029a06445128ca11a7231b45698f51176a162c2fc85a32216194a7a8c5250f1a1b744c585050b8f24fc4bc43bb830a0eec2118f5f0302039c2e38f511f261a840cc90f111c225fc5da80d71ec50eee0c280e70302171c7a88f930d42066421983bb1c7a23845da858b20f323cc3fe4f93829a06446508b3d15a628946368d391912149444c878d07ba15ac32b898d0f8e204c24f87690eba1bb47a94f518b8e05340c2818101ce06446508ad303323d4421985031ebe02b436e90f09ea3171c07386a117023d4408d80a30332238444e90c89ea305340c88a251a7222643c686570b4643e22e3c181059a171a58cc28503ba3d424d2c19911c1171e0cc85c7015a443a2e3c181030a10cc5c082c9134906060cc80e7030a10b483c910d2206053476a8a251a06322469c8f93016e448c70b897912fa23cc47a818112aa254c5da8d8b064f1f8436489190b8e0c9c4104181829a22643c686570b460a7c0c085351bb22c641ee5123a21a3e4c38f80e7030a10b42139103029a3b545148c6f144a34e4644808520f23e9c88b9121224541868308aa2a247066488f5121810a3c4288fd1190a9244764bc897d12aa23dc47a844b0d92246488dc7b71a9944665f78bb4a22f053444c878d1bc214c432b8d470b4a3d9a7c9d10303321a8488b8119223243f47c988e0a23341e488b819912f224fc70b803d0d42039c8868185085a440c0a68ed5144a31b469c8c891a0622643c685310cae238442688c70ffe0a7c29a828503c2263c7ccc5b11f32244a88bd10d030a10b4213910303323d7c877911721e31a8487888e0a22f0614216910d084e3d7c87786a101ce440c0a68ed5144a34e444c878d0cae168c719510f91be2384310858b18c617e2886d079030a10b42138199220644348879115898a4442889c8f3176a26a2888c97912fa25544a988f311ea1f84364872d17f134763968d1ca21f0ac40a680e70112063c550ca251a7232246818aa1054942de0cc88e11ff242dc31d510d8562440c0a68185085a109c0cc80e7032228946818c891a720a943c78aa10d4223845da88a90b16442e300863a95431e3c0a688990a6a3a2c71085310cae37641ed823704661be4027836d1541442664785ab0a95440e46f90792205441e47088f30c41441646f9103833244064708bef0c4141e60c2842d20f202247bf871f22023c4487a51019efe061421690790e3e02240cc88df21ea3aec87fcc7f11c143f6470863b113a187a77ccef9127543ce3db86c8934b05e44d250798d42061421684270332039c470887921ea052483c878f1d4a289469c86570b461dbc70b803d21f243cc5da90fb8b16394287cc0971a5941e60cc86a111c218842c5876f20f143de5d18a24a1eb1dbc14f50f3810a05340c88a2914fa2894644878d1bc214c47538cf919f61c6c38a87471fee36446a38ae7094e0b442d88307067d43c65da88a30b1617fc2fc87290b992e0e85d86c8934b025c4d28b82833306644e850ef805202ba395c08913721e3483b8ea6833306644e24645812e1cac2de85fc833306140cc841d08361914627841701ce141485089b90ede43b6859829a8c8b274432289c4a07b257c4bd4645830a066420e841b189e105c073850513721914044819520e2328459e903c8c8b0664322817b219d19160c288c911b61914875ce170b72439e34186371ca119160c28199083a313c20b88c911b63d7c8738029015e1912874c4950655439e1e786830b6a2f0c787cf0f0bfd06664e889c5033238f2872c0891a2906660cc89d0a1c72af45d550e180fa009a865d0cb1555437e44a8c08833306140cc81a2a1bb2c5c5cb894e833327140cc814d01ce274c4dc8505032231cc36e50db85aa1fd286ccc6d130906660cc89c4a1af01f465d50d58f1236420ccc9d301ce06144dc81990346434629285050dba34545698ad500e201f46508c7b032204fc81f419993a626e428281851192236c07381990dba2b4c65090d10321434e2da86c8a1a3061446d88c9033243445a79082a1a316e4867c76f1c2d38ae53582e490c30db443083b0833306640d08f5d0b7238ac34150af911e42ba753cea70f8d433616a83b2a1970dac60250c98e82304a863c0890a0e27ea862c73d015a17f2861c37f0ab5430665f83090a9502ce05986c8a17f31bc6b1821b0bc2169482750bd95a229f41a24373800e0dcc55250bb8b2a18ec32190b981ae187a85bc0350b3d42d62d48652a167052c2938cad995a0642858c00f01420bcc1b250af86da21844a0884aa15b0d7c1b28487065941ae83586849fbf)) (q (ReplayFast.packedGroup 6 0x4ac4e2805d119218fc30a876f0c862fac46d86c90b2e16547a6800f0fc217145e787bd1a493e0641690da951f1c7c15748718f22349202ed083138a274c0c288c911b604ac321863f17d6185402e84230a0a434436e80eb01ee2b4c56a8ca118f62a3c36486e713d221c40c980711f3d2a3e2cb800f007a40fa02ec63f0c2a2fac32185250112017436386e713d221c40c98ca115a615ac2b484a3093a13d4849405d8112149436486d90b2e1654370800f0fc21714547876f1f020a6c0a487bd03261a1c6508f3100ba2b4c1179099893615aa841c1851192236c09590538f86190c5f58be700b616242c587e100b21b2448d8820a0031e440be811c9e2b05d478a4ff981160aba7efcfff02da2f3a7edc08b0545248e18f892310413d1e28180fb19592a3e3c88179023927a62e085c320021f82194c00d0c2e0ca44f449fb8b7616f47ed87e09347316c0af4871829a420a3d5c94512862ab2398c8f50d9113962d287170bcd066611a85290505060628788610ec62c4a098c5a719f104ae09586a503322384098812b0d4a06640c287ab03021cc40d184e522311cc608d812d12f225f47b7884d221513960cc81811cf221c43d58131033204ac3528185030221e4073814d0a4a10cc0c88a251452340c6448d391ac637841ed83dd06da3f7c15082a70a06021c69e84a5093e32dc53b87310fa2139447a8ecc8e6304ac3d5887902621a94388873113ea42dc1898601216921c63d58131033204ac3528185030221e4073842d08360ab4044814d0f3e25f467d88f50c0242da0c0c7ab10f204c409586a50332039c0c281a3030222ac0a6819119422b4c4388427025e141c4d14871830a1eac09881a301ce21e40c088ab029a06446508ad302561a940cc88710a0a268e4ec89a30936158c29187b10fa121c60c287ab0262068c0738879030222ac0a681911452358c6378a251912289c7118bb50fc604ac3528199085a0ae415682bf0ae6143c43088710e22268e3e889a3127521c6044814d1f4e21c4294852f1a8e1f642d388270bcd21c668d83dd06d23baa0c0c185034604ac07381810846313c21390c7025d06060c0850521660a9c04390a113f6105a0c0c42d08360ae415f8181029a143c3e98871151d3a3e3788b848f5704ac35281991e8e06140cc812b0d4a068c4568c7f0262039c3d58423084e04bc044852518b22b4c650818b047a280a3d5c185033204ac35281a30c421f8c4568c7f10f204c40738181213210cc70b87ab0586280e202896b93b21f423d5c4c70e7e387c49d87d111f21c243644181885a0ae415682bf0112143c29a81490316289c5128ca11c463224430852b0a620f74713830705a606c454787d912d6351c2538a02826304ac3528199030a1cec09881a311c2060487e8ff920221f443d5812f023625e44be884d11ea304c76682c301451eae0d1873b08661eac006809920a6304a3d5c73b0fa2385c89182c31d9a1eac7478b4ea24702b460850fd833204ac35288e102621cec5da88a30b1644343e84ff9830a068c098812b0e761a940cc80e710f206047fc8423189e04bc08d8b81029a149401e8c59159a2b4c6818d391942062c0358a3900f617f460982a70b4620d43cf87630506196484fc2331f093fe6098812b0d4a3fe45d98cb30b1642e431d4ff982560664352873b0fa21dfc0c281310302141443c81a301ce3fe40a6852508661b745668ad318da32844c6818b120e01ac577893b1d9212f42c489048303068c39d842d057e15cc87e893b21de20542fe870b0b9904c609586a50302188484f81311eb9443e03e8c04a21b1ea439d8ebea217187c31d51058e221f4284cc0e71ebe141436e82a105662b4c0a48087213143f62138f5f0571427e310812b0d4a16e42c5873b0be93d460a28eb5827e32ea098ce171702162c7648029026218547b2412b830a04ac0d14327846a351a095c12b1ea23ad40c2812b0836039c0cc8f51064e404420b8089032a32845698a2518da427c47088df0f1a3a9c388871f12f224fc7c98aa98ad62aa44c4509f825606647a88e78a02339e45b44f5182563d4445581850836313c2828327082e06640738b6911c2022487288df2142327423784a305363bc428c900d8e26424a7a8c0e702563d440c2841b189e1414193841703322da487290a11f27149c14d4f51830a106c6278505082e23744568cb321423d440449071207640427a8c58b213d0c9e09583270ede3ad6455819919af25e44aa895312fa0c8e47a88f711e6440c364844b0fc2269c1918cd69ae725545d8911097f3126c254911096d31a8447049a589363272193c327030a04ac627841b0a06105c0cc80e70f1a42843b783bb011241c475388a78e263d9a1ddc6a10e8223844538cb30b1623cc2fa8ebf0e1624ca193c12b115a060646f89a4825706640c28181064e04bc0958e1708662fe41dd8f9312fa25e44798e8312aa254c3f08bf721f90eee5fc83bb0302039c5b4814d0322328459e8ad3064e04bc0cc85050ada37a42b4849b1ae6145c28e85150936403448b8eb5127a1c443e387871fee351c25287389d6b245475a8f510fc22564881500d92763534388900ca207245c48c86c911fa112a87ec321122a2f8c878c05b10413d4628a8aa30efe1f1c38f829a9d6b1f7447c86c9122e1edc75a4d738332) (ReplayFast.packedGroup 6 0x21c80b8417029a32943ad878720952e2e28286a1030a2e2c20b876f029a0a6c291878f1bd232b45698ad501ee03ac6508c7b1bae1f1c65d8c5f8ece1d6c3898d909717141435080890ede0a6c0a58f1103261c4c82b4a2b93d21a840c2842d083602247bf871f0ede3acc14f49e983da017446f864483db1a8402e818518fe07b42188429085e14144f4871f095215b43b78ad518f61f1c3c78d2493d33e940f6c6a100ba31fc455818511ba21e4095814d145607b438f80871e2232ac0c987670eb61e1c5148ca10c86412c5698579084612a481690be83db28ac02e88ab18fe0534350889d176a061446e88db10f204ac4f48423011232ac0c9877f0f1e289469c863f2176180432985a30d921cb40f68c2c93d310cc26389e8945701744558c7f029a1a840c288dd025610b40448193144a34e431f860111521e3c87a49e99a3a2e0a4d8c0a9171525762c485fe8d431a8402e812b0c86162c5da8645937223820a9c95d136102de5518709135101760c2805d016e106c20b8c4f083a19140a9878d1f0602244f484f10a0613f44bc893f14561c4438f8f930536052c0c98a25194231b45698aa894571e343e38ca51d4e2d0c0a3814101ee325c65d9087196d27a60448a2b0e261c7c38c8f9f21da03ac07b89e918bd3fe624e84a318c2146c65b4fdf923e1b227cfc0fb20e23d9a7c8ce7911c13e0e05b864500ba40427c0c8ad11c119160c280b7083a106c62784170a0a1914044815320ee28aa797c1951db303dc6024a2b8f1a1f1c6528ea71686051c0a080f71287325c7e248c791be2382322c185016e107420d8c4f082e04ac35081530c7e19143214153816e22b446f805d11c102de0a98185145610bc2148431016e231c4a1871f154312a46f3494392860aba463c153025628ac354863f030a10c429280b70f1a01745b4884f118e205c5878ccb154215aa587c0a91a592a865668c6d0b8e0f1a547c159060a0f724a1cfc30545054e0c28a2b086210a421786a9016e04ac4a1863f0c8618042bc8152928702dc44c878d030a28ac21885250852141436e8acd18da26341e389431a72322421786a900ba04ac5b4863f109e231c30087ff11321e343b78767151e196429886f71ea52a3e0ad8d24945702dc44c878d00ba06140a68a8f154214945878a2b208602242118979127e0f1c5d68a01145e0f6c1ce8190954306142168ed90112109c54780b7029a22643c6805d0256064c5128a29191234e46b186550c0219042bc8aa10e3e17a43a3882d1e5e25f414f8f6f0a6a3e42550c2b101122a82797c0fb0f1a053444c80890326289469c86570b4e16945148d631912289c71185e9222e1da441682d10a1240146c84ed9830a10b405b814d11321e3402e812b0d422da431f8601109e19544638b11102e28bc0c9806b010a34b2550c0fb15420652712c4f115552a3e05b81851c4a2a3c51590430a0a02242114a8f9c4a02dc09586a1151d389605b8185085a1dbc58780891db20ac2655c193144a34e459f4b0f816e053444c878d00ba04ac3508b690c7e18044278655118e2c4469c8817145e2cdc0c9907f0f8d23260b2844a8acb185404d40b7830a017446480b7086210a42828525085e237c0958b0f0c8618fc300876f11c218843f187f70b2a1b243738ca709361d9c3ad8565162e2b3c56890af14fa302441383071ff20d12464c8df0256190c4be87f7177508f64af8978816f237c02e812b030a190c31f88e10cda19d430a86210be21fdc2cc8595001e1b24653849b119214942b58ad118de02dc1ac834f098e01a438f8087195502de24d81850a4a15ac5698ca115a229f401e805d011210cc6b08193017a08f40fa876f1a6e007419f830100d202dc14d4dd780e205140c94b0f91be238446f812b0c422c3c2c5863d0cda17e44fdc0931e5d23262b98ca68e5703ec14f436183d636c451f81b9000d0176095818511b623244e989c500ba105c627841d0a0a0d843c686430c7e1914395808901d603dc7c18147180a27bc8368ad518f640ec3e346458a0a16242c689fb001e00f436486e70c8a428407580f71f3d355607b8d7a93f7003405d80dd01c603845e18bf500d602bc3b78f8313d3052c14d43618a0a414c044876f0c8618fc5f5861512c640044f486c70b2e003c0bd86870f7a0d8414d49e98a0a1b2437387670eb63fdc6c8906f15a632840c98f350276375a4b1c9e90d92165c2ca8e25001d185e7ff8684865305ec007405d938a274c0c288c9025601745478429085e190c31f85790c020ca40a9c50511321e3436e8acf159a2b543b3875b215e34e46368c7b0caa193c1e387c702a605642d285a70baa258c4b28cb11aaa1fd2194c18502562324321858d0b12274c4e2805d151e2f6c31f84290a0a10bc44c878d0a4a236c36e8acd18da0f1c4c689430ece0ca45e18f808653241c30b86c90fc21b9c4fd87ff065211b47a94f81801e024c7164df99fde2cf25e7c5bd012617f2547c8990f1a14940a6863f0c0219545888d6b192e2ea42b48969078d01764e98525138a061446488db0256420c02e8429085e1414321863f17d615e430086150ede2f3c36386e713d237e47ef8de9159e2b3456890af18da31bc53e8a8f0ece1d6c6c88b17170e0abc254808b0436077c630896312ca1eac7c082d10de2209c1a34bcf830a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c446524295927e27245e08bc3052a440c49e4d7f851e10640be83e5139200c42a284ef127e25545e182949abb24cc41088f30fc10a564438573053e0a94156893b01f635743c6890721b22892147c0310a8a0aa414f82a501f635fc4e48def1c823b9c6e88b751c6605f40bb8295051e40ec2778955110e23544178f1d09de10044aa8957117a2f0c40a88170e1e412e81f86c89e3b1124195881d103e40fc5e18e429c6715146f789c91c820a9401882a9053e15dc24d8d7f1c6640ec78e50439252104281fc73511ea24ca7b8c76d163938ce07d8ee7145229f4042903f207613bc1ff895512ae0c04033806300b23dc41a282990cce20bc719503f889230ac1ff903b89d625e2816c8f30821405e0c88195007e057403c8a1d93c628727c9c5b9001d236634588d89aff15146bf8dee9cd301b403c8c049aff15142768d7f0aea25e21cac0df072900c61548031081a15147c98e6907fe272418082a50aee021424d83c301ce065451483bf200329f4167833e9cd310342a288c880633e4c2068545006223261bf8dee806300c4206854507fe3c7467e831b0632003c6a087e1109a38244644d4185da0efa018c40d05d60efc2a282eb200200a47348cfd202e00c41bf8c4d07ea112c3f089011a8139a62068e6907fd40062068a0c9f2705dc0b8800f1f26400280bc31b081a0d7a802c06b06bd4006175840d141a0efc01483f31cd13e4e20685451bde05ac0be813b0a8a0dfc14f82a5055a0a240428eb509de28946e8893f12aa34e46368b75110e1e3432b88d5194a262c4c288050eba1da438a847b1ea53ad604281929bdf2f046bfc9c90aed350674884ad1a8132ae6f7906a99331e440a48e8b050a13446bf49f79bae03fc75c84f1032201f475a8cb6918f1e0c3c48b168d4b05c478c44318a0632621ddc5a10bfd06160378c04825716e404c85fc80bb017435289d111c2017435283bb1f260af40c2842f1956022c155841d118e056c09586430af210a421889d70a06148c2548563159a322456a8879176a2a3c1ed8a2b0fc60dac1b48e27211604040d889f6995732ac7c9c05d0d4a0eec1558185083a231c0ad88991f2610c4291842f085204ac31f8601057a275c25485030ac62b347c8cd390ca93dfe4f382849b0f22ac687c9d111c12da625483468777017435289d111c2231c687805d0d4a0eec5b4814b1b0e021c0c98a251a7204ac31f860113a240144544d8780ba1a9409586430776274439f87d10f521b242ca8bb511c1343e1dd8cab80ba27447bf4b6980ba274435283bb0f6225aa1ddc05d13a21a940c288c720022da420b8c4f1956052c29383bb0952021467a85051f210eee8008cab0a4e231c3cf814b030a2da4627841700ba1a9409582b30a0603ec1dd8089032a33d4512849d0946340c69c863f1bb60a0c30082351b0e19421ddc18516d2313c02e89d1056603ec4638cab029640041dd88a115a632840c5806b182132ae0c28b69189e105c02e900105420a9c28180fb21412da602e86a5118e04ac0a688991a1e1e7c80b8b69010e32aa5b4c05d13a21a9439d87d1202e343c463812b030a18fc5b4884f18221f0430f870920ea0d6449d5017918e343c3cf8899029a017435289d10256061439f82b30fa218fc30087c1202e19545888a2f1a1a064404480fb0845405e02e89d10d4a1cfc095863f0c862da42c5884f18221f84115891b1275343e4638899029a017435289d10256343c5128d390c7e180432a90058efe25aa687c05d0d4a274415390051a1e404639d85891d9a1f42802c05d0d4a04ac3215001918e0174352812b030a109c216841b029a226431f860105720ab415f80fb0f3e021467d48c780ba2744352896b00ba2744352812b0c7e19c44634f9f83d608527c9c79f05553e0e189823f1a2229e27bfc12b00ba1a942c04f17980a14848324ca78dea07aa5c5ce6f078927a63b18d9091bf21e447046a98e1a0a62350c1791e2d16067bd86428aab155c88d428b868a0d1c18382d5181107b66d58aab0b022c5a02ec28b00ba07b44da86a922322382145c05d03da26d414588ab19ad0a2e4f486a100ba07b414588df194e0b2c4da8b8b17061edc25b8d4d12aa15546c54b8b936a2e2a653c9b52231237e0f6805d11bd2fe648a87e0971744746ea88f720552e0e864874291bf26d444ec4c722210a2e02e81ed136a237c0a689e90d4204ac0448193145231bc44e897917de2fe46b98bb50e3e08740d7826d05960a2c88e489d93d21a8402e81ed136a237c0a68089032628a46378a251a062274291878f03320a0c1198b830e3e12a477d4b8380ba07b44da8d7312f1227644e805d03da26d46c4902b223923766fe8586913b27a40c286a100ba07b44da88df029a02240c98a291ac631bc5128c891a0621e446e8bb5113a23cc5c186e7122e329c499849b0e221cb410e821b1f4e06d4515875d162e413c555878f033128ae28e830307b927a6350805d03da26d446f8185085a445438f9121136a447a46fc8df21fd07b602e81ed13d21aa432249e98d4206144f48a2b1716108c6278089029a064c5148ca118de2b4c7bf871f202e12a4652850109ea086c2b58fa308f2351a7bfceb3011205340c98ca115a6148c788856b0ad21c4c38c849d094613d43ad8aac9d671dbc14d4b8b8d4206142828b8b0e3e) (q (ReplayFast.packedGroup 6 0x45f639d869522fe16d404f917d0bfd46064e588e0a2ff1a545e1917aa2fb1644364517b8bfa00bc2fa51798b6e1a1a8b5cedd00ba0a0c8b58284a2ef1c7c3e351758a0615a28b9c83f129d45c625184ff0acd45be3b682aea2db1d646c8516ba2d62d0c5178c9722d215ac2b4849d0946134465b516b8f8e1bbc3b28759162e36448b48ca115a615ac2b4849d0946134455551698322064c076806f1975459e4c486fb18c1459638f8cc6a2c7325c2b5516183be078467fcaa519fd457e09183c2a2bb1f746268e6d077e047c17e515b86fe112a8accb9712a1455602e91518ed627128a7c56b229b12a4157514b8a022aaa8a2c0ed180944c603d80f903293b764e98edd224205240a588ad2227106c47150c799fa0d8a833d11705093b7613889d31db9402e20d8c269dbb01743b5914512f909c6890805d04e203fc8aa4dcf8d6a188252dc085223109c602e8a5b0eca09c252dca5b0dce270402e876b1e8509c652d89c1224201748a68dcf04e20214043806d00f210b47fa869511c63b746c88cbb0c0e22a48a58b109dbb1d6402e42719b9e09c48908c650319373e8a6827114b6270485f91210efe1e143c790871b221b148338a3b15ce270402e80852232289c5128a291c4632246378d630ae2373c6a385291dba44b480585e70bd23b1c2bf821703ba32ec2d9880b1841402e19a88e307aa0da42134edd843a086c76381dd19d244b26e7c9c100ba11346778d4d11c6109c4f289b48ae3128476e4271a17e0ac4138871114b62704890805d22621e3c7528a27144a28a47118d031a7229f4141827f218e14bc29482090416373c6a38571084e238c6ef8e4110f222a43f18657173620147674571938201742b884c3178227944da8955222624ca6e7c05d0eb21b122b8c9c100ba24ec3b589b484e31c4452d89c1217e448402e8271229a44c43c78ea5144a28a46818d390ae229f4142906711c614bc26b8085084e3b2c3288e2110160f444488dcf0936129c49d8d471fee26d26e7c345067e1fac1688d928ae301746818d39050a22a426b8eca84e3448485f8a5b04e215c24dac9191ed115c60ed89c100ba1dac3ac897d136a06446678a2519120f54180900b17823da488185710931296e85f8a5b0561333e06584db199d296e8909151032228946818e8b144e388c8a785351e0e021485f912100ba1d646c886c514b645546e784db019608fa6e7cdcf111e2254378915785aa21cc1d75155884e1b8a8a9c879113244aa8a8d151144a3224261842d0a6a44848a989d320ce21e41ee830106c63ccc03587111d75454e21686e3224145467529120a29f1d9402e514da17e0ac28a5ca2f032145164799144a29332840c851178a66445a83fc14320fd451e5088dc0a28b106c6e151438d7e15ec6744e739ce6363a29fc5770a7214fc5b8844aa28315fc2f44e3b885a38ea870c381077d1aae11b823301fa1aac6c890e1197544fe01c87fb0b4144f640f80670b9944ee1c384ee87f70fec2bb51399a72195a822c42d1382419c6ef9045115544de2d9857d0bc544d611a827ca26731fc47151318e3e44b2897c237162d44b663f912b8d2a238206ac3bf141a104406a8e6ea25301d477d512790f2226489350c78a2a431c2a351278d3a302a892c93f0821448602e876d0569447e38f82baa237056c71351198292064a88bc52d155544564e9910b884e345a5a3cb470509347e1ee8d1f11a943f67ea83b2a1db149c292816aa1b709f46828c58a1a31c4c3c387c69dc7044c771492d92f224b44bd50cb86d2432a7b4c9b31ed2362a864c523218f056c14150bf8eda017285dc4cb155542de5228b1703d21e1414050b58f161c4c3e350af817a300a843c7910f1e31fa841c7450da61b124dac9b51ed141fe09e8cbaa0ef325c6f4507190de234a835c5271a29419e21688e2a0cb151c2098576a0af2224443817ca09f1e34652503b91ea24da147c4e5162e29e483341fb8daa0872018c1fb051e104c20c82a500620a7c156828981f602147738dd116ea1da43958f71207630244638288a07722044128bf09ee321a46cfc82b11ad1cae43d83ed90be234a144c0fb010a3a9c38a871b18a5093624a881d0e1223020fdc28f03f60fb41f584130a8a3c8c4e4895517820a7c12687b713361b2447a8934849b353424a881d06560034031824c83f715144e482a5051e1064209803103f61cac5e0829f055a03ec6f5871f1ba22dd41448d9f1ee240ec881897ca07724d46a688f312c13dc63db899b0e85367e018828f082610640fd82ad054a0a7c07d8deb1ba22dd438f82891e451cae3958cc592aa3c8a395c1fb051e104c20c82a500621cac7738dd116ea0ab438f8289053d2f1623e804d1b3d0fbe10d89f508fa013466242958dea36c2144c0fb105e02243ae88d511ae3a9c43d888110d21e243b48b1283f73abc4e48545178a2f041528031051e106414f82ad1afe0a241f782951ffe07ec4cc884d11663c764798d8e83f710240fd885507292f1614489c9051e15142248eaf12aa13ac2768bc308122f14354857312751aa638486a8978b1b245e2903e9d5f27244bc4e33922e1b226bfc73511ea24f20fdc29903f6015c7b843ef978624ea144c3ef051235fa1f7c28f083205f41f7813b1392104c0188bc1054a0ab40428e33052a25e2719c93b1d5e) (ReplayFast.packedGroup 6 0x12b21fcc40b19da39fc8e083f9078516be2d78f1287f3102c1fc8381238a0bac7bb800ea38b102c1ae51c188160c6481751bd85d60d6c1f983bca35b102c67643298ede0ca26e0c345068611441734d519056219446b4b15935e1f0e2a385d7881a15da194c0fd00ba0ca44d985d71e861b9c58a80890d761f0a5afc4a30ad92c562eb814b045a03d407486e7162a01bc6868f11144a1da412c875d1a0609fc50881dd1b812c563738bf28f87052c11680fd01ea03a40738d0d144a09647b38d031a7218fc13f89ef0c02013c32845d7865203f43e180e70bae1a2c5c885b50f6619fc34386152359175e07e805d045a03d407d80e9105e02242eb8b5f0286064c6528a25145237443b482590eba1c4c6818d6316ea09fc6c888d7009e2c5441b91c110ed2d7e02e8089105e175c2a589e313de2d7c5b3901516862cf45178c832232235c41b8d5110ed405645387c6865303f43e1805d045a03d407480e7237a221c43d888911020ca48e68143202a27bc41787d9203f3d9c38987c7167a320c579901f11ad47063f685e2865301ac04483cf0d162e4431e85b50b1a1a0c78a8328a37b03f402e822d01ea03a48e2814b239a022403789ef237a23545d28b7704b23d9c53486ef04fd46f607a80e9000e2b944f7814b01fa017411680fb104a20ac8e087d911a620e48de8d391ad62cdc5d48df5130a1bb47b351c581fa039c8e291cd00d60224042868b17221d048e7c5b50bf9471607e87c300ba08b407a80e70312405441785d6a02b1a2c82947c3845a03f407a90150f86052c0a488b30d16341663190fa8f8703f407d80e901ea08b48e2876f202a4734035806f180a0174073825904c61f0c68289c9239e25e442688c29a0b080c682906ca39f10341fb51cd81f608b40738193144a09646818e8b04060a0c20689c92393145483e51c58ede472c07a80fd045a40544d991c523921b9c825899912f1412e4d9904aa397052c0a488baa39303a407a91c900de2fca8e4c879045a03d40748193144a09647b38d031a7234cc13f89ef1176471e0278656a38b26dc07e80f5045a40547a18729122e3d3c49d51c391e624ca8e0cb7716d629a469c86570b621be412c827ea37f21241bd51bd8cae19547c2c83b1f0a1b0c2a5800716be2b9443b91ab8fa616c280ac87900ba20bc04485d791aa2e945bb87190e261d745178d9120fe064a116c0fd00ba03d407d80e901ce1e3c3c58791202a21e48c98f5502921f8c11685d7105e02248d5819313c228945148c8914fa0f741a1834508de14a422882e7237329b465b45d78d16162c84b422d8f1e1e447aa822d0d16162c2eb863c845b1e3c3c88f55232605243c5822d0a4646f48dc8ca8a37b141c4d98f20845b0bb420f84c3135e0d94162835d045a381a80ac7c5202946ee205902ea02b039c07e91a90f1603d40749015237301c45f94e598112102c72c5015a37240524f0c81300a227828dcc7910f161e143bf80f501d21da43b782591ece36444d989ef20fe36240278193144a340c13e85151a9a2a8c48c91b792aa112a80ac0e701fa03d48d4878b0f0a1da480a51b38816131c8d950159b222a5c83f9014a36b102c8d9cef3205d46c68d38ceea35f130c20f8ced1dc146ae044882f0f161e1488c8a291ba2358c5ba85e30bce1c6458b88d711aa1fb47b551a98f1e1dfc8d486130c2a1a2c8d58687235b0f3c7988e50a3571e3c4b18bdea3531a2c31f51a7883e33b28d2c8870f3e195a8d1c4a90e7d46860a58f46a33b30544704d3b84fa09943b98daf000234ea866c85f10fa23427eec86921993d2e2d38fdc974b3d2c3e3402f8242190c31f802f0c0206b409d865483db04843518ba48357068c0d5864280473fb4011801f04ca1d7411a81ec9fdb1da43ae8feca33701ac2f389faa3271e443c788ba9d031a1434386191f25236e7ff90d30d0d229600685b91d011b662fe86d90bf1187634a80b32332345a059c61d2336188446d88a501661d0434a8d2d0bea1fdc1158e1e914b466c46d88a50c42109c30e8741225a1494214869500ba45fc4798933127a126c25a856b11822b4c2da8ca12325466e34a88e1233345544e8519781fa141c68a51938bfa01ac6b091191a1f03f414d40b38d2a16d405991968c3b109c214872f0d2a017404284a92326343c43c8c7f0c42227c29287e32332467407e856b23362b4c2028ca1031604ec694873b0bfa41d430e519f98aa363a8cec7e30542466e0a48525095202142b58acd15a632246368ca10a620f6c1ee818b060a0c1c07c80ed197637745c288471316261c3ce8912a33316e405791978e762f842ff4d0f9a1e464e8cb86952325465e02e862111b61dac5f7519585d642b28c9d15511c146463fe918f91f21b228c4c4a90ad91cbe3979188a31b11e4712c4fd1c49462e0428d60a3132714880c6952201461e30880cf075d45fe3b5805c8e5f01743b5872ea25b26e4896517d8a4605246564ffb959e0b3c7fd4ed58a4605247a3472f9a1e22b4397917d02921a5400586210b26461c63f85350fc645fc43c85b5002201748c4897f016603fc7138d191da9462668786950c42164c764472f8e5e0a828c3c0a30e7a17fa397d17f0b6a1cbc364518589162302397c05d1a1e45fc33b86950e5e1ddc4e587d09a1f1a546875183938623827decfbd0c21))) (q (q (ReplayFast.packedGroup 6 0x2dac4f18a69140234e45438199124939561ed83dd06f62a1c347830f13c537f654686c49b57273c34f84c31caa1cec3d687a912763dec48a8ebe9af32634847828497b301b465d4b9d845a26b25c7c8d310b61a3c3ec8a8713de052403681dd0326346c512837b1a0644d2598c1dd03dd2c8e5398312939f26b402e8149083e0fe415f8087032628946e88c8916ea130c4e791af0a6a234c46a8d1b07ba219442d882306ce0c043ec83bd06c627bc175803d0161273e20f805d111246c4720450d90b6234a1fcc9cf0a1a0fe24f4c1b304291c863468e888b5f216c43d88ce895b0b9c1bcca710fb10bd607e805d05ea08b407a80fb01d2039c4d684ad0b5e20bc04487c3057e1a3439089e9110221ec1bc8d510fb227bc31f803d0c2a2826664800e86f301744f4887b111202245bb8c83145e2944509814320fe40641bc49e980ba20bc04487c30d1a23545bb8b6b190628bc5288a8318da284c88c814320fe152c0038a6b14e625ac3bf86c90d960de43eb87d5128237044c5853306290de64f18a87180a0de4504871713d128262b88fa7196e36ac88b894514111f0e4438bd91a191c8639389ad0f4e1f422d7c69f21520afc793805d0efe1f0c37387a70296221c6868a251ba2340c69c8b75234a195446a88d31aa2209442d8d9b0b5e07743a646e98e761a7c4d686e90e411f0e34f87218f822e72374c709127512b611680f501f603a407e80e7095a1ba43d687a90d922cc4591814b135a0174509882f011228945148dd11a0629f45ba87c303321c8415f4b3180ba126c2628bc1010a132c6868a291ba229f45ba8b23105e0d1c1678b310e431c845614b238d3e2e3a374ce5516460174509882f011228a46e88a7d16ea1ba424d84c517820d141a384cb059e2cc418283030e42301465d8cb711a20b647b54b31881a27861bf83bc8dd31ba402e8b23142637445ba8a2914fa28946818089105e26b40cc82bf0e422b0c46e472190ca216c6ee83451b82128425391b88baf216c6bd44ad845a03f407a80fb01d2175c15f877f0936395459180850942129c3908aa515562cc460281dd095a28a44f083050dd127864fe86f30b521d8c3d0472189361dfc59182350dd214a43908a131ca91c865128d0304fa07740f089ef0e8a1dd436246e9935a1f0a2ebc0fd01f608b43bf8b23135a03d407486e9099608d45e082bf0e4207742568a251a0609f428a85290bad1c863bf8b23057e021411a843f088201742a5800714d629cc72a8a13105e28a453e8345068e0b9c3e983150a520214509882f144a28a46e88d0314fa358c5ba827d068a0d1c0f082e710ca37f456189e10bc51ba611682bf01fa08b43bf8b2301ea03a4390854b13de2b6c3744b23935a052c46ec68d12d51ba63bf8e55010a0174509882f145231bc53e8d631df60d14374871d0d8a1e544f088dd0bc51c8604280fd00ba08b407a80fb01d2039c0a181dd095a28945148d0318de29f46b18215043606d412981b304fa1c84417834500a243042f18adb11b91c8628a86e9135a1c845918aa50a5e365a256c1431d690bd611680fd01f6039c12b825d05ea0afc2568d78920333cc52744ad935a3c4c20681dd028624048e4827c87f312b41fc4d97881a41f2480c06d0286365a1fcc90107f13c4e4d6830503ba01b40a18a5b144a28a468189f318de09fc10b87110efe3c4c2d4868d0fa13c4e3bf8e558d3e3c9a6bcc2f501ce03f407d822d04ae0afc0a1803d1af226b4261841f03ba15dc28a827d14ca2a748d8841f00ba22248394d79883e40ba648c1931207374c46b44c180e23cb217ac22d057e03a407a8c0501ce03f407d822d05ea0fe426084fb13c62a1c12b81df12060524297827d14ca2a745db8303083e0f0a5dbc3d507ba210c1bd49258292222c71091bf07b5240e07380fb05ea1cf620683c285eb039c07e80fb045a03a407a8c051caa097412b890105ea13021fbca6916ed0bd602e82f5057e021c0ef83f7029214bc6bc911887ef021c206837f141a112c16782e9105e12841a38c9104290bd6789836705ea112c1bf84e3029214bc1fb8a0d1206107a1fbc36700ba0ed41fb849b098a14bc34f805d03be09f45328a63153a31bc1ed821510f2222c035867287ef14bc2bb8925057e22240ef83db166a09f217ac69f234e3ddc2068a0d05ea119422f800f23a21cf415f8085094208545248d0304fa04ec0a589ad07ee2eda39ec1df0e7a47328e8c5150a6624942bb51cd83b6077c04b822e9eef0d9c0a4852f12053c4e1b38381070a0524297844b234e240e18183d5153e299c13e81df057d24064e7897d12f213ac225846712062404506840d1cde002c071863f0c82167c34f4e5588da13044e784ad0a1b25f44bc83f91cde002c071863f0c821a7c3fb8e5487f3273c4bc897d07860f1420f832f001600e4320864310a60fe2260c4fb0a1a2aaa256c4451cfe10342248dee87f3187c346432989e613fc555422d84c608b41fc81490652148c2b48acd1a0612b2194c14901fa017407d876f065208b4073841f19da0f0c1b38f1319de26dc16284c10aed3c4e444853507b62a7c53384ad84b20a0a1fcc0fd01f60ca4073840b095a0b241fc4e6784060a0483f86ef1b2112b607e80e701f60ca4164840b19da47047338e491cfe3732022c805008a35ea1fcc3f905ee) (ReplayFast.packedGroup 6 0x8a4112821f0d922dcc32186410d76198430a8bdf0cba003c3878069120e0c041a48989105e02245d68a830685075e6c48bef12f225f447a8f2d0fc208f427584ed1d120f1413686c907860d4c175891b1276075c3964f8588160bda796c85310aa19045b983c49d1313ac27683c51d1209b272ccaff0446039c7b489b5136611242228bef12f225f44a988f50d92303c68e89610645303e4a984451366303c3e14d1d887228341e182fd001639ba607c7e1096624ec68e87110e02021c7888f5512452bfe111822d01ce0fe44e48d8912f224fc6cb814915fe0ac44da8e4719de021c38f841f032620bc5148d630bd215e432186410d76197432f8d4c95ff1e4457f8889181d365e2068e7f20f9303e4c58bab18f61f1c38f82b08447039c60785f10296221c111879f139225e449f8e5915ff145429a8d96844708b460780e70be2221c0a585270446271c3c88f2d1eea3ddc06188450ea6183c57f8afb14322e54087894f0026134c6544f758f22149c5888d391ad629a464b8b6b166e2ea414182850ad623543e3898d0e961bbc23986cd10063d4a2f8c68b0be2414a796c5270296221c72cc98b175a2ea45178a691ad6320c0c98283050a46947bb88d3002602fc0208f84844708b40738bc312fa23d44bc8bef1b12088c3dfd0a90fc2255c7ef844a8447303c3df897d11ea25e45f78d891cb21f8449d86c912be16ec27584ed0e1e0f141368223006e11a272cc95710a6112c31f86410d9217ac387848912751efe4be88f512f2303c293877f17861b243848e591e5a214c31f869f0f7e1a2a796c97d11ea25e436487070e122f0c5f78d89181e257c6ae893b09d613b41e183c504da0d3c744c03705f9396649f88791276262c24d8e37a2c62eb2607cf69136a26cc5f7897912fa254c47a87e117861b2449d85bb090e12246ae8b45933e1c3a4eac69f0b0124966c488b792f21f0e4aa89d917ee1c867be844a89833dbc32042f593aa1b22116c0fd00ba0bd411680f501f603a407388b70e4213047ba9081124a39643e144c180ba47340a58b45181e38dc2918d7d11162ddc2608d1f192e30142b4856b08e20ca271bc9bb1b1230ec20582f717ee112c67e891906ba0d8c1758e891c6e02c2607d0f1237d2d168e6814b00ba3cb48e98b45142647446e8887d181d2d165a291d792c2475617688e8968b052c47491ad1876102c1768e890fc2021c5a251d380ba20d48e8840b1cd947460a58a13194237445698b7511aa220c8d851cd8d1a26ec3d682c323931cfc3e851bf937646e64bc89550aa625f28d8c50718b235442b685190a3e1bc42518cb6a1e3052c2918d7d11162ddc68f8c97060a0c0c60085688e4308b407e80e70e4243c28d7c9bb14171eb43e848b781fa08b40738a0b116e43c677f8d0d144a34e4860c69f00ba190c31f86011eee26ec7bd4f77910e3dda77fc69f1dfe414a840c9c71ed922de50582f501fa01744118829116e42040a48523235d420607e80fb116e017441780e7081640e647482ed1cda1f8281bc4a50ad923a62058a0c916f40dc07e805d105e03ec45b813b0296052445c840b063636fc1bf8bf71c260d8c1ae844b05d6247487880b0916f40dc07e805d105e282c17a80f501f603a447485150a4e148c45b840b168b0c6c5a29081080123a617a819319422b4c5128d0301ea03a4654856b04ae13cc27f849f11d209f25a2c19319422b4c205831b06c60d7417580b1007a30145a28ca90ad6127c1944b458a2a149c45b8b44a06f03f402e882f14160bd411680fb098e40e481b90c10a4646d2860c19319422b4c39f8c59218140de09d814b029222e4205831b1b7e40dc1b1503981fa017441784c71052208c50582f5045a03d407d80e901ce40e48d78143029227bc2058ef30fb220d43f082ed21620e041de50398a4e148c744840b20720d928d7c2f5032632845698a251a0608b46548c590ad6095c27984ff138e09f45f784730fc2351c41a87d8941703f402e82f5045a03d407d80e900d606245e38721104620bc414808700e2131c4f78c050fb220d450587e105da2f8c1b283010816148c7b583dd19122b3462c89c717dd282e263805d14160d8c20585231ed6430442d91a798b244d663a88d2a183271c49d8d0b2153246c3644a0b86020c6c40e85231ed60f7449d8c89138e2b3462c4721845a2f1c0c4806b01fa017417a80e70d3e17f42d187211416149c3cf91a5162229a464b828304ae15a2505c06b0a9726ec608408d8a96282c046508f98761002817c2ed0fc12fd6321863f0b1a003c07080e301ba2fd280cc5190a3e32da7bbc79f1c413a2639f8e889eeb141c29388a115a6320c46a88d70b5e22044328c09180a050c0388ca89d13102c17582e905da30ec4b08921001e0e04744840116e633f41a5834d0d8e1b840fe822e924330ec4b08d2b0816017c626837f0fc2112c49084b11ee93cb628381490a4631646548ad300e2320c6028f1391aa235c4328f6a9d130ba41768c3b12c234ac06e86409b571d8c3ba8b1695db077414249cf95da194a374c79b0b4a1cca17ac6e901f608b407380fd07f20bd44e74b9d95da178a4e7c9ad0986470420f835d05d239fc72046e981ce03f407d822d07f20bd407a80e9139e2e746d584c30d3e1ba47934925911214d40a4879f0f8635f468f804316ee)) (q (ReplayFast.packedGroup 6 0xf744038d1d105220bc5598b229a3b1a4c7934cff91122352670c9f50bce2acc57285b29983271c34f873b183b1f443d390ab0b1239446bf903f0b6e4612607c63b0bea035c7c94bc795662d5c4194b8f8e762e042dc8b4f0bfa17d48558be50c6e34a25c5caff0666099c444814911aa234c3f2886b10b621b45c5812f171e28940c8911900d6021c5e3806d0d3e34dc2ff8c5b017616247164b8f8666222429a81491a0632241ed83dd100e2acc3ec8a73181e032c5c7847d04f9303e1ee83db13de395402684db04f92e3e4038535029200141f283130f3e20bc2f84b8b9112234c436885b11aa1f941998535029208b40c88a2519120f6c1ee880718122e3c1f2879d1b552bfe0a4853511122bfc1168191144a32241ed83dd17162f7e0c88dd116ea32845698cad0ad6235446984f309fe11c440387e5107a364a5c5c267057d2dce47a90aa95ff099c15947c18d8e1f0253fc0e70be125ce3cb823e924f11fc67f491b944a32846e88c8915a62dd41ed83dd0ad615a4238844f099e32dc65f8a771582144c1cf88cf100e0cd41894661944a32846448ad307ba15ac2b4880708e20cd422784f319820c4a32fc2370f2e0a0a1f1c47108fa0852199c267111214d40a4859b144a28a46508dd11a0632245698b7507b60f741f1879d0f2e197c13e88d3107a11f4637800111aa201c3f286f11566290c6c88a7303d20c4c03c81b9066a0ccc10e856b0d9e277c11682b88cbf0f8c3cb879d1112052429a859b144a32241ee83db1ba22dd4514800304ce136c46a88d3100e1f9441e868f0de229545438d91047e0dec07a81bf1daa0e6c15f86d300f2277a249c84906f63e2430843e39112052429a859b144a32241ee83db1ba22dd46368d030006089614184db1316235446982250eae211c3f286f10d1e2e54543894f10da0dea133c8890a6a05243c883e3044a08a424982670b3628946508d0318da2cf47458285131a37d43a586ef0d9a3d4a2cdc1490322004c88c44938f22222429a814907ca0f6c54f8dd114ce064405f8e8a87cb03040658c1d0321099e0a4853511121e441f18229044a099c182800713de28fc1f283db092623545d28b77145e29a452d828509831bbc0f44493866e20ac88c87d91ba220f41f3cb7511a50f9654f8c891ba22dac88c833711a90f8e3c888890a6a052468f83dd153e2a745338c7b17523a2c1428df5131a1d2c37786cd100612047a942678f22222429a8149044a08a40f78043009a446411ecd4f050908a623f847d1af10896403881111aa26340e6cc6d16d5072e06c80e7039608c41128bef12f225f4276823d049e23d46c583c3078a002c364832f123e2fdc205893b0e4e2f0c0e68c0e844b072c11880d901f203b411680e7138e27244d98527039a0894440887b07c637d413387110c5e1d643b28227059629946818ca119062b3446b856b0ad2126c114819300d60cf4625840b1f0a124c22543e38f22149c5a18b3714d2325c6368203050215ac2b4814320fe11cc2278c05170a2aac269916684cf08b413381ca8453113c0a1907f13de2ae45628d910fb2144c38a882b088212aa113c7910a4e399a112c7910a4e03e4076859b044a37d431787590eca234c5bb8b6b14d2325c6368203050215ac4c681430dde23ac23a8dae844b1e442938b43166e29a464b8c6d040615ac2b4898d20fe113c23a84d3196d07364448e8b07ce29920e5c0d901f203b411680e704da197c33089c913660b2c29381cb044e08a411281c9043e07341f2897b124e23cc2d084c107c60524444859b12362dd454f8ad511aa234c1ed8569105221742678e54923737445338dd71d16278c3a584df19c10f8e07388a5065e28541e283e322b522962058f8507860d8c71f844a87cb26cc3c889c90a4e036407c80ed01ce24fc4b983e507860f142cd8889110221ec20582fd0fc61f6449c89ef120e050c03789891b2a064a2cdc79113162ea41f3cc830c5e234a1f2c97309d6112c1f28939092a0d8c1da8be287cb13ac2258973127e26cc3c889c90a4e036448d83e5076a1fec49c8907092a12444c48ba91ad6320c317862718ba234c7bb85ff0bf621e44448665080d0f9642a8973127e27244d9852701b2285421c838107ce0f941f083e3001e241c03489890ffa168c5d4859b0bd635ac452892d8296469248dc4eb0896215407387e105fa347448e891a8cc3197c073822d04da36245f7897912fa23d4330822704521efa48dc3e314291efe3df893a8cc30b2c2348d97001600dc5c5465f845a039c13689c7056625e44be8469001600dc1e2885509d639bc4af85528cbb13a411e43e387c60f8424c44c1859608a411285fb0bfe1ae4869435394022c4211ec0df049d088e275897a81b308b4073822315fe396429381d7138e1e4406c897b125a249c47988f506a608c411e84e90d920f0c1e282cf16e6190c32086bb0c26197c5ef865d0fc21c3c41081db06020d24140882f0112299453f834286a723d411680e704da0b2c0e4821f1ede190c32086bb17be1974721423d81b225ec0738223049e002c07084c081b3039c11682231cb2075c4e3823d12be1f7c429884d1e5a18fc32086c70dc21aec3de826d049e003406c85cb0d1108f649f8e5901ce08b411181d7138e1e4457f852709d613b41e183c504da0b3c01b82cb039a) (ReplayFast.packedGroup 6 0x1a644e8897318360acc07f8d971c5a1e743cb8e3f03ae2aac24f856a83af34445748b170af61c742f08ce9000a013c0eb4e3f89e232b2716c53505060a140ee81df03c235e453c8aab06d214ac1ea88950625365e25284fd0ac535e6574874b1a9f2c5c38e91429a3b072c02e83330292064c6508ad3144a340c29a8edd0f223aec745856b0ad20a1438c87130eb213442278473155933fe40388130bc5333626d875510923ef411f46ab8396017419981490326289469c8c891a0614d43cf88991bb2388432b82831a360f7430386030b52169c26d847d1f050b8602e822d031a289469c86570b4a16a41198c310b4e38843028a291ac6289c0ef8c33199a17a438e8d990d5623ac58b82e11555333602e8c990fd61dcc3554c9995662d5c418426793a2099a595cc1512e52c6628483b286670ccc11681490322328456981cb08063054595879f1632187460d89731142272a58ccb2b029214d4199822d03222894681865f19422b4c644840303963e3c4e1879f0f3a305402e853512e6460c8a9862107b60f743f1836d060e2c62595c1490a6a0ccc1168191144a340c6368c89144e388c0e58403182a01741428b2b1386333464c897322a614c41ed83dd131a0db418386fb1b7a244c4398e8e9933072c199840316563262666c1cb0666100c59589c3182a442c5958333029208b40c88a251a0614d40cc865f18da322420181cb0a1e14244e18c150a6a25cc8a9853107b6262c6a3836d1732253a64cc9c3182a442a595c149066608b40c88a251a06066429a82850cbe32845698c6d1912100c0e588a1195a15ac4e584ff08e6454c6a383db13162e64423894e8807072c85f4333839614d40a483331dba1e445958661080606446568a251942340c5698b3d22d60a142b58df5000211cc37784a31931100e2018b2b0396017407f861c88072cac0e5833300ba1e4429a81491132100c03d916b14ca32846b581910c4e3882595c1cb06663b7402e87910a6a05245958695113233040c890b31de228946818d391d160a1471086ef0eca13447654cc197be0172595c1cb066601745958bdf81fe2e2e21186e29657072c76e805d0f2214d40a48191195a1dac5128ca1138a340c5698b3d18360a142b58df509fa13c423986ef0eca1b063ac8aac8667072c60a83330d8225cc4e8873b039622643cf805d0a6a0524595806b0bfa168c32b8b111ad628bc5348a01192e2ea40c88283050a0f6c1ee856b0ad203b407f84db08fa01042278c24965722643cf85350292064c51a8a2509363be257fceef127525ce4e1842d1a2d1b0619988990f3e072c02e85350806021415944038292446468d8a2507ca340c6448d3905060a1454783dd1c42195c26d83070c061be47e043338396274419984028cc3296c2548a328807072c60a873b1e890cce15981cb0572017429a81490666099c07f850508050cce39d8c1500d602142fe8ec90b6e16d436486df191a2bbc25988c084cf1c940598e02844b1c442f34045818620ec02241d784fa25cc14241cb8666222429a814915fe072c5bb8a2f1402325c1ed83dd0602075c0ee81df044a064452d911901da03fc0f7806b040e1f4c3eb8e550996133c5fb8563083e0d8a112caff03ae077c0ee8889029214d40e58b7714020f741ed8b6b1a7228bc199819101ce030452d911903de021c40991a50be1075e44481490a6a072c5bb8a0107b629a45178aff066609f414284db01961e5c0a48191223208b40368ccc83972bfc199853502922e2c67f8661039606445128d0303ae089432f86c104fa0a143ce82668d831dcc47542678a6a0524444826717162bfc0e58191144a32241ed83dd19fe19840eb822517be340c32f8807145231bc5138b03138e3764142877f0d822c6441e88491a3a18c404385db04aa085a58ccc09131f1dcc58b46c190521cec11dc6930fa1089644481490a6a06445128c8907ba201c1ed8d391a06289c581833304ce089411d879d0f2e1b0448d827d09b608fc52a8a570d1e2bec43387e90c2218c248dc80703ba077c60281ef0ef720ac60446c1907a212431886d3154e2cac3bd423b8506136c3a589ec844b0ccc29a81490f3e3ddc141884909b608ea0ebc267171605240e58191144a34e44e382250d8204bc0eb90c121011b065c5822504ce33fc44481490a6a2bfc0e58191144a32241ee880707b631b46818661138e0ccc5ef83f912f22e0449f803d180a2e1c360879f1ed91b0658c8285131e10f40f08912844b33fc44481490a6a099c5c58aff039606445128c8907ba0f6c5148c6f18da340c330833306da1b0432f8225100e271c3bf879d0f3e3304346808710523cf43e88c091b221c4460281b5009a085a360c535029222241338b8b15fe072c0c88a2519120f6c1b6852b07ba340c3308cff066608ec3cf8cc10572021c835839f11a508ee4038283050a27b40ee81e103be1b040f7882b0475072e5c588890a6a052448d8a2519120f6c0e583a111a5246e1338b8b138e2bfc88c806b010e304407f81ca8cc32e2c4448535029219841ed8a9f1ba2064407680eb01b119860028cff17162bfc44485350292032c060914915a6299413e8d4f0ad6081c0c586611235353e57f8149019614d4060914914ca09f40ef80c106ea001467f8267111214d40a483e503221dfc3cf8a251912)))) (q (q (q (ReplayFast.packedGroup 6 0x4c42018972826302240984973883625ca4b6c333029603fc0de806f031e28944b680ff029601bc0c78a251a72340c3cf88951bb621e48e3496d883625b44b9cc151a2d25b620d8d390f3e16a4812489586664674355c14b0f3e149c07f8191144a340c1418dd919422b4c5148c6f01121aac2b184fd0a060acc0ef81e11a8e1d2c36281fb8e3a07ea3aac2d30afe277a355c4a923420aca201c14b0a4e03fc0c88ca115a63d1c2b584a905650cce3cf814b01fe3b741138ef10a4e06448598f470ad61c4451284fd093a340c636844322d6080c5548a55000631e2113c79101fe2b345698ad51a06328463d819122621f1c09e907f0eca1db43ac8a57047e089a16bc1bd115a44ac16b808901fe3b743c88ea70a4e43946b087190e261d6427e849d15590b5e0de8273915a081634c88e08383106c60541bd8292072c19982050112064c68e8a2519122744139840303821a6435581bd05ae14c2355c69905ae14aa0dec1cb066608140448d1d03821a6420181490a6a274413981bd06d60b5c68d41bd83960ccc10280891a3a070434c840300ba052429a89d1032628a46b18c6f144a340c0de877f057e1f4438882b91f4e0b6c55541bd83960ccc10280891a3a070434c8403037a0b5e43c9182837b14d40a48333040a02240e5805d0326289468182850506070468e89d104e603fc5148d631912289c5818d1b07ba0db41828307211606f471f8e2718120b5c16d86aa837b1d54666861105b62be45558c0913c615f40de80268383072c02e81490a6a0ccc10280891a3a2744139879f0381223e34c8db48d570ccc10280891a3a0aca201c53503960ccc10280891a3a27441398ed50cc20aca139c1b90666081404481cb00ba05240c98ca115a628a46b18a251912340c5138a5d1a3a14d413982b3045a197c16d8a8b0d56100c0028cf7060a124c5db843f099e136c69d46ab85661a6429a879d050a06640f38aab111e225488544038a6a017415982db1516197c34c840309261aac11a8aab111e0afc44ac4a30ac5223e27f82be8d5709f43b98dae892711041818bb6880714d416d865f04660a0c13e877f220a1dcc5088daf15ca14c4674888f112a15f460442db8cbe0b6c4c7879d05060a1411986ef0df227aa16dc65f131e1e7478242d9894e0b641a3427383960ccc10280891a3a06e434c85350cc244520f4c1b90666081404481cb00ba05240c98a291ac629f45128d030a6a0a0c14281df03ba07840f4888f112a0b5c13982391af22aac60484a705b2277216bc1e103ba358c04480f90afe35e4604882d05b631444ef4273980a27bc6048aeb105a44da0f4c53502920ccc1028089039601740c98a251a060a0c0dc8a291ac6289c5818d1b04e61d2c14181e909b60a140f081dd1a9e30c4545837b107a18c411680f913d907a626d8755092506e619982050112072c02e81490326289469c8c891a0628a429a879f113237645478e210cae0a0c68d82730a62180c30285a509b630c41bd8a8714822a9c22189e303d206e416b80f913bd070644c808901fe063c67d8cf9144e28945148a2f0c0e180c30285a90b4a169c7118c891a7230c46f085312116070441688731b7a2ad4170c8ed12da25f20e0ce270b3a1f644ef81c11a8d081619981d700e201f40e5805d0a6a05241028edd0f22100c1708b43145e29a464b819105060a142b580ed09a2113c2398c2285c3075c10287910396017419982e1010e1dac3e38711098e342c49e88f711e61efc4bc440380ba2f7c65642e18396271410281cb22fd09ce0a483e501da0f6c68c8190840b081419981d7010e0aca102c33303ae01c4043807d039614d40a4822d080606445128d03191234e41028283050a08cc6028a7904e6226432b83dd0b4e11f4189427383960174199840303ae021c3bb8e43139642ac47a84c71c3d08163bf879f1c85075e0e5805d066614d40a481d7045a100c0c98a27144a28a452e8d031912358c32f8273088210fc11a819904fa1e743cf82051a7613cc15f42058d3208d402e81dd1a9e1dcc6c88ae705c233a4102826509e625ca170c57d1862308444790de84e7052429a81d7039601741998193144a340c32f8a291ac6100c35582e11c5a39543ce827304fa07740ef8aab1a9f2ba46a742738efe1a64637827300ba1ddc12a89cb220a085a72ac28503be07844c78aaa9c5b072c0eb840305c21aac0a4853500ba0ccc0c98a251a0632845698a291ac632245138b03045a38b472a8283050a11cc12d8563057d39563bf8e438d3201743bb89cb239138b629a865f1556351c65b8afd148a29dc5448e2d0f3a263a716c5350cbe0a0c14282331c5a0f745db888f112a18443ec8e3f8afa21cc3184e2d809a0c4c0f486ef13e90b860a4853503ae072c1998193144a340c32f8c890f3e22646ec828307ba0b8423e8e2c8d57052429a81d703960ccc0c98a251a06197c21e86ab0f3e22646ec8e2d05c20a0a355c5350396075c20181490326328456989d10e4a38fc6cb842d0d5538fe0e581d7080610f471686990292064c6508ad30a6a38fc355842d1142131c8838e1e9c7f3d1c4e14e2d866605240c98a251a72322468185350f3e22646ec865707ba013c2d383130b4a3f3a355c6991a2d075e0e5805d066614d40a48193144a28a46508d031912358c56986ab1a3a) (ReplayFast.packedGroup 6 0x1d746d786550cae20ec5878f4b046620a410183f711a936be44387910a4e055c0a88b0f0c9e169458b8daf0baa23545bb8b6b192e31b42b4856b1a8a11d41944daf910e1e442938cc7222a11cc6d74b0f9076183c57c8afd154e1c4c5d287e50153208c604402f910e08a43c882bb0152105405381ad055e04ec0b3876d1eea00ba054c88713b608a43c882bb164e235441287e5105e2c3c3a085a301522b3469c864f0c02189431f40a98152149c89587d9220e0aba895c83510ba1cac609840f1c992c9e44387910a4e2ddc5b58b75192e31b463d85690ad635144c587c7089e127459349db93b60aba87cc5b921f13fee3c88527110e399c4698b7716d6325c63685690ad635144c5844f08ea2c9e376874909a644aa4edc2bb164e276c3b6869093b708a415d8b2702de1e442938ffb13b621e48ad876d22ad456e41788d716ee2dd464b8c7b220e40528abc0a9079e455a882c0a9220a0f3c5ff91578d061a142da87bc9ff70aec59382290a4e131c0538c0d0eda25a2593c88713b525a620a80e71eba049c18c850306b63fec2b442298576222415789db057625a4157822911121e443b7876d164e3f0c0ad81271eea2cfa593c2af057625a4114876d014e2c9c8a191538842049c0d6914999aa3d328a1c8890ede1d743b487910a4e3e3c42f8acd15a62b546368c8318f626344c588d50f8e200c48687131ea544de21081ac845322244ed87910a4e1da43ae876d0d461a440ad8f750cae3aec32a85a70b52364441d8a771e7a347c114831293b71e442938e6711a62ddc5b58c9718da15a42b5898d13161bb423a87490ed2276a895c6cd155944563c88527174a399c3e38cc70fca2d0c59b8a69192e31b41408569131a262c26f844f08ea200c41c8d92a20f41bc2b5917109e6441a882cb0f136216dc2c587e0a1bf0c1c1818912a1af13d42809106964f2c3c2dc85b51eba2e424b4c8890576149c86b8969164e437646988d51aa2216c86e496991121e44293896911a6235486f8bad12cb25944c5496991122ddc5b58c9718da41bc4b4898aa1af22243c882bb0a4e435c8828b7716d6325c636906f0ad6262c22784d3220f12746a3510591121e4429388d311aa209486f8b43175a1f1c4c6898b0d9a1d24376883921e324347a950df9402325c837856b089e127419a8d47099e0f5a86bc8890f220aec2938b2711a6235482690df104a1f943ec885d107620e409386a313162c3c5d485a31ad6193c2da8b90964f2c9c444879116d62dd46368c7b13161f1c86b898d0d9a1bb439150df91aa3cec7b890dd904a1f6286bcfe30d9a1d2438986c48b8f171c4c5490d8882243486e4dd59baa24da860c84906d6183a854c7671b21427e24c840707fe247442888bca0fb21b443581270785414e436886b1d0d413641788d4a04b056c32a4fe3905e2e927efc717162d3f3e3db904a9f8326cc81f4339867211447f14fbd882e39827c9c4c320c93e2630288910ca935ce4da89791ae61b24045903e86df2ac41b78cbe9f0708d45564f6f9e7a32da661c0871d72330c2f34f6d893e32da796c08b0ad62b443258c6f1ac6086c37c85e69e0b0e0408d83bc9df31c7c6334eef905e413276acaf515253aee44585a50f0e195a649c3030942324c2b84a5f9116297a747c0eb075d319e46b8c670f8d3a2e4aa853d13513a264d989328c9720bc045871f15a22b4c56a8c6f14fa358c6418c7b04360d1c1a285e711aa235c3e3804d0fde20dc3258ce09ccf34bc3e34e5998b624f449d85fd1d06246448a8be300ce0cb272ac20b0509390e64188d49c5b1a3431e4dbd90322f8a6bccc7511a9353e46a8d3b98ea15aa68eccf701ee32ea67bc191032a00fc86b4ccd94d228bc0a1819300820a12628c88111a92b163a48b16956b1d244c44aa9839a262a355cedd0d551d363a6909f04fd183665d860d0de12906460893893db104c02f800f01a60f0a4efc2e905da39fc4ef49eb8322065403c907e93bf22cc69549dd86fa270e54687d8806700cc31e498f8012003409949739392104c29f496d927a440c49d47398e5a1ce2481c8790801225676e89c29127240c0ca488d81f201ec0c746ab938625ca199c88711a5089e6e988d28383070411383328807235c3958f7107cb20946044333935a1dac4e442d78c621b4c2c2422790de03fc29382d709fa13c428289c7044e15ac24e8cb71a8e0ccc46b8b77145e0644898907e86672094415833d0fb206546e9872a85af149c43780ff0ad241ac5678ad31c46320c1d9833b17a107068cc81bd115a0b5c76e869903810b5e16b81bd115a44ac27880ff011241aa0dfc40306660f940df85118eee0ae20dfc0ff07ca06f41998973029602240c78a2f144e388c1708a251a721aac604896d08361e7c0df82d3180a181c8048e20837f03fc0a58089031e28bc5138e2305c2106c804868f150e1bc45628c0901fe052c044818f144a34e45138e2314521674710860706fa30141d5875508b206fc28846ab8f3e22343028e2085c320b42be82d510e62ad417083b287cb0ccc355814b01fe06445128d031bb6289c71183330a4e1e7c0de88930faa0b54439915707660f9427e850306fa2a1c15981df0885224e0a580ff032228946818ddb1a721e7c4b6889510f2388432b86050df2366a201c3330f3e052c07f81bd1126)) (q (ReplayFast.packedGroup 6 0x358c64188cf0b5e21946048ae9053217942bc864285330a642d986f30dee263214cc05100960f72149c06305810a462928c588403049c02a8819013e1a44035808b08420d7c0d682eb1e99018e02a88b50ffe21e404f869100ba1c7c46a8ba516de1e0c3c48d630ed236445738bcd0af2018c093864280c7017443c809f11aa1c7c02a88b5174a1e4445c80650551015643c809f0d22017402a83f702da349476d900305461c7c031829302423d7409381a304021ebc3b791a1052222cc3f08dcb05fe1494309806706ca34a424d877f198d0a463ee829106320f0403483ff0cee0e5414c4293a006027c1fb82a300aa349476d805d10f21a4469382930f5f1c7c41784a9011623545bb8a51192e0874130918880c7400c04f83f705461c7c76d805d10f2076c031882f0952022c77b88d480c701541fb80631a4e400c6928edb00ba21e434882938842303403288d310da0a445f587e085230174111c7dd117e45c2032c50316ee325c36e8f550ede45c2031c3f705220a4c8018d2500ba05b434881211eba068c100806500c607cc0fa876f08961ebc36487e111fe45c445f822307fd400e1fb82aa9db70fdc1544cb187ba0f6c183900287ef0fdc16083f70576015443c809f00ba1c7c658842b228604847ae8127024a1dbc4e491a109861e445d28be906c63a0c18e8edaa287015434881ad0cea18fa658c3f70576027c38f805d10f220bc5d287911eaa45c44edc76f05690fde65883f7013e017402a88790d22276c60688bb232620bc486871f1749276e65883f700ba1a448cd852319620fdc02e88791eaa45c44ed88d516ee325c2b491630ad6141415784a905da108450649db9eaa015443c809f00ba20bc4ed88d316ee325c2b4856b0a0a126c176842106c9276e348805d10da10844ed43f7813e017443c8127024a471c5698ad5190631ec46a88d3105e21b41fb914323410fde04f919322ee0fda8e3c5031f1e15a429388ba996342044eb8cb110f201748e3812710da228689a88a0a38f32c402a8691238e47248e6c16f081e06b28e4c05d0d22466a8e3ccb100aa21e404f869100ba21b44508ad31906233c4178c0d23372fac45f49db835a276c7a64cb18f5a1a445784b339b563022578c9d9011f26ec3e84055a39e2bc434891c9012201548cd808f1666027c02e882f00b600f40358879196247443d787e10fc647348ea85230ad62b345688ad3191231bc53e8c83119e067c035809f00ba20bc1a382cf10f2471c291882f13ae3eac713885f029e42428eac8791176149c2b58acd15a22b4c6368c6f14fa320c4c6898b0ae20d1446788111072474e18a89f10fb1474634891d08ef3017429385030ad62b3c5668ad115a6388c6368a7d19063f744c6898b068a233c408883910da2ac43a48b290ef132c63488cb123a319c40cf863e99634724047809f0e2e1c743888af10d22024402a919b16660174417805b00d621e43d791d30fc21f8c16085270ad62b345688c6d14fa26344c58345102232c48404af1a39202448cd808f1666027c02e882f00d6473c5788711034e0b048e9819f23a1474e4dd8c3ea3a321e402e85270ad62b445698a7d19060d1c46782cf210221b450651cfa3360aaa578c6912392016c02a877f0f5e02448cd808f1666027c02e882f00d621e48e681a7033e275c578850323123a4e5698c83119e21b48404af18fc21f8c02e882f1d2622ec3cb879d0a4e15ac5688c6f14fa08747d38fab068e06d45784e93941a148c1678e930ad512b61a28347060e116c01084aca39b466c1604b3389520b023d0cb330f41466e04f805d23920244417808f007a003403588790e3e47348e7878b0f221e148c98f55209a1f8c5bb8b6f1506358c6b4919b0da6364454b8ae70b0e16cc01283070685473e8e4808f00ba027c43c871f1fc602428e6c05d013e21e48e482a9011e1c7c048882f007a003403584a9174a23547968b7716de29446b1821b043a35a48cd86f904f211e436b87451b6147267ae869117cd471e0d38a0ca34345c47aa519da3aa22ca8c1c05500b634a28b8c8f31699459e57a8b74a2c7148c62c515b9906234a04fc69122b6459c04f4ef784363bb65288b768db3211c4a8409fa2b61a4404f8f4d22c61b6477b8eaa813f027c7765163a2c61b228b7c1ad058e10aa767c8251d9d458e348915b1a521bfc5e79162a2cf16e48b1cf5d0c7d456e30a89fb079d455e4d78934a25726bc6778aa2a22b08cc1324c9583ba3252882cb171ed5435e8e786c89b5f15ac86b8568964f26cc2088937161f25545d84abb92c226a24edcf550cea166431e490d855e08a63b682288acb0a0411b894e845308a4017816f13b60aec34883f7220a1e44293882f0d2205bc486840f024e18fc2b281ac921b1d743b4850310be21a42b48ad315aa320c63d88d50f8e22043898b1287ef1a442638415014e30347798f5c805f276c3c882bb0a4e221c486802f055e1db43518b0f07ee2c4469c8d6b192e2cdc5d485690ad640546a2844f08ea2aec255490d93b62434092886f024524364ed88870f220aec29387690eba1dbc3b681270a06217c2b48acd15a62b5469c8c6d190631ec1fb8d45131623543e38b270dda24344128f52964f08a426384151de62c9c017916f0d452c9e088876d1eb92c3e4438b2720990fde44387910ed2) (ReplayFast.packedGroup 6 0x69e47f88f90ff90196032834f035501961a780630d2201942e28f5d035a069c7164065869e1a4403181d513ae0af42cb87e10ce201940d681211eba019c2e1835f11fe1b22338c66b0c75165e02a809f0d221f7430986850f4e172c716800900b6019c6e58126869f075403185970ce20d3a2cbc06300aa027c348800d0c2a029c34190ab0f4e1f343e486df185e172a1a7c69100aa0af41558baf12c61f2c343863721561e9c0d68597069e003c034848903f119c60318055013e1a443ee87df0c261a1434190ab0f4e165c2e5805b00ce19dc6e581a30c7d075602e887100c60aac29386911236265c33b89d70a0615a45668c6d12b61f7402a81d5181a06b44448a09014e19c434341d593ae0af402a869102423d740d1836306ca019c3fc87fb05e21a1c0ea90ab0f921b924cbc063033e2ebc032861521561f343e48e2d0dbe24f24adc91b00c60aac438852700ba275c34886770a0615a45668c6d12b62bfc4cb8c0d1112282257fc0550d22029c34286871c52003a504c77f0f9a1f2457f49978d2219dc15e82ab00aa3d740d1899706c61f8403386130f95265e2e2836506421a1c03482ff0f4e11140fc495b80ba21c403182ab0a4e1a4448d867713ae140c2b48ad319062b34644809f0022048460681ad1112256c4cb830117c5265e02e83dd07ae05540a7836d180a02a4467886917d625a660487ff0fc102a641480a892b700e40d5491b80c60aac438852700ba275c09d8f4d02de066c0ce888906ca0bac7c78acd191241ea438c06310e23d340cb819d12361eb403283650072248e34886429237018c1558871032e05a47a682bd0d22246c491492f903e0d7a491c63f0cde311c664491b891207da438c0630f5a029c4eb8065057a01543488edf0d0a184c4b1887102423d740d185c500ce170c3f086c906c60d7c47fc45f0ff207544ec86e490e31a4403187ad00ca06b405380550d0a184c76f867192c606aa053c0550d22058c7eb406580aa1a440cd8fd7175d018e04f8691014e1c7c03181270842019404f80550d2201ac0cd8baf0c2a1a14341877f0b461f1c59e863d15e615e42f041a78c2a2eba031c0a700c6015434881a7058e05b43b78b4d136623dc47a902b19c9069e0d3805d014e018c04f80551a4a148c438867111ae2ddc64b85690a0a23fa338c52300ba1c7c33887c70f161e1447f85050ece37a46c88ad31e7a320c79d48ffa2e22d3447b88f50d9222e64d98f3f12a625543f0844b0b82248a438c09f00c6029c0d38d250a4621c4092805d00aa1a44436864316a62fac4b186871e9a165c2cc86c90fc2248c7b4487180ba1c7c3bf87b30f8e1b243388ef910da0fde47a8b4c834f029c0318691034e0b1c0928c0d16a62eba0d3c41500aa1a447ca87b90aae18545ae8baf1eba3032053c06300ba015404f8691014e0a8c15781a7052e30340b784151eba3d6c18c8515187632ac25d8ded186a265c4b4886d08210a5e7c78ad315aa320c63d90b504973cec3b4875d1b222c5c79e88d511ae21a47b541a7814e1a448a94065a29219da031c05d0526015404f869100ba018c0d386850d0e18545d7867700ca303420a8cab00ce3d72032c88900ca1e443c187891a4a140c36e8ad319061cac46a87690ce9069e04f871f00ba05b47a6816f03360674876879100ca3ecc6634063813e1c7c02e877f0f8e2d0c59b8a69140231b4031813b02da3d340b790ed04060a140088889174a262c73383dd07b620e4065891a80c71dfc04f871f00aa1a4402e80630cee019460684151eba0c642038125058e0a5a032c71f0f8e222429286711749018e04f877f0f8e2cf457980550d2201ac0cf8baf0c2a1a0c2d185e10af218f202ac09f0d22017443c80550ffe1f6c45c88b51032205440b8063105220bc12583f710e2029c0d38baf0e3e1a043bf87c716862cdc64b8c6d00ca22fc2928e670ad215ac4c58839089e134c24f8d92917f130c154835d05d23b9449c893b1392241436387bc80cb0fdc3488055102e027c02e8063105e21c45d786810496205440c88b500ca157477282a890e30fdc04f805d00c620bc02a88190d2219dc032842b1c9d0196125809f00ba015445a806311720a4c38f85250ce21f1c3c887830f12349403287691e7619d679e8d908ce32d0c59e8c971906365c2b4856b1e7613c424f8f6e8bcb231c604455d8856130c70089388727231c3e3424b93ae0aac16085e5013e0174031882f00aa205c40a8819116a22e43ed87df0d220fdc4ec895b0ce21f343408baf049619d433b83930aba24e46de8467120915762598bf70aba13ba33bc127226d19d65d782bd05561b1c33a8939096607e40348f5d141119d649786df03560d8a338c055102a1a443e889330ce242ac36f863a8bcb015440a8691138e27643e88b7312650fde04f805d00c620bc02a88190d223d3433a81970336067431e829980720d7a031c063057a015445a806300ba0a4e48682a285231e445d2406380aa22d40318879013e01744eb871f10e22e92100c86d0a0a31dc467406380aa22d445c887900ba018c10082930a4a140c74985688403018c02a88b511721ffc43c809f00ba080438b908105820a445698c83119e16bc4328b3284030804093806300aa22d445c87ff10f2027c348805d058214948408291159a2b445698c8918da))) (q (q (ReplayFast.packedGroup 6 0x3d3403b806300aa027c348805d0552029c151808b0135029e03b8597013d019604f805d00ee018c02a869100ca05b47ed82a30e3e0aa404dc82f09523cb404d80a708fe1f1c2d18b431b7229445418c97043a086c1a2918908b21be40268d8c814f12a43bf86870b46179c57b8a511506325c10e821b068a462422c86f5099a2f1204dc4a90a4a145c3dc86870b4612342f38af714a22a0c64b821d04360d148c484590dea2f12032c09f00ba01dc031882f014e0b6404d83cb092607c404580651e5a11fc6338ba50a46202c42d88651e8107c60f882ae8b2b1d9c58b4493813601dc04f871f09260aba1e5c09b00ee1dbc053914d00c507c6249809b814e027c02a807700ba018c16c81f10796026c032c0770f161dfc02e8063013e20bc02a8691011612a4325856b00ca09e4343821b0b463fbc52743cb813e015403b80a700ba018c16c81f1105e319c5d287c7106e2d0c59e8a5115062bcc04d808b095212342f4821b068a1fb437c81dd19c1026e02e809f00c601dc05382d90136002c02a869113660fdc0ce82af0d921ecc48b8f3f134e254c4aa8397052e190c01c83c483e31c4438f89b307ee45c40ce86c90f66245c79f8d4d134e254c4aa85590fc207c418fc5c10e1d0b66293879105b2331c38f890c85b312a44864299833a33ba149c5c11041067647b8b4c814f029c15d40b58f2222247f140a7813e01dc88f809b00120174031882f0d22029c1a7829902de2f9c0d640a7814e026c00580550d2233243d9892317d6258c343819d1c8d029e4ed807681370b6403b876f05263d3404f805d00ee018c41780550d22026c57f855d1392029c18f82bb0e3e02d414c834f00b6016420385391cfe1a0c47b86131b1d029e14982a8813745c41498f4d00ee018c04f869100ba026c18f82a88137248c2bc869100ee027c02e80a70efe026c0068be68137003c04d871f1ad235943e3431f835a0a6415d42939e9a0154348831f001a0a4c1e544938ede01da149c05d00ee0b6404f877f09261f1c3b7871f052615763d987311699124e02e807705b2018c04f882f0d222d0c59e8c9719062bcc46b88d5106e18fc30986430af2124c36486df0b2a1f843ff855d1fb617a42cbc71f0545157602e87bd23622d32249c6c70f6a1ecc2cf852711021f8c88387d8863f1a4418f448d8e3e022c23fcdf90f8d0b6634882d9063f2d4c00742d98d220ad469282af013e0174031882f00ee1c7c2548f2d0a4601547a685150a4e022c00682d908120c7c1e5caff0d0e1f741e5431f8f661b2432e8e8d0c850b661808067068a1a1c6b78a8085331c7c417834f083212a42938f2c814f3d3402a8691014e0a6203bc07713ad0a66007805b0d0d01de15e90810ec64204160850700c646245698c83013e124c15584a901162b4463781b514fa2b346368acf18d20c7c03b829905b106d638e81b504390b6602e809f00c620bc2d78527011612a41a28055162e12343bf82d9131a11fc4088f5285b312a41a28301068e22244408c0910ca0b6416a87f1081e25c42038dbf0f560dfc236855a891b015434880a70d0a123434344938d22015403b82990f5a3b7c0538685091b184c1e5c9630c850c863d68af0863f0aac16090810a0e018c04f82bd03cb12a404591890e2e07846384077a1020b04283805d0532027c031882f0d2204ec0b68f4d02de01948b18011159e2b345698e2318d2340c6448c83063e0c84444888507961b0c03b81e502c7058c86d41e5846a08cc12c89ef180a1f644328fdd091901de03b830503ca16ac029448d972e2a2c4a8849312e223bc55543cb80ba05bc3488063013e20bc14c9081058204ec0b68f4d00ca458c5668c8915a6320c19088891a0600443b187750f420a14141823311d60af2190c05d063e233c1ee8865060e332460486e71b550c7e43f885b119d0a6602e805500c6027c41780e7024e04847a682c10a060af40d1808b053212a41558691022a27644e38c3f0fa21dfc85591890d9623d45688a7d068a0c0418f88890ef10c7e73b8bc91b7d0a66254886d23122b3c5688ad31c4629f464183b1068a233c1b38301079636fa0b1c6f50505018e031829902c60b0214cc063056905a624684951a99058e190809f00c6058c15d871f0552017421580550d22130c0b4836506c60c042ae829922de04ec7a682f305de1f8418f881d0896165c49a893b0db624147458791111214d46f287c68b2f26bc4e48791111221b473342998552015434881211eba065c74180670d0e165c14c89388b2f09343b78b4c8abb1a4460683191eb905a603184c302c610ac02a86910c2605a47ae81971fa61a0a0b4c61300c6027c0b182bb05520174215869122de30347a681690aba00e431e455d8fbe130c38f8be906b60cb42468b63069f2224148432180c6058c21586910cee3d341758e7482c7018c2158055013e1a445d7809102c6185405386830e0e0aa42e587db103e206c261832106ba22fc17489af1dc10c8621584c30aba380414ccee522ad075653881ab85ca0eb20d3c1dd043501960b6852302dd018e348805d00c60aac438852703aa126c032813b1e9a05bc0cb819b033a22242b58acd19120f7418082990c8501960ea806313ae0af402a8691069e01943e586870c2618548558baf0cee06ac0d681211eba069c3f083211b95) (ReplayFast.packedGroup 6 0xcdc2b58d61198e2b4456980ed0f121e0c6378ca1043a086c6eb83608167380c0598422918b307c04386948feb1c4415081a5053e00a41528331810a2e2a152c14d094a37240c984591c35099e637821c834b0cc41598331005206941528427094608a402e80fd09fe15b45698ca11c16099c153808922310cc601481a5054a109c39c84a3045223141988b5f0ad6140428a8525136a2c9c47a88f3176a43cc6a6433184520694198808900520a9421384a3118a01745698ca11a1e065219bc7b920560cda30ec5150a4a1ee419bc9b518fe3532198c2290052069430e814d066e2b4c1988cf2866f00a40d282a5084e1ce42518b5f0ad6140428a8525136a470c49d8bb51d3e2ec2198c229034a01bc03d80290c3a05341528427087e01745678acd15a62b546448d39194231ec0c8888d01da2c944f18a871b1a3e2419887c70a4a1d943b58d730dce1c8a198c05d176e0cc419b876b0c5e18b46ee897d11da1fd26c6c05d045200a40d2861d029a22343c387810eca3642462c05d0292148c3e58acd15a6340c6509119226202248b5878f0c390a9646282a51dba0afa462c22900521b8c4624d69a38626641e648c5834a08a402e88c51c5e30540448d69056523161148029037a0a9a40ac8991a89069621188e3183621e401481a5084608a40de82a50a4a131c02e88c5127620544ad82ed0c4205346c68363015a1ad41534d8d920e0c041ee8a9d054e35d65d48d4492b70d741b284951c092316014842304521b8c39f41a5898e108c114805d1c5e238c6ef8c7f05da0d7409c8e070d6a1cfa014cc4f118a06944ad88e31e3e1ac460a8c4f19660bb46c6802917ee32d61bf83be805332cc1768c4f196a0d941ae81ff005235d26c6cc4f1e3e1ac465982ed1b1a1c94455879f10f2052c39f82bf098e2fec65a893b01ce241c87b818c9b1b01ac51c8fb492b7256c6934d4b99fa112a4adc8c500ba32cc150895b0eee23ca0d2c8c5189e01740d28ed71e3e30546938879196622ac3f18d4b055a01740448d6905411afe35f871d1adf07ac10d4d69894613fc69f4d4b8112052c69d82bf0572129c07e818d14f628a463781b49a77128c51a48c5989e23144718cb30ff245fc4be48c5989e370c6278a0d1c7a2fba09cc4c7015a0d9209bc137001604e2461c8c50fbe230a0b6c16d0f5927de27e89f6981f1a2c607432393660c8a3d0c4490f41349e62788e29a3f20bc796488d911a45a2501c68d1405342629c902899af26cc66b4ce19366447266cc5091eb11d563318e348107020c3aa46618a461982655c4c320892e3e3468b8e98e3103c8ae43fb88260fea3e1c9c70f850ee634f9010876f0edc1dc4c47a21a1eb25c6c69f1ef518d631a8b8c964325545904bd3936e3e4a085c9b302151c063808bd2986b10348704c2f93923d0a615c999209502ce0598c4e97d322248934be7810a40125e4c78d21392dce0a68cd896c314148534b5d80d63dca339c68d0ce52d4e1168de286731fac19c4b2b936e3a2a06cc0d900b92c662168ff495ff22ec6a54af1917636e24cbc40d1f0d256e5b0805c849f3b7459540e181c2093a276c4ed12bd24de276824e924715f441685e8834b3c7c35890bf034a126c3bc8f1f0d62103c47188ab0f1a08a4357871f01160ad462a87c71686294410e81af0246103c732826d049e34920d2c40f11c632cc78f8923126a1fe420781a51419248e3bc86b1045201743b689070d6222ac3c688790d5e1c7c15a87c7166e31b46a28bfb1a4924861c08d829237235c46a886b111601522cbc8890b2d23fe4d9911091df42f42b548cf8c0a18c23d0cd571856360a114c2bd0f4208a415e48bf90d6234a438c95518511e9e69d88d684533e943d382af04520a8a40fd043135508a65d882291989206e42e8f388f97148c2b547b58de22e523d3c2af05460af43d382290f6a1dbc4d947b5857a0abc3b787b48f9320943dec88311a91ed615782a30f4e0af411491108f4f0af43d0d0bf055d1de6214869d1a2d1c1e291815b05091b6e2d289128d2344d42b446718d62345a32ecd1f11aa31d42e1c56b0ad2113c23884f3156d170617489208b57203c37b8b128b2f21e44438ef51b7d124e46a8b6b18da38744c54483938a104222fc7910797222484a81cd11a50c7e22f87fc85773d544d98d4d1a122fe2149c57d0af644120f8c76d00a905a64aa89aa824304844d98b4d11ee23cc47a8f55136a353425b89a719de40ac4a989550ab21f8436481690525068e7aa8d4d096e269c4a989550ab21f84364848f063d04864d9805510de1dfc3d986c911ea048474487111786319c7868eee824326cc4cd8410813f01cc0aa81dd060a27ca04dc2d1163101de6a387470d89019629784a103be0c0c241406393663a2c5e0893680ab017404f8063105e01dc0328f5d024e049401e809b0346447c02a877f0576319c3bf87c716862cf4579808b15060174434885f10da20bc2f481210dce33841a182d31fd9048636487bd07ed015604f80770136068c0328063024e04847a680550d222bfc34385a3223e017441782bb0116179c6b18b6f00ba20bc24688d70f2221b48b841a380ee0194092809b00c6017409381211e9a3d7404f80550d220b6414b816d0d0e019c0d18caa82db1ecc364876f07ed029e254918903ca192a04dc0650242)) (q (ReplayFast.packedGroup 6 0xcce4368681066538a64d790648d032ddc517819503261d6c07b8e288ccf33f418d841302ea1a0433387e1116618643418fe38ed61a2a333c17511f61fdc2258e7f0bea0e2c3338d829ae73f4c3b7886d0e3e1c4449c893d135e0934460870b1ae61a060ba876b0d0118e63ee86389ae7221c4698b77145e418c0c94639916605d430c868888cb3f4c388871f02ca13a47e8841310da0d941b1831b19fa0c646b98939127a26bc46086c70e1617f42fd87fb00720bfc2d084650d1618e43c6876f110e09b4469829f04622ddc0a58a2f14d2064c104827e9ae73a0c23387f90072112c73f89050fc217ec363838d0b9a22cc6b98d829fa3104c0558f7306ca0d8c18d8cfd06323f8c74184670ff200e44828fd10bf53f8e49c893d135e2304363870b0bfa17ec89f86a289d313a487a81649fb736f407580f71e6f3d4465d806d0325378e7a883da9b7b06540c880791ea12f6648287e10dbe36f2274c71f02ca2f647e9859b0e2226bc49d8915127a13a433e86df0fc21dbc3b58dbd8d162d3c30985b91b791aa638d87150d512f667e9886d0e361c54445876f11a60ad4354c75b16ee364451783908b37072c4ed44e99fa621b4483845f1c650e467528f350b3603ac5ec41658e3e3f4c38d87150e2227246bf897312763cdc21580df039638ca06fc9731e6e10ac4e4893b120e35fc5b88541053e03ec396876d1bc61aa406f89c91afe24ec5b885090f7e150434581650896247c7a140df89d2037c1c846a98d161b242da86a922f61a820b2c16512fe435a396c9c90e59378e7058dd116ea28946368d39111605343c68de311aa2614469865710d2201474f4fd796e215042bb4fd58d2a2eea7e9c05d1dba1db414f4fbb9276245c6bf86c89dcb3bdc1a38ee506893ed6038910e9f6701743bb805d0ed60a826efc42305da377a7d2cf9318113e5608280f318093e4e38d8715162d3e46269898a865b125440e832c8bf342b42db85f89f0f02ac7bdc2ed06c93dce02a82b50eda0b02762c82510561f626bac4a90e2a1c6c6c88b1717fa2ddc5288c970ad615b428e85171556116422b8215067e01343e58db097fb234c46a881b10ce20943784b3f9ad62cfa533c78f02b614d4533871517fa3c1a533c15b0f1e222c29a8a6707b63cb454783dd1eb235d4415834f11aa1c6c5bb8a691d8a0a0a7acc71f1fc53cb641e884911a6195455ecabd16e935d618385351116056c5598d9b16fe469486f8d6b1ae93b163a58cce94cf1e3c54f8a9d157a299c63d8ba90caa0a0c7e5898b1bda137c76244a1980e3bdc79684a11a8d301e2948c069e5b0d1c1a282d505a60c0c7138f098a52351a77bc4a71e113bd630187950ca93b9616a8eea9dbf2544746ce8d06f93b6e57e8b9684bf1e6c12f4e9f908a1d4c58943df803e27ba028c9f1151a3a4c1ef805106253a4e067837a9d1b2a345cc4e8ba2e626322c1c78f174905b659e8c83045a2d0c5178191027a050c0ca807b13de437443c808900d604ec5a9868b079e1a0c34285b91d16160c0b64e8b8d162e0431f472d9c6624ea262c36d10fe0f6a15fc5b70bf90ac615f82b10ede27242628bef12fa32f46c488f5185e1cb43df4e898322065403d907e9b8716d42dc8b811721160e3c8822d1ee21cac71a868f156230243788a8715b6370c09e8e7700f60b4c0ca8ea7144e28947118d030eda1d743b48d910e261bbc2c1802704aa098414083ab0a5a0df26e1ce351ee21cac3478a870de21e441168191144e28946508e231a062cf46fa875d0ed23644377828504fe14b4299823304b60df46e18cb69cef050c09e8c049c9f21b43b38ff70eb62c5c4f78d91080601bc6e98f349c6b209462846818d161a0239ec37f0e7933765538cdc9c5b04ec8e5840681b7101c06d84009c53051c6014e1d980a02a270dc7191b21286e00389ef180a286c3ec8f6b11060572703d1670bcd38163798d909bf303a47dd4ded8f061d4c4c54de5908a253a6f1c78d029a382c6eecf911449371e7058ca31f951e860a6818e825b0dfc3d04037825a00dc1de48758dd61e6432b453b8a76222444589b712aa1ee443a4dc385a20eaa23dc47b122536f670b863c9b73180c3038c029b1b284c6e9904c9ae717fc33285fa90eb21e44448aa290db21d4436805c9a1f04b41974cbd8ede25e260fc45715552ede2168e029473271c4be49038602240a462d0ab04751fd639883cc8ce3086410e804103d516761b4851707b51426479893c86c316743cd83378f2a2c5a138c509094615b47ea809a834b107465e402984e200a42148670805309c43bc81a50052448419b836104e21b8e2148cbc86c3148c3c784a522c90cde13890bf1a4909c602e82710eda0cdc0d2827100ba03f451c82ad094a13fc64e433784e2017401481bd06c2109c3bb8e4684e30cdc13882b906c306941388a39005212946e386610e4909c60148149034a09c48bf84a50a4619843e584231cc20cc48438cc6866f0694014843d053e1294150833722fe0d842b585150a4a18744da86e3054a1c7c8e18bb51f9e3532371c08508464164499436180ba2b445698ad518de328463d83310f8e1b8c3ac8423010a086c0c9821d0dea051409f836086632b4c650871f016605341988192866f0a8402e876b0fea02cc0d288c50e220a8414f84a5005210f4226805d0c3a) (ReplayFast.packedGroup 6 0x31b43ff85311ea626121c3d03f1ffd0e164e4806702ca2f044aa8cbc857f019c261811502ca2f0425c8fd30e3e0a243b789af19de25545a6892913560b147e7425190823e9208ac1650ede019c5e0871f0e22045421281f70d46049c1e18387070a27ec60941f78eda059208ac067022a07da05bcaa3016e1eea0fbcbc112aa3aba08ac0671fa627240b28bc10e3e1c443b686a303ee21a442f825112f23d7408a89570126304a128c067139205945e0871f0eba25e45ed8f9312ae25a20fbcf731fa6221c03384c305521e3c0b28bc109961c6c38a88d316da2ddc5b58e2314d231b47b3875d1f2636440fb80ef020209644758cbb02ae09fa0fbcb970136351c88b81df13160a044a7825b108e0ec20b2c0670aea0a7c15a81651fa6019c261871f0e361c54388808503960afc29984b91cfe12bc5e0897d12f224a447a88f312ae13ac45986c90fc216d44108573064a360c0fb81750e1e003c128917a8a671e44443814b032628946e889791a7231b45ba893f1eee38d44c589850e8e14cc7a942bf80ce3f4c0e58bc10ed60afc1bf840d1d0d0afe03384c3010a3f4c38a886d057e06546e88b750eb63e4c20142bf81d603dc727416580ce12bc7b4806709860ad40428fd30ae612e46778bc109361c7c38883e50e5a1dac15f868b1176199c0c9813b1c5a360c1c5838d09d632bc4d485cf02c9199e7e9806709860f9415f88bb0e3e1dac345886d097233bc5e084af0e2237445ba875b1ee2235c7c98825181220d43ed838b09d6304c4d48f3f2256173c0b286670cf239ea3edc8bb0d162b746c1805f02ea0cac2e78c128e5b0dfc829870b10f2472c274470b86fe28146c1805f060204ec0948193077a400451443e594b637445ba83e48dcb03fc4378892886b3e4c555419b8c9e195c064860e822f030c307406780ce3f4c38f87110336045c21a89c90e5a0a7c14482a88b371a2c2f6864288bf00ac3724435a1ea045e38f87110b36045c4d7893b122e10d43b7876b0e1510d608b89af086a151c2cd80671fa6066c22f82bf90da02140a581931ba21d6c5ba8f931ee2234c0e0c88310fa302208bcfd30b36066c43680670e2a045c3b7888711a62ddc5178ff71bf60ad208bc1170b3610d40cd80671fa61c7c3888f7303820afc3b7868b0e1616d42fe85f520ea09bc2c588b31be61f82385c6670b721c2670b85f08ccf1a2c75641179fa6166c0cd886d086a019c38f8711127624f44ed80850ede14fc3b5868b022e111447d88b3057e23043f087090e16385215fc71f0ed61a2c3888667057d045e345895b022e24143638b4f0b6e230208bc7db0fee045c460495b923a247c8c78bd88b371c7c38889c916e235fc28487bf1d5d117e20c8576886b066c0338fd30e22166c4e48b7108be072c21a8ee088bf1c44033819b0b36272449d89071fa61c7c38d87150d5222243c8853508be42544378869175a01545348a0102b6299c32f8cb11b211aa64e48fba8b373f4c4ed86a907c9066e7e9819b12b626bc4e4859b21e9256e7e9819b0e3e1c4458a8b630396256c14f4bcf9a022dda5b1cfd300ce066c388893b0e3e2c545b1829f0ede1cb23bdc8250ef51cb66bf872c96c7296c6e88b75136a0f966a8875b1f263dac46988d510b60f9258ac2b512b71dbc5b88d7f0a121efc65e419b8e221c7c4ad81b9081a1dac351812703362c360d68e4d13f5066e35181670336316a4adc95b162927b62a38b6292b7019c0428fd30e2206e438d871512b61dac4f6495ba1ea052c29f819312b637445ba8e3493db1c440dc871f0ede277e09785f092b7219442d86f11f39199e3ff80850e3e1c442e7853f10ca216c3ad8fa48b9f1f6c3ef907511661a2c2db917b0bea09bc057868700b2173a29fc887029613a679488d284df09bc798868b0be906e620689c90a7d059602c90e8822f1c2c2fa406780ce059438f87111fa60fcc08b81b912fe0e0420f84e906ba0ba473f83ff17ca0f0a274c34d186906e60dc841f06ca0d8c17582ed23820c6c18c86b90bfa17fc2e686c70b4106e620f8f8701560d8c18d83190fc23b8c73640678e221c7c0b283f3083e199c17582ed12b606e40558363103a125419688c100ce1b1c5e785fb0b421a8a0dcc1650cce0ba438883f3022e06e4274495b82ca199c17682e90e221c7c1f98117083e24ec49c89c9120a1b1c36f8681037202aa340c363227a17ea0dcc1b921e9199e388871f02ca0fcc20f8e7506ba01ac055809903ae0cb449d90f513910fce20f89af16c624ec2a38cef122a0ba44ad411782ca107c08b836505d23dcc7e9836307e6072c87a84e887e70bb417582e91cfe22cc4ef83f313d913a60b2841f0e2227242bb8fd71cfe1e440f4411782ca1c7c7b9841f1fa61c444bf811709d227241628fd689d33f4c38f81651ee625fc3b7811688cb046c31e4117822e072c14f4333865a24e208bc117083e0e040ba89df0779059638f8fd30e361c54388816510da13a42098fd108ca01ac4bf80bb0cce3804799835d127226bc16783330d023f8c0ba85f50ff622cc74e8dbe8d0305d403585ef0b6a16dc2f688c10d023fb42488a2707fe388c58646678e3e11944bf80bb0e2205942748fd11fa601ac3b7871b0e2a0c6c67e8d731c520ccc33385ef0bda1dac08c90069fdb039c07f90068d03065475c80e7200d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fda0fccb97007a0024192807913de03b418e85a10d8e1b8462581f90a4a28cc6de41f9881605ec18c88b300d2101c748848f03f10c763f182ed11e630244bd8881127e23544018985175a28bc6de840b06322f9a15fc71103ae048400480b90e3e16e404c85fb0ed614ec3ac8f930126019c24d84a5093e2aac26582bf0b421f74479903c857f002436f86e11272312c225831d092e0d8c03482bf081514ee4d98c3717de23d42d0432580120c9437887e310ce168446986e110f22224625840b02f60c647ad8e9106c636fc27184850ab50c9644088d311aa18bc4018c9d1ac206542668a25129e436205cc03d03ae1eec17d80b9064a1dac3ac89b31f2638d4604432590ba234c43d876b136502e60eb871f007a1eec2dc853b11f620d442e88d310f221ec05c87e10ed645c205cc325017123ee0eb87bb05f61dac3ac8f9317de30243ff8e351b521f8229dc1d70f760bec3ac853a8fef20941a2880d11a91f6e412888511a91eee049808503ae1c6c38a8b77145e064c0ca9131017a068665d916c81271c4438f86970126048438f81a106b3455405942fb90ce367a128c53b10ce0d620d0c71f02423b8c38881a103ae1d6412882fb00d627ec0f486c19f26019c25481d706b22ddc5418c971aea15ac1e88f6b068a1fac19f42fb84a204840eb876b0eb21c7c0338ee30e2206842548697239a0d645bb8c9705f50d6646b882b0a750bee2b587cb06b214943dc425183ae1d647c981210ed61c7c0338ee30e220684254869710ba219c604882505f647347b58d4f0a4614943dc825085f7075c3ac8f9310ba219c60481210e3e3b8c38881a100d627ec0f48067095214ec17d8ece8aeb23dc479902b057514ee0eb871b0e2a3e4c6c88f6b17f90d662b582518a2a1494108d171057507a62078e4a83433b8c34b8421015630342fe81ad0b6e46547a6412183ae04840d081e90eda04420f4c71f03421a5c3888093812638c20d0c1d7024206840f48009001a04d20d0c1d7034221bc09080e70e361c5475c86e504a208420d0c71f0e22019c0eb81210ed61a544e286670bfa36d44708359034210cc45641218a76075c033871f0e361c54388872d10de04842bc82510d2e1614254876b0ae9161605585fe8ae7127c842425190de1c7c38d87151d7203fc3728a271ba21fa47118b750eb2234c7c98c8f1b2220045ac8adb0de220cc2c288431e1504860eb872d10de14ec38d871502423ae407f86e50423289c6e88e2316062dd43ac863111a63e4c55388011082302457c87eb230d048629d872d04a2075c033871f0e361c5434b80ab04223034252849f0ae62ddc64b876b02421b7427886c08ae721bc46988890ae509460eb886f00ce1c6c38a84a90ed609442bac1210aea100c5bb8c970ada15ac27884fd0a422aaa128c86f1d7203fc3728a271ba220944158b0316ea1d64318825111a51cb60eb871f0e221cb48a887bb0e3e1c440eb80670ed61f6c3ee88f30a12467c89647db8e3e3f523ddc6950bfa45443b583598d2a36d47ea83590a111cb60eb91510e591cbe3b581d68e5b075c388871f0ed6199e2da85b7225a3f5428491852385173e0828f028a77084c03581d700ce1c7c38d87150e22173c01e85b90cce03fc04280790bfa17ec34a857910de1dac396856d0ad613c427e81d700ce1c7c3ac8f930a762aaa396cacf15a62c0c650863103221d640648c028ccf1c7c2e785b900d61c4434b85fc8b9f01ac38f871103d21a5c2e785fd0bfe45545f08fd48b9f1c7c109806b03ae019c38d871504221dac09085cf16ee325c2b6856b0a0618de2938d248b9f21bc20185758eb22c5a108c86f0d2e303410885738ed60482108c525111244d42b541e98426075c033871f0e361c54042806d00f207a427884fd0a0a1c7c0eb80ff00ce1c6c38a87591f261b146478a6f155627bc56d80bb001e1cbc108819119422b4c2b5853b8a420e165908f22842321bc06480c704222c145818a9516da0ebc5e887eb05c90846437863105ae1fcc3f483af1eae2f420f4c0ff0ada2b3c5698e23194206443ac86c513de02ec063800f076221bc39741d78e3e17c41c2871f03ae16e40f480550d161c440738e17042201ac62d85ff0d4216243aa88da8423019c28187151d6e065468a84a5093e08445138a5d04ca3d9c26b8d46870b1c4438f806703d2075c2da85b900aa1a2c1c280e71c2e140c29d806b17ca34543b7906b0a2a26cc8d083f719c914ee3458f0e8a6716e402a83cf0c2a25fc877859a83af07a4033871f0d161c4429985f503ee1a2c2fa858b04de075c33f426f80aa01747aa81cb1165075e34585fd00d60154341813b04de41d478a81d70a4615742828ca88a671c7c38884b88a6314946a744b98d1617d48bd8b4f0d423ffc69481f78c6e17c20f4c71f0e2207dc0f48384870f3ffc69441e98b12162c3458055170218dc2dc85fd17ca460c341877f1ffe3d540f488b2870b1c7c2f842bf83961a820fbc71f0d161c446e185f483eb2e042f8406780ce1dbc0b241158786343c1df406780ce272408a892912f904560b28115057e27241c282c51fa6019c5e080310a7607dc26180850e3e1c6c38a871123860e1c25c868b1b8639442c4858d0bfa1b2405781f50e1d12e63c684b8870f1dfc1c384b9829a32f43ae8193127e255c51287e11912) (q (ReplayFast.packedGroup 6 0x25fc0d045eb80ce075c0fc8f93172e0a74090809301721cb438a871b1b220e2429d8bad16ee235446988671812200c4a787c51309125e5cb88891036234c46a8867092e30222c9c06703ae048405c81f91f260e2456384eb087a11043b685128a7728bc64b81730ae613ac276c5730ad241242b644eb8652123e2058e6a87130a7438a871b03f236447c9806701261cb40eb84a9010a0e2442e887b11a62ddc3dd8a2f1506325c4468573231215ac024851b183e0cfa1c4c29d0e2a1c6c0fc8d911f261cb40eb877b071238d417d86f0853b075c04987110e3e019c39680af03f23e4c38a871b1b220a744da848e89cf30ec15d448f93663f048e187e112a60944364429d93661f7c45a8915127624cc6ae848711ee132414e831a877726cc4aa810b1266122c5fb8d8909910ed64af893918aa3e121acc32f08160bb42c98365001e01ac24a819486ab32fc66f432b888a0cac70442519eaa26cc79f40af83ae1d6409080af0cca1c7c2f786630cb616dc39782510bd60cbc3f083550e5a024c388806703ae1c6c38a8f93053a36421aac40b03420be2197c2ed20f10be6695840b189a21646df84e71a950a765ac8b9702e632846e88ad316ea0a7444488d311aa219c40d849710650a7614e849b094a127c85d810a853b26cc2b589b51c1d094639680b90242075c0fc8f9305f20a74094877b0712094429d42f983f2024c04280670e3e16dc090872f015e196c2f586650e5a02e40eb883510ba1f8436088f30ffa0be40078381059a23cc094917101ca13b44bd41f98eb2075a0d0c4471bed05ce6de80f901da3cda057c1d70ed606840b98213024207e4057840b0e3e019c39681d70e361c540e88acd15a631b4641881b070a14944448d4f11a6219c247898d13161d6440190f083a315ac3e585150a4a33820d0c7110e3e075c3968173024207e4057840b017216dc03585ff0ed61db409482230fc22134428897b078a23d417585a082e704840fc80af08161c7c2db872d03ae1c441ac81a110d605cc11187e1109a21444bd83c511ea0d5417583ba82e71cb40eb81a110d61c7c14e812106b207e4057840b0b6e05cc0e887e105da23cc1e2897b057f038c73741738e5a075c0d0886b06b204840fc80af08161c7c2da8093017205cc2da85b70cf20afc3f082ed11e645c41e2897b09d6257a15fcf431366072c46d88f512f621541e282eb20a2003a0d0c359024207e4057840b0e3e16dc2da806701261cb40eb871b0e2a0a7415f87e30fc20684469887911120cbc5128ca11a062b4c1da81d102e61dfc3dc87cb0a4639520b9c6850d921c7c03380930e2218642ff897f059605ca30cc09300ce1c7c2c882cb0d4107462da866f0cd6186474081d10d910ed643c8b7310a61dac791432f8326446409d8b7311b61ee430c8e8103a325fc175859103a200ea15fc2bf03432ddc5178193032a04fc0a280f903410afe40d88d711a622145e3429d8eda075a057c067012602e409082bf00ce1cb40fc809308720214254871f0172048438881d70e3614ec41580af065e234c5bb87bb145e29445418c970002064c0ca91890092011c07e833f042a115c14e81c6865f1c4438f809301721cb40fc8067087221e4016871f0b6a16dc05c8121078a31341c087e1001e164c8c8402d8b6e16d401685ff00721fec007832f05fa2ee43f0861902ea111449e89390d0a23044c940af8b6e16d443586c911ea0ed41e2867b116600b42ff859119ae0bf45dc8445148100b601680ae8cf72f8417c8e96876b16dc62683b50cf61f8229dc71f0b6a024c0428067095216dc396812103ae0e2446b886b0a760d1c16783c5189a1b243f088f50cf72f843fe453b9502374431781948713024c042806709522ddc3dd8a2f1506064c024834486b302e4090853b03ad07e638f85b70e2207e42ff835912fe02e409081d7071214ee3b68128892b039c1c4c3c3141a0e2481743e5870236fc1a683be86b3024c05c8121015e43bc7cb41f98e3e16dc2da872d0172024c090871103f20d643f0849500720cbc17e800f1772111430c8389127a24e419588c11eaa264c5df89951d460f9420044958e3e16dc1ac87e1017204841df8389001e00d450643598e3e2f820fcc71f0b6e07e41ac8be10fc10d66336867b0e3e17b42db872d0172024c09081d700ce1c443ee88af17fe214485681cb05d20bac00785a10dbe0d6412480e5057f0b3409441f98e3e17b42db85b50e5a02e409081d700ce1c440fc87e1057e0ba4175800f0b4218641c486df10b20d64224895912ae23044de893286b32fdc2258363092a24e215fc71f024202e40fc87e1215a37c20fcc2ed0b2642b4870800e8173048438f83590e3e16e400481210e22019c0eb80b9013217ec47d81f910362ddc64b876b057e14ec292856a91f7102c0bd831906c60d7c5fb82ed06fe22cc6df41f98f8a07e2370cbf70215123e033809303ae1c6c38a8783118e22242928d91172e302424b88d51a9e2ddc5b584a5093e325c2478c6d155615a440884d3130d125e29288071006123c5d68987129e134c26e85691a620f5a247ca2f140236f41ee80f91ea10c967c9915883f31c4438f80b90b7202642fd80670126002409081d70e361c543b587591f261b146c8853b057e07e45bb8c970ad61454292840b02f60c641b1831d9aae) (ReplayFast.packedGroup 6 0x2ddc2188d2492173024485832892b3112c5fb90c689271db42498d248a572e1c5bb8b6b192e31b44ac84ec8927019c2498525006a22643c6876d021a1c7c38d871502b618dc66586e30ad62b346818c891a7243242958ecb0ca91b8e4e286e28c6f1e347fd8f750c4a1952249c7150e3600d43c680670eb236447c9876d021a1c7c0d28887128e103c09186371a4a3fec42e8867141a39b437887ff0fc223cc176877b092525662b9856b18c2134c16f494791b631d442c41a5938a069246dc5731c4a13b242cc88720e10436086917e90ab03e48a2459393720f8e6278c26864b22ac6054159863202641b1410d8eb63e4c3b787151fee1dac0338035021a056416f83250a0a25bc32d8e3d08da164c5bb8c970cd615ac1f1851d0f8b102c8d6844b06fe2d822c9c7f111ae234c3bd8879110e164a192c0670e2a3fdc0ac82df0e361d6c5538af91f261dac3e280350ada2b3c5698c6919061fc43ef886511ae234c3f38887064a25c23f8c87d0a191f7e3ef8c0885bf129424f8d4682b31c6c38a875b154e2be47c98b790ed61f14033803509ea0b7c46d815910da219471e8c090fbe15a428b88588fbf220c5668ad31a72320c0cd84dd900a23520acc71f00ce00d43ad8f9309ea1c6c5bc82df11b605640868715154e2be45088ae51b221dac3e28711128e220c44586f10fbe235c3f587e70fe22c445d0897109ba18645678ad31c4632841d686790322048408b88548fe31c445178a95192e15b44ac85688fbf1c5438d875b1b2200d40338f9316f213d416f894711061bc446d8159021a1dac38f871116da2ddc3ef8e2318d228bc64b89710ada15a43f88959842613540c983ad0cdd251e38d803500ce1d6c7c98b7909ea0b7c0ac876b0f8a1c54469895916d6001469c8cdb0ca90b7e21f87d510fa251a0acc06709ea10fc3ad8f9316f21c6c16f81590faa251e42d894711e2234c635897082b3019c27a82df021a1d6c7c9876b006a1c7c38888db12b605340ac866f10da25624adc067006a1d6c7c984f511b60b7c086876f1a4a051c4ac886d1c7a21624acc06709ea10fc38d87150eb62a9c57c8a1115ca3e4c5bc876b0f8a00d438f88d316da2dac3ef8c691a7225c40cd91ab11e10b7e09d810d0e2a1c6c3ad8d911f261dbc7fb8067006a21e4441888b10fa1bc446d88651a4a05040a389ef00f20b7c7488e3d23590b7e07b82df047328b40ca410d8eb63e4c3b7876b0f8a019c01a871f0e361c54388810d09ea14642b48ad3190608e409d814b02b61a8c092895910fa236c055841503592566469886d10b6236c33c4239959a34e46818a1115ca0a0c142823903ba2564441887d0b62336c328495995a6320c5668d3911a6195442d8cda92af222c1ed410d8eb61dbc38a8ff70ed61f1403380350e36255c32d888d021a2b34569888b02b6148c6818d391906195414188d31076033466d4957806a019c28f81df10a22b34681828505020544668410d8eb63e4c38a8ff700ce00d4086886d111a2b4c64188d311ae255c43e877a92af00d4033886d0e2a3fdc4468ad31906234c44188d7159e31a47fd875b1f262d6438f8957064a25c43f38832911b2144446495790da1f5c3ea887d1066234c1008b770a3e325c446d0371a8d043638a871b0eb636447fb876b0f8a019c01a871f0e22223443e885b11a62ddc64b810d231219e2446c7150e361d6c6c88f931fee1dac3e28067006a1c7c38888db0cf204345d6888d110e3fec2938964911b019c01a875b1f26236c71e87150e3636447fb876b0f8a1c7c192888c91b746245698c831aa21f24604488d8e2219e442c810d16ee2e8446988d712e2220c3f386f0821b052c5178a6913d604340c948598816219460487ff207121562d8865090a3127c80e47df80ce1c6c38a8b77192e15b42b4875b094a127c26c8aac8fbb04bc8d646198ada15a4252849f09b21eac29bcaa5159214da1f1c08500ce12a401a8b77145e29445418c970242064c0ca91890eb602f469b84f50a023e4c00d861907c62aaa3ddcad716ed1cbe72589fa8e5b0f0c360c37f07ea2fdc1b1467b987634aa33cc0ab0d463f1c33b466f8d4602ac4d186768cd715b42b585070cb6147c6924665824206540c8807902823012331c177091d196e27a85011a8d1866009801d067d08263ec888321b90436104801304fe02fc0864593911614ee2ab838988163fac8dd41f991d207e41758f1886b3004400981930d460a76055815f0ced07e68d688e91d220bb44b0410d9432043409089ee83af3fac247412180da356205cc88310fa1bc201ac1d70ed600d2057c57309da024e27a914a806b019c049872d0172048438f81d70e361c540fc8f931b222d6414e83890a762ddc01a87d70faa217441988d6806b019c388871f03ae024c39681f91f260a7438a871b1b22048405c83890a762ddc24b859309da2b4c650840b015e0d6444086f10fc61864223837f0cb6003c4bf82eb0bf600d41de465b90f2102c005905b0b2e27ac31cc31b092918662058bf70bde112c67e836312fe02941c085968bdf384c2f5ce090fc10d66033871f03ae024c39681f91f260a7438a871b1b22048405c83890a762ddc24b859309da2b4c650840b175a02bc46988d510ce30243ff88030bd6132c28d8bf7131a0d643bf87910fc222cc0be86391d22))) (q (q (ReplayFast.packedGroup 6 0x23d447b8035063e0134443878d08621c7c38d87150e2215540a58141028e076c5748b17180a00443648469051a039c07a826d050e090a146c19517e2289469c87590e8e14ac49741db886200d42aa8141063e0134443878d0426019c38d8715170e22c412285210eba076c0ca8bf1144a34e463687490eb214ac4ad42458ad62b343a48c8a83b7043447a88b10d922e1c21880350aaa051c0a0814b063e0134443878d0426019c38f871b0e2a1c4428d8521155626540ed821508b215b4566896515a5076e07388f703b607ac51f8007002211a4136824384860a34122800f089616f448f870e932b221c3c68a4f149225966b58c8318da234c46a862f12c925d64588b87086200d42aa81470282052c18f804d110e1e34109871b0e2a291c4f781eb01f2006c10a8a4f149235ac6418c6d11aa2596295874912b7244c4c248b1886200d42aa81470282052c026821300ce043438d87150d8a323c4f78b291162065407a80f90ef922c65638a29194231bc56985730ada15ac46d8db10652146c10a81b70a25155601a831f009a221c3c68431032628946e88d3916ea195432b88d311aa1d1c41d88050fca3e92026c21300ce10c408680350e3e1c6c38a8711136615547c9895b238625d4499804d11ee26540c98ca115a615b42b583290a2a14741914457829a3ca46be404d9366470c56386c5126623dc4b28995032628a46508c6f14fa2b4c2b6856b099a144c28a843d08b2115c10a83230a463f3c6d889ab009a0cfc5904323936622c44b089a912aa0c8a4cac9b3029605347e78961134d25964b28ad3194204848529013032925964d9856d0ad6133427e8aab08da214428e8965089525d6388810d13661c7c4ad91c30e361c542aa86c51f26084c0338431063e00d4042807900da1b844f784cb12aa25d48528ca115a615b42b584fd0a2a2aac4d4851d12c125d60a089551366207c2b58acd15a632246508191018203b406c895712cb3f3c621481f936624ec8e18515103e26a47e7852312c1256e48b810d00ce1c4439889b3077610422aac10d136a043438f904b00ce04344d98711238610c418f895b010a00d42aa8193144a34e43c08747033a2d3432a8879111626cc49d8c550992121445883228aab052c0a689610aa9256e0868711198a1b82243c9170a2a312455d4213821a1c7c388849b042626cc7dd42138426019c2548431063e00d438f871b0e2a1e344438487175a2ea45178d6b190604840ca819311a6235405e87e50c5e14ac4198b5716aa284455f8747125f16c4327452b8fae2014327874719b5121e01a831f110e1e34033871b0e2a121c6a289850a360b7c3a486c4890f00d418f888700ce127c254871f0e2a121c46988d50fca200c419891316fa2d52243c487006a0c7c443878d00ce127c38a8b6b1a721d1c3a4864f1316203c28d891305be2e22243c035063e221c3c68067093e129438d87151f261b147a98aab1006146c29588d4866314946a2431f8862043401a80670e22271418f878d090e142449d8907066212a421a88990a4a0534660898d1b2a064221accb31f790cc6033831f021a271402e8431006a10d4292848b0ad603fc1984435821a1c444e284870a1232cc4718c4f086a105a245c5251466382a243c487021a397a243c49b006a0c7c3c68067021a271449f848b090e111c47b84bd086a313c739443588620214033831f00ba03fc21a85211ac1121e0338035063e1e3424d893f0916121c08684c9082e4152245c5251c6e0f1a243c49b00ce0c7c08689c508621c4423684b30916470c21a848719661494198856a886b10c4033805d01fe42843ac84f109fa10d2243c10d138a238c0338431189e0cc40e8431f821a271438f8711063e470c7e0893b12662ed447b892f12aa254c364844b0fc216ec2438d5c925f04344e28711063e24cc47b91c3176a10c403389a9059640aa18fc10d122e1cc408689151232245c4e2871f0e2224f4497895512a60c7a497c10d0905163e05586a31cb110c60868431136625e4086843113661c7c388895512a6042c2c78fc1238624cc36487e111ee16ec225848709122d14410458f821a10c44aa910316990c7e3f086c90896163c18f466f936625844cc91c28b5724a41dd4493936625d21e2c9b320b9002600482eb125e42b2071c12701c60f12218c03500ce1c7c388849300ba1a8c218812712ca16ac055866f0bfa168c4ad45ab80ce149402e8035110e1e3438d84a91a9e15ac4158acd15a618fc69c8c6d190618041e3898d11a6193c3a488390b5525962498431024e00d402e88870e3e1a8c3c680670fbe04ec0b581671eea19542c68ffc8fbf103c09386a3161910c601a849300ba221c38f86a30f1a019c38a8711086226542938ffb12ca21a442f87df024a07b431f81670c0225a432786550952055c6a788251b352656218849300ba019c01a88870e3e1c6c38a871102d625a4692850323122b4c641872b11aa314c3bd49698d4602ac20a858518b606b42c58f5d0632372a4b2c0350f1a019c38d8715162235ac64b8ba911b62b144c5495b910e1e340ad8f750cad10c603385250926017401a88870e3e1a8c3c684310fbe049431f86011a4a056c7ba86548fbf017442f886900ce00d43c6871b0e2a140c2b4875d1f262a9c57c87de886301744438ffb11a6) (ReplayFast.packedGroup 6 0x1ecc364873911fa25b44c98938961b26e44714af9869a36fa572c0fd1bd52b764aa8ad79762042a564c5150a46147428b8e0f0f722aac48c8aa3089a46da562d1630ede0a9a55fc9c91c812aee8d68e90954f107c540c9af1c81299e0d9845104392926517819294830a64516c55d042127ce433886f05cd25d622d80211b491b5e76386d71971237618280730689083e042822d031507c6254820f1a3d018e4ba81f100c61ddc46e49a79f4e15c46a348dd9112222c3d688dc80c722244ba81f100c6245c7a140639112222c3d688791a9a33bc4ec88f700c526564a984b683e3222c0f882b1058a25d44ca89a39112222c3dc854913332fbc15d49958ede0ab24bac889135d1d8e6a880cd1ed61d8c15c49659ed61d8e14f82b1010a05240b2c2b102ca1d6c7ec8ca4819b0ac40428d510fb64134469886d10d6216c60480cd025e25945a18a2f032605342f840cd8fb63544469885b18122bf4435904d056202143b7873b135a1a7c15681cb045a052488c8a251a061d8c6d587d103c21dfc3d68cfb04fe03343074965856204bc15c81650f8e1d143b385f10f0e2c5a4adcf6b10fe39dc09f81451435251e6a887db0fb221fc86e4731893624bc4d98f3f0e62126c4d9893c925f26cc4aa896c923f2cf45798b43192e2a0c528882f0952347c045821d23120d1422c84cd07a20fba467c7110f8e2cf45798b43192e2a0c528882f11161ce42548d1f011608748c4834508b213341f748b1905e12a468f808b0c96179c8c48af7099a2944541821d04360d1422c8bc4902b21b444988d718ce03ac5bb8b6f0ece28bc6b18d530bce3474702480988160bb402cc36506ba23a402c8b808f4729747118265076606c417247518f5a1a6c4d987d08e3f149440a471b8d2a199c2fe47158ea21b12196c4231bbe1c5449d835d012a0cb22e4c4f50b911c562118ddf06c91ae60de829a8c17375c42a85558322065409f8fb4861f1dac187452b88163bcc81045119f62003a26ec79f204911a6444841516950c3e18784a50eee0aca22ec86d01fe0c7a218c30f094a1dac15343b585d6003a1d3c17d115a3a4218fc3b31da20642187c76b0a21034602e80ff032a28a46b18c6f144a34e46448a27160605342ce8d99063e15fc1d3830f0c061d4432985a90b4e1f644f7836b01a10c3e69c8c8900ba3d2c3298607061e139438b86f504361294254849f196e326465d880713e50c3e3d18b9b1b72149418783dc874f053407f8195144a34e4302836d0e8a194c68d85a50a4a1e8a18fc745063e218c467431f9e96178432985e30e2e2e6c40387a30a4a0f7216ec9d912650a3602e80ff037e13c485942879ac629f44138cff0685020e0828082848b04041384213931620244c441db893a15aa0dbc03f152a325c1d983b10ada15a42288017018e3c5a0d0c13b032205ba086c191032a01e473b404d8102450201ac035063e0134443878d08621c7c38d871503420434042807900da27bc5ad86c5036e35ac64188d311aa1f9441988050e8e193a0dbc1a108620434036807919760134033831f042600d43c688870e361c544f786c5048a148428d8cb7089a30143ae808500d6083c56988db0eb20a1a086c10d034200d418f804d110e1e34109806708621c7c38d87150aaa11746b081950296051c146851b0a4228a45728aeb18de001c5528a47036e3e7a086c1a103b6083c01a831f009a221c3c6821300ce10c408687150e22039c16e818908ba091429083a7162234e46b58c9716d62ea42b688d311aa1f941d4874912f62614483880312260ed45bf883515650e9e218803503420b740c4845d028e076c086897b127e0e9a22ecf9311610e9e01a831f009a221c3c6821300ce1c7c38a82450e8e148432783a70b62201440788d5039a26121d3caeb15d225d216ec035063e0134443878d08621c6c38a855500f201b44f786c505ba1d1c32a42dd80ce10c418f8035009a01b403c8c050e361c544f786c5110e1d745888d39192e2dac46d88d30c5e34da0d0c20f006a0c7c02688870f1a10c438f871b0e2a05042aa806b010a0b745888a2f214a064420581a108d10b760a080050caa195c30580c3142206445728dd10b622dd426e420f806a0c7c02688870f1a084c03384310e361c540a6848b0a4a1554009856b048a01b416e41db806a0c7c02688870f1a084c03384310e361c540ed807900da083c0a6848b0a4a15ac12282dd959a1b1464489ef0182255a107c43103b601b403c8035063e0134443878d0e361c541d3820f162e3014332860b02823772107c3a70862076c0368079010a01ac08688f7006a0c7c02688870f1a084c033871b0e2a083c0a08191144a328469c8ad30caa15cc2b688db1b720ca4143420f96b210c40ed806d00f20214107806b021a23dc4768035063e0134443878d0426019c38f871b0e2a27bc36282450a361484555875d0d720a1c46d84fd159e2b34569845d1a72320c16e88d50a5620ca143c12f050d1ae60338431063e00d4026875d021a23d436481db010a23cc38f87110d72251c74a85bd091d0e9e21881db00da01e4042820f00d6043447b88ed006a0c7c02688870f1a084c033871b0e2a039c23489ef180a1b14122851b0a422aac14388db09fa2b3c569845d19060e9c469446981ce03ac143c40b04870bdc4ac41db821a)) (q (ReplayFast.packedGroup 6 0x17441784570e66222429287ed18ee41323f6c82f11121fb2399c19d205628b2390c13105360a9c05ac8ed01120174011882f0e4202d439988d711262ddc5b78b7501d228bc64b8d6318f61fcc453473380ba008c044882f11361ccc45380e921ca2fc464e85210a36260c25188ee8e670174011882f0e6623545bb8b6f16ea28bc64b8d6318f61fce6a9906f20da1c6446390148e67017401187f3105e02244a1887b11021ccc28d86ce8fe7022441784a316be2b445698a7d19420d140248a128e6732dc6a387330d051b3e000808900ba008c4178ca90ad201240258ad114fa358c1a185e30bce1fcc3678d489287148424e8309217a15a2453c089105e229c4d188d51f162ddc07a89429347146c2908089105e260c47784a316be327456a80f518f627bc80a48ef996e351c80f8682914f32a468a815d01ea2872390c05d011220bc47688a70e42098c44948eda2e2155c4b08ce0914f20bc44387ec8e43008c27f84f300ba0224417889b0e420014074819517e228a453e86e90a4212746b046e9910232dc53b86e90d05226e2ab8a2c8e43022441787211136148424e830911dd226e27f84f3105e32dc6a387330d061fb61318f8a8e67022441787ed0fde229c2f48af7145e2a0c509804906851c863908521093a35842b58d4f01ea2b4443d8881180a29f460487ef068d1c8627f84f3065232dc5108c0514ee057407a819317e228a4440868314fa1ba618a87ef0685161e602908b02020eca250c0cf0caa109606380bd0761033e06180cf076104c675982a6816b20bc44388d51f162ddc07480f5145e325c6ad8fc4804b29f46b18dc1068600942f1402380460ac4045805d105e04c42c38055016a109415a8721169a23b466c82c10562056c445808b105e019c3c78c930dd21ccc2d384a1219a234443486f1196e1c9e0cc8b35180d12865bb8a83140212847b3472180aa017444582c10562019c14844258b0e0aa20b4c92902d102d62c3805d0262008c1588127084a0fe403382a9016a391a2c3c1310046272402e85871b1225e415681cb185e25543938bc10e41161e02e813100460ac4045882f00ce161c0e58a5b053228945148dd11a72358c5ba85e90bce28b4445878f158638843f6883b0da61d1c7a545878562019c0988023139201744d18539811620bc7ac904d1b1a3e2c5b78145027e358c2f485e7003e1bcc4f790828263008c02e882f0262015420c8587058111ae29c8e7f178223dc235458780ba00c44e482b100ce161c2a3917112c237bc4aa80b68b0f221c148428f8832272409385868263008c02e80310562022c417889b045a06545128a291ba2340c6378a7d1ac62dd45ab81151dee2df40a590cd16ce221c3cf828f11a204c467185e90fda1bc465b8ba1846a14b4141428f8e3a0174417808b045a06546e88b75219a28a46b1814b14fa289469c8f77234a1d1c1474b7d93b21a344e48f4496e723d451c4b678a8e2d34464cc410aa725542a94115939225f42068d89022a39fc4644b5780ba008c01882b1058a226e15c80230ec6017401882b10116019c788889b16ea31ec6fa855d0a8e084244dc82f1ee2235c46a885f10f2226c4408cd691373c44604868f16ce226c3c88ca51d4e2cce07b8e768ec72724206812f0b0f283417b8e6d1a1237ba27dcdd116ea1d8a011c02305822d5c02e80230562022c41782b9045a37ac5138a291ba229746378d6316ea2ccc2b88fa70bd2179c116805d11262fc46a8885b10161bc46048cb715be13ec11a877504ca06c42c34b3385622d5c01182b9045a01746f58dd116ea022c41787110e2e2cca5b8c68d14152cce15c822d00ba224c6a8885b16e21f245994b71857226b43468a0b00ba354471a8b3296af008c156418f81d605040c7402385620174417806721ea008c5ab80551116160a5abc2b114b62d5c246cdd116ea35420b6cb43167a28bc5798193032a354c2f4813d2061008e15890f500ba019c045882f02da01543c787c716722d0c59e8a5d14a2320c57985710bd20ad47d3805d105e1e3c24685a90b4e16946a887f10de2008c27d8cb682db0ac487a805d00ce022c4178f11102a10340b689af1176151c162870b8aee126c3858bc082db0174417808b102a37d43c88b43167a05b42468ca5145e2bcc025813d032a40c42f44b6386063ac240ac75b10292d5e0a48d8d00c62592482c089110e3e2c46a8b77145e325c0c98d5b029602f415382a1231215cc07a8c0080b3130c209805888cf119c3fc890496ab21e444390570d092d2e443822716a52d164fd858d02ce06b2594c58b11651f566a3803500d61f545a187c71f962ca23eacaab00da01e460280eb010a01ac02e8cb7197e29ac01a8a2f152a27ac3328fdb03221a2c0638b45174a399c3f2886d05ca00c41d583cf163a140c3ea4b459a8e2ca63c48b158d163d9c1e78b1d0fab385c31f4371806a1f54395885f16da2ddc5ba8e671c4628bc5288c7b0f22231c3c687891fb63fcc36a80310ce212a44c9806d00f2301417283711d1d264e01a81950326085c075804702b91ece46a8bf116ee2dbc0758a2f1ac6354c68e468390f62204378467f905e0c6c41041f78d1619fc0fb8e508cff1a2c5e1805500ba1b1c341867f0f663ffc0e5817b1e2a45ec007496d8d16439a2e5c915122e172a47ec4bf088e) (ReplayFast.packedGroup 6 0x144a32ec7ef0e661584227805d003a20dc444865d0e9e0a6c2798503156e11c423a889b1cce234c3c18b7716d6280463683d7130e211c4a78f3d1729226e41188291112226c1eb83dd018e20f44e1837a91372a7c54e8c7b17521f1c4c38769118e20e4054474f80ba197441188290fde1ccc00e88371112158422787130bba1c6414d84f3156e11c423a874f11a62ddc5b58a2f18da375c0c98195130e04fc07a8f488e9f222444d8bad130e26343a788390ce9226e5178a011bae064c0ca83d7027e03d441e8e1c8cbb1fbc399805d003a20dc444856111aa2ddc517889b174a1e0c3c4829b0cba1da4131813f19ee364244dc05d0fde1ccc00e8837111223545b58c6d16ee325c5008561089e1c6414d84f30a0619742e18ab7027e0f5c23a8987131a211c4638a8b06f520de14d850323761fce04a88fa8fdf113c02e801d0a0a141c27a812f0536021c24f803505be32dc555848d1e7a216c36786e910fe399c4698b77145e29440c981951ea21fb67fb801b0f5f1bd410b46e982fa22ec8d6867a8d9f216c7f9887b1a5d123618487c712de3fdc3798e0711ad0c265a18b3d145e2bcc0c981951aa617a405e801f180902de86583d8814f052c43e8883032612343ec40498f1a221c5d24023969221da00ec01d00aa012402e8023105e029c291888b1a9e12a411440a7814e0074024802306122ddc64b80b705b30af47d78527237d02de1848b7518f6029c00e80550092008c02e82d90f1e26cc8b8819d0f8e258461d8711006a2b7405b4309814e007402a805d105e235443c888719ad029e00e804900ba008c41780a71236148c5bb8c9722c6453a053c309003a0154024805d004620bc05386a7057a022c8c48ad115a629f46418b6911ae0b3c4368669024e103c1de863f189a187a325c527110e175e6bc8568814f029c1144309803a0174011850704521fcc4eb41db9876232200ec0490112008c0ed801d16ee0c240a48523195100760ed801d0092008c5178c97142615a40a585150a4e28b2184c1db003a0124044805d004620bc46a8309169a067461d8a2d0296064c6508ad30ada126c2eb91a3125e31022ebc9b310f21e3c467892f0a6326d44d4430980ba008c41788d511ae20dc044852720d6220465480d90d9e04f47b88d5483b70074024808900ba008c417830916ee235446b8879004a06546508ad303b6222422b85230cc215ac18ac7390e61076e02e80230092022400e882f06122ddc46b8025032a328456988d503b6271c4be897911ea154c29388870ad61a3485591a30fa10c265178c97032a02d406c84fd09e23cd465b41db803a0124044805d004620bc46a88d710f200940ca8a25145232846818c6d14fa2b4c59e81db003a335a0edc0b5011220bc29387911bea15ac01a87130e32128c098828302861ba485b84d3170e3182098c4d10e962ab205ac51f03b500961d480d8803b0124044805d004620bc184801d045a141c835819517e2224c68a90a1193a3744436885b10ca14642518b75004a351c39f89bb04122dc200ec05d0046012404483090a6220bc18a80b5214246245688ad314fa32846418b691426235c00e813d028621b469b40b580ba008c0248089061214c405a8315105e13d4280865b196e04c42eb8b77145e2a0c509819516d2007483f45d780ba235c6a8885b04121a0c29cc68d064114c688c81490a4637446548b750cb6251a18ac2b3016b01740118049105e02d4298831511a914c61848b7716ea28bc64b8c7b14262d7c2b4827b0a3240343e3431580ba008c1848089105e235c6a8886d10b60c5428c802509462d7c64e8ad115a629f465083470fee284c00e847f9cee3022012c089105e32dc6a38a6d0de2203440580251452284c13d8ff70e2611fa18ac05d004620bc46b885b10da35441848089195215a468a813d02862b4469b8a7d003a007c1a1828723a502d618480b4826329dc044882f11aa3e2c5bb8b6f145e2a0c0988a1286130224417851f093a15ac6b08ad115a629f46508c83068e0d1450988d71aa21fdc00e8309027a175a05ac50109ea02244178cb714ee02d45bb8b6f145e2a0c50981950263050c83f801d003e0d0c1438314816b20bc4b788d68093008c02e8131009202d402a8531055600d43908fcb0f5e222c4764531816a015401181310092022c254805d105e141c8c48ad11ac6139432582aa8747122461640b5816a008c098804900ba0d043f640b580ba008c0988049068220bc47680b5138e24145014341811612a441785072142462407480f515a22b4c53e8ca119060d1450988d511ae354445340499a4a0124098802300ba012c15041f1911214c2025c08b095220bc01a81f10a720f4c1e889ff032501260988023011612a402e882f009642848c48ad115a629f46508c8316d20d1450988d511ae1fdc00e8049017a20dc3f78d7a8097226c47681310542008c02e808b095220bc01a87211a3e1f1c3c48983116223547c5834116ee292400e83a3017a012c69b489b8262008c04584a900ba20bc44d90a123122b445698a7d1942320c5b483451426235446b8d51003a02f4453c049106e286a44dc1310046017415087f38a0213d404584a9105e00d44b788d716ee2dbc5288a831ac60fbc1a24721806a20bc59e891f1c8504c615181310e420a6c3f6c0230112)))) (q (q (ReplayFast.packedGroup 6 0x7aa0ebc01d081604bc0ae805d053646b41e0815f0a92475c0eb4549806a1e3444380491f96399c41488231686216c3ec8c97096315a42b6851b05bd057e0be919d1d2105760ae82a902ba0aac0ae8055003a01742a4850709e613fc2818421024e2f7472483c302be0a8c25889b307ee167c15fc979057e19020afc503084239240af812719da2f748dd82f71cda3a44048831908961f8440b81f300d115260ae8d24896300d46f38525093e241465b415d82ba12c415644bb9e46254c4aa8ce10fc21b24370844b220620643f744b182ba007426182b100ce12c4043805d097638a42a2c54915021dbc20f873301f605346f58ca51ba21e1c5ba824a8977057415880670962007402e84bb0a831dbc2a080fb1bd632846e88b3d16ea1f1c3c4824a8a83272420f8e411b12150225dc15d003a130c15884b100ba00c42a284130a1e47041b1835d03fe0bac0078dcd02ee2c7a258c15d053d0ea61588067209d0c76436888911a6399c5bb87830f1228bc7ed90a882bb0ea4283815d003a271c7908d8912f20a9c043908109760c740a6819319422b4c2b585250f850c7628191bb08160f04258831902ee0c7225dc15d0752141c4e39081054e021c4bc8d891e42017400e849b0962053444584570326123411344b18a0646ec20583c1063205dc7f58d57109a112c71c87e0891b021c2278561093e346c267883d1edd0ea60ae82a0861311e429b42679942320c0ca83a911ad07ee25884bb089505760ae81fb091a141c1848087006a1ba4476814d032628a413082668dd300d4043878d0dd23f2c6528329168605040a38a511f563012184c48d0a0e057400e84c711fe0074263850309fe13cc28383092369229e2058ef2891b07ec0ae805d003a123414d80870f8a26cc1fb819d11da43cc81589b51e4635344a98955079220643648bf70dc21fbc6c547c5806a0174443878d1f96399c6528b430282051c5178a51032a08741d486bf803634da246c1fb02ba017428284f50a0204bc14d8087006a1f1432d8cb7154a2aac51f848d1e7a216c3f8887d16ee399c5178a510f021e1c6ad86bf0d891f160ae81fb010e007423687c5029a147441bca3303251f1628287c487bf00d466387c708f232020fdc15d003a07ec28384f309fe140c39983092376232401e80e7106e021c01a86e91bd60ca45148ca1148a31bc59e86bf07250c2602e8525111215ac6a78acd15a620a44118c8918da320c4698023107a20e41eb898b130e1e2449341fb82ba017400e83df0e660a6c374891b02fa233c27e84f11a8e32dc5528aab165e287c5368a3f03f620a479e88a706e107ee01a808700ba02f418486830f8e21a43a2877d11ae3bb40fd491b8dd200d404385250ad6331c5688ad30f061e246378ca1043607ec6eb8db0919305f446446e9806a021c29085731ac2331c5688ad30f061e246378ca1043608740fd8193008e006c85743df82ba017400e850509ea14041ef829b010e00d437481e30cb632dc5528aab147e12344148f3d0cba216c4698e6716ee28bc5288dd7194e086a0f1c0350a3a15ac6638ad10eb61d9c63781e30f491ba609786e887bf140427a815d00ba0a6c04380351236196c65b86cf1e7a0f7a48dc0350a4215cc6b08cc715a21e243b38c6f1fee087451d801b038d23be6ad90a51a39197643f88850fb10f7e7f98b3d1906235446b88650d0505762b0844f00ba05741ef865d010e127c01a88ef09e60b7c65b890511da053465287871ecd2416443878d00923f2c7338f3d166e20e464548ef8cba0f7c0ae849b00ba1b4c4d983f7033a23b4879902b136a3c8c6a6895312aa0f2440c893b0e86112c3f7c70509311b4e01a8561110e1e340248fcb1cce208c59e8b37190631b47c888b08cbb0f7c0ae8561089e017400e829b09e62adc23684751ed2221c6a28bad17522eac5178c8318f623547e585dd04c606521efc15d089e017428384f50536021c24f803505be32dc555848d1e7a216c43e8fa31ccd05762b0844f00ba00743f787330cba021c24f803507be20a441188ef11121b4c279832905be32dc3ec8905107a0574733490594ee346c0a28f51062603d41eb8d1903291b4e3f7873300ba007432e83df1052208c4778889093e158422786d305be32dc5528cbf15561f6450f8a6d147e2b041b885128da701744448035010e13c426784d31a3605144828af716862eb43e389870e8a1e247a989130da62e1c5748ce8920b017404388891a3604fc0a2801d145e2944500819507ae34dc189801b003e29e410b8a4503d61bec37c89870bc22bd45d548ef893605f44778503101222cc2f78e9091df05f424f8733089e017445388cf09e20b7c65b8aa515561f6450f8a6d147e0dc2467c17d025e23268ce8aba9163127c2278cbf0e9e2b043958512914f017443c8683114e32da1efc035010e0174458888911aa2fc45d28b7716de1e245178d631bae064c2f4813f07be420a458c05d119200d404388b10179232601a849f010e13cc19482df061240540aec769118d02f646a8bf1174a2ddc5b78789145e358c6a981930bd202f48418a2302b922c60be8035010e017400e8879110221ec45888d718ce2ddc5b787830f1228bc6b18d530bce17a42d986d31b5922c602e874f114f13c444dc12f15751d3e24f844f05be32fc3ec8ac110d2) (q (ReplayFast.packedGroup 6 0x3a407a83a916ee1fc446988d5015221944118c050fb20484255cc73096107564438deb193a34545f88dd1093e129428d882910462dd46a381d4875328bc64b8d5b180a02ba1b7c01d081608e40ae817d1192039c5c08c9d1a2a0c6424d8515080e2024459424b818a0a9a11cc0c5010e0a9a0afc23911a5031602e815f018a0ac40438067017a00742a2805d02be03141588067017a00742a0415f818a02f402e876f006103160af836f017a05740628087006a12ac399814d054a37246548ca5093e403a062c15f06de017405e815d075203ec06284ab032a1ccc5128dd1029a092a062c0bd075203ec0af836f00ba057400e80c50e6605347058a251ba2092e69c8b751d76092a1d4c01d098e057c1b780bd02ba0ea447f84ab8a4a15a46548d1515aa051409f80f518f627bc80a84258f123d9a1d4c01d098e057c1b780bd02ba23fc03e805d0a4a175c44485691052208c2ee8acd15a62b546448c8318f6234c3ae87c700461da43c4883d1bc636420afc36f017a057447683a9084a03ec0af4425806a021c6f58c9d07273454650849f094a146c59e8aab0ed20e4a0afc01d06de0f4c1d48035010e23b405e815d01ce03a407a815f0f1a3f2c6528b43028e325c60284ec87a712f440485ee87530dbc476805d017a057400e83a101f6031475b81951a2a11bc5138dd10a3629747118b75156e1cac2288453075609943a580cb14b1031607d807100fa0ea406283d301521cac42f823887a701f407d8fb50ed2231c3e38b391686388c5178c97032215b42b480c708de146c19c83aa818b03ec1e980c511ae08e611c8b7687a723545d2878907a5031642f886901f6220434187d918122ae44f78769118e1f1c59c8b4314ba388c5178c97032215b42b480c5018e11bc13283ab08b612aa1d4c07d00e21c4c38c85dd07a6235446b886907510f4e07d8b6d16ee388c5178c97032215b42b4846f0a362adc22883ab018e2fca1d4c6830eba36421d0c01d08160dc404a80a1170205c41c08f0505ee33c21b8c40b098e229c5c08ced04850dbe3b780bc847328bc0db8190817b02f414f41d7829a0ea20eac7f10fb1063e6508dd115a62dd425888d30e56235443488230fb102f6150818f02ba007402e80bd0536021c0ea81d70e6606748b883f7169a3724815849b0975075e04386dd1236149444485d7038e2b3424f8ca91a2a208c1d08c89028a04fc07b81ef07ad075614d8035010e02f40c7815d003a07540a68dc9194a32a424d878d0a2a06748b883f709762d320eac035010e0574399891b0a4a127c2b48ca91a2a2b4456a8145027e31bc6b18c7b1a6e1f1c00f801b0f1233a410b854915d502f602e818f02ba0a6c01a81d511da02f43c688871f96399c5a18c97047102f601a808700ba05740eb80bd159e2b445698ad51c4631bc6508c8318f6064c0ca88d70e561f1c21280f70152231c36a836e817b00d404385690ada236c2b984b10a3612945228a21196e29b41e980bd06e23cf21e9c87b13063cf477c41d7806a021c02e815d10d2217c0eb823915a22b4c56a8c6f194231ec0ca87c701ee03ac3a2878906de1b5466e436f806a085c4c98047143908e642f8869006a021c2b4856d0ae612c428d84a50fb232dc44088230f65075e01a8087194a32a40c98983194202f4569882309621f620eac01d00ba04bc467840b1c9a39b435d861f0c7d063e15081d710da01740c7829b010e07540a6888b09d1075602e815d10da071c76981d50d9e147428b87ef028a0f4c3f688d318ea15b20e3c6dd111244d20c7c1d700ba0a6c0438035102a20a441181c7031e1d6c86887671b2223bc3788dd116ea1fc20c7c86d16862cf45178c831ab6064c0ca818f0fe2234c07b8a1a838f01740ae8035010e205435f8823105221b40ea86e9123e1f1c3ad87670f4a1bd4379821b093e12940e380f7004208e20e3c01d038e28c451b836f14da2a5c1728d811daa0eb248fc035010e21b459c8b43167a388c5178c9715e6064c0ca856d084a03dc252875b0ece071c5188a3722123f32374c03510da085c37487c70eb61d9c37a87a48dd300d410b8b391686388c5178193032a264c023842501ee2872367c1d500ba057401a8087102a1afc2b48d1515a22b5407b8d6318f61f1c3ad87670f4a1bd43798217043636042528d8483ab01740ae8035010e205435f8823105221b400e8a4b149e31bc7118ca115e62b4459d81950ada1f1c3ad80f7093e12943b387a50de6360456d8ae106de075235fc823105200d414a84b115a62b546418c7b0e561f1c0548767118d0a5636787d883af0a840eb82950535175e29288890bad0a5602e815d010e00d437482950a3a145c35f8ca50fde1e043c38767054a2ab235fc5170a3a00d4043805d028a04fc1e9891f0fda327435f821c8fdb00d404384a505be2aac65b8c05124e3cf442d8e6711a62ddc51787ed0329249e46a8bf116de007c6bb491f949e31bc6418ad111aa234c2b689059052208c42d82df0fb11fbe01a8087032632945148ca10eb61d9c6378d6315a61e942b686f50de6129410b85e1197e28c476342959952051409f80350ad234545688ad51a6e31bc63d801b0f8e085c10e875b0ece11cc14a46e9806a021c4de891b0a4a127c2b48ca91a2a2b4456a8145021231bc63d82170f8e3fcc37a8549948e) (ReplayFast.packedGroup 6 0x2b4c5128c6d1a72340c1f590b2881300d477843eb8a4e1e7c4438ddb125a15ac4c5898d0b4e113c269916087d3007426388a686a300748dd4153803a0f4c0a9808706a202f48dd43958aba139a1a8c09500ae007440491710357149c0d540bd82f6007418c840b00ae09bc6df88fb189a0dfc02d87e108962474410409580ba015c05e850510da0e540438095029632a40c9851f0a3232846e88ad316ea15b43f888d7094a3dba04ac09513b20d421cac09500ba015c05e850510da1cfc1a88395144e32846e88e2315a62dd42b4856d01ea08b4159439580ae2d4c1594351812a017402b80bd0a0a21b41a489bb16e10d26293856915a6320c39588d7015208e60b6906b166632a20b6c07d1f6a39dc0758cac817b017402b816d010e02f40a58193194237445698b7510a21fc411c88d71052208c17fc7d90cb609ee44682478a3215a211cc05d00ae05b404380bd0442052c0c98dd116ea1fc46508ad310a2007443282390ad215b428c84a5111a32dc3ec8f3d0f7908e6205850716c239248dd812f0fba0dfc18c91d7187637344ac42218296064c5128c6d0a4e1e7c443853f1952259c4c540bd812a14e402b816d0a4e02543468087003a06ac05e880903fe09bc1108ca91a2a04f40a180e7045a34dc00886430b3e1b7c09d868d17d6190c02b801d101209bc4ec89630d0e1f3449e42218816088200fc527010e235c4498b7716d62dbc5178c9718da358c0c98851015e15a40a18e7715d2140400f85e90bc61c5c38e85b30f56220440789868443141c8dd87dd1eb6102c5b091bb189a0dfc1f8805b19cd06ae205849b17ee35841bf80e7078505b600e91b282a70074263880900ae09bc2058239017b007447d91ba812b017402b801d02da14144368599012a021c01a8f11102a20a405e822110861afc07b81ab087e12940a9856d043a2b3c22d82fe835706ac28f8519197e32dc5358f3505ca0bfc51342219cce234c5bb8a2f192e064c13d856882a7292c6378e2315a20eb442883390ad902f641188291e7a3d0473387850f1642a204ac05d00ae05b42cc886d003a19d446b88d3105202543f881c11e7a02f42ee8fb501d63bc205ecc5f1e21025602e816d10da007402b85990cea235c411882911a6131c28288bb1e8220d442186bf01ee02f40358095014205d430a815306a2088422681ab0a3e146455b8cb70ada31cc79a4221987610241c5844b1232088424c415382ea22ec43685050392111c22688fd0d12172c0d5851502a506ae2b48ca9159e39dc7118a6f0355072661d8d83080e0e2c6a540bd82da017402b850510da00742cc867511ae234c41488231e82210c35f80eb01ee039c41a84c70ede1aec0e48349017a05d41f5800f17c600e45ea40bd803a1aec45d824711fa0e54344861501790e5622385cb02a50d2628a83e90ad22f8c56782cf05ff388c1d642478d7622ec2638c3b048e02f605e800e839321b4469883f1086141401e8319180a2f8c5bc82cf075a388c5488acf173e15b44b8876708aa23c205ec1c9017a10241ca826c817b0c6c1a480bc848f002c30a824717c60bfc3fd86408d7f0ec45498e231ba231ec5678195032215a42ee83e184f61f1a123ccfd07c2112c12380e48d7722ec2638ef306c60d9418d87e105e242c40ba84c706c60c6c7798c3b12b2360c1c5838d21621f8233ac86d0a0a2db45bb8e2318d2325c2b685690eb6147c28c8ab708a211541d683b312e21b6407588471d19166643685050a4e326c2b487130e322b4c641875b0e5619d446b416d8ede05b22a2cca31bd505b602b8599010e00d4788801d02da22ec3ee85450cf50ed645d840b097a2fdc33d837f02f605d41da83bc82db00d4043805d00ae149c3c88c9b1bea331c27a816d05be20a441182948b331dbc00e8555898e15262058ef3091d15160bd848e847302840ba83e4818b0c6c6df405780ae0314154415d87022eba062c0570556031411c805700aa057400e805d0a7612ea15fc2bf0785150648a88191a9905a64d9816917ed12ee0ce902b07ee43cc4d98b4d22e226d44d5895517ee12ea29dc0350f1a221c0248fcb1cce20a44118b43167a2cdc64b8d6b18da15cc2588b890fb220e441d89850db6193a274c6dd18fa3f2a1d4c04307b90e8603a8efc8473015c11c82aa86df0dbc8dd83c30d823faa1b7d1ad078108e602b8e70818b0a8c02bc0c500ae0ab205ec03b0b321f8202bc01d02ba031405e8057031e0a9c04389c71b1208e428a852507ee0bd63e182f4847332a40a69080831f017411c8ad30b9215a42b68ac50a3a129416f8cb71556063c6e88b750497092c4148f3d0cba1432125c8d511ae219432e42399942320c0c78f130152216c79c418f9bae37e42aa4057817a0174062815d0472015c07d8eb7032a34542378a271ba2388c5ba80f510da21a4476851b054e063c25281d58d0632da07ac46f11a6235c1d883b3108613542288f6e80af08e402e815d003a102c1b780f511da0e841e988870782015c64e8d1517e2126c24f84a50a3620a44118809196e1bc441a87e106360d741b182eb016237340bb8e392069015e00e80f507a60f041b7805d11da0e8420580e705ee2fdc2258cfd238a0bac4ac80b100ae05dc84f40f586de08e405e805d02ba007412580f50a7625848eb880901ce269207ac88703aa))) (q (q (ReplayFast.packedGroup 6 0x31ec32b88d50baa1f1a0c7c05300ba015c0c7829700e201543c781971116148c27882af006a160c7338cc71046217c3a740ef80e2015c077819780e2015402e80531116063c02b850510da234c83b8b7680a7014c133807100ae014c077c05d031e015429388870f3e03bc4e389d70a0615a4566810198da171a077c79f0a4e243429d80350a061b4c6634053803a01c420a805d031e1414436805301ce3d740cb819f063203bc74c856c81df2b3c5698e2319060ec4469836710f236fa029c23900e201740c7886d03d21a9c15e805713ae141402a801d0202147c28c8323159e2b4c52e8c830fe2234c46b80a910f2220c12c8829196e1f6422681b313e20c440e4813b02ce00440298c0501de4452029c1dd00ea16a402941c9882a06b40e48bae8647015c02e801d00e201540c7886d03d208e435389d7057a040428c851f0a0a10542b6827b094a2e2465b8aab04b2234c5b58b6f1a72358c1a48323035a04ec12f8daa864701ac19143498fae24446d581e10f36169438b8aae86473cf42728daa84b3017400e805700e201540c7886d03d208e435389d7057a040428a887910fa220c37887e304b2059c0b0805d003a015c0388055031e21b40f482390d4e275c15e8101137618fc30f8853090e332212cc41500aa215c31f410190da14142b48acf159a2b4c6818c830fe2234c46b80a910f2220c41487d9151a29c4080879b1b550406080813b02ce0a0c14280110466077460241019c4621b420a81ad175e02ec0e4844d020208d41be8259076104063d182830202055c6024239831e21b4282805d00e2015402b878f04723be401a816d1052208c7338b4310fa325c13d87d884731dbc03882ae83d301c402a805700ba221c7fd88a113ad0276093842102ce02748de418f80e2063c02b852303d2015c02a815b0452049c00e842100ba0f0c724836712ae2a7c63d816d0d4e271c7b1864283d301c402a805d031e222c02b852302b608a400e842103d215a45668ad31912320c4ab88d306ce41f20f4c07100aa017444580570a46141c27a89d70f1e00d42c18cc7120a399a0c7c071024e007421083d305ee2fdc225880919fa4714175842105ee2fdc0f48baf114905b63c780350f8d02fe2938238812b39dc0c8407180ae0254291814900ba02fc0c7917d0ad232a407b80eb159a2b4c038816d13de322464184c50152235c46a88690cb9063e02e8057012a02fc0c7852302923d1c2788323010e064c5128ca11ba232245698b75098a15ac27388d711aa22143a7432380ba015c04a81cb017e063c0ce91710a46052421b801d098e0c8c44583491d4a28946448e1907310d2602e888b00ae0524012839d14be234a191c9b3033a45c41fb855d0e72092e4da81a2831f148c0a485050ad232a45668ad302da32246418f13098a02a205fc057012a148c0a4805d003a063c44580bf01b245f47528a25194237446448ad316ea255c1ee856b1afa234c2678471089e123455b418f80ae0254291805d0396007405f83f722e206744d980d90aba28b48d090811d4a3284569856b0936063c0d1873911721d0a0c7c9b302a7245c4ce905e817f015c04a85230292017405f80871952064c27a8501194237445698b750ad6214416f824b196d02fe02b80950a46052402e801d02a6063c8be856919520acc566807100fa340c6448d37018202fc1ed83d51a6609f4442878b08fa408a0a9c057012a148c0a4801d0a0e13d428082b302a6064c5128ca11a06322456987cb0eb62adc238847307aa0a1413e878b0ece333a0a9c50109ea141c04a805d00ae054c5a18b770eb625bc46b88d3105217747b58fd90f8d054e03e807100ae02542918149003a28bc5008c9703221f2c69b8ab708e203041ea4095812a054c133c3f722e22d340ce8c3b0d92245c191415387d2054c04a805d00ae0d24133808707d6009429f43498a4e052c3258349195220a4411885f02da30221f4c057012a0e54293815300ba0fa4043859916ee1cac29c834920d632a443480f70b3f39dc1a84599945e325c0c981951666236a29cc4f10a06021c02b852700ba1cac27388d711aa009444088b11ac1139e27884fd010e20a44118f3d01521f6465b82df10a2358456980f71942116e73b8192872b45c40ce839487d3054c02e80570a4e099c11cc56906922b4c434885f190608e41a8cc0901523142133c1530a060acc0a984f109fa140c02b8527012a1e441a8826716ee2dac5ba8a2f192e31b463d8f350ad637d45968cb708ea1c6455a877c84cf0d440a9809500ba015c00e872b04ce37440c98195027a050c01280f71c3a235a133c72b0f2213c427e852717562b542b58ab708ea11cc4c6898904ce235c79e8b950e92253a133c79110d2232c3418267172a29944a7874b05010d4602b879102a613c427e8527003a01f41a88b7716d62dd45348c9718da31ec2b58df5156e11d423987130e322624142874920fe36421a8c07d00e2015c3c8815309e213f402e801d0e560d4446b8829015217746028df501d631ec11e435180ba054c395807d00ae1e4427884fd012a00740128869047a374463d81911bea39dc2ee8c51181108f62938bab15aa15ac55b847508e626344408c091cee08f40c84153803a02541e9805701b201740a9835107d210241f581db16990fae0a581911942) (ReplayFast.packedGroup 6 0x1934480821a848300b40e480351f962d0c5178a51192e090412c817702d609748dd4259848200b40e480351f962d0c64b8a51145e007412c87df04bb12a401a80852312087412e819484b30f4c7484241839200b469281f70cc6226a0fbc0351f962d0c64b84a9010a1f148c441c99d6600b400e829b004602b41b84023845202dc02e878d110e007441588250046399c4698b6b1a7231b43ae8769228e1bb437589851a8a193c26c8de5108a1ed2011c229016e0174412882b0f1a221c00e8023107620e43ae876903923f2c8a386ed0dd62614871864e83932cf459b8d6b18da193c4c2898b0dee14847a940b780ba1e34443801d11aa2e943ae876916d634e463691470dda1bac6a289850cae193c28d8de502822e5c57e88450c1d00b600e817d005a1cec20280b71166318c25c40b7803a1cec34586850d0e184c1e786150b6a16dc2dc89630d921f8400788f908bd00b601680a380ba014e87a8030805b05f400e868b005a014c05180b71a0a22ca05bc055006a02dc07382f50a06072400e868b00d60f3c3428e851ffd02de02a803505ea03ec28180b7039306541c98eb6816f0074345806b079e25dc5c840a3803a1a2c0fb88b30b16015c7928b8080af0074345909680a700b402b805d00aa05f400e874100a602dc25c85b5048206546508dd115a62dd43958b910536140c08e80ad0c6a028c7b288b2823b41bc76240a3803a1a2c0568635039217fa016c055003a1a2c5788aff117616d42db85b90c260f3c30a87e112c62f0c36480a312fe23e401687fc80af017402a801d00ae00d408e88d5174a2ddc3c48a2f14a2325c2b9825911b6291451088c70daa19c44c984a500d62c543ea84f10961096602e805700aa047400e825914fe2fc208ec057006a01740be801d0d1621e4440887b052e0a641888c67023a14cc5e4431180ba015443487d905ea03ec28184ab03290bd600e868b21d617c214cc01d0d16017403583cf16aa3ffc5e1895c852f21e40fbc17d003a370c0fb896d172109be3b7801d13bd096602a806b010a232447d8b8080af017402a8057016e2fc4120c17d003a1a2c03583cf1eca18ec45981c98b12185a077c50510da057a05bc05300aa016607d829a80af014c02e8055003a21e42f880e71ec2385c28180571a2a06544498eb70a361484513886914ba388c3418a57196e1d74229845104ca0eac065824080af017400e87410d1601ac1e78b5512ba3ffa029c01d0e821a2c0298bff1166162c25c8f1b0cda1192029c01d126217c2028cd470fb216b440980b6803b014c02881c900ae00740de82c0803b01640288053003a0fdc0ce829905e90146029805900a226dc00e84c314820a64077842b0aed014602982b100ae019c02e81c9037a0d3c02a82b500ba208c41480530562019c02b8fcb166e31b459e8c8316862944443878f00a21cac1a88f3d170a09640a88157180a06c4040821703be078413a8fbe84b3017402880530562019c02b8fcb167a320c3958f3d170a2e54414835115fa208c59b8c6d1ad62d0c5348a51110e1e3c02c91a504be19542ec825919c614b448989850ea6253a12cc65f20d1072602c8053003a063e20981819392059655f809d9b1239fa02cc05300b20274160415d8caa097c74f409d80b21dbc02982b480b3014443680530562015c02e808700b2052488c8a27144a37447118d3916ea0574561888b1052208c12f809d045a1dd40c0409d80a6027415c415d813a063c02c409d82ca016602c8053003a027205ec71d0baa2c5c3298849015102762a384131501016602e805700a6014400e8059037a104c158808710da130c15c89ad045a143c7208195112639fc5138dd11052208c2268e2316ea0ecc39582cf15620d741b28a6b06320b9400880b080b30ac4043886d00ce37d43c8881516862cf46528e67105228bc641813d028621ec797835080a3014c1588057003a017420f805900aa049c04e815b056a222c0ae83f9017a33b43c78b43167a2cdc5348a011ad631b432b86550b4e33ac0cc85350cbe262c1428de5108a077c0288b9882bb016402982b50ede0b0204ec01d00a6470402c8127083e130c8d6809d1cfe265c1ff815d12b10166029801d083e015c02e80590396391c029801d00ba015c158808700b244640e48a25191205240e5841f15021454677895705d208e61b383be839301640b2805d00ae01640e587ad0d1a014c1588087223228946448149003a107c2618a810a2a14f467782e9141a0efc5c0811b06ce0e5c1ea86130602460c1ad418f8d1a017402b81cb0641059602e805700a60ac404391191ba22dd46508b3d0292019c3ad87c70ede1e2c3b381651b223c4c4148f3d1ed6143205ec2b100ce3f2c723405980a6007420f8059017a063c02b805d00a600740e481e98a8e2a020e4c14b0562021c116818d144a31b469c8d03110e46942d3879f02960ac44d68e410a2a39fc6ec8283131a113411a9160817b03bc02cc05900ae02f4029819680b3007402991c100ae130c40489ad04de2b2c502844b05d201620cbc2c50561063e02980bd057203be02b80530562021c0338f10817b04bc00e8053098646b440480bd091d014e00e819701de06744d98053116d01c689a8f8e80a701c402b805500ba014c445852302b61e3c0c78569159a2b4c56a8d391906)) (q (ReplayFast.packedGroup 6 0x14c27e84f11686127c65b8aab145e33344f582f51fc9045e24d83b500a7149c3c88cc68083102c00e81592375009600a801d00a60094020822d1de21dbc1fb875d0ed2451c053c6e70d91010600a8053004a099c0e4801500a6052c3c7805d003a1414436804106e2029c3ad87c711a6015c89c8b6a8083072400a8053004a052c3c7805d003a19d43f8875b03ce2b345698ad51a0634e46508c7b214a06440c987c701ee023402b80410ca20a1413f81170a3241020f3c05d002a014c0e4875b004a19d43f8886d0a0a052c2b685690a3e146455b845508a20c7c075824103ce2c22120c05d03920054282856d0ad2147c28c8ab708a21154029878f0eb6009433a87f10296007407b80eb03ce289c5308b3903261f1c04680570082194413f9041022d079e4368e2318d20eb476f8970839300540298025003a1d042aa80ef1366046e56e897881df052c3c7805d003a03bc0e480a711a6399c08d8b6a82ef1d6c02b40a782961e3c02e801d014e2b345698ad51a7232846418c7b0322064c6a8875b0f8e004c03781c100ae30140618650814f017443e801d0f1e052c0f380ef0ad22d7c05185191a8e02e455580a71d8a354403d806f02ed072600e805d0f1e052c0f384f50a02196c65b81c921ba285c5bb8b6b145e34e40c881931c42004c061810e83cf147c24e80b5198e2b343ad87671a06451c0f382848393017443e850109ea03bc0a5878f003a196c55580a71d8a01ec03788d702ef319c6028b7716d628bc69c81910eb6030c05b40ef82961e3c02e886510b625bc07781770de230240518afd159a2b4c69c8ca11c4206443ad811682ef017400e87c9104a2dac5d2811b9a721d6c02b865681df01744b7885b10ca052c3c7801d038202e457e80a3159a2b4c56a8d39194231ec0c8875b0f8e045c05bc0570ca1028e05a856916be406a012c14b00ba00744438ffb1eea3ddc496874700ae326c778896f0049015e37586cd228d014e00a82c9003a1a2c3a0805317fe22cc78d858b0232015a029c01d005a3d8470b402d803a17c200ac015055a0aac016801d002a1cec34f805d00a60a8407d808f0146271c1dc87d11d923b340358d7f09363ada047c7b1011d028e436888701de2f3c469405380ba00b400e80150e761a7c05180b70236014c4e383b90fa2190c31d8ecd01ce42e442988f51cba4282029c50723122b4c65080528237046c0bb801d002a152a08dc40b003a25fc08d8171070246b41e083ff069a23a20bbc02d00ba102c00e80150e761a7c2fe811d097a2fdc1e08389102e22f442781c9170205dc18c8d568393007400a869f0c7d047600e869f0e76102c0ac8b8117e902de00a82a081470a9c00ac0150145014e6418240802b014c00e81c9016e1a8c00a88ed12c2162c4d8876f0691005605b816b0392014c43c802d002a00d41a485030f1a0074351805d1cce1f1c024885f1686325c2b6811d093602ac20a8159069d00560e48015053502de0e48311016d07260e4816b003a1f7a0fbc393072d0726029887900ba00b40e488ed064607dc71e91d683ef00d4254808505322b445698ad518de320c63d821b11aa1fc43e3875b0dea16543bd41c980ba014c43c802d003a1e340e48035174a3f2c0a387e51686325c2b9836f16b22d9405784ed10ee0ca43eb81f710650dbe01681c9006a3f2c5a18a2f024219940738df903ee102c00e91bb01320dba1cbcb43167a325c641906f21b90e4e28084f516862cf464b8c8321ba36bc2908d4680a7017402980310ede014c14f437196862cf45178c831bf607e20a3c8870f1a399a029c053005a051c01a83110692140c1b88ad518f61dbc7e588ec86e305ac00e86a3231215a405584150a2a3fac1a7cf5d03590d266928311806a0174016819b11da14144368259144e32846e88c6915a62cf45ba875b0f8e1fc446988d70f0e1d9c4418b170c3230243f3897084b321b401a90a502420bd465d8c0513de09645ca875b1fee1e1c7338c670f8e21f40e08b3912a21fac7118d2085eb01e407b819484b330144f78ff70f0e399c63387c703822ce43f38c6912e1066e01a8fcb168628bc64b90a50242236c76c8664828f014c05bc29b062200560168015054601743b78503016e03ec0a38ca11ba22b4c5ba872b0239051e4438dfb032a3b1442f815e802b00743a0801502d625a200ac02d0f1a01744438503003a03ec00a8a27144a32846e88a5d1a722b4c59e8b750ada15a47e5872b0a3614843ae8769156e451c22984510dd609947e48258802b03ec02e802d110e1e343b78503003a42940c88195028e02340af8015002e217c12c8acf16122ce45d385691f96146c3ae8769228e1bb4375898503363b6c4a7425994ba388c13283ab0eba136c52c41f99ee21fc4104405380ba07e40294241810a1fc43e48d51024206546fc8c0883f30174016824111da0bd409d817702e205ac5c0832303f2021412c819318e60a62191c31105350bd612082f506231dbc47642f5848223b402e802d0536349444d80350952021412c829915a22b4c6378ca1190608740908193032a35443f88209003605044f74299895200d48c4856b09ea140429b84790436293c14bcc8304bb25bc4694259810a00d412c8ad315aa328463d81930c9a1f1a12cc085095200d48c4856b09ea140429b83df08f2) (ReplayFast.packedGroup 6 0x17400d801d05720054116869f1e4e1dfc0758b81007a08840a588871a1a33ec7958cf916962894412882b10b6340c6048d9b15fa1b0c0f0860f00061d32075c01d00361a7c01b8f270efe0ae400a802501bb08b402e806f8296221c5838cfa807700dc206801b135a007439d869f002a130c8e08025127a0d7423387c11e4d00de01b8267003600ec00e806f033e152a037c037003626ec00e89d48077017400d801d0d3e00dc39d8015007601bc06e886d045a09c44dd87d10f5a052c5a98f471ba2147c28c8b751a8e07e206ec06f0076141400d801d0d3e00dc4dd873b002a0acc3e8808523121eb4569814b19e501be00d801d006e26ec00a806f0586448a037c01d00361a7c4dd873b002a04043e88c1102961dfc035897f171a064c08c863d0bea289430085a3008334e4328403b80ba006c01b801501d600ec0208b530a0e32846e88ad316ea028c3f887c91aa21bc2020c9bb003a1a7c09785808077006c00e8037002a00ec16180ad098e047201dc01d003626ec34f812f0fba30448eb867b12fe03745c6863c806f017400a8527008201543cf8887003600ec037803705b22b34636898b127e271c4bc406f8036271c00e869f024e103c0378bdb03da190c6c48b4505fa3c1201dc209008200ec436805d00aa221c45080148413010400d89d6806f007400d873b0d3e02ac01b403b80820054114806f0a4e3ebc5668d39081e049c00e872f007501be00e801b0e7619e2020c05d002a149c00e801b0e761a7c020806f02961e7c4438163138e1f44104824199422d4459f420997522b4c84c8a0882c71414436869080df007400d873b0d3e01bc4e38c1c80df010402e80150a4e14144368569159e2b4c7118c691942082401680e707663f7416882d30442385c03788250676062c73b8b79181225044b8877511e101be43685270a0a15a45678e2307660b4c7ee8ad3190632845668d03040216bc44087d9181239dc0c5806f13de08cc0b18daa8443007400d869f0b7205ec4b690fb1165082600a801d003604040b082c3015906ee543837c82c3007400d869f1d922ca400e86728203007434f873b0256385c06cc01d0bed010602e80150a4e006c075814b0f3e221c02089c701b206440808a24808301740758887002a149c00e801b0d3e0104110806b010a049449685a31a5904965888d39192e2dac6d790dc81d7007400d80248083006c00a801d00ba0094020806b0441010600d801d004a017400a85270e761a7c08e85fd0936168c2b58d71125900965c78efe8037009400d841901d62724020854722e22d342bb8def12c224a45954041804a006c075828f00ba0054158805502da2cdc6368b3d190635ac5a18a6914a20ad43c78067003a221c0208f710f921cac3ec8c0915662ba45bf812500e601fc4f781510466469413f81e10b6104963c78fa70ae2351c29682351a8a0a0437d89128083009400d8419002a007402040eb804a006c4ed4041898602ac0ac8f5d00770074351805500ba06b409d8161234a2d14774401b804a0ac400a82c5002a00941588067003a00ec0428f1100360e543c88a7f1d4d006e00a80250562019c02e801b00760214788886d008237d43ad87c70a8e26bc45d877f0f161d9c5518b171b2224fc5bc8f35144e28a46e88e2318d231bc5ba85711ee2234c46b877b108603ac1d6897105a223c2075c50b09f22aaa020c01d002a0094158806700ba006c01d80851e221a2c5a18b3d145e320c17a81931dce234c09d8e7701ce21e42018547135e339439a8589169e166c2ff403b803a00942618015008200ec5e189728083130c15880671bea38a201dc025098638a400d886d00ba2cf464188d311ae200401282b1002a2d0c51782f5167231a471180670e5600ec0dd81250f220ac45a18a2f05ea2ce4711886d0826019c6528191008201ac03680eb087e39d44f182cf150e0df41d641bb8f222d0c51782f514d2294459c8e2310da142c27c8041027a41fc73b8cb71516302488b81df06fa1fac10c828104a60eba020c791168628bc17a8b3718da29a4652819100da03ac60291171efd00ee4008b43145e0bd459c8c691c4621b4020803b024b04f473b8a8b18121f9c3f58971075a25141be403b8f2229a44368ca50076081c22a8285130225c2020c791168628bc17a8b3718da29a428584f9007604f483f8e7714ae32dc88b81df08ea0a0463c898880771e4451782f514d232940c8806d040e03ac60290668037005401282b100ce0074097803b010a3c4400d8df50f8e22ec8d4401b804a0ac401d808500ba1d8c206801500ce2d0c59e8b37145e29446418c6d032a064c2b8813d028634dc00d821d042e126c25381e104ee09d44f68d511c6a0a546a38945131631843418b84807700942618040806f3f1c4b44025806e009400a82c7045100de00a802500aa0174157816d16862cf464b8c83006e214401d91891ee21f2427e84f1196e02e41f686f08077049400e86a3015610540dd4037804a0abc01b84a9081e005402a816d1686325c01a8125003a1a8c7d780530a2a00ec8b8819d12c218fc6388bd710ad00ee59e8c831686325c02a805d0fe235443358208806f103c092801d0d4602ac33b87dd12b205840b3837f168a0bac01b803a804b0094165801483cf0d2c20041c9806a149c3c88c9b1bea))))) (q (q (q (ReplayFast.packedGroup 6 0x3fda016c023003600743a0802d13660fdc8b8819d0aba092a016c045002a008c282917d01ce00b2024c01d0d16006c39d91ae808b008c00a801b003a0124330802d008a0e12024c01d0d1600b487c8b80808b039c097850722f9008e00e868b0036008c019c73b011d008e011801b0e6600540198505008a00d425480852312078c5688ad315aa31bc6508c7b04363f6c0c987c7008e1bd452181ea808b006c399801d0d16025c867802c8067006c13787328047006c00e802300ba00540228437006623647aa4033803a1a2c011801b0f72011406e80150e0601244c88ea30d4216344bf80330bf1012600e8532805f02ac61c4025806a2a8200dc01b004a0b0400d8055005e1e7c00a815b0a6a0174444804900c201bc7d78acd1a06322463690c90e0e301c547895707ba131484a83c701961d5c0f0830721be45845bf8ae314a6001c559894f047e2194122406f80c2012401780250036015400a801d015630e42d189d700ba1e7c0ad853511123e3c5668d03191234e463687070cbe255c1ee8659212a077c0ee90c110223682030c02f0092017400a801b00aa1e7c0ad8535111201847d78acd1a06322463690c90e0e255c1ee9095078e136c06581e121be211c5bf8a8506f5018600d8127003a009439d86a3015619dc0308c388093009400d82bc805f009400d82aa804b006c02a801500ba222400e878d004a0ac4017853502b605b45a18b3d166e29a46b58c6d050a3c1c8d2909503be07744078f98805f009400d82a8804b017400e801b0d46015400a8889004a056c01780491eea049c58384dc804b006c02a801500ba009415180498a4a222401a814700923f2c6f3816309d2217c5a1850309e20e7c3a78a01100e0f5a012c015003a006c3518055045200d46f384a903da0a7200dc01500ba06f401282b1055a01bc00d8289053d006e01282b1002a006c0de82ad006a045400e80d9170216e45e184b881b300540de802500360ab41588035022a00b2037c015003601740de8025055a0ac401a8115003a130c037831d139203ac6bf80fb1ffe03640c88195027601ac1e786850eaa34a206cc015037a006c02e8025055a0ac401a811500de0c7407584c3003a328459e87690f8e1e245e180de80df00540de801b004a0ab41588035022a01ba012c015037a14940808025029a046406c8f4701d1046600a814d054e0214254883681d30094080801b002a06f400e805d054e036407489c70772190c8518ec881d30534292888918b2141c5668ad30bae32a46568c89190601e403680e907ba1fc446989ef100e1f943ec40d9802a06f408082a0804b0074080873b002a149400d81bd00ba222415384050fa20a844e38c590a0e2b3c5698e2319420364042802501f62184100886d03161dec1d98fa9028a422206cc015037a040400e873b05420174292801b080a1f444e38c59159e388c2838023097216dc012843701b203ec43683b3059e42b405285ed181d009600e80248203017400a801b11120074080814d0f1a045401a82410d9a2ea438f83c70dda1d248a341158f1a053402e88891b8e3f2c0738b3f1679040602e80150a4a006c0de801d020204642f8811501ce025c70b8f470a06051409f8d15038e175c03d885f180a1dea04bc01d012d046600e8085095229fc6b04115803600540de801d0be22e0404bc179012e16e41e78737070d040602e80150a4a006c011806f086e037401a80eb01f63d1c2818145027e34542b4807915aa27bc63d84250f8d03ae011801d0e11037600e80150e8202b4263813918b60d8c741833280df008c022c01d03e9008e00e80991639006e00a81bd00ba007434f868b029a008c292801b03363d1c14d4023829a1e3444482b100ce075c0a380491b8e3f2c03c87e5167a35ac32b80450ca9006e00e869f0d161e3400a85250036008c01bc0351f41008e00a801d0d16053434f81bd006e008c14d4037802a14943c6805d1112007409281f70cae05dc7e5401b802a149400e868b029a0174461869f0f1a222403780dd006a371c7e58b37041a00dc073801a81bb0054292878d00ba222400e80dd16222d0c5d686570caa3f2c6f6805681bb280464b85c307b901be00e80150a4a1a2c0a6805d11861a7c3c681bd11120a6c01a8fcb166e083401b812f003500de02e801d0d16230c34f878d1112162c319908d0fc1006e3c68fcb167a19046b58dba802b006c01b801d002a26b439d8b7101ba0ae4158869f1e4e1ea45c686c900de03ac0808f5f21de3042080c01b006e007400a89ad13a903ae2a384c3082619f475f896115b101be00d8037135a005400e869f171a190c5c080150036007434f80371e4e1ea436489ad0e76304402d8eaa8077130c1f940158036007401b82b9002a037411682b10e761a7c02e803b1e4e1dfc08080eb010a0454855814b110e33e42d1806f1ebe43bc2fe406f806e0ac406e803b020203ac04280150036007415c805d0d3e3c9c08a90ab045a1dfc03740278362009a08ac01b16e5040600d8037135a103408a816481bb00dc00d82c08077017400d80370572005401d886d169600ec07580370562021406e801b05723d7c877816081bb007400d869f006e3c9c3bf82b9002a03742f840eb803600dc4d6801d0e761a7c261841312763ccc1268f26807700dc158803b010a) (q (ReplayFast.packedGroup 6 0x3fc04380df01de34545138dd11c462dd407a40c181820d92061c01300c2141443680ff01b2038c67e831901d20b3c1a583b31526388c6e88acf01be030c65988ad17660ff417890b10202112a061c0c305de1a9406ec0dd1b05030e1e080c31b0503a6009806101fe141406c80e3063233f40748cb3115a2ecc1fe87e301d60d94035810f0896113407b80a10176004c65987e3115a141443680ff193a3ae468a846f144e157c65b8e2316062a2453683b107660df417286050afe18c207bc01300d6141407f80f70abe3452087c013099603dc05081018492186c07240f7802601ac282886d01fe02c406f80ef1a2a0044513843108de388c65f8e2b076503ae030801301fe141424d80ef098d03a6009806101fe141406c88e311ca03ac22380f706ca01ac07480fb9b06145468a40e981d2004a07bc49b03f603be0438c9c81d7004c1e08d8301d305f435a89d081c7038c0748cb305e60bc4352903281d310046df83c105de1a92071c35d06be126c0358c9c81b3004c030850510da03fc1b383b11526388c6e88acf01b233f418c831b01be038c0fd844b01d20d9417882ef0fc20e3c00740e98182004a071c38d07161f8406690b081bf004c0438eb881bb14542b440d98026018443680ff0a0a0d9c1d88a931ba2388c56780cd01820d8a066c49b0ad9030e09d8190818301ac75c409788160ba4175806f07821a9481a406180c2102c67682f708962834037ccfd0782102c17682eb0d4a3a441ff896111660e0462688bd001e205c0f98e3906ae01a2030c06108163914472406d93a23c7a030c013235a0e9c35a840b13a23914471405d9c1a004a02cc15f179d01566b68654809326dc4bc403386320c6c2e640239c16374c6be401d8cb6091c6a3401b8816423a00ac17b037a05e2009c01d00461a7c009801b002a30bc3d48f26802b0174011801305820ae400a82b1055a00cc0318149041e37445ba80cc808b05241078a2918de28946448d03010a08b467c8cfb03323a4c1ec83051dd6366c3758fa68067006c00e80230d3e1cec00989af098624ec48a8f27171a311a011c01b0026008c4d78f4f003a006c009802317861aa2011c76f0046004c15a40238046004c00d819d22e20fdc4d7801d185e1ca47b48979095e1efa011c05d002a004c1588067006621b43b7802302920124445804512ca02144158c90809321b44698e6716ee1e143c58a2f072242a2022c01d17860074345876f02561c22019c013056200cc162803300ba004c1588015008a13ec52d40458026006c00e8bc3007500ce3b78023853e004e00d801d00261a8c011873b137600cc1fb8f788067004c01189d70066140c00a82ab0a4601540ad805d1116458c436820101962b3c566836d06d60da47118c89008a28ac54785870ef501160098023003626ec00e80ab182100ce00d80231376007400986a3024e1602011c01500ba004c02a888b003a008c01a803302b6148c3c7816d0b06399c5a18b3d0fca29a45008d6b1e0e1c1c1ed83dd0cae077479688071b3500ce011803500ba00540098055003600cc02285030ede0fdc0ce90f3205601248c48ad315aa320c63d8f3b0f923dc43e387690eba1bc47f04049803a006c5a68bc3136600540b4858e808b00cc009876f008a006c0ce91711366049c00e86a300aa32f40f6863f12a60bf4071861e808b006c0ce902b07ee43cc5a6801d0d4602ac21081691f3619da019c0131a49008e11480138066004c161801b00ba00540118033002601144dd801d0e761a7c291888b0fa21ea43648b8d07ee058c0978642808b148c3c7803502da3c446638b43040e29a438340138066008c00a805d0026148c445814d16a6289464483dd1ba22dd46508ad30f9635f419a85c280270acc009801b13660074016c7410235004e02e80150066148c011888b02c605343c780ef008a45f465480cb0026030401640458a4613d428080450f960a5c5694045956e11c42398b468067006c019819d20560fdc87989b300ba008c00a801d136a26ac6a6895312aa30ac1e48bc30216362c2dd83a2806700cc022805d002a008c445801b0a0a21b44698b77145e382c12c80588067006c00e869f0065011602282cd0036005400e805d025e01244d9917109763da421c8bc31efa0afc506858d17710126022805d002a008c0a6888b009212a40428dc900de064a024c045006a0054011814d00c201247058cad1942145c5698b3d0ada1d6c3e382df0ece1e1c362404980ba0054011809700da01e40a6888b003a012406080c30196145c06c8b7716d6280464b8d3907b215b4329865505be1bcc409909a81b300540a6805d111600746be87f111a621945e38807100a0f641a9865281970adc2b44097806a05341528dc9194a32a423787870a2e424a030c05d111601840378e0a80c3017444580610a0213d40a680970092001406080c312ae0f6428e8aa514e60c4c40388131afa2af43294097803a01741ac806f9ba225bc1f3406199122dac12e4049806a34dc087806d14323e8c6524045803a1d0400d829b0ede26cc1fb819d21e640ac364891715ba26aa016c01d0ad232a4566808d19120ea2011c01b002a00740118049008a00b43308061136615748d089b5164212da030c1490a4614144368de922fa32a47698acd01ee01b468189ef1e0e) (ReplayFast.packedGroup 6 0x3ae400942cb9cae004a164ce95002504ce0998012830f061c00942c58d7a004a15fc6b700250ade359801285531ad40094135826a004a14ecb9b00250a6650a8012852f34fc009429594f6004a07ec0fd002503fe07f8012851f18ac00942898c5e004a13bc627002509c6316801284df1dcc00942678ee2004a12ec57b002509663b28012849b1894009424b8c46004a123c62900250916301801284831d84009422d8ebe004a110c759002503ce079801281e303c4009420f8c0e004a076c0ed002508363048012841318140094105820a004a081c103002503e607c8012840315fc0094107820e004a0fdc76b002507e6439801283ef219c00941f590c6004a0f9c85d002507b6437801283c718c400941d78eee004a0e3cc310025067e5e8801283071684009417b90d6004a0b4c013026e108c4718013026e108c6598d4107020fd40c383b6824f1e4c3ab898a824b004c301879319f504562d2879919f103461d983b114ce0b941b6837880c3004c068876d002601840938125022a21bc27e84f102d2046414d4169824e045403080d101f62b4c092856b0a3a05a414d4115802604940c18561089e05ec03080d1024e03ec59e8a4f0eb21d9414d8087006a127c3e383550efe132c26784d3033a26cc5f7819f144a28a46448d63022a1e942ba82bb0de60f342f3899d1ddd04560a689568213004c07d8a4f0eb21d940438b3d006a1f1c0cf8a291ac618bc3168109022a178410b86f91b21067e009803502e606546c881090f5d067607d8b3d0f8e2ea444488c70f12261c68d8b871b22244c40189271ea1060e0bd806101a2049c07d8ad3024a293c2b5851d0a2e0d5422c829b02fb021c01a821c82f7004c3b580d082f300d414d41258026018409380fb15a615b42b485170a3a0a6c04384a505be046465b886710ba18bc09240fb8026328464180fb0c16206c4338f6b015223520bbc0130846345c73086b518fd049e00980d10eda049a0b4c013010e13c427e89f7197e2a945148a31147e31bc6b18165806a087410d81651d8e07ac02785e082cb087410d8ec70df21782093c12701a201840bb81690a0a05920b4c0d11f6605a20bbc013024e03440308b8b01fe05c40bb849f053505de6b08087053505c600984f109fa27dc65f8aab145232845188c6f1ac62b4c59e856b156e021c01a87c70eb21d9458b86f30dea1784763821682d3004c21189c517ba39846e78d1682cb004c29289b90c3a26d435a88e1176a30f40b1c4b31ed1049e03081270a4a034428b816502c60a6c0b0c0131372021c06f80ef144e28a43b584a51c46358c0b0416382c6004a0b2c01301fe058e3b58138824f0a6c0688061010e049a0b0c013093e126c01a82df02be218c43989b50fb230f43a187ff176a1f843db899482bf004c65b8a6d07660ec41b6815f0bd201342be82e482bf004c3f58339193215fc40285e08273108c5ee8e52824f004c5ef8d1481a3004c03080d1054203f409c851d0a2e051c27f82a7196e351c04381270229051e15380130a2e147407e8deb1ba22dd4009808701de206c25282df023232dc43381248273004c15080fd01a2018408084ff09e60a9c097c013010e358424f82df023232dc093c86710ba049632e8f3d17e1040600980fd0201047600988d10cba15f43b087731fbe17a2080c013195a040468a8569027e0514433885d00fa3ed456989ef0cba02a47214119822a3db207dc0fb0025045600981731ba22dd446b881b1e790406009856915a603ee6508c830c16235c40d80a881a3018407d89cb01a21a6415382a10202149487f410193961c9406f8ca115a6140c2b1849b13b21a644e585091775034607d80610542034428a85250202140c08a849b021e131a08ac9d9139614245da8ce0821f004c07e80ee8203108c0c187c320b2120a068c061054203ec08782a7002603f47058ca115a6140c2b1849b093e046447988f70ee603445da902b19c103460098e0b19422b4c6cb80871452358c5128c89144e2c0c44c8de10202034408a8aaa8233276464641158e2e38fc3018b16821f004c03082a101fa382c5128c89029a03ec2118e6110f241ca080c013029a22646f083db07ba2a9465b836d14e627d437883130afa334a07dc0130eee0a8207bc3db07ba0dcc59140e9802615f42bd8b1280c30184074803121ea0ab206cc01301b2238a074c013055a38ec4e980d9915a1ad464340a18aae1ec44b080c080c3018407a82a700c3004c03080a1082e037c6e88b7519422cf45698a271c46038c043886f11a6030c43c850301b1028605080e901eb0a6c075c76d002503a605082a681bb1cfc4e388f7127903064ec8d42811f004c3d88557097a2fdc3e18c43188a24ac35b808e8143004c03080df1ba22dd4060886f19422cf45698a271c46021c05088d310f2030c281801301b30a8401a87c70eca335c066c8c711b5030e009886f01fe345407a856c8183004c06080a11cc232cc45689c5190e142435a89d88183018424d80c1115622b406f8ca1167a021c75b82a1006a3f2a060ce610143030c00980610a0a21b407f80a110f2234c5b68b771c4628bc64b83b3059e033406040a180260184071850510da03fc06c80eb01420d9416783b31c462b3c06e8013059e141409d845c814301ac050817101f5038e009850510da))) (q (q (ReplayFast.packedGroup 6 0x1e4446b8c6716ee2dac534845318da134426982810dde3fe200cc5270f22014c2b5825904422b343918d0318da1bbc37682811f5a262200bc0350952014a006c47b08de149c17887910396036c086800d144a32846818c6d167a37d412c8221228e1bbc3768285050226244c6813d09be20fc689894e801b072c178846f009e0434263847b0a4e1e4406d8191032a06840a1813d011a006400b854903da00345828b4316ee2eb40f18df50e5609643a38ea90c221bb457d8989172a0f246f2400d81b6131c2a48143027a023400b8019002202b42938a9514d2325c0db83af0ad613f42788367156e11b42398475050208c4072800d063216e409a8069043e09b2072c741001e07f436385b508fa17ec117818304d623cc072897b0c0224fc0f1898918da2c020fec1fd1b6e1b2223ec5b50e1a17ec49c88f30305043601a81c91bea014c64d840b1686126c24f8159145e0434275447b81d60bc2237c2f10396036c15880671bea2d0c5178bbd1dce0602178c46f0a4e11ec17882b30952462a178c46f009e036c161822a812b0bc404a422b8e761a4c4e3847d1a5a08ac6bf8509059111f64e385b50b6e1b2481f8d7f096a230223dc46f009e11ec23e404f8296221c0c88a251ba2340c69c8b751bb624b47bb88d511a6013c37c8805041207dc6cd447d81b6149c39d89c70d260acc46286c7207e35fc24d84b31ac223042db8b5c88f711bc29380db08f61e7c859888716a613cc27f8a25194237446818d3918da2b4c5ba8ddb125a26342b588d5100a12048b08ab688f7271c34982c3098e431468590d288df0ae406d81cb0e76062c1588085032a37445ba8e3505f628a46378a2518da34e42378b4b02961e7c4438f7706c207cc1ac820f0de22e545c281b909362f04265894f1df626144c5887508f511be06d83258e76271c5b988c48317130c4b940db83ae0d2c0fd80db02920c940eb82b3010a062c6508ad3057211962918fae81b7075c1a581fb064a036c35581d700da0acc28290a0869707ec150432583f60c92127c24f053d0c961a580db03ae30544e882a1049e1194200850522fa105c192446581b6075c15081bd21661414036434b83ae036c0fd86950e7627441f682a1037a282a06dc1fb08ca118c0eb80db054205ec0a5846f03222ddc650831d1aa21fc446b8ad301723b1405a865b0145036e0eb82a10e761194231817b03ae052c1138191144e37447118b75063a1fc446b8879110e220c5e389bb0fd611f4205805f127a24ec0ac8917025210dc676897f141a30ec1a680da80bf102c25e8bf718760dfc00d805f069604a41de447d8a0a0eca21bcc17086e1a02232c1fb08c911be5178c9708a63a2405a84f50a0232da232c46508c6075c15986930e7612a40428d61235e149c150446583f6075c39d869308ca46bc233c1bd054111960eb873b05661a4c8d781d705421a4c23184650a0a119a232c4630a4e05ec2b48d15195a2b3c569806b00f22c0c6418ec911a615e443d846488cf075c39d86930256123a232c1e3045a3af2231c1d708bf07ec15c445d8e56200421c406d982a01b222ac4171dad114e5178c971d12028a228ca2f1e0110e63f48bc6886f1b7c2334431801e0c642cb41cf82ea248200ac175002a003a070c7ad0d26102c45d86850d0e19ec2dc844705d203841de826d0702073c007442b910e0c745bb8a2f192e02bc090c12106f21992212c87d0412194a0ddc1bd0d55033e4368e2316060b641d881e30886033c10481ba88331b1c0c1441382961e7c2938d031a72376c141865103be09141078c84880727048854401982a26fc60d43fd85ce0cfa1fcc00903050fde2118bb511460bb485643f5982a25e439d87d1133e23821f9c22107e309647f843ed8d2a321a1f4c035010a08721f3c03504350f563e3878507a90f4e1e987c687bf1f1c3c0878707ab096458b409788163a44124809706bd0f4e12c88c6879f13f46a343c989e243f42b443b990860ec4110825909fa2ab21dbc8d3075b07dc0f98c08875306544498bf1145237440fb81f314fa2dd43fb8f40874f082416b42d583da0b540e088d0874722b41cfcc1523010e764e68bb687232f746a0838102650e3e60a832b9396321a124c40b19fa0c6418d83f5072e1f841df884d06560bac225800f049244ea1c5c40b1fd60e3c04b838a871f102c1c7839105d243844bf43918636102c1c7839106560ba46768463077e0e046d1405983da0d844438058872f102c1cb439991aa235c0fb865c872f0fd46a0439388160fc41df439188160c6c1c78bcb0bd50e3e67e840b08960bdc205844b1a560dfc06983bf05d604ca1c6ccb716ea1a0c46942279116089c705438b81b639f2187c2eb0696396c09941ff9a4e32cc3608d40830f07fc0c34013861e004a17dc2fb002505ce0b980128713125c009438793e6004a1bcc85500250dce7ca80128107020c009437197fa004a1b7c63700250d8642c801286b33bd4009404d809a004a1abc6e500250d4e5728012869f173c00943499246004a19cc81b00250a4e1498012866736e4009432386c2004a18fc98f002504de09b8012863b22fc00943119c7e004a17ecf8900250b6e16d801285af0b5c00942e185c2004a17accc3002506fe0df801285e71c0400942f1a262004a177d19700250b664f2801285a3) (ReplayFast.packedGroup 6 0x34e45698b7504420bec3e4825900ae451c21280f50dde3024378827f1a22028c268823e83fb036c0068021033601a404b8141036f155c0ea8741136606dc83041d58e822b720e1c741136606dc56b89550a6106de4d989610cde40b2010c19b00d2025c02280350952428404281951ac2289c5148dd1160631bc53e8b75043a1164010419b80d2025c022800d01b6062c3a0819b072a06dc14d81bb9d4a31cc3e541b79366126c39885091ea9066e0068045012e01a40c5874101b626cc1ca81b70f7215d40dd819b1ad20aea0ddc7411366153c5d8893c836f3a948be8ca11ba213fc2798ad316ea02d417d87db0672364a0cdc74113660aec5518b0f0a11062e01a84a9010a06546b08259044228a46508c6f167a086c3e386f504f21e920c2ce331269025e00680db012d05e63e3878b07aa36447b58370812f3c8c4aa8bc11786042a022c0db001a025c159804500d20164153814196a6052c6508dd115a62dd405a82fb0f9204fc5af8cad0a32025209fc4ff09e6025204bc04500d2036c0068059010a12a485081951ac2289c5148dd1160631bc53e8b75004213fc04b86610541008617d84a90fee133404a847908ee086c10a833f0da2008409f838705ce234c28181c3038104fe5358a6f15622b7c0f983a6812f1cec2268c2903b60eea04acd47196e1f6405c8096808b01a4158808501b6003402c81951ba22dd417d87c9012a008c113833903da0eb47628a8d05720ab40428195144a34e4445814d06b201143cd80cd84de2c5a04ac2b101b6003401880950572036c0068059029601a404281951ba22dd417d8a251a06289c71181ed06ae234c43e81c1048209bc7628b17151a07843cd827f050a096c26b823306fa0ec204ac547081a21c46f7406981b600341c240598e7626cc01fc7ad0475003601f80db001a01640348095144a32840638d03167a03343c682210f8e096407591470dde376c14d41359afe060a03dc07b030903d60a080e5841e1942066c9c50d2a02cc70184331f01025601f805901b600340ca819100d602143a08095029603d2064c9c51cf2349a04ac9c50e3501a602c80db001a2714158806700d2328459e87c70f1a4402034c069007d016601f80db001a271402c8ca115a6032404a80cd054e06f4146806c819b00fc06d800d012a032404284a9231228d424582a10a0601b2064c9c5111e02cc04a8433074502560dd82ac80b301640c881950296021415340699dce0ac202ccee7045500fe01f8ca1167a2b4c5128d3901b6003402c809500d205343c6822111321f1c32b803500ad01a603489c50d2a02cc04c8741015a199c6964099806a0f4c46d4095938a0fb43c687c70e2200d426380798a1210d2034c0eb049d016606d800d138a305439d838f037a0a8415680690a4a05347a38c1a807f036c00689c5007e1d042638509086a382c7ea403f81b600340ca806b012a064401f8059138a01e401a80991c1604fc0598e6913de236c56a8c7b07e61f1a04cc0db001a06540358095006a064409d8059138a105c1f68e11081204843c689590f8e04d45a18c9711b502564e28c150e760e3c2fe8e0b0ccd01661ce842d1c16271468b84c31c76062c1fd85f306c50066126864e801b025402c8019001a026407a80c799422cf45698a2918de021425490a1006a15cc6b0821d0f8e096428d84591fd1026604a8059001a065404280f4812b016400680e5013202546508b3d02f23f2a04ac0590132039400c800d1c1606440ca813b00d602540cd829a8133039402c8019001a036c0638ca11ba22b4c59e8b75053600d42b987c704b208843c488c7019a3644276838909d6026447d40c781ca003414d8059003206540c88035018e0884444852502e604fc73482591b221e243e38e67174a2cdc1d688031745031e0638059006a00640ca806b0322003480b80bb019206840f681b711b6096446387c718ce399c59c887b11022c0c21c81e2834323ec2058510818f016400c819500f200d40c8803f0936031c1108525027e331c4f783f0818f2fdc26584bd0936016400c81910276003480b80c7019204d412c81b70ada13f40d041b783da2b3c5698b031906078c469845d033d06860f680350ae6033465b87c718ce399c59c86831c461fac1d741358782102c74882491aad03960758059801a0a8402c8019001a0394153410d9c6a0eda072c085095242840ca8d6109e613fc5148dd10a4232dc53e8b750fee0bec37880a58d06025e0f988d280b30034150873b01b6271c00c800d012e28946e88c8916ea01a4443805911a623540fb81f3178e1ffc40380a50a4a05341ee40a58e76271c20580e5127a142447b87e107823134086838b014a092435283fe821b102c1b282eb0d4a0232072c40b097a2fdc1e0837f05ee0c3c1df409780321cec06d89c7001a06440ca813b00d601a40a68059012b102c04684bd179617ba046c3c1012d0166281805880d3101411d4019801a0064027c0eb053d0066156800d85e21e442378527001a005c00c8a25194237446818c6d15a62cf45ba856b0ad202d46fa82fb0946096411091470dde1bb4140898d09a2075200cc2f108de003400b847b0a4e1e440c881951d12025409e8a57164a006424e84a3067a32dc02783ad1c6a2ddc5b5845318da134c109404f893a128c65b8b850a4e)) (q (ReplayFast.packedGroup 6 0x3f401882b3056200ec07f80f901da0e540db814b0f1e01bc03d8041093a128c0ac8b11044209dc05b4041856215ac56682770442015c020404381da0ac403d878f01fa03fc07c8069093a128c0ac8b1116ee010c710407b8f1e3c44663807b067a2e9463381f7038101be28a81c28063013c01d800d01fa006c018806f01ea0a7c086814506f204840a687b9022d048625480f91f5e01a4569895b19060bea08bc9b30a2a2b2415d88b5044504360428193021a328428a8ad31f5d03d601a808514b605246508dd1194a2cf45ba878504b20bec0bc406f806200ec00680fd0542198415c40318036013c4d9803b001a03f407f80f901da03d401a806d0062155c0868047168601bc3e3877f0c9a2662023c031095228bc5288c97008e04841f48faf23122b1c22c84cd0a2504362548035010a26cc75a8ca5193e28a46508dd10efe31bc53e8ad316ea2fbc1f483e71f5e0bec3fb82bb08b211e4266809480db00d404280f901da3c4445d806d0952096411088eb07ce293c6378ca115a22cec75a83e11f5d03d639d82b91852154c1dd404f801a03f401d804f018a1ae444480f9010a00d40568a2f032605147a88379021a2dd463d87c704b2088486a40c5801a03f4233404f801a03f4027829b01ea0ac401d801b001a03f407f80f901da1e4429380c5093a128c08b814310f622040ac8b7705f60964144822100ae30248a388d706f201ec73b86ef066a064c4fe8a2882b30ac45348c97199a15a465d83551486134426082808287149c3c880fd01fe01bc64b8ccd0ad20de41aa810d09a62aa208bc0fd01fe03e4076805f015a326c0c48a6906aa134410140c58562149c07a87910076003407c80530ad609641448221159a2b4c8a38d0319061bbc71a82fb11a60a1443d847e809f00ec00d800d01fa03fc07c80ed010a013c01a805f006212a40568a51192e0fa42b98faf2312116428d8354815b2d0c5bb806f0f8e38d417d887b04b21792023c4a9010a28bc5288eb507ce011c6d3405f8f2237d46528b3d028639dc64189ef1c6a0bec086887b0fb1013e00680fd0036271c39d82b91ace0314462403b801a00ec02f8cc100360e1402f803b001a03f40de804f0536149444480f901da01a4252849f00de28bc5008c9702e615a465b84cf09a60f6c1eb814503de201c40888d5039a261a037cb770512234a034c56b15a60a248ad405f801a03fc00d80e708162f7402f89c51966349a02fc00d01fe039c07e840b17ba01a44b0805f02b2123a034c0ad001a03fc20580e700d233b414c82f700de112a056c00d01fe102c26380ad0a5618e41b140698036003407f840b0302149c01d879101ce00d401f8c9b1bea014c08b8b43093e0564666837909d500ee00d800d01fa00ec0228467071d00ee00680fd003600ec23383848077006c01d8b21185100ee034803b001a03f415c80c5807e0a82034c00d01fe102c39d801b138e131c056852b12760d8c40e8494807f221c01f8b1116ee3ddc021c24711a500fe2938a2f14d2325c6868ddb040e15aa01dc00d01fe102c39d801b138e039c8ce8069092a05d4010c3810189006e0fd803f0076006c00680ff004203f460a82a10086100a01fc01b001a03fc01081fb080100ee010800d01fe164c00dc1fb0076006c01f800d01fa0a84021c661056500fe00680fd057100ee0fd801b02f6008400680fd01fe03e4076873b007600fc44588d316ee28bc5008c97054205342918d0d0b920f742b58043002611c4611401b83f6066c00d800d01fa0ae415082b3029605ec25480851a1a327c6488ca11ba213d4280882510562b4c5ba88510129066e01081fb007d028e05a8e7720fe024c05140e1927a24ec48a87e10ff20a62036c0fd01fe0ac44d7840d0a8e0214385403f8e7626ec01f401b83f6003407e801b0541017e20584bd17ee30ec1bf81e70779006e00680e701fe03f4010873b137601b4205805f00d625fc68683811ba22dd418e887919da0ef41a6801a80bf003407380ff01fa008439d89bb00da102c02f893d1276245c21b405f88161cb402f406d854201a40ba80e08043003407e8021037a0d2a010c021001a03fc0fd806c804300840de800d01fa0d2a010c1fb004203d600680db81fa0aca010c0db0042003407e82a1010a05ec07c852700463ebc5bb8ad311a6235c650887b032639dc3bd40db801a03f4159873b004210ac349812b001a025e07f80fd091d01a6349812b12fe003c2ff85911189008e07c80ed145e325c0578e6908b5008600680fd08bd003606d800d1366008401182b10e82075404b806901ea382c6508ad3136626d449d881f213103d605984331c05025e06d800d004600843a08ad703aa26cc455854d0a61008e06d800d004201140118097006a01a425480852142062c3d08d61054a03ac65084cd0a3a0d5459e83df1c4901164d983f48047036c010800d136622ac69391131b3a12a4042802321423b9c6b084fd09e228a4637839f08120c241f3402381b6008400689b31156444c6ce818b00b1008600680db012e01a40cd80210e820754022814d1116382c0118a2519423744412882b19122b4c5ba8ad71456132c04a84a30ad626d440f404581b6003401081d5136607f40228557205a258483040458042066c0348097008a052c3c78ef1032228946508dd11a06) (ReplayFast.packedGroup 6 0x460de840b01ce2f7473687e10636006c0068087007e22cc0088f850bde2564225835d123a0bac41085c5016100460de81ab0035002e00a82b3002a007c0de840b0036149c0068051032a41ac6b08049144a28a46e8844f09e6340c6b18b75156e11cc6ed800b03e60d4416d813b1cee00441c888b30fe6003c1f28026801706546e88b75098e102c46988790a56009c0058381039e165c1a6839280a3005400f81bd00d6009e263873f138e102c29580dd1a1625641b1893b00160764224831b11821c341174015803e271c0de840b0036149c006808707d606548358d61144e2894514844f0936127c6818d630092009c1aa8bef099600545f889791cca398c2188c4d12bd0056459840b001a17bc4ac844b19fa0d74175801501620c5c6df805b0922313433f87e0804f0034043801b0a4e13cc1948cb705b629b473b82e30402009a024c00d03ee20a4449401f837a012400f84c708163bcc04b402388160ef200fc0f902f6006c293800d010e00fc00f80231052208c5bb88d310f602a43ec8e77032632a4650865b15a62142024c1d7056605ec00d8527001a021c1f5801f032a41ac6b088291ba213d4280849f0719006e03280630562014401a8463003603fc00680871dba07b41688a291ba231bc53e8d6316ea012441785710692234477b8879013a335a024c4c308c6014403189c905620034024895512a625f46c586e1136a23cc2a187430fc21c1437f85410931018e0318065853e03ac02840638562014401a801b001a021c3c88c6505a1014615682b908c6018c0598b670292006c07f800d0562021c0688195145e27245138e2305c228a46b18a7d144a322402881f500ca209c183834307360f64405828f0bc5019600d80ff001a0ac40438195145231bc6e8846318121f643788b95048209bc58b894d0e2e269c2948369046a13dc270405188c6018c0598b670292006c07f800d0562021c0688195145e27245138e2305c228946448ec100a20db41d782d300ca389c1ec852f060a422c1068a0e80cb21e4448820480a3006c07f800d0562021c0ca8a271c463b0404d8149145229f46378a25191232847758065104e2d8c1a182d304de014404f81452116432c5074051901601420a2c2b1003603fc0068087032a28a453e8b63144e388c760809b05ea1c5c03b4065801a021c3ec86f11a8e269c5c280650e2e243a068ccab0f9e2c62059c06308c6272400d80ff001a0ac404381bd08360ae476b814b0f3e06345128d0301662e840df40b3898602cc3e7897280c70ab400d81ed08c60034158808705a237445ba814501a220bc4688b6700c60ae2068c2b908c605145e9801b001a0ac404382d11ba22dd419c8463028a2f4c00d800d0562021c1688a2918de289c71180ff06ae09bc12081ed1052208c0548b170e2e078410b81b104c203420a2c00d00360ac404382d11ba22dd40f68c5d0396118c0c74085905e0d5a00dc085053e03ac00d40858562006c01a800d010e3b740a281730312061441780850322296c5148d6304e217a20c8c08501ce05cc0c4840d0a8e0bdc6f74085801a006c76e814502e606240c2882f056200d40438195145231bc6b18571069217a40c88085094e0a3c04ec149001a00d404381951452358c2f48dd116ea289468188d1013a19747848f06813b00344688221052502160068087032a28a46b18035069229f4637882f013a02120c8c40d0a8e37bc1bf895509de09a439e41859392130c5538cef189623dc0e98184831305cc00d8edd056200d40068087039610340c480e701da03e402f84c3157e2f742f78e7e8313006c1588181806a00342a28df482ff0e4c230417383f6006a0a2c197003502760be81f30959006e00d82ac80f707cc0fb882f16c63b3c46e84ad075a087410a8a450e2e07aa00dc2b9056201ec00d8a5b1ba22dd40de809d03ae109c823409d801a018c826401b8036126c15c89ad081a075c04e857680370ae407e89ad081a01ec00682b1010e051476b814b031a28945148d0318de06d40b9879f003615dc28a8e7f1bb2197c141844d03be07847c1401b881a15bc00d4173935a402a0a2c2b901fa26b4206807b001a0ac4043882f1bd628a46378a7d068e0b3c0a281730aee11ac0d78bed037105ce2068cb51781051600680fd1bd637445ba814382f6317203dc2b900f60ab40de81d7154e33bc47b8a3880f726b415c841f00f6390209ec0fd1ac104b667f8312824303f407f8299091e0bb42e0400781f203b40068007038e3f9a08bc0ff189e32cc1768298821b272c22a40d3989e384481340c5846a0a0a05bc241162d02ce44a8c8680df3644517806e810b00340438195145237446378a7d1ac62dd410e834911a221fc256407b8562003473f856f05d233b41c9818706b501be0068191027a33da021c5270f4d00ee47b89328063124c62b844a805b470c2d5902c80372f0417b831f025a034c0bf400d801a03fc07e801b007600c44e280b300860fd41f1802d009f239c4e28085006a064c7888ca1053e2b4c2548bef176a0742021c01b0062271400680ff016600ec07e8041037a031414f80250535010607f80e7189e349c73682f7053232cc3fc8d8e806300ec00680fd0036013c4d9803105660754816804100ae0a6c44582b10a46010a02bc2510fe9010600d804f001a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c142871504f9003e009801b001621b407f800d01be289c7118ca115a628a46378a251a72021c28284a905b20d3c2b185190a3e406465f907f1462003c067825d03ae3b1c10a821d03ba078413c85d106661942007c00b001a006c0718087001e010e34c83208027002c006801b01c6021c683800f8036002c28280ff20d5002e005849b0086016c00988fe8017003400780890016466400983e32232328456987cb0035016e0fd80130086027403280438036003c33080130016164a015c69921fd004e00d800f001a02242938013029634343cf8a251942340c5698b3d050600ac78890d11a7602d42b48719026100ae007802b0086002c0de80c880af349c2848cb28087006c00680890a4e0bbc159402b8026006c007800d011234346508ad30a4e3eba009c00b233206f44568d26801f002c0068423001e004c1548e2f037a455478f40138026131c00589d10e7e00ac19680428057002c4e88013098e1cfc49d8907001e052c00d8527037a1e7c06d89d10846238c2118879196626341768bad08a20d92009c00f0296002c211800d010e00ac3c782a9006a38bc3e380131b6500ae00d800b001e00ac021852313a20034043814b0846238c2118879176a346c1768238808727441f1402b8016274421181bd0056045c471402b837a0034043800f0016108c0158d2710f232cc1cb87e305da0cbc14a835f0d960172015c00f02960034043818d144a002c21180292012006c293879f0296340c1428c6d1a7200344c58657131a2514008c5a722c1003e00584230056003c263800b0846006c0de88ad0a560e040ba81cf1b7e33f418d855b088e0f0c1df80d705da0be43f0400f8016003c008801318fe108c586401381fa03e407380350016006c0de8df501a62d0c64b80131cee02ba009c01b006a00346fa8b3718da2d0c5348a510f22149c07c80ed010e080c4fc825313ce004c0be40118016108c008802b937244ca008c00b037a22b400889c51a4d004600680870016003c00d80351bea2d0c517818d027606f40eb88ad0846123c73283191eb60e0c6df8b412185003e4e8872480170034008800f0112002c6868dd116ea010a005c01101f2003c005805b00d200ac39c89b5164e23cc56e805680d303d4036405b802203e4007802b001626cc00d87ad013e2fbc7aa87e10576245425b895513b2016c2ac8445090a40ec0d1405b93661eb448a805b096d00ae006882f0112006c0bd80b119222ddc64b80a2801f004407e800b0036003400780930f1e030401580d10a46222c07d806915a629946f487071a66113c23984d106a9034620581208183003404380351e21024e007800b018207ec04940c1801a003c162801b0022002c01589b3018203ec56981090f9503064d980e7001a102c45d83b51cda2f7407087e105e624543a1402b83f6003e00880fd0566003c005802b007d01460ef8b308057006c00680871a1a37445ba8ca115a6052c0bd87f1063a3244428888310520bfa007c00b002203f401f82b3001a021c00d817b001e052429180fb19522b4c27a8501023215aa007c01101fa002c07383b51176102c4dd805118763d6c62281cf0342003c49b802b04d9014620582e9053100460068051011220bc0ca8ca1167a03040248f8b00223bc411090d10172386a008c051001a20bc00d8f8b10f202240ca8dd116ea02c4008800b01a20c540dd40d1801a0224417889303e63e2c43c8049032a37445ba80b11452358c7a083a91016089439840c180a2003404481951ba22dd405880110016030406e888b01a10376826800c81a3027c3d689bb10f22fbc39f89bb15ba3a843f040c18022002c028800d011206546e88b750162030400d814105650306060873f137630ec25f88f71ba903063d680b393762662058c14300190046028800b00360044204818a8023006c0288661001600448df40a5801a078c32385e280b7154c16e40518016016c0288093898e23fa028c1fb00a1016e00d8051001600340438035081200440ca8049136632845698b3d0f8e0964110877f0f162c5c362827b17de0aec28a8d6105be133c02d81491ed6346a028c00b00a2024c04e409f92a626ec4578f3f1e85027639f89bb0235025e39f89bb1c3e2efc0ed409380a201960eb82b280c71a3c3788a87196e0dec0ef823304f9017e3d688bb0181016e2058c3b18960ba40bf40518016004401fc9bb1249007e27982de803b0b0c00d40118036003404381951ba22dd46508ad302f6235c469804910a2208c0eb82ff00360034043819519422b4c4288a2918de289c6348b03108220fc0f18267045a176c00884a5003a2dec36288f103c225c410b809303523b1a008c00d010e06545148c6f0036327410e821b0a02078436b400b80360034293800b0f22007c07680f901fa00440448017105e07ec02f803f093a128c0ac8b7700870a2462e403f80360a240214011803e03f40de85550022007e005800d004e022400f4027801a06540248ca11ba22cf45ba8df504b208843898b171b2202941a8401f8016006c0c081bd01d6007c0a5888706dd007e3f9848e8017002c00a80f901fa0acc006882f0036149c7d784a915a6010c6508c8303ee07cc2cf8eb4802b003441780890036149c8358d6100923e2c227849d09521a0c65b84f30565002e00580fd0566) (ReplayFast.packedGroup 6 0x13cc27f80130952003404480fd1bd628a463781b5144a3224013805d029a22645158125022a2ab202ec9d9001e017400989d10d32006c4708621113e23cc8cf850880bb006c00984a9001a03f46f58ca115a628f2013c00b054e002c15080270036004c254800d01120a5a02bc29d0c9d009e0058027054101265fc8d4c804f003c4e8801b0026141c4ec83e30036015c6938c5519662ecc78e400f80160a9c009800d0016003c013804906a60a82024c01b095200344178089001628a46508dd118de29f45698b7500f60d142b183d111a1009e007801300160a8400d84a9001a20bc044800b01fa37ac27f84f3145237446378a7d1ac62dd403d8b630652351c08e400f80160a8400d8013001a002c07e8341138e009c00787b100920afc4b540498016155c3d880b2804f0034417801b011203f46f58a2914fa12a41a28d6318de002c27f84f307de1c5c5e282610429004e00582a700160a8400989d10e4a108c00d800d010e009c005806101ce061c18f8049029a3ecc3d08a251cc2322443c83f70a4a34f474d83dc8093274421181fe8027002c150801b001a002c03080e7004e003c0c381d70026051c080400f8036003404381951ba22dd46508ad31a2a03bc024851b094a003a013c00b054e002c150801b001a002c03080e7010e009c0ca8a2918de2894644850709fe061c18f84f3138e01742118725029a398443c83f7022a04942928d1b07ba0d9c1808bc5077e0d8c175849b026606d410a80bb0d8a30cc1858d4680bb006c27984ff001a002c03080e7004e00fe00d800d010e06546e88b75067204bc28e8cb71a8e3cf41cc402780160a8400d800d0016018428384ff030e13cc4e3816900360034005806101ce021c0ca8dd116ea328456980130092003a009c9c70816002c00680a1011e3dea007c01b001a15cc65b868311a623540f98f3c8017006c005800f004e03fc0098ea519422b4c0de87cb093623fa00ac1ed18b9003e009800b0036003c07f8ea519422b4c232400f801603fc009801b22fa004c0de801b001614144d9889d001603fc009801b22fa002c00d8503001a03fc0098ea519422b4c291800f10a205c2009c00f002600548aa803f004e0174005801501fe0034044819519422b4c5148d6318de289c711800f003600d42548349043608740f080650ac6146416580eb04b208840fa828f12ea364414386f080cb003400a8089003612a400580ff032a28a4637800f006a086c0f081dd043a358c1a4857114fa289c581850309e213f47128cb707de06a45748345067e3b1c41383a505a633a430681e280bb26d402e8c3b097e23fa02ec8ab1352255439c8ad6807f002c07f800d011206546508b3d15a6003c00d906b1bea02d427884fd0e261c641108aac802b003c0fd8013082e003c00689c501b1004e005800d0026022404240138026131c00a88ff004f07ec0074015801e002c07f800d004e005438987190bba067c5bb822100dd0056006800f001603fc013807d003602fc27e84f10f2207b46fa8c671cce31ec414887b0479004e007801b001607b407f800d010e072401a80df01820d5c0248a27194237444118e2315a62cf45ba885101861f1c46984f10f160ee47a0400f801e0054159400f8026002c00d803f0866003404480ff1d4a32845698a2914fa28946448523029206f400784a90ac613c4823882f098a3b9201fc013037a003c01f401d93b224ea00ac00b01fe004c7528ca115a63e3c00d401380260acc00789c7003a005402e80650016004c034849b012d01a600680891d6e006a032c14b001603fc0068089032a2894681801b0a4e06fc3cf80c480bb017400ac00b003a03fc0068089032a37445ba8ca115a628a46b18a7d144e2c0c7118a5d00261cfc007801b03da005441788d10566140c04d83b307623f74421806505aa220c05280b903521f6412e9019038a158c132849d064d019643c87311e8220341a2401d80261cfc007801b0016131c00e82b30a06025c005801b017e003200ec9c700f1004e00789c70036002c006808701be289c5148ca11ba2388c53e8ad316ea004c254801d0ac61454293806517f627644da89a90aa62bba032c01b01fe00340f6882f08760ec41a288d106ce240a00ec013001e271c005801b09e2007403281bf2371019600e805d801e016e4e38272803b003c0058013138e03fc00a91b880270034005801b01be32845698a251a06289c711800f01fe004c00e805b1b3a105c708810d0a4e1e7c0a585630506126c02e84cb09b6112c1d58cfd059e0d7202ec01b0a4e003400580df144a340c0a5879f0506376c10581e103be32845698d971452358c5138b03010e03fc16f841308862d6c2d38a550e9608fc362820f04ba0c4441885e880b7004c006800b0036037c6e88b7519422b4c5138e23010e030a009c00d0016006c06f8a2518da340c007850309e213f4009849f0ac20b7c5cc8b8900b636740868ddb0f3e104c0a581e10506169c4898c610e963a2a02dc01b001613f42788013093e32dc00680df1ba22dd4043800f01fe07b402488d301721a0c6af4013801a021c00789c7124a006c00580ff0a4e3582007c0650036002c282886d01fe003404380e301be289c5128a291942388c6818d6315a6003c0a485231d8633d46cb82df093e12a40af820b0e3a)) (q (ReplayFast.packedGroup 6 0x31b46378d63190626344c5879f110e015402388cd01ce03042d38018818307cc0fb88870f3e01541d68ab3004e2dfc0da8913162e10f422080c081cf139448480270759011e3cf88871052208c02381b502ba055c0738fab043607847a440e78dda175474f864e8043037400d89c7001600e403d8099013e00cc0038ec90ace168c4ac8acd08920dfc69c8d410cae008409d803e81c70334555408d980a0eb202bc0ab01c6006c0058039001e02ec3cf888701ba13cc27f805500ae127c16f832908862e645c48027150e0ddc04688d516ee2dac5b78a6918da358c4c6898b09ca030448987d7129d023665b88871052208c79e809503e608245b68b6b04de212c69c8c6d1292193c4c685a51ea5015e27f84f30f3e221c06e8d4f0ad602344118057159a07cc4c6898b1a063cf48b08b950ac9038e00d8887001600e40558033000e1e7c2d18d4f0ad62b345698d3918da320c327898d11a6082440181f7178d030612282370f3e0154013865f0502055c8b08c050b4e08045ce864e80ab083c7dc815100a902363cf888709e613fc04688cd16ee2dac5b78a5114d234e46368d631f72263407186ed0e3a039c3e980c081cf13fc279879f01821f5c2d3890b0c9e091458b40c1a2c20302071c79f07423eac602832903be038a046c4ff09e61e7c44388291046015c4c69161011a038e0608a6318de098410c40c184b60a02046c6ed0bb6175438e829d0c9e2c245888b0314d2078c12b828080af208c4148bad175229445348d6b1f72011c77d81b50baa1c5c02b40478bb2009c32782090151009602383c1004a0232020c2eb00ed008606080410b7a16fc0c188c1207d006e04d801b009201ec8ce80b917ba39b403e80210fc100e60058527015500ce04f807b0132126c0038ec906c60d943fd803300721062070c0f306d60ec206fc1510ca902761008c04810b01ec042836306320272025c2e9009646b206ec1fb0055036e4c683dd1022458206cc05d1a2d00be051809f000e04ac00480c1015e00fa003c007005d035e003875081a7001c2c240d1800e3dca067c0070dc5032600381a4818f001c7c340c5800e457a061c00708d103060038ee2817f001c3bc40bb800e08a205cc007239902d6003890c8167001c4fd40b1800e2fa2057c0071e9902b600382bc8157001c15540a5800e048a051c00708410286003840e8123001c048409f800e02aa04ec0070221026e003869a8133001c3564097800e1a5a049c0070d61023e00386ae8113001c34e4087800e30e2042c007181901f60038bae80f7001c20a4079800e10ba03bc00702cd01be0038c3e80db001c1574069800e3492032c00705690186003841c80bb001c214404f800e3062025c00716350126003816e808f001c0b54041800e047a01fc007035900f60038668804b001c5d78381081e00941ff402b800e075c4eb4027810201d46024025869a19a200dc0071dc6044c5d788fa8027001c151400f800e275a006cbc710064252005c2c1000f001c005829b01d6003a003c01b001a004c06f8ca115a6001c0159188800f003400d801301be328456980ff004a001c007800b004e00ac2b4851702c100ae007822104b2003400d801301be328459e80ff004a00d404384f1005643441ef86c51c4a0b7c28e8d608057003c01a800d0026037c6508b3d0f8e1dfc003802b1366002c01e4027801a006c00980df1ba22dd46508ad3144e388c07f8025010e030c27884fd007d004e003802b1366006c0138025001e002c00680130096013c3dc803d8aea25f2013c01b004a001c0078035001a021c005806101ce06546508dd1167a2dd401589b302ee0ce43e3825904422fbc01383df0152115a013c77f000e003c006800b005626cc2ba82bb0f4a3c341e686e717ee26743a14025801a021c007801b004a037c5148c6f004e12a41f38ca1167a2b4c07f8007006a062c8508faf07be4632013c00d004a037c6e88b75000e003c0fd8d9d03da234c43c8cd6804b001c0058557001e00d400d800d004a00ac4d983e30e421f1c3bf8bef1e4625844a98048804b001c0058557001e003400d80610816004c0fd812913663fac5f78960800f003c01a800d010e006c02080270a4a011c254803d004a3ebc6638ad115a61e0c3c48d631942375c00340478056003c00d8041004e004c2928035001a021c005806101ce34546b0849f094a0d5426784d304b208840ce8b8a8083003c00d800d01be32845698b3d0131009e0158027007a011c4e28040808f00ac013803d01f203b40078013006a002c02380ac807b003c00d800d010e031c0ca4027801e006c0098035001a021c0058061004e04a45148ca1007a31bc6b18ad3167a15cc3e3825904421e343c48d911b622b9c1f3821719d2129436b402b83f6003a013c00b0036003403080e70329004e00d82cd001f002c153800b0542006c0078503001a037c6508ad3001604dc8c48060801f002c153800b0542006c00984a9001a043c007801b002612a4006808901fa37ac5148c6f036a358c53e802713a213fc279805d0056239c0328329196e291409e8069068a139403b83d1162e1d1467d4069945231bc5128d39003612a400680890016209c41686f111220bf410486530de616a42ea8d6e80cb03f400d8013001a37ac6508ad3004e14747d7405d8036) (ReplayFast.packedGroup 6 0x6600082eb05da0ba403b89610cf5005e3cd80e6802b0d6412f8f4b0666194a001c4a90a06041c2b18acf159a2b447118d0314fa004c012808b00ae00e40019090802706c40414003905a209c6bd4001802a000400c878d0006007401b8012802b0054009c0170025005600f8015003a148400080190f1a005c00184a9006a022c3e380eb16862cf45288c9715e608748c488db08b229140d48164802b007428d85210a4a000400c878d0006037405d84a9006a1f1c5a18b3d14a22a0c64b8af32312007c390808b138a00540148355196e0fbc7d58a6d07f9007e001801d003202ec000878d006a1f1c5a18c9723122cf464185250a42005c06e80c91c6a0bec09f8068803302ac00bc0bb0032007400b8002803302b406e89c700021e7c00e852700060064049800d02b63ebc5668d03191231b486488990e0e0f6c1ee898d1316049c26f81e1108e437c4a78ae316fd006600e8003095203744e380010f3e149c4438faf1a9e2b34569882f1a7231b4641873b013226344698907207e470c16485a3003100563e38d650691000600080d1000602ec254804b00d203ac000c0d1000603744e380ab0136149c00f8001015a12a47d7808b159e2b345688ad31c46340c6368c6f14fa320c00a800f00b606d4281810703ca009401080b7051500860838025000620b4413802118121e5c58b402586da07d41d840218006015c01c802111be262a010c827105a1d247a48c330105000600f80d101ba02ac29389c7000602fc05d882f09523ebc0458d4f03e22b44569887910f62204024800f014231bc53e8c83068e0d1417d83010fb2101c6df8a7109c6156c23691d3000207744f482e6803f0374192401d801600460758064801b018468b4003800601a400180eb0155000e00180dd004a003400889c5003a008400f806c8043000c06e800d138a00740ad879f1132009400885350042003c01a80530f8e12945a18b3714d2280463687070b3a036a010c0250006037400689c5003a056c3cf8899002214d42818f8f0e4e032c566836d1a06322463680390e0e197c1ee83c7212a077c4a788110041007603c801c803f03747e180ac803b022468b40118176007406e800d00f20094001801f0f2200d43e38b43167a2cdc5348d6b18da271405f80290162056c864870706620f1c32b84df0021007e06e800d00f2024c6e2401d81ba033c006c01d00da009400e8003111214d4006800f0f2200d4148804b0f8e399c411882916862cdc0f987d9192e31b416f8f911bd1003600e80031112003c3c8803505221f1c7338b3703ee07cc636800c803b02ec0018889004a00740f68070803b0094001801d0f221e7c3ce8797003e010424f802f0bae0334194402f8082127c2528535005e0ce45bb8c970ad213cc07140418a6a15ac0f88ad319060ce4017c0cd0151007e04d873b005d007600f80eb0039007e06e8003004a010424d8067093e1294444853511aa175c5bb8b6b16de13cc1948a69140231b46b18cb70072015c65d8c25009a0a0438e8717225d007606e89c700060094020849b00ce208c414801f120e007200fc8890a6a26341e58bad03e6325c3ec801f0ad1019e051809f018e0d9417582c7138e026409a8ec88083009400188890a6a15ac5668d0318da00e484a898b127e015c0f880250006012c48385350ad62b4c6418ad118de037440180411052348c19c83ad0de22e140138c0503623eac10a871703be244a02bc14f1f6d012e01a80528083027c0518099138e021c764902d207e0fe2012c0251fa6002a01cc15515d900160029128804b03744e4800b0562019c00185350f2222243e38b3718da262c49f80dd12f100861898a751725000e001802500d1000e012806d004200e4001816d166e31b47e98527004203744e2800300721e3403d8e6110f232cc4c588f3224900e603d8021115a02244724021804a01a401081ed000601047fd80388083000c3c88025004207b401c8527016a00d43e380531cce319c5a1849b093e129443d8c970ad213c465b8f3d012e027c042403980ca009607580028043000c01080a5004a01ec5ee8e6d0fc20c6c01c82b700820244247404180f60d7c020803e80730084052807b0096027c121402580f62f7473687e10636012c024919d004a36fc1bf89588043008400180bb01ba0b1c00d402580fa0e04024807b233a2be401e401b80f6130c55f8e7f05d2006a010c04b0049006e01e839300fa0d6a001c0dd0042006c005800306c22ddc64b80390ad2006c0058503001d011e10780de8007006c00581ed007201ec024800f0a06041c2b48acf15a629747118c8307660ec4395819f11a61fac1b388791102030c6df8cfd01561f64538800f020e140c0f683b10766156c26589dd000608cc1728265036602b200dc0dd00360086049832a803702ac02b80dd0036221c01089c70176002c01c879f0ad2192c5668c6d009626344c5800f120e011c24d849f094a24ec388806a8043006c055879f00960082035c823105201ac4898b7f154a252c559406b904620a4443879f00aa01ec2d281e101ce132c11a894b12b20a04054806b14ca35ac579825f0bc2055c04e40e783c2169402a8cb715561bc401382090c9e2c445288a69042e095414040c18b4a1c5c0f086fc808f1e7c4438567159a2b445698d031a72))) (q (q (ReplayFast.packedGroup 6 0x1e2c1ea400b800600140f68035033e319c5bb8b7504b208843c58c9718f60f5436288510025001e00281ed1052002c5a18b3d192e320c46980071bd21f2c32e84f105bd001e00380dd001d004e712827a8017000c4118829000e037400281ed006a1f1c12c82210f16364453b86f1001e148c19c800b06da2ddc5008c97098a0f5c42881550625003e0008394800f000c00281ed006a1e3c0b68c671cce2d0c414882310fa325c3ec885104f613c41e7400580020374002805d208d001600180110002001c2548005014a003c0098097002a2d0c64b856b0f96145405088bb0172073c05940158002000c0078013012e037400280a5000e26cc01a87c704b208843bf8bef1eaa0aec28a8faf15a6320c17d8179014239b402491790fc1004e0018005000e12a406e80350f1e05b401b8b43167a146428f8a51192e35ac641800d23120bec3e4835508b2086410e81e104ea01fc00988d3008e0232009c87d0382366c0728c04801f000c00080dd000e12a401a8d1f0e4214540b687c70efe0842006c003006a01cc0d3400781ba001c000801b136e028c5538cef11ee0ba406a40078146001c00280a5001a027c04b803f19aa02ba006c0030002001c06e80a3136600140528bdd1eaa26d467688b91705002e001887f110a1f1c12c82210f162c5c6c8829301522b9c46b91671799001e00080a301ba001c00480a50272000c0ad852302da2d0c50080c506ce255a004c0eb0005001e0518019000e0294004802306ca0e0403e4009814a00640518020800f000405181e9000b0b1c001c0ab015a003c0048001001a004c0058007012600ac0278005008a225c08385030952148c2b18acf1c4600945688c6f1606000c04586490f361e540da83111625004e00080070126361a006c001000e024c4df80d8800f003c0038009800226ec01e40078002075c002888b237d00160558001000e010c0568001000e024c00a800b001e140c0838005137612a40eb8045001a022c291815b0ac62b3c5668ad11c46322453e8013004a0024603882d1dc90056000805d1c5d001e0568007001d0026291911a800f0004004800b000a001c00a8f8d13420f1200ac0010012002c00280071376276400a8c55090a00c4264899d0075005600089bb02a624ea004c00b000a001c0048c55000227644dd80151f1a23d4499899b1e45005600089d9137600c44a980150002353449988f311ee23d43f0844b0d92205c244870e802b00044a9891517de1f82004c00113b23314085400782f6141c3dd88d2800b02ac0008005012601e47174005801e001400581ed00e20072002c0010016007429189bb0176028c01480050e760264003809f00ce034c3708009005a060c4aa905c800b007400585230052005400b8004802b000401340058176148c0ad801503ee07cc002844109e6158c56680411a7200ba002c01503e607dc0ad80bb0a46001427f803316222c2c5348a0107b60f74031830d102232dc6a3801f15120dec02a826f0f2a1b12019c1f303ee056c05d825f0066208c2d386530496012c54d8d630bbe178c38e808100ea0cca025c3db009a0f72002c15b0a46158c5668ad11a06322469c8c6f07b60f741ac825f000a00be2d3824d0ca500160f981f7075a018c5598b17087a29cc38e8005062500560ad80bb0a460054220843f046a13cc2b18acd15a22b4c6818c891a7231bc641827d07b60d6412f88d103ba02f44118fab01ed00560ad80bb0a46012c581801515862ddc5b58a691402325c69c83db07ba158c1ac825f09fe00bc02680e900a2078c1378dfd1d25014608180f104ae014413e404d861a169c65b865315123a4a017c209084a0dd42d481c7005d005605d804b1606056c2918823105200542b184ff009a2c445348a0107b60f7403183750412096c131827d03c60804028404d9052208c5818033041210942e9802f84c6078a00ac82902b62b345688c891a7231bc1ed835904be02f40028fab005e09bc00a402f82b600ba025c15b0a46292c5308a99159e2c245b683db0ac60d6412f88d109fe208c41480bd00c600be21283750bb23bea00bc001003a002c2918029002e009e4ec80d6802f002c05d849f094a007400b81f703e600bc65b8f3d004d00be0ad849f0a4608d402085a7049a194c5888b0b14d228046b1819904fa0f74610879b0f2a00ba020c00102b630243788b85122200cc5888b0b14d2007c1378337033100ce604826f064500be0ee8207038e33fa013c15b0176148c16f87d90b4e0904137824d139e009a00bc01d02b6002c05d849f0a46005c5618b7716d62dbc5348a011a72358c1ee835904be09bc01386c5046a30844f8827d03ba081c0e3812c802f000400e800b0176148c014802f1052208c291824104de005a014c00b02f6469a00ec00f005200ac00e800b03da234c63a8dfe805300ac0198029015900ce000803300b100f64ec806e8053002c252849f0051009e24f84a505be2aac362879b09ca0154013402f899627643704017893e129416f86c50e2e005a014c00100560074083800b0a0607b44698b6d16ee2dac5b78e23192e34e41d8917504f6135428a90191712017c544824104de1b1400f879b122212843eb837c803b00044dd801d17ee15344aa8c41082100864f08bf6803f1e6c060401d803201ec1b2803d00f9) (ReplayFast.packedGroup 4 0x298c4008019921e281a00ac563159e388c070834f19750036001822101d609643c780071dba004425480050016148c01a80f3020a23ac3838a631a0631bc566800d0432365c69a400f8006002c0ad878f000e3b7400884a9000a148c01a808b04b208840078017162e00546498e250ac62b3c5688e2314fa00941454015905a209c00a40178006001c76e80110952002c291803503c23c1c526821a802b000c1108259162e364460482fd1122004e5888a01196100460008003000e07ec4da8163000201e44dc90591269003e001822104b2056c0038edd000a03cc082827711d61c1c5328d6b0ca216a42a8400b8002001c4dc8001000e22ac03088e2800f000c00880010006002c00281ed000e209441584a9002600543c5800f16722d0c59e8e2314a2325c641800d231221443e588d309e238947a083730771003e0018007002a1e14005882b006a096400b800f02f1005e0008007002603741ca40158002000c00984a9001620ac412882f000a07b401a87c7006e399c59c8b430a3e148c7118b0314a2325c7a0800d231221044218e2515be0dcc1d782d305ad004e001800b10562094002878f02da00dc5a18b3d0a32147c64b8c83012a13f48c440078002002c00380dd0709003e0018005006a2ddc5ba8c9718f621446f487c71c4a)) (q (ReplayFast.packedGroup 3 0x26e4002878f02b6003c0478259044200546c8800d03f209344708879002622a200ac001001e001c4dc80dd136a40fc053400d800600040058035000e3b7400280110952003464a822104b2056c3c785231422364458b8b7f002a38940ef83030e0e2d1c531889700310036001800d01d60964005815b000e3b7400884a9000a148c01a801b03c23c1c00b8a6114c6340c03f80730676388c6378acd075e08646cb836b1a69006e001822104b21e3c0038edd002212a4002800b0a46364458b801b1c4a158c00a8acd1a0600e200dc003000209641108a1116fe002c0ad878f000e3b7400884a90a46077c1818707168e) (ReplayFast.packedGroup 1 0x5d8001001201a2000c001000e000c63f80890c89000e00180010022001c76e800b0a46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688663 : (runProg 6 (evenMask 217) (s688663,get4 s688663 0) p688663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  intro h24 h40 h46 h60 h64 h80 h94 h109 h116 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u25 := Z1254
  have u89 := Z1255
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
  have u124 := (R Z3914 u60 60)
  have good : Claims4 f s688663 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2576 49),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z567,Z3339,Z567,Z567⟩,Z1196,Z1871⟩,⟨⟨Z156,Z2792,Z156,Z156⟩,⟨(R Z747 u16 16),Z3514,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u25 Z1357 25),Z2025⟩,⟨⟨Z264,Z2990,Z264,Z264⟩,⟨Z936,Z3671,Z936,Z936⟩,Z1513,(R u105 Z2198 105)⟩,⟨⟨Z350,Z3226,Z350,Z350⟩,⟨Z1071,Z3853,Z1071,Z1071⟩,Z1727,Z2384⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2626 u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u80 Z596 80),Z3388,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1239,Z1924⟩,⟨⟨Z181,Z2817,Z181,Z181⟩,⟨(R u80 Z807 80),Z3543,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1402,Z2068⟩,⟨⟨Z286,Z3043,Z286,Z286⟩,⟨Z972,Z3719,Z972,Z972⟩,Z1560,(R Z2244 u60 60)⟩,⟨⟨Z391,Z3253,Z391,Z391⟩,⟨Z1105,Z3879,Z1105,Z1105⟩,(R Z1763 u97 97),Z2403⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2693 49),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z644 u9 9),Z3425,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1261 25),(R (R Z1975 u110 110) u118 118)⟩,⟨⟨(R u1 Z200 1),Z2836,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u80 Z823 80),Z3598,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1437,(R u41 Z2086 41)⟩,⟨⟨Z304,Z3107,Z304,Z304⟩,⟨(R Z1011 u24 24),Z3763,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1585,(R u124 Z2269 124)⟩,⟨⟨Z479,Z3299,Z479,Z479⟩,⟨(R Z1144 u118 118),Z3908,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1808,(R Z2434 u109 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2743,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u46 Z690 46),Z3462,(R u46 Z690 46),(R u46 Z690 46)⟩,(R u89 Z1317 89),Z2007⟩,⟨⟨(R u65 Z238 65),(R (R Z2887 u116 116) u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z903,Z3641,Z903,Z903⟩,Z1471,(R u105 Z2152 105)⟩,⟨⟨Z329,Z3158,Z329,Z329⟩,⟨(R Z1039 u116 116),Z3813,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1607,(R u46 Z2338 46)⟩,⟨⟨Z519,Z3320,Z519,Z519⟩,Z1175,(R Z1840 u40 40),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2586 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z574,Z3345,Z574,Z574⟩,Z1200,Z1881⟩,⟨⟨Z160,Z2796,Z160,Z160⟩,⟨(R u80 Z752 80),Z3522,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u89 Z1370 89),Z2029⟩,⟨⟨Z268,Z3016,Z268,Z268⟩,⟨Z944,Z3682,Z944,Z944⟩,Z1517,(R u105 Z2208 105)⟩,⟨⟨Z354,(R Z3234 u64 64),Z354,Z354⟩,⟨Z1078,Z3857,Z1078,Z1078⟩,Z1749,Z2388⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2640,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u80 Z604 80),Z3394,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1243,Z1934⟩,⟨⟨Z185,Z2821,Z185,Z185⟩,⟨(R u80 Z811 80),Z3559,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1411,Z2072⟩,⟨⟨Z290,(R u124 Z3082 124),Z290,Z290⟩,⟨(R Z983 u81 81),Z3742,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1567,(R u124 Z2257 124)⟩,⟨⟨(R u80 Z397 80),Z3259,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1115,Z3884,Z1115,Z1115⟩,Z1772,Z2414⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u49 Z2700 49),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z658,Z3432,Z658,Z658⟩,(R u89 Z1277 89),Z1991⟩,⟨⟨(R u1 Z207 1),Z2840,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u80 Z827 80),Z3608,(R u80 Z827 80),(R u80 Z827 80)⟩,Z1441,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z308,Z3119,Z308,Z308⟩,⟨Z1016,Z3769,Z1016,Z1016⟩,Z1589,(R u46 (R u41 Z2282 41) 46)⟩,⟨⟨Z496,(R u124 Z3303 124),Z496,Z496⟩,⟨Z1148,Z3915,Z1148,Z1148⟩,(R Z1812 u97 97),(R u80 Z2468 80)⟩⟩,⟨⟨⟨Z139,Z2747,Z139,Z139⟩,⟨(R u80 Z699 80),Z3467,(R u80 Z699 80),(R u80 Z699 80)⟩,(R u89 Z1324 89),Z2012⟩,⟨⟨Z249,(R Z2891 u116 116),Z249,Z249⟩,⟨Z920,Z3649,Z920,Z920⟩,(R u89 Z1490 89),(R u41 Z2171 41)⟩,⟨⟨Z333,(R u46 Z3168 46),Z333,Z333⟩,⟨Z1044,Z3823,Z1044,Z1044⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u46 Z2342 46)⟩,⟨⟨(R Z536 u9 9),Z3324,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1179,(R Z1844 u40 40),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2590 49),Z35,Z35⟩,⟨Z581,Z3363,Z581,Z581⟩,Z1231,(R Z1897 u33 33)⟩,⟨⟨Z173,Z2803,Z173,Z173⟩,⟨(R u80 Z756 80),Z3531,(R u80 Z756 80),(R u80 Z756 80)⟩,(R u89 Z1380 89),Z2060⟩,⟨⟨Z275,(R (R Z3021 u57 57) u60 60),Z275,Z275⟩,⟨(R Z958 u17 17),Z3688,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1523,Z2223⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3239,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1089 u81 81),Z3868,(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z1753,Z2392⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2650 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z618,Z3412,Z618,Z618⟩,Z1247,(R Z1947 u40 40)⟩,⟨⟨Z189,Z2828,Z189,Z189⟩,⟨(R u80 Z815 80),Z3568,(R u80 Z815 80),(R u80 Z815 80)⟩,Z1428,Z2076⟩,⟨⟨Z294,(R u124 Z3097 124),Z294,Z294⟩,⟨Z992,Z3752,Z992,Z992⟩,Z1571,(R u124 Z2261 124)⟩,⟨⟨Z470,Z3263,Z470,Z470⟩,⟨(R Z1119 u24 24),Z3896,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R Z1789 u33 33),Z2418⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u113 Z2720 113),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z671,Z3439,Z671,Z671⟩,(R u25 Z1290 25),(R Z1999 u40 40)⟩,⟨⟨Z218,(R (R Z2863 u24 24) u40 40),Z218,Z218⟩,⟨Z894,Z3616,Z894,Z894⟩,(R u25 Z1453 25),(R u41 Z2121 41)⟩,⟨⟨Z315,(R Z3131 u57 57),Z315,Z315⟩,⟨Z1021,Z3776,Z1021,Z1021⟩,Z1596,(R u41 Z2289 41)⟩,⟨⟨Z503,(R u124 Z3307 124),Z503,Z503⟩,Z1166,Z1820,(R Z2482 u110 110)⟩⟩,⟨⟨⟨Z148,Z2752,Z148,Z148⟩,⟨Z736,Z3496,Z736,Z736⟩,(R u25 Z1343 25),Z2017⟩,⟨⟨Z256,(R (R Z2970 u57 57) u60 60),Z256,Z256⟩,⟨Z924,Z3654,Z924,Z924⟩,Z1502,Z2177⟩,⟨⟨Z340,(R Z3180 u64 64),Z340,Z340⟩,⟨Z1052,Z3829,Z1052,Z1052⟩,(R u80 Z1640 80),(R u46 Z2346 46)⟩,⟨⟨Z548,Z3328,Z548,Z548⟩,Z1185,Z1859,(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u113 Z2614 113),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z588 u16 16),Z3380,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1235,Z1913⟩,⟨⟨Z177,Z2807,Z177,Z177⟩,⟨Z776,Z3538,Z776,Z776⟩,Z1392,Z2064⟩,⟨⟨Z282,(R u124 Z3032 124),Z282,Z282⟩,⟨Z968,Z3703,Z968,Z968⟩,Z1556,Z2234⟩,⟨⟨Z382,Z3248,Z382,Z382⟩,⟨Z1095,Z3872,Z1095,Z1095⟩,Z1757,Z2399⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u49 Z2686 49),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z632,Z3418,Z632,Z632⟩,Z1252,Z1963⟩,⟨⟨Z193,Z2832,Z193,Z193⟩,⟨(R u80 Z819 80),Z3585,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u124 Z1433 124),Z2080⟩,⟨⟨Z299,(R u124 (R Z3102 u116 116) 124),Z299,Z299⟩,⟨Z1004,Z3759,Z1004,Z1004⟩,Z1581,(R u124 Z2265 124)⟩,⟨⟨Z474,(R u124 Z3295 124),Z474,Z474⟩,⟨Z1127,Z3902,Z1127,Z1127⟩,Z1798,Z2428⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2731 u118 118),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u46 Z680 46),Z3447,(R u46 Z680 46),(R u46 Z680 46)⟩,(R u25 Z1294 25),Z2003⟩,⟨⟨(R u65 Z231 65),Z2874,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z898,Z3620,Z898,Z898⟩,(R u25 Z1460 25),(R u105 Z2145 105)⟩,⟨⟨Z319,Z3146,Z319,Z319⟩,⟨Z1032,Z3799,Z1032,Z1032⟩,Z1600,(R u46 Z2331 46)⟩,⟨⟨(R Z510 u73 73),Z3314,(R Z510 u73 73),(R Z510 u73 73)⟩,(R Z1171 u24 24),Z1828,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨Z152,Z2787,Z152,Z152⟩,⟨Z743,Z3505,Z743,Z743⟩,(R u25 Z1353 25),Z2021⟩,⟨⟨Z260,(R u124 Z2986 124),Z260,Z260⟩,⟨Z928,Z3665,Z928,Z928⟩,Z1509,(R u41 Z2185 41)⟩,⟨⟨Z344,(R (R (R Z3208 u94 94) u110 110) u118 118),Z344,Z344⟩,⟨(R Z1065 u17 17),Z3848,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1712,(R u46 Z2350 46)⟩,⟨⟨(R Z561 u73 73),Z3333,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1190,(R Z1867 u116 116),(R u113 Z2557 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2577 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z568,Z3340,Z568,Z568⟩,Z1197,Z1873⟩,⟨⟨Z157,Z2793,Z157,Z157⟩,⟨(R Z748 u16 16),Z3515,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1366,Z2026⟩,⟨⟨Z265,Z2991,Z265,Z265⟩,⟨Z941,Z3672,Z941,Z941⟩,Z1514,(R u105 Z2199 105)⟩,⟨⟨Z351,Z3231,Z351,Z351⟩,⟨Z1072,Z3854,Z1072,Z1072⟩,(R Z1733 u33 33),Z2385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2634,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u80 Z597 80),Z3390,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1240,Z1930⟩,⟨⟨Z182,Z2818,Z182,Z182⟩,⟨(R u80 Z808 80),Z3553,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1405,Z2069⟩,⟨⟨Z287,Z3045,Z287,Z287⟩,⟨Z980,Z3726,Z980,Z980⟩,Z1561,(R Z2247 u60 60)⟩,⟨⟨(R u80 Z393 80),Z3254,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1112,Z3880,Z1112,Z1112⟩,Z1765,Z2405⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2694 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z646,Z3427,Z646,Z646⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R Z1976 u110 110) u118 118)⟩,⟨⟨(R u1 Z201 1),Z2837,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u80 Z824 80),Z3601,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u124 Z1438 124),(R u41 Z2090 41)⟩,⟨⟨Z305,Z3108,Z305,Z305⟩,⟨(R Z1012 u24 24),Z3764,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1586,Z2271⟩,⟨⟨(R Z480 u9 9),Z3300,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R (R Z1145 u94 94) u118 118),Z3909,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1809,Z2435⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2744,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u46 Z691 46),Z3463,(R u46 Z691 46),(R u46 Z691 46)⟩,(R u89 Z1318 89),Z2009⟩,⟨⟨(R u65 Z239 65),(R (R Z2888 u116 116) u118 118),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z905 u17 17),Z3642,(R Z905 u17 17),(R Z905 u17 17)⟩,(R u89 Z1484 89),(R u105 Z2153 105)⟩,⟨⟨Z330,(R u46 Z3164 46),Z330,Z330⟩,⟨(R Z1040 u116 116),Z3814,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R (R Z1627 u16 16) u24 24),(R u46 Z2339 46)⟩,⟨⟨Z522,Z3321,Z522,Z522⟩,Z1176,(R Z1841 u40 40),Z2522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2587 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z575,Z3351,Z575,Z575⟩,Z1228,Z1886⟩,⟨⟨Z161,Z2797,Z161,Z161⟩,⟨(R u80 Z753 80),Z3524,(R u80 Z753 80),(R u80 Z753 80)⟩,(R u89 Z1371 89),Z2057⟩,⟨⟨Z269,Z3017,Z269,Z269⟩,⟨Z953,Z3683,Z953,Z953⟩,Z1518,(R u105 Z2210 105)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3235 u64 64),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1082,Z3861,Z1082,Z1082⟩,Z1750,Z2389⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u80 Z608 80),Z3395,(R u80 Z608 80),(R u80 Z608 80)⟩,Z1244,(R u46 Z1941 46)⟩,⟨⟨Z186,Z2822,Z186,Z186⟩,⟨(R u80 Z812 80),Z3560,(R u80 Z812 80),(R u80 Z812 80)⟩,(R Z1418 u60 60),Z2073⟩,⟨⟨Z291,(R u124 Z3088 124),Z291,Z291⟩,⟨(R Z986 u81 81),Z3745,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1568,Z2258⟩,⟨⟨(R u80 Z399 80),Z3260,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R Z1116 u24 24),Z3885,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1774,Z2415⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2705,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z666 u73 73) u109 109),Z3433,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1994⟩,⟨⟨(R u1 Z211 1),Z2841,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u80 Z828 80),Z3613,(R u80 Z828 80),(R u80 Z828 80)⟩,Z1447,Z2117⟩,⟨⟨Z309,Z3120,Z309,Z309⟩,⟨Z1017,Z3771,Z1017,Z1017⟩,Z1593,(R u46 (R u41 Z2283 41) 46)⟩,⟨⟨Z497,Z3304,Z497,Z497⟩,⟨Z1161,Z3916,Z1161,Z1161⟩,(R Z1815 u97 97),(R u80 Z2470 80)⟩⟩,⟨⟨⟨Z141,Z2748,Z141,Z141⟩,⟨(R u80 Z708 80),Z3488,(R u80 Z708 80),(R u80 Z708 80)⟩,(R Z1340 u94 94),Z2014⟩,⟨⟨Z250,(R (R Z2892 u116 116) u118 118),Z250,Z250⟩,⟨Z921,Z3651,Z921,Z921⟩,(R u89 Z1491 89),(R u41 Z2172 41)⟩,⟨⟨Z334,(R u46 Z3175 46),Z334,Z334⟩,⟨Z1045,Z3826,Z1045,Z1045⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u46 Z2343 46)⟩,⟨⟨(R Z538 u9 9),Z3325,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1180,Z1845,(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2591 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z585,Z3372,Z585,Z585⟩,Z1232,Z1900⟩,⟨⟨Z174,Z2804,Z174,Z174⟩,⟨(R u80 Z757 80),Z3533,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u89 Z1381 89),Z2061⟩,⟨⟨Z276,(R (R Z3023 u57 57) u60 60),Z276,Z276⟩,⟨(R Z960 u17 17),Z3697,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1525,Z2228⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3243,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1091 u81 81),Z3869,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1754,Z2396⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2652 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z620,Z3413,Z620,Z620⟩,Z1248,Z1951⟩,⟨⟨Z190,Z2829,Z190,Z190⟩,⟨(R u80 Z816 80),Z3575,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u124 Z1429 124),Z2077⟩,⟨⟨Z295,(R u124 (R Z3099 u116 116) 124),Z295,Z295⟩,⟨Z993,Z3753,Z993,Z993⟩,Z1572,Z2262⟩,⟨⟨Z471,(R u124 Z3291 124),Z471,Z471⟩,⟨(R Z1121 u24 24),Z3897,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R Z1791 u33 33),Z2425⟩⟩,⟨⟨⟨Z113,(R u113 Z2724 113),Z113,Z113⟩,⟨Z676,Z3443,Z676,Z676⟩,(R u25 Z1291 25),(R Z2000 u40 40)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z895,Z3617,Z895,Z895⟩,(R u25 Z1454 25),(R u46 (R u41 Z2122 41) 46)⟩,⟨⟨Z316,Z3133,Z316,Z316⟩,⟨Z1026,Z3783,Z1026,Z1026⟩,Z1597,(R u41 Z2293 41)⟩,⟨⟨Z504,(R u124 Z3308 124),Z504,Z504⟩,Z1168,Z1821,(R u49 Z2490 49)⟩⟩,⟨⟨⟨Z149,Z2753,Z149,Z149⟩,⟨Z737,Z3500,Z737,Z737⟩,(R u25 Z1344 25),Z2018⟩,⟨⟨Z257,(R u124 Z2983 124),Z257,Z257⟩,⟨Z925,Z3656,Z925,Z925⟩,Z1503,(R u41 Z2181 41)⟩,⟨⟨Z341,Z3185,Z341,Z341⟩,⟨Z1056,Z3830,Z1056,Z1056⟩,(R u80 Z1649 80),(R u46 Z2347 46)⟩,⟨⟨Z555,Z3330,Z555,Z555⟩,Z1186,Z1862,(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u113 Z2615 113),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z590 u16 16),Z3384,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1236,(R (R Z1918 u97 97) u109 109)⟩,⟨⟨Z178,Z2813,Z178,Z178⟩,⟨(R u80 Z804 80),Z3539,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1394,Z2065⟩,⟨⟨Z283,(R u124 Z3033 124),Z283,Z283⟩,⟨Z969,Z3704,Z969,Z969⟩,Z1557,Z2236⟩,⟨⟨(R u80 Z384 80),Z3249,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1102,Z3874,Z1102,Z1102⟩,(R Z1760 u97 97),Z2400⟩⟩,⟨⟨⟨Z87,(R u49 Z2687 49),Z87,Z87⟩,⟨Z633,Z3420,Z633,Z633⟩,Z1253,(R (R Z1971 u110 110) u118 118)⟩,⟨⟨Z194,Z2833,Z194,Z194⟩,⟨(R u80 Z820 80),Z3587,(R u80 Z820 80),(R u80 Z820 80)⟩,Z1434,Z2081⟩,⟨⟨Z300,(R u124 (R Z3103 u116 116) 124),Z300,Z300⟩,⟨Z1005,Z3760,Z1005,Z1005⟩,Z1582,(R u124 Z2266 124)⟩,⟨⟨Z475,(R u124 Z3296 124),Z475,Z475⟩,⟨Z1133,Z3903,Z1133,Z1133⟩,Z1799,(R Z2430 u109 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2736,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u46 Z681 46),Z3449,(R u46 Z681 46),(R u46 Z681 46)⟩,(R u25 Z1296 25),Z2004⟩,⟨⟨(R u65 Z232 65),Z2875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z899,Z3632,Z899,Z899⟩,(R u25 Z1464 25),(R u105 Z2146 105)⟩,⟨⟨Z320,(R (R Z3152 u109 109) u121 121),Z320,Z320⟩,⟨Z1036,Z3800,Z1036,Z1036⟩,Z1602,(R u46 Z2332 46)⟩,⟨⟨Z512,Z3317,Z512,Z512⟩,(R Z1172 u24 24),Z1832,(R u113 Z2506 113)⟩⟩,⟨⟨⟨Z153,Z2789,Z153,Z153⟩,⟨Z744,Z3506,Z744,Z744⟩,(R u25 Z1354 25),Z2022⟩,⟨⟨Z261,(R u124 Z2987 124),Z261,Z261⟩,⟨(R Z932 u81 81),Z3666,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1510,(R u41 Z2186 41)⟩,⟨⟨Z345,(R (R (R Z3209 u94 94) u110 110) u118 118),Z345,Z345⟩,⟨(R Z1067 u17 17),Z3849,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1723,(R u46 Z2352 46)⟩,⟨⟨(R Z562 u73 73),Z3335,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1192,(R Z1868 u116 116),(R u113 Z2558 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2578 49),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z569,Z3341,Z569,Z569⟩,Z1198,Z1874⟩,⟨⟨Z158,Z2794,Z158,Z158⟩,⟨(R Z749 u16 16),Z3519,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u89 Z1368 89),Z2027⟩,⟨⟨Z266,(R Z2997 u121 121),Z266,Z266⟩,⟨Z942,Z3679,Z942,Z942⟩,Z1515,(R u105 Z2200 105)⟩,⟨⟨Z352,(R Z3232 u64 64),Z352,Z352⟩,⟨Z1076,Z3855,Z1076,Z1076⟩,(R Z1736 u33 33),Z2386⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u80 Z602 80),Z3392,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1241,(R u46 Z1932 46)⟩,⟨⟨Z183,Z2819,Z183,Z183⟩,⟨(R u80 Z809 80),Z3555,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1406,Z2070⟩,⟨⟨Z288,(R Z3051 u121 121),Z288,Z288⟩,⟨Z981,Z3729,Z981,Z981⟩,Z1562,Z2254⟩,⟨⟨(R u80 Z394 80),Z3255,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1113,Z3881,Z1113,Z1113⟩,Z1770,Z2408⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2698 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z647,Z3428,Z647,Z647⟩,(R u89 Z1272 89),Z1977⟩,⟨⟨(R u1 Z205 1),Z2838,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u80 Z825 80),Z3602,(R u80 Z825 80),(R u80 Z825 80)⟩,(R u124 Z1439 124),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z306,Z3109,Z306,Z306⟩,⟨(R Z1014 u24 24),Z3765,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1587,(R u46 (R u41 Z2277 41) 46)⟩,⟨⟨(R Z483 u9 9),(R u124 Z3301 124),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R (R Z1146 u94 94) u118 118),Z3910,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1810,(R u46 Z2436 46)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2745,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z692 u16 16),Z3464,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u89 Z1322 89),Z2010⟩,⟨⟨Z244,(R (R Z2889 u116 116) u118 118),Z244,Z244⟩,⟨(R Z907 u17 17),Z3644,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u89 Z1485 89),(R Z2169 u110 110)⟩,⟨⟨Z331,(R u46 Z3166 46),Z331,Z331⟩,⟨(R Z1041 u116 116),Z3816,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R (R Z1628 u24 24) u64 64),(R u46 Z2340 46)⟩,⟨⟨Z530,Z3322,Z530,Z530⟩,Z1177,Z1842,(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2588 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z579,Z3352,Z579,Z579⟩,Z1229,Z1887⟩,⟨⟨Z165,Z2801,Z165,Z165⟩,⟨(R u80 Z754 80),Z3525,(R u80 Z754 80),(R u80 Z754 80)⟩,(R u89 Z1378 89),Z2058⟩,⟨⟨Z270,Z3018,Z270,Z270⟩,⟨Z954,Z3684,Z954,Z954⟩,Z1519,(R u105 Z2212 105)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z3236 u64 64),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1083,Z3866,Z1083,Z1083⟩,Z1751,Z2390⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u80 Z609 80),Z3397,(R u80 Z609 80),(R u80 Z609 80)⟩,Z1245,(R u46 Z1942 46)⟩,⟨⟨Z187,Z2823,Z187,Z187⟩,⟨(R u80 Z813 80),Z3561,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1425,Z2074⟩,⟨⟨Z292,(R u124 Z3090 124),Z292,Z292⟩,⟨(R Z988 u81 81),Z3746,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1569,(R u124 Z2259 124)⟩,⟨⟨Z402,Z3261,Z402,Z402⟩,⟨(R Z1117 u24 24),Z3886,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1775,Z2416⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u113 Z2718 113),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z669 u73 73) u109 109),Z3434,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,Z1288,Z1997⟩,⟨⟨(R u1 Z212 1),(R (R Z2861 u40 40) u64 64),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u80 Z829 80),Z3614,(R u80 Z829 80),(R u80 Z829 80)⟩,(R u25 Z1448 25),(R u46 (R u41 Z2118 41) 46)⟩,⟨⟨Z310,(R Z3126 u57 57),Z310,Z310⟩,⟨Z1018,Z3773,Z1018,Z1018⟩,Z1594,(R u41 Z2287 41)⟩,⟨⟨Z498,Z3305,Z498,Z498⟩,Z1163,(R Z1817 u97 97),(R u80 Z2471 80)⟩⟩,⟨⟨⟨Z146,Z2749,Z146,Z146⟩,⟨(R (R Z722 u94 94) u110 110),Z3493,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,Z1341,Z2015⟩,⟨⟨Z251,Z2946,Z251,Z251⟩,⟨Z922,Z3652,Z922,Z922⟩,(R u89 Z1492 89),(R u41 Z2173 41)⟩,⟨⟨Z335,(R u46 Z3177 46),Z335,Z335⟩,⟨Z1046,Z3827,Z1046,Z1046⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u46 Z2344 46)⟩,⟨⟨Z545,Z3326,Z545,Z545⟩,Z1181,Z1848,(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u113 Z2612 113),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z586 u16 16),Z3375,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1233,Z1901⟩,⟨⟨Z175,Z2805,Z175,Z175⟩,⟨(R u80 Z759 80),Z3534,(R u80 Z759 80),(R u80 Z759 80)⟩,(R u89 Z1382 89),Z2062⟩,⟨⟨Z277,(R u124 Z3030 124),Z277,Z277⟩,⟨(R Z962 u17 17),Z3699,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1553,Z2230⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3244,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1093 u81 81),Z3870,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1755,Z2397⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2681,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z621,Z3415,Z621,Z621⟩,Z1250,Z1954⟩,⟨⟨Z191,Z2830,Z191,Z191⟩,⟨(R u80 Z817 80),Z3577,(R u80 Z817 80),(R u80 Z817 80)⟩,(R u124 Z1430 124),Z2078⟩,⟨⟨Z296,(R u124 (R Z3100 u116 116) 124),Z296,Z296⟩,⟨Z998,Z3756,Z998,Z998⟩,Z1573,(R u124 Z2263 124)⟩,⟨⟨Z472,Z3292,Z472,Z472⟩,⟨Z1122,Z3898,Z1122,Z1122⟩,Z1796,Z2426⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2725 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u46 Z678 46),Z3445,(R u46 Z678 46),(R u46 Z678 46)⟩,(R u25 Z1292 25),(R Z2001 u40 40)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z2865 u24 24) u40 40) u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z896,Z3618,Z896,Z896⟩,(R u25 Z1458 25),(R u46 (R u41 Z2124 41) 46)⟩,⟨⟨Z317,Z3135,Z317,Z317⟩,⟨Z1027,Z3793,Z1027,Z1027⟩,Z1598,(R u41 Z2294 41)⟩,⟨⟨(R Z506 u73 73),(R u124 Z3309 124),(R Z506 u73 73),(R Z506 u73 73)⟩,(R Z1169 u24 24),Z1826,(R u49 Z2491 49)⟩⟩,⟨⟨⟨Z150,Z2754,Z150,Z150⟩,⟨Z741,Z3501,Z741,Z741⟩,(R u25 Z1345 25),Z2019⟩,⟨⟨Z258,(R u124 Z2984 124),Z258,Z258⟩,⟨Z926,Z3658,Z926,Z926⟩,Z1504,(R u41 Z2183 41)⟩,⟨⟨Z342,(R (R Z3206 u94 94) u118 118),Z342,Z342⟩,⟨Z1058,Z3831,Z1058,Z1058⟩,(R u80 Z1651 80),(R u46 Z2348 46)⟩,⟨⟨Z556,Z3331,Z556,Z556⟩,Z1187,(R Z1865 u116 116),Z2548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u113 Z2616 113),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z591 u16 16),Z3385,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1237,(R (R Z1922 u97 97) u109 109)⟩,⟨⟨Z179,Z2815,Z179,Z179⟩,⟨(R u80 Z805 80),Z3540,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1399,Z2066⟩,⟨⟨Z284,(R u124 Z3034 124),Z284,Z284⟩,⟨Z970,Z3706,Z970,Z970⟩,Z1558,Z2238⟩,⟨⟨(R u80 Z387 80),Z3250,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1103,Z3875,Z1103,Z1103⟩,(R Z1761 u97 97),Z2401⟩⟩,⟨⟨⟨Z88,(R u49 Z2688 49),Z88,Z88⟩,⟨Z634,Z3422,Z634,Z634⟩,(R u25 Z1256 25),(R Z1972 u110 110)⟩,⟨⟨(R u1 Z195 1),Z2834,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u80 Z821 80),Z3594,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u124 Z1435 124),Z2082⟩,⟨⟨Z302,(R u124 (R Z3104 u116 116) 124),Z302,Z302⟩,⟨Z1009,Z3761,Z1009,Z1009⟩,Z1583,Z2267⟩,⟨⟨Z476,(R u124 Z3297 124),Z476,Z476⟩,⟨(R Z1142 u94 94),Z3904,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1800,(R Z2431 u109 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2737,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z688,Z3452,Z688,Z688⟩,Z1314,Z2005⟩,⟨⟨(R u65 Z233 65),Z2876,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z901,Z3637,Z901,Z901⟩,(R u25 Z1465 25),(R u105 Z2147 105)⟩,⟨⟨Z326,(R (R Z3156 u109 109) u121 121),Z326,Z326⟩,⟨(R Z1037 u116 116),Z3803,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1604,(R u46 Z2333 46)⟩,⟨⟨Z517,Z3318,Z517,Z517⟩,(R Z1173 u24 24),Z1838,(R u113 Z2507 113)⟩⟩,⟨⟨⟨Z154,Z2790,Z154,Z154⟩,⟨(R Z745 u16 16),Z3510,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u25 Z1355 25),Z2023⟩,⟨⟨Z262,(R u124 Z2988 124),Z262,Z262⟩,⟨(R Z933 u81 81),Z3668,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1511,Z2195⟩,⟨⟨Z346,(R (R (R Z3210 u94 94) u110 110) u118 118),Z346,Z346⟩,⟨(R Z1068 u17 17),Z3850,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1724,(R u46 Z2354 46)⟩,⟨⟨(R Z564 u73 73),Z3336,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1193,(R Z1869 u116 116),(R (R Z2574 u116 116) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u49 Z2579 49),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z573,Z3343,Z573,Z573⟩,Z1199,Z1875⟩,⟨⟨Z159,Z2795,Z159,Z159⟩,⟨(R u80 Z751 80),Z3521,(R u80 Z751 80),(R u80 Z751 80)⟩,(R u89 Z1369 89),Z2028⟩,⟨⟨Z267,Z2999,Z267,Z267⟩,⟨Z943,Z3680,Z943,Z943⟩,Z1516,(R u105 Z2207 105)⟩,⟨⟨Z353,(R Z3233 u64 64),Z353,Z353⟩,⟨Z1077,Z3856,Z1077,Z1077⟩,(R Z1737 u33 33),Z2387⟩⟩,⟨⟨⟨Z61,Z2638,Z61,Z61⟩,⟨(R u80 Z603 80),Z3393,(R u80 Z603 80),(R u80 Z603 80)⟩,Z1242,(R u46 Z1933 46)⟩,⟨⟨Z184,Z2820,Z184,Z184⟩,⟨(R u80 Z810 80),Z3557,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1408,Z2071⟩,⟨⟨Z289,(R u124 Z3079 124),Z289,Z289⟩,⟨Z982,Z3732,Z982,Z982⟩,Z1563,(R u124 Z2255 124)⟩,⟨⟨(R u80 Z396 80),Z3258,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1114,Z3882,Z1114,Z1114⟩,Z1771,Z2413⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2699 49),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z652,Z3430,Z652,Z652⟩,(R u89 Z1273 89),Z1989⟩,⟨⟨(R u1 Z206 1),Z2839,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u80 Z826 80),Z3603,(R u80 Z826 80),(R u80 Z826 80)⟩,(R u124 Z1440 124),(R u105 Z2101 105)⟩,⟨⟨Z307,Z3114,Z307,Z307⟩,⟨(R Z1015 u24 24),Z3767,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1588,(R u46 (R u41 Z2281 41) 46)⟩,⟨⟨(R Z484 u9 9),(R u124 Z3302 124),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R (R Z1147 u94 94) u118 118),Z3911,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1811,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2746,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 Z698 80),Z3465,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u89 Z1323 89),Z2011⟩,⟨⟨Z247,(R Z2890 u118 118),Z247,Z247⟩,⟨(R Z908 u17 17),Z3647,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u89 Z1486 89),Z2170⟩,⟨⟨Z332,Z3167,Z332,Z332⟩,⟨Z1042,Z3821,Z1042,Z1042⟩,(R (R Z1629 u16 16) u64 64),(R u46 Z2341 46)⟩,⟨⟨Z531,Z3323,Z531,Z531⟩,Z1178,(R Z1843 u40 40),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2589 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z580,Z3361,Z580,Z580⟩,Z1230,(R Z1896 u33 33)⟩,⟨⟨Z172,Z2802,Z172,Z172⟩,⟨(R u80 Z755 80),Z3528,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u89 Z1379 89),Z2059⟩,⟨⟨Z272,(R (R Z3020 u57 57) u60 60),Z272,Z272⟩,⟨Z955,Z3686,Z955,Z955⟩,Z1520,Z2221⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3237,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1084,Z3867,Z1084,Z1084⟩,Z1752,Z2391⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2647,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z615,Z3399,Z615,Z615⟩,Z1246,(R u46 Z1944 46)⟩,⟨⟨Z188,Z2827,Z188,Z188⟩,⟨(R u80 Z814 80),Z3564,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u124 Z1427 124),Z2075⟩,⟨⟨Z293,(R u124 Z3091 124),Z293,Z293⟩,⟨Z989,Z3749,Z989,Z989⟩,Z1570,Z2260⟩,⟨⟨Z459,Z3262,Z459,Z459⟩,⟨(R Z1118 u24 24),Z3893,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1784,Z2417⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u113 Z2719 113),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z670 u73 73) u109 109),Z3436,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u25 Z1289 25),(R Z1998 u40 40)⟩,⟨⟨(R u1 Z213 1),(R (R Z2862 u24 24) u64 64),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z883,Z3615,Z883,Z883⟩,(R u25 Z1452 25),(R u41 Z2119 41)⟩,⟨⟨Z314,(R Z3130 u57 57),Z314,Z314⟩,⟨Z1020,Z3774,Z1020,Z1020⟩,Z1595,(R u41 Z2288 41)⟩,⟨⟨Z502,Z3306,Z502,Z502⟩,Z1164,Z1818,(R u80 Z2479 80)⟩⟩,⟨⟨⟨Z147,Z2750,Z147,Z147⟩,⟨Z724,Z3495,Z724,Z724⟩,(R u25 Z1342 25),Z2016⟩,⟨⟨Z255,Z2964,Z255,Z255⟩,⟨Z923,Z3653,Z923,Z923⟩,(R Z1497 u94 94),(R u41 Z2174 41)⟩,⟨⟨Z336,(R u46 Z3178 46),Z336,Z336⟩,⟨Z1051,Z3828,Z1051,Z1051⟩,(R u80 Z1638 80),(R u46 Z2345 46)⟩,⟨⟨Z546,Z3327,Z546,Z546⟩,Z1184,Z1851,(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u113 Z2613 113),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z587 u16 16),Z3376,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1234,Z1907⟩,⟨⟨Z176,Z2806,Z176,Z176⟩,⟨(R u80 Z760 80),Z3536,(R u80 Z760 80),(R u80 Z760 80)⟩,(R u89 Z1383 89),Z2063⟩,⟨⟨Z281,(R u124 Z3031 124),Z281,Z281⟩,⟨Z967,Z3701,Z967,Z967⟩,Z1555,Z2232⟩,⟨⟨(R u80 Z381 80),Z3247,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1094 u81 81),Z3871,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1756,Z2398⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u49 Z2682 49),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z622,Z3417,Z622,Z622⟩,Z1251,Z1957⟩,⟨⟨Z192,Z2831,Z192,Z192⟩,⟨(R u80 Z818 80),Z3581,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1431,Z2079⟩,⟨⟨Z297,(R u124 Z3101 124),Z297,Z297⟩,⟨Z999,Z3758,Z999,Z999⟩,Z1579,Z2264⟩,⟨⟨Z473,Z3294,Z473,Z473⟩,⟨Z1124,Z3901,Z1124,Z1124⟩,Z1797,Z2427⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u113 Z2726 113),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z679,Z3446,Z679,Z679⟩,(R u25 Z1293 25),(R Z2002 u40 40)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z2866 u24 24) u40 40) u64 64),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z897,Z3619,Z897,Z897⟩,(R u25 Z1459 25),(R u41 Z2126 41)⟩,⟨⟨Z318,Z3140,Z318,Z318⟩,⟨Z1029,Z3794,Z1029,Z1029⟩,Z1599,(R u41 Z2295 41)⟩,⟨⟨(R Z509 u73 73),Z3310,(R Z509 u73 73),(R Z509 u73 73)⟩,(R Z1170 u24 24),Z1827,(R u49 Z2495 49)⟩⟩,⟨⟨⟨Z151,Z2759,Z151,Z151⟩,⟨Z742,Z3503,Z742,Z742⟩,(R u25 Z1352 25),Z2020⟩,⟨⟨Z259,(R u124 Z2985 124),Z259,Z259⟩,⟨Z927,Z3660,Z927,Z927⟩,Z1508,(R u41 Z2184 41)⟩,⟨⟨Z343,(R (R Z3207 u94 94) u110 110),Z343,Z343⟩,⟨(R Z1063 u17 17),Z3832,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R Z1654 u94 94),(R u46 Z2349 46)⟩,⟨⟨(R Z559 u73 73),Z3332,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1189,Z1866,(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u113 Z2617 113),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u80 Z592 80),Z3386,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1238,(R (R Z1923 u97 97) u109 109)⟩,⟨⟨Z180,Z2816,Z180,Z180⟩,⟨(R u80 Z806 80),Z3542,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1400,Z2067⟩,⟨⟨Z285,(R u124 Z3035 124),Z285,Z285⟩,⟨Z971,Z3716,Z971,Z971⟩,Z1559,Z2241⟩,⟨⟨(R u80 Z390 80),Z3251,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1104,Z3877,Z1104,Z1104⟩,(R Z1762 u97 97),Z2402⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2692 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z643 u9 9),Z3424,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1257 25),(R (R Z1974 u110 110) u118 118)⟩,⟨⟨(R u1 Z199 1),Z2835,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u80 Z822 80),Z3595,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u124 Z1436 124),(R u41 Z2085 41)⟩,⟨⟨Z303,Z3105,Z303,Z303⟩,⟨(R Z1010 u24 24),Z3762,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1584,(R u124 Z2268 124)⟩,⟨⟨Z477,Z3298,Z477,Z477⟩,⟨(R (R Z1143 u94 94) u118 118),Z3907,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,Z1801,(R Z2432 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2738,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u46 Z689 46),Z3460,(R u46 Z689 46),(R u46 Z689 46)⟩,(R u89 Z1316 89),Z2006⟩,⟨⟨(R u65 Z237 65),Z2886,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z902,Z3639,Z902,Z902⟩,(R u25 Z1466 25),(R u105 Z2151 105)⟩,⟨⟨Z328,(R (R Z3157 u109 109) u121 121),Z328,Z328⟩,⟨(R Z1038 u116 116),Z3810,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1606,(R u46 Z2337 46)⟩,⟨⟨Z518,Z3319,Z518,Z518⟩,Z1174,(R Z1839 u40 40),(R u113 Z2511 113)⟩⟩,⟨⟨⟨Z155,Z2791,Z155,Z155⟩,⟨(R Z746 u16 16),Z3512,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u25 Z1356 25),Z2024⟩,⟨⟨Z263,Z2989,Z263,Z263⟩,⟨(R Z934 u81 81),Z3670,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1512,(R u105 Z2197 105)⟩,⟨⟨Z348,Z3211,Z348,Z348⟩,⟨Z1070,Z3852,Z1070,Z1070⟩,Z1725,Z2382⟩,⟨⟨Z565,Z3337,Z565,Z565⟩,Z1195,(R Z1870 u116 116),Z2575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688663 ok688663)
