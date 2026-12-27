import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s688615 : Store4 := (node (node (node (node (node (node (lf 141837671120900) (lf 13798732086115580952630) (lf 141837671120900) (lf 141837671120900)) (node (lf 56627600613383) (lf 3227987) (lf 56627600613383) (lf 56627600613383)) (lf 140200551866527) (lf 14967087323)) (node (node (lf 900812293645844612) (lf 139105067245757) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1433647) (lf 3342715) (lf 1433647) (lf 1433647)) (lf 118211393151111) (lf 140202699579599)) (node (node (lf 87420906365063) (lf 141304224751809) (lf 87420906365063) (lf 87420906365063)) (lf 12416622741) (lf 52232104534087) (lf 57731273269289)) (node (node (lf 102815008776331) (lf 3309867) (lf 102815008776331) (lf 102815008776331)) (lf 12685107371) (lf 16443449557) (lf 140203907735787))) (node (node (node (lf 13221601413) (lf 113643749955258445950812216) (lf 13221601413) (lf 13221601413)) (node (lf 10920724715757726105608) (lf 3490145) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691389105) (lf 68725987057749)) (node (node (lf 11476885643) (lf 69826975096895) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904783) (lf 1294366) (lf 105015105904783) (lf 105015105904783)) (lf 119311039013001) (lf 141302345490649)) (node (node (lf 1140973581) (lf 3285391) (lf 1140973581) (lf 1140973581)) (lf 93696104730989123407757334) (lf 131405532717199) (lf 1958123)) (node (node (lf 6375858207) (lf 3309875) (lf 6375858207) (lf 6375858207)) (lf 68723839311917) (lf 7986667591) (lf 9372026984762366017742))) (node (node (node (lf 10134610055) (lf 69827377979499) (lf 10134610055) (lf 10134610055)) (node (lf 32438613270539) (lf 3457387) (lf 32438613270539) (lf 32438613270539)) (lf 55530236715013) (lf 14832804045)) (node (node (lf 13758472331) (lf 9445881518900173848766) (lf 13758472331) (lf 13758472331)) (lf 132503030849681) (lf 58829979607051) (lf 15705358564)) (node (node (lf 1220629) (lf 3408145) (lf 1220629) (lf 1220629)) (lf 3825655849) (lf 114912858284177) (lf 16980517093)) (node (node (lf 8191210140077751713934) (lf 3547567) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12685058221) (lf 66526426882121) (lf 17248952529))) (node (node (node (lf 40133315338245) (lf 1144052860663447738) (lf 40133315338245) (lf 40133315338245)) (node (lf 33538124849165) (lf 3211639) (lf 33538124849165) (lf 33538124849165)) (lf 1026937276964839556) (lf 69825364418591)) (node (node (lf 25839664226311) (lf 70926889525345) (lf 25839664226311) (lf 25839664226311)) (lf 168229171806260) (lf 51132458639373) (lf 7986798663)) (node (node (lf 466967) (lf 3195173) (lf 466967) (lf 466967)) (lf 136902151184565) (lf 745557) (lf 1957999)) (node (node (lf 55528088969221) (lf 3244363) (lf 55528088969221) (lf 55528088969221)) (lf 69823216672815) (lf 123709622493385) (lf 139104933028053)))) (node (node (node (node (lf 9262121092) (lf 136905775440087) (lf 9262121092) (lf 9262121092)) (node (lf 10847144912192706764806) (lf 3359063) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 140200551768223) (lf 14967070923)) (node (node (lf 1006739467) (lf 17249050813) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 3441021) (lf 61026049777679) (lf 61026049777679)) (lf 1646665) (lf 9371954918371161194702)) (node (node (lf 113810124972175) (lf 141303956250849) (lf 113810124972175) (lf 113810124972175)) (lf 16443220149) (lf 12322920488879339946054) (lf 66527500738633)) (node (node (lf 12684845205) (lf 3440941) (lf 12684845205) (lf 12684845205)) (lf 12819325083) (lf 14832803989) (lf 132507192058063))) (node (node (node (lf 7231862348606289805445) (lf 136905775554777) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940896786378424328) (lf 3195235) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 141300197728433) (lf 139103322218715)) (node (node (lf 24740152582155) (lf 115457138711704186634616894) (lf 24740152582155) (lf 24740152582155)) (node (lf 8781442908838841073806) (lf 1572928) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 972888033719779464) (lf 141302345474257)) (node (node (lf 97316511015049) (lf 3350935) (lf 97316511015049) (lf 97316511015049)) (lf 16577405111) (lf 131406606491791) (lf 16846282987)) (node (node (lf 105014032031895) (lf 3391803) (lf 105014032031895) (lf 105014032031895)) (lf 11658900734477227950124) (lf 14564384967) (lf 1974385))) (node (node (node (lf 13355901063) (lf 68727732002875) (lf 13355901063) (lf 13355901063)) (node (lf 58827026554891) (lf 3408241) (lf 58827026554891) (lf 58827026554891)) (lf 11953940565910847266820) (lf 1826911)) (node (node (lf 11611021453) (lf 70927023841393) (lf 11611021453) (lf 11611021453)) (lf 106114751766673) (lf 129206509478091) (lf 7852564549)) (node (node (lf 14295408773) (lf 3522833) (lf 14295408773) (lf 14295408773)) (lf 66524816023605) (lf 123709085556937) (lf 16980517037)) (node (node (lf 4362330129) (lf 3342661) (lf 4362330129) (lf 4362330129)) (lf 9298023808194401697964) (lf 66526963769429) (lf 2007157))) (node (node (node (lf 4899086345) (lf 68727732084829) (lf 4899086345) (lf 4899086345)) (node (lf 11068316684945203691532) (lf 3342711) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 43435608825863) (lf 123710025195727)) (node (node (lf 25840603750411) (lf 70926084087873) (lf 25840603750411) (lf 25840603750411)) (lf 12483739828) (lf 1495245658989821964) (lf 16577847527)) (node (node (lf 5972860937) (lf 3326245) (lf 5972860937) (lf 5972860937)) (lf 1116998273120780468) (lf 1794261) (lf 62129856897103)) (node (node (lf 10773348927599370608644) (lf 3391821) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 96114251522628260181950494) (lf 1008925627905638600) (lf 139104664330421)))) (node (node (node (node (lf 4630618117) (lf 140204310323383) (lf 4630618117) (lf 4630618117)) (node (lf 127005338443943) (lf 3211615) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 14698504347)) (node (node (lf 5033287691) (lf 9445872513900345000124) (lf 5033287691) (lf 5033287691)) (node (lf 11142328850567594819598) (lf 3359103) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 12101460469257547055112) (lf 6510338137)) (node (node (lf 96217938911367) (lf 9482770506747171700960) (lf 96217938911367) (lf 96217938911367)) (lf 9002857885867424645268) (lf 12322920488879339913230) (lf 66528037642281)) (node (node (lf 14832607373) (lf 3359023) (lf 14832607373) (lf 14832607373)) (lf 16845856923) (lf 9003002018649834291348) (lf 132507191861423))) (node (node (node (lf 4764852231) (lf 136905641107641) (lf 4764852231) (lf 4764852231)) (node (lf 792726454291169416) (lf 3342691) (lf 792726454291169416) (lf 792726454291169416)) (lf 1153027620231151800) (lf 16980353243)) (node (node (lf 42332338626565) (lf 141304358887647) (lf 42332338626565) (lf 42332338626565)) (node (lf 97318524526761) (lf 1835104) (lf 97318524526761) (lf 97318524526761)) (lf 50033081294923) (lf 1153045214564909264)) (node (node (lf 114908697043081) (lf 3547567) (lf 114908697043081) (lf 114908697043081)) (lf 12282290327) (lf 8781650092566125297806) (lf 16846250155)) (node (node (lf 122608365592731) (lf 3211583) (lf 122608365592731) (lf 122608365592731)) (lf 12685107373) (lf 16577716439) (lf 202318730371182))) (node (node (node (lf 1140924423) (lf 13946306040904549089338) (lf 1140924423) (lf 1140924423)) (node (lf 96218878664843) (lf 3506545) (lf 96218878664843) (lf 96218878664843)) (lf 112713432342661) (lf 69825498701911)) (node (node (lf 13758472325) (lf 70927023808609) (lf 13758472325) (lf 13758472325)) (lf 132504104607913) (lf 129206509461643) (lf 2007269)) (node (node (lf 3691175943) (lf 3326229) (lf 3691175943) (lf 3691175943)) (lf 4362543145) (lf 132505178579089) (lf 15369609389)) (node (node (lf 794689) (lf 3260743) (lf 794689) (lf 794689)) (lf 35738356211759) (lf 8120901717) (lf 66528306045013))) (node (node (node (lf 110510650499207) (lf 70926889361469) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611234469) (lf 3449251) (lf 11611234469) (lf 11611234469)) (lf 12027736550504854511622) (lf 140202833862871)) (node (node (lf 43433863536647) (lf 141304359002305) (lf 43433863536647) (lf 43433863536647)) (lf 7852204085) (lf 14832738507) (lf 16577781927)) (node (node (lf 10330573028832359645192) (lf 3309863) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 4228358203) (lf 5973385285) (lf 62129856700463)) (node (node (lf 125906229469349) (lf 3539277) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372719) (lf 6376104027) (lf 2023543)))) (node (node (node (node (lf 10000343173) (lf 2039929) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981128999046) (lf 3375457) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 11806492703664705601592) (lf 53332555817037)) (node (node (lf 11476770955) (lf 70927023595583) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 3506559) (lf 105015240155279) (lf 105015240155279)) (lf 119310502125765) (lf 123710025212121)) (node (node (lf 7600842263877932630150) (lf 3195139) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 4228309031) (lf 131405532717255) (lf 8255266891)) (node (node (lf 120958896783500) (lf 3162419) (lf 120958896783500) (lf 120958896783500)) (lf 68723839311931) (lf 7986683991) (lf 140203773452495))) (node (node (node (lf 9597689991) (lf 1121531563521802424) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 3359079) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 139103322218701)) (node (node (lf 9731940491) (lf 9445881521099734106334) (lf 9731940491) (lf 9731940491)) (node (lf 106114751783081) (lf 2080894) (lf 106114751783081) (lf 106114751783081)) (lf 50032947060747) (lf 194620672491620)) (node (node (lf 936828446616682632) (lf 3211535) (lf 936828446616682632) (lf 936828446616682632)) (lf 1515577) (lf 123709085573325) (lf 16175161517)) (node (node (lf 999886538786652302) (lf 3408193) (lf 999886538786652302) (lf 999886538786652302)) (lf 139101174472885) (lf 9076798002144061472918) (lf 16175194289))) (node (node (node (lf 4899020807) (lf 139105067163835) (lf 4899020807) (lf 4899020807)) (node (lf 1417261) (lf 3277173) (lf 1417261) (lf 1417261)) (lf 125907840311429) (lf 69825364451407)) (node (node (lf 17043571204107) (lf 70927023611969) (lf 17043571204107) (lf 17043571204107)) (lf 8855234388183685070992) (lf 1679437) (lf 1892455)) (node (node (lf 118209782210711) (lf 3293463) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719529) (lf 132506252353681) (lf 1080992568731861164)) (node (node (lf 24741763391493) (lf 3408201) (lf 24741763391493) (lf 24741763391493)) (lf 69823350956063) (lf 8120901705) (lf 68727329300533))) (node (node (node (lf 110512261111941) (lf 14020102025499227422780) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879686285) (lf 3195259) (lf 11879686285) (lf 11879686285)) (lf 127008023060679) (lf 140202833862815)) (node (node (lf 81605370723245044522893318) (lf 141304358904001) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 7852171301) (lf 14027432077) (lf 62129454243913)) (node (node (lf 12550660251) (lf 3424553) (lf 12550660251) (lf 12550660251)) (lf 8254906427) (lf 7852433477) (lf 69826438291535)) (node (node (lf 30239724216359) (lf 3490127) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117039) (lf 8255168603) (lf 66528440279127))))) (node (node (node (node (node (lf 1106053) (lf 140204444672231) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 3277139) (lf 56628540203047) (lf 56628540203047)) (lf 105015642808479) (lf 14832853195)) (node (node (lf 900812294115631238) (lf 16980599005) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 25841409253391) (lf 3375485) (lf 25841409253391) (lf 25841409253391)) (lf 127007486173319) (lf 122609976598687)) (node (node (lf 96216999387271) (lf 141304224686305) (lf 96216999387271) (lf 96216999387271)) (lf 16443187381) (lf 52232104534031) (lf 66528037642341)) (node (node (lf 120407194820747) (lf 3326251) (lf 120407194820747) (lf 120407194820747)) (lf 12685107355) (lf 14564368533) (lf 132507192090831))) (node (node (node (lf 11074183301) (lf 113643491687329514818043960) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786378440740) (lf 3514795) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 141300197744825) (lf 68725987057741)) (node (node (lf 13624369291) (lf 69826438225983) (lf 13624369291) (lf 13624369291)) (node (lf 131404458746027) (lf 1376296) (lf 131404458746027) (lf 131404458746027)) (lf 972891882211819716) (lf 141302345490641)) (node (node (lf 1224988445433233416) (lf 3293443) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 12819308727) (lf 131406606491847) (lf 2056427)) (node (node (lf 52228882915343) (lf 3326259) (lf 52228882915343) (lf 52228882915343)) (lf 68723570810925) (lf 5839052823) (lf 9372026984762366017710))) (node (node (node (lf 11208351879) (lf 69827377979483) (lf 11208351879) (lf 11208351879)) (node (lf 58826892337163) (lf 3244399) (lf 58826892337163) (lf 58826892337163)) (lf 46734412128261) (lf 16980353237)) (node (node (lf 9731940485) (lf 9408965512754617893054) (lf 9731940485) (lf 9731940485)) (lf 106114751766697) (lf 12175328519691929477130) (lf 1876069)) (node (node (lf 46732801122309) (lf 3440913) (lf 46732801122309) (lf 46732801122309)) (lf 66524279136297) (lf 132506252353743) (lf 16175112397)) (node (node (lf 253969) (lf 3178821) (lf 253969) (lf 253969)) (lf 139100905971885) (lf 5973401673) (lf 17248952497))) (node (node (node (lf 2751537157) (lf 1135045110511911098) (lf 2751537157) (lf 2751537157)) (node (lf 1351112876580225060) (lf 3252619) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 1630279) (lf 69825364353055)) (node (node (lf 43431850270727) (lf 70926889525313) (lf 43431850270727) (lf 43431850270727)) (lf 1499317) (lf 1495245658989871172) (lf 7986798631)) (node (node (lf 3825393673) (lf 3227941) (lf 3825393673) (lf 3825393673)) (lf 136901614280873) (lf 745559) (lf 69826572574827)) (node (node (lf 55528894341157) (lf 3260747) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672799) (lf 136904298930389) (lf 139104933028021)))) (node (node (node (node (lf 1089541) (lf 136905775440055) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 3424599) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 7084410014100092207262) (lf 16846151899)) (node (node (lf 2885787659) (lf 16980549853) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852390) (lf 3473789) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 48933166964805) (lf 9371950412022486253726)) (node (node (lf 113811198713999) (lf 141303956250817) (lf 113811198713999) (lf 113811198713999)) (lf 12148056213) (lf 12322848423038629232654) (lf 66527500738601)) (node (node (lf 12684845197) (lf 3457325) (lf 12684845197) (lf 12684845197)) (lf 16845889723) (lf 16443416773) (lf 132507192058031))) (node (node (node (lf 1105927) (lf 136905775554745) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 3228003) (lf 101716168319113) (lf 101716168319113)) (lf 141300197695665) (lf 15101305051)) (node (node (lf 42332338626571) (lf 115457138711704186097745982) (lf 42332338626571) (lf 42332338626571)) (node (lf 8781505959783715651726) (lf 1638472) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 972891882211819656) (lf 1013431976714764496)) (node (node (lf 114908697059465) (lf 3416479) (lf 114908697059465) (lf 114908697059465)) (lf 12819292327) (lf 8781650092566125297862) (lf 16040943819)) (node (node (lf 122606218076311) (lf 3178813) (lf 122606218076311) (lf 122606218076311)) (lf 106115557187757) (lf 16577667287) (lf 1657395039200723048))) (node (node (node (lf 13356032135) (lf 69827243630683) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380184383498) (lf 3441009) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 11953940565911115702276) (lf 53332690034767)) (node (node (lf 13758505101) (lf 70927023841377) (lf 13758505101) (lf 13758505101)) (lf 132504104607917) (lf 113813212455051) (lf 7852564517)) (node (node (lf 14295670933) (lf 3178773) (lf 14295670933) (lf 14295670933)) (lf 3825639465) (lf 114912724066449) (lf 16174915757)) (node (node (lf 6510092319) (lf 3162439) (lf 6510092319) (lf 6510092319)) (lf 1564735) (lf 6510288981) (lf 68727597867109))) (node (node (node (lf 40134926016521) (lf 68727732084797) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351112876580175884) (lf 3375481) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 56630687899719) (lf 140202833862875)) (node (node (lf 43432789794827) (lf 116061638510497148122693696) (lf 43432789794827) (lf 43432789794827)) (lf 1482805) (lf 14027432139) (lf 16040911047)) (node (node (lf 466953) (lf 3162407) (lf 466953) (lf 466953)) (lf 1116994424628740264) (lf 1794263) (lf 62129856897071)) (node (node (lf 99517413531813) (lf 3440973) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 1117015867454570708) (lf 1135043461982748852)))) (node (node (node (node (lf 4630683653) (lf 140204310192311) (lf 4630683653) (lf 4630683653)) (node (lf 127005875314855) (lf 3244383) (lf 127005875314855) (lf 127005875314855)) (lf 4362592317) (lf 16846119067)) (node (node (lf 5033517067) (lf 2089087) (lf 5033517067) (lf 5033517067)) (node (lf 97318524510375) (lf 3383707) (lf 97318524510375) (lf 97318524510375)) (lf 12101532526851584983048) (lf 6510321753)) (node (node (lf 113810124955783) (lf 9482770506747171700928) (lf 113810124955783) (lf 113810124955783)) (lf 1499191) (lf 100949364644899552838074382) (lf 62129453998121)) (node (node (lf 103364428988556) (lf 3408175) (lf 103364428988556) (lf 103364428988556)) (lf 9224227824150619963546) (lf 1761367) (lf 140203773485263))) (node (node (node (lf 2617434119) (lf 1153058410315284696) (lf 2617434119) (lf 2617434119)) (node (lf 828755251310133384) (lf 3391845) (lf 828755251310133384) (lf 828755251310133384)) (lf 1153027620231151792) (lf 123709890928845)) (node (node (lf 42334217707533) (lf 141304358887615) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751783085) (lf 1966192) (lf 106114751783085) (lf 106114751783085)) (lf 58829174317131) (lf 1153045214430691536)) (node (node (lf 114910844559501) (lf 3358983) (lf 114910844559501) (lf 114910844559501)) (lf 16577388711) (lf 8781650092566125265038) (lf 15772246187)) (node (node (lf 122606218043535) (lf 3244351) (lf 122606218043535) (lf 122606218043535)) (lf 16980091067) (lf 14967038103) (lf 1657395039200723048))) (node (node (node (lf 22541129293831) (lf 140204713140459) (lf 22541129293831) (lf 22541129293831)) (node (lf 129204361732267) (lf 3539313) (lf 129204361732267) (lf 129204361732267)) (lf 125908377215173) (lf 69825498701903)) (node (node (lf 13758734477) (lf 70927023808577) (lf 13758734477) (lf 13758734477)) (lf 132503030800529) (lf 1053955576194228362) (lf 1876165)) (node (node (lf 10256777044239291965446) (lf 3162391) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 66524816023593) (lf 132506252353737) (lf 16980222125)) (node (node (lf 6510092305) (lf 3293511) (lf 6510092305) (lf 6510092305)) (lf 69823350956087) (lf 66526963769417) (lf 66528306044981))) (node (node (node (lf 110512261111943) (lf 68727329235005) (lf 110512261111943) (lf 110512261111943)) (node (lf 12684992683) (lf 3473785) (lf 12684992683) (lf 12684992683)) (lf 118211393167559) (lf 123710025162911)) (node (node (lf 43433863667727) (lf 141304358969569) (lf 43433863667727) (lf 43433863667727)) (lf 4094074917) (lf 121509793849485) (lf 15503777959)) (node (node (lf 1269787) (lf 3326247) (lf 1269787) (lf 1269787)) (lf 4094124075) (lf 7852466261) (lf 69826438324303)) (node (node (lf 1026919682362613892) (lf 3359055) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 106115691372703) (lf 6241869899) (lf 69827109511271)))) (node (node (node (node (lf 11074084997) (lf 66528440393785) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 3408225) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115691421881) (lf 68725987057755)) (node (node (lf 10403045515) (lf 69827243729007) (lf 10403045515) (lf 10403045515)) (node (lf 131404458762415) (lf 3539327) (lf 131404458762415) (lf 131404458762415)) (lf 110514274869385) (lf 123710025212113)) (node (node (lf 7600842271574581174410) (lf 3219847) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 7986470967) (lf 113813078204559) (lf 8255266859)) (node (node (lf 990895282450497676) (lf 3195187) (lf 990895282450497676) (lf 990895282450497676)) (lf 68723570860077) (lf 6376054855) (lf 140203773452463))) (node (node (node (lf 10134560903) (lf 1153058410315055288) (lf 10134560903) (lf 10134560903)) (node (lf 32438747504683) (lf 3424615) (lf 32438747504683) (lf 32438747504683)) (lf 46734412161093) (lf 15101305037)) (node (node (lf 95117487743115) (lf 9445881521099734106302) (lf 95117487743115) (lf 95117487743115)) (lf 97318524493969) (lf 58829040082955) (lf 1892581)) (node (node (lf 936845489248256140) (lf 3244303) (lf 936845489248256140) (lf 936845489248256140)) (lf 35737953558569) (lf 114912858316945) (lf 16980467917)) (node (node (lf 999903581552459926) (lf 3440961) (lf 999903581552459926) (lf 999903581552459926)) (lf 12953559213) (lf 1777753) (lf 141303419363537))) (node (node (node (lf 40134925950983) (lf 139105067032763) (lf 40134925950983) (lf 40134925950983)) (node (lf 33538124898341) (lf 3309941) (lf 33538124898341) (lf 33538124898341)) (lf 954875284611965060) (lf 52232909873183)) (node (node (lf 25839664226315) (lf 70926889590897) (lf 25839664226315) (lf 25839664226315)) (lf 450613) (lf 51132458688581) (lf 7047274567)) (node (node (lf 100066162565254) (lf 3522841) (lf 100066162565254) (lf 100066162565254)) (lf 136902151184567) (lf 8855446076609906966728) (lf 1135039063197843628)) (node (node (lf 55528357437477) (lf 3424585) (lf 55528357437477) (lf 55528357437477)) (lf 34638576082975) (lf 123709622509769) (lf 13724918087123332661300))) (node (node (node (lf 110512261177481) (lf 14020088513050675216444) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992677) (lf 3219847) (lf 12684992677) (lf 12684992677)) (lf 118210990497927) (lf 140202699612367)) (node (node (lf 87420906365067) (lf 141304358772929) (lf 87420906365067) (lf 87420906365067)) (lf 93091568025198314593222676) (lf 14832738445) (lf 62129454243881)) (node (node (lf 14698143899) (lf 3457321) (lf 14698143899) (lf 14698143899)) (lf 8254873643) (lf 5704818709) (lf 69826438291503)) (node (node (lf 25841275035655) (lf 3539279) (lf 25841275035655) (lf 25841275035655)) (lf 140200686117023) (lf 8255135819) (lf 66528440279095))))) (node (node (node (node (node (lf 1138821) (lf 140204444672215) (lf 1138821) (lf 1138821)) (node (lf 56628003266567) (lf 3293523) (lf 56628003266567) (lf 56628003266567)) (lf 140200551833775) (lf 16846135515)) (node (node (lf 900812294115631236) (lf 16980598973) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 34637770743823) (lf 3391869) (lf 34637770743823) (lf 34637770743823)) (lf 1035945575462789254) (lf 140202699579551)) (node (node (lf 113809185431687) (lf 141304224686273) (lf 113809185431687) (lf 113809185431687)) (lf 12685058213) (lf 52232104501263) (lf 62129454227529)) (node (node (lf 981886983952621706) (lf 3375405) (lf 981886983952621706) (lf 981886983952621706)) (lf 16845873339) (lf 14832804037) (lf 132507192090799))) (node (node (node (lf 13221666949) (lf 113643749955258445145505848) (lf 13221666949) (lf 13221666949)) (node (lf 10920940888539839889416) (lf 3539297) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 141300197744817) (lf 68725718556749)) (node (node (lf 7453250302387237781643) (lf 115457138711704186634747998) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 1409068) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 7969930299079227113608) (lf 123709890961617)) (node (node (lf 79724190736521) (lf 3318163) (lf 79724190736521) (lf 79724190736521)) (lf 12416639143) (lf 122609439662223) (lf 1925323)) (node (node (lf 86441664369572064459407374) (lf 3522869) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 11658630518499585720364) (lf 103367511432038939215052822) (lf 8855513644349823500462))) (node (node (node (lf 13355835527) (lf 69827377979451) (lf 13355835527) (lf 13355835527)) (node (lf 32438747488267) (lf 3285391) (lf 32438747488267) (lf 32438747488267)) (lf 55530505150469) (lf 16980353229)) (node (node (lf 95117487743109) (lf 2105473) (lf 95117487743109) (lf 95117487743109)) (lf 97318390276241) (lf 12175328519692063694858) (lf 7852597349)) (node (node (lf 1243039680132456452) (lf 3457297) (lf 1243039680132456452) (lf 1243039680132456452)) (lf 8120639543) (lf 123709085573265) (lf 16175112365)) (node (node (lf 532511) (lf 3260741) (lf 532511) (lf 532511)) (lf 16980091061) (lf 8120901719) (lf 16174948529))) (node (node (node (lf 4899020805) (lf 1144052309766652090) (lf 4899020805) (lf 4899020805)) (node (lf 1351104630041640972) (lf 3277175) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 47834058006599) (lf 105784551419033653416149022)) (node (node (lf 43432789811215) (lf 70926621089889) (lf 43432789811215) (lf 43432789811215)) (lf 1532085) (lf 1495237412451287052) (lf 6912794663)) (node (node (lf 5972877321) (lf 3260709) (lf 5972877321) (lf 5972877321)) (lf 136902151184553) (lf 185823505596500) (lf 62129856929871)) (node (node (lf 55528357404677) (lf 3293515) (lf 55528357404677) (lf 55528357404677)) (lf 69823216607263) (lf 136903762026697) (lf 136905641074869)))) (node (node (node (node (lf 2483101701) (lf 136905775308983) (lf 2483101701) (lf 2483101701)) (node (lf 100617059377319) (lf 3391835) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751548590) (lf 14967070875)) (node (node (lf 5033271307) (lf 16980549821) (lf 5033271307) (lf 5033271307)) (node (lf 11142328842320922066958) (lf 3506557) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 48933166964745) (lf 1843297)) (node (node (lf 96217938911371) (lf 141303956119745) (lf 96217938911371) (lf 96217938911371)) (lf 16443154597) (lf 12322920480632667160590) (lf 57731139051561)) (node (node (lf 14832328845) (lf 3506477) (lf 14832328845) (lf 14832328845)) (lf 12550758555) (lf 14295802005) (lf 140203907735759))) (node (node (node (lf 4764803079) (lf 136905775325369) (lf 4764803079) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 3260771) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194305118384) (lf 139103053766861)) (node (node (lf 42334217674763) (lf 115457138711701987074490430) (lf 42334217674763) (lf 42334217674763)) (node (lf 8781505959783715618958) (lf 1671244) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 972891882211803272) (lf 1153045214564942040)) (node (node (lf 114910844559503) (lf 3449251) (lf 114910844559503) (lf 114910844559503)) (lf 12819292311) (lf 8191291231262545068174) (lf 16040943787)) (node (node (lf 105014032031887) (lf 3244349) (lf 105014032031887) (lf 105014032031887)) (lf 12953559227) (lf 14564384919) (lf 1657395039200723048))) (node (node (node (lf 7305658333200028598407) (lf 67627146502203) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736881380318601226) (lf 3457393) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 117111747322053) (lf 69825498701915)) (node (node (lf 112711552868493) (lf 70927023841345) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833297) (lf 120410282221707) (lf 6778560549)) (node (node (lf 116560313360516) (lf 3277077) (lf 116560313360516) (lf 116560313360516)) (lf 66524279119913) (lf 132506252353741) (lf 16980418765)) (node (node (lf 532497) (lf 3211591) (lf 532497) (lf 532497)) (lf 35738356244527) (lf 66526426865737) (lf 68727597867093))) (node (node (node (lf 4899282953) (lf 68727731888189) (lf 4899282953) (lf 4899282953)) (node (lf 11879686315) (lf 3408249) (lf 11879686315) (lf 11879686315)) (lf 56629748359175) (lf 123710025195679)) (node (node (lf 43433863536651) (lf 141304359002361) (lf 43433863536651) (lf 43433863536651)) (lf 4094107701) (lf 121509793849541) (lf 16040911015)) (node (node (lf 729097) (lf 3211559) (lf 729097) (lf 729097)) (lf 1116998273120764072) (lf 14631485652) (lf 69826572574799)) (node (node (lf 95119098552453) (lf 3457357) (lf 95119098552453) (lf 95119098552453)) (lf 106115691405471) (lf 1117012018962530504) (lf 1117027413064843444)))) (node (node (node (node (lf 4630814725) (lf 1117028512710705334) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 3293535) (lf 127005875364007) (lf 127005875364007)) (lf 4362592313) (lf 9224371956933029609626)) (node (node (lf 9597722763) (lf 70927023792239) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 3441023) (lf 97318524510351) (lf 97318524510351)) (lf 12101532535098123534344) (lf 8657838169)) (node (node (lf 113811198697607) (lf 3162371) (lf 113811198697607) (lf 113811198697607)) (lf 3825655847) (lf 131406606508239) (lf 66527500509225)) (node (node (lf 120956615032972) (lf 3440943) (lf 120956615032972) (lf 120956615032972)) (lf 1548349) (lf 6376071255) (lf 140203773485231))) (node (node (node (lf 4765048839) (lf 1153058410315284664) (lf 4765048839) (lf 4765048839)) (node (lf 828759099802173576) (lf 3424613) (lf 828759099802173576) (lf 828759099802173576)) (lf 1153027620231119024) (lf 139103322218709)) (node (node (lf 42334217674757) (lf 140204578889919) (lf 42334217674757) (lf 42334217674757)) (node (lf 97318524526737) (lf 2031736) (lf 97318524526737) (lf 97318524526737)) (lf 43435877294091) (lf 843877)) (node (node (lf 114910844559497) (lf 3383707) (lf 114910844559497) (lf 114910844559497)) (lf 16577388695) (lf 8781650092016033906830) (lf 16980517099)) (node (node (lf 122608365592727) (lf 3350935) (lf 122608365592727) (lf 122608365592727)) (lf 106115557138605) (lf 14430036119) (lf 202318730371176))) (node (node (node (lf 40133315338247) (lf 140204713140443) (lf 40133315338247) (lf 40133315338247)) (node (lf 1053944578930204810) (lf 3178869) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 125908377247941) (lf 53332689936415)) (node (node (lf 7527046280383705464964) (lf 70927023743073) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 132504104607889) (lf 1053962173263995018) (lf 1876133)) (node (node (lf 100615985488007) (lf 3211543) (lf 100615985488007) (lf 100615985488007)) (lf 8120705081) (lf 123709085524113) (lf 1135039063198040268)) (node (node (lf 1351717) (lf 3342663) (lf 1351717) (lf 1351717)) (lf 35738356146207) (lf 6510288969) (lf 66528305913909))) (node (node (node (lf 92918464454789) (lf 14020102025499227619420) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611234445) (lf 3506553) (lf 11611234445) (lf 11611234445)) (lf 127007486189767) (lf 140202833862863)) (node (node (lf 81604190059559036492267526) (lf 141304358969537) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 7852236853) (lf 13758980237) (lf 1108016365720617126)) (node (node (lf 50031738707979) (lf 3375401) (lf 50031738707979) (lf 50031738707979)) (lf 8254890043) (lf 6241820741) (lf 69826438324271)) (node (node (lf 1026919682631049348) (lf 3408207) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200686117047) (lf 8255152219) (lf 69827109511255)))) (node (node (node (node (lf 13221568645) (lf 113643749955258445950943320) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 3440993) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 68725718605901)) (node (node (lf 11476787339) (lf 69827243728991) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 3211649) (lf 131403519221903) (lf 131403519221903)) (lf 119310502125705) (lf 141302345490653)) (node (node (lf 7600842271574514024582) (lf 3227907) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 3691307031) (lf 131406606491851) (lf 7181262891)) (node (node (lf 120958896734348) (lf 3227955) (lf 120958896734348) (lf 120958896734348)) (lf 35738221977645) (lf 7986733143) (lf 131407143362735))) (node (node (node (lf 11208302727) (lf 1153058410180837560) (lf 11208302727) (lf 11208302727)) (node (lf 25841543503883) (lf 3359083) (lf 25841543503883) (lf 25841543503883)) (lf 55530505183301) (lf 16980386013)) (node (node (lf 112709673787531) (lf 9445881521099733975230) (lf 112709673787531) (lf 112709673787531)) (lf 106114751783057) (lf 58829979639883) (lf 1925349)) (node (node (lf 936845489248256136) (lf 3260687) (lf 936845489248256136) (lf 936845489248256136)) (lf 4362543159) (lf 123709085573321) (lf 16980467885)) (node (node (lf 999903581552459918) (lf 3473729) (lf 999903581552459918) (lf 999903581552459918)) (lf 139101174472877) (lf 53332287348809) (lf 141303419363505))) (node (node (node (lf 1140924421) (lf 140204578791611) (lf 1140924421) (lf 1140924421)) (node (lf 24741897609229) (lf 3342709) (lf 24741897609229) (lf 24741897609229)) (lf 1026932878649892996) (lf 69825364418639)) (node (node (lf 43431850270731) (lf 70926889590881) (lf 43431850270731) (lf 43431850270731)) (lf 483381) (lf 42336231399437) (lf 7047274535)) (node (node (lf 117659959279767) (lf 3522847) (lf 117659959279767) (lf 117659959279767)) (lf 136901614297257) (lf 8855378520966094717072) (lf 1135035764260307116)) (node (node (lf 29139809902597) (lf 3457353) (lf 29139809902597) (lf 29139809902597)) (lf 69823216705583) (lf 136904298930391) (lf 13724936101521842143284))) (node (node (node (lf 756683911430455428) (lf 14020102025498824769596) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611185293) (lf 3244411) (lf 11611185293) (lf 11611185293)) (lf 127007083520135) (lf 122610245034143)) (node (node (lf 96216999387275) (lf 141304224751857) (lf 96216999387275) (lf 96216999387275)) (lf 12685090997) (lf 8117504253868195217548) (lf 66527500755017)) (node (node (lf 14698111115) (lf 3522857) (lf 14698111115) (lf 14698111115)) (lf 94905178124558541550600218) (lf 14832836821) (lf 69826438094895)) (node (node (lf 56628003282983) (lf 3162451) (lf 56628003282983) (lf 56628003282983)) (lf 105015911243935) (lf 8255135771) (lf 69826975162455))))) (node (node (node (node (node (lf 1138823) (lf 140204444672183) (lf 1138823) (lf 1138823)) (node (lf 10846928735012546469894) (lf 3342675) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 140200551833759) (lf 14832853147)) (node (node (lf 1138699) (lf 17249050845) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 3416479) (lf 34637770711055) (lf 34637770711055)) (lf 1035945575865442438) (lf 140202699514015)) (node (node (lf 96217938927759) (lf 141304224555201) (lf 96217938927759) (lf 96217938927759)) (lf 12685058197) (lf 61029271330831) (lf 62129454227497)) (node (node (lf 10403094669) (lf 3391789) (lf 10403094669) (lf 10403094669)) (lf 12819325099) (lf 16443482325) (lf 140203907735783))) (node (node (node (lf 13221798021) (lf 113643749955257345633878072) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786378440712) (lf 3162467) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 106115557171377) (lf 123709890977997)) (node (node (lf 1155085) (lf 115457138711704186634747966) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 1425454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 936859236700815496) (lf 141302345474265)) (node (node (lf 97316511015053) (lf 3326211) (lf 97316511015053) (lf 97316511015053)) (lf 12416639127) (lf 131405532684431) (lf 1925291)) (node (node (lf 87421577519247) (lf 3424567) (lf 87421577519247) (lf 87421577519247)) (lf 11658900736126696767540) (lf 14967054551) (lf 9372022478413690945710))) (node (node (node (lf 11208417415) (lf 68727732002907) (lf 11208417415) (lf 11208417415)) (node (lf 58827831894059) (lf 3375473) (lf 58827831894059) (lf 58827831894059)) (lf 55531042021381) (lf 9298167940976811344076)) (node (node (lf 112709673787525) (lf 70927023841401) (lf 112709673787525) (lf 112709673787525)) (lf 132503030833321) (lf 120410416455883) (lf 7047258181)) (node (node (lf 12147925125) (lf 3490065) (lf 12147925125) (lf 12147925125)) (lf 4362543157) (lf 132505178595473) (lf 16980517069)) (node (node (lf 794655) (lf 3293509) (lf 794655) (lf 794655)) (lf 16980091053) (lf 53332287332425) (lf 1153054011731607728))) (node (node (node (lf 2751602697) (lf 2072701) (lf 2751602697) (lf 2751602697)) (node (lf 1351112876580225036) (lf 3309943) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 56630151028807) (lf 105785658228184424664186910)) (node (node (lf 43433863553039) (lf 70926621089857) (lf 43433863553039) (lf 43433863553039)) (lf 1532087) (lf 1495245658989871116) (lf 108203214782563847118569510)) (node (node (lf 5973155863) (lf 3309861) (lf 5973155863) (lf 5973155863)) (lf 864792845495992488) (lf 1761493) (lf 62129856929839)) (node (node (lf 10773348927599102173188) (lf 3342667) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 96114251527134608856891422) (lf 136904298930377) (lf 139104664461493)))) (node (node (node (node (lf 2483134469) (lf 140204310323415) (lf 2483134469) (lf 2483134469)) (node (lf 96218610196615) (lf 3473755) (lf 96218610196615) (lf 96218610196615)) (lf 9371806279240076607646) (lf 16846119115)) (node (node (lf 2885804043) (lf 16980353213) (lf 2885804043) (lf 2885804043)) (node (lf 11142328850567594852366) (lf 3539325) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 12101532535098123534404) (lf 6510338141)) (node (node (lf 113810124955787) (lf 141303419248833) (lf 113810124955787) (lf 113810124955787)) (lf 16443154581) (lf 12322920488879339945998) (lf 66528037642313)) (node (node (lf 14832607387) (lf 3522861) (lf 14832607387) (lf 14832607387)) (lf 16845856939) (lf 16443416725) (lf 140203907735727))) (node (node (node (lf 2617368583) (lf 141303956283577) (lf 2617368583) (lf 2617368583)) (node (lf 828759099802173604) (lf 3309923) (lf 828759099802173604) (lf 828759099802173604)) (lf 9445602264933595545776) (lf 14832853197)) (node (node (lf 24740152582149) (lf 115457101795695841518534718) (lf 24740152582149) (lf 24740152582149)) (node (lf 8781505959233624260750) (lf 1687630) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1663051) (lf 1153045214564942032)) (node (node (lf 97316510998665) (lf 3482023) (lf 97316510998665) (lf 97316510998665)) (lf 16577454263) (lf 8781587041621250719886) (lf 16846250187)) (node (node (lf 122606218076303) (lf 3309885) (lf 122606218076303) (lf 122606218076303)) (lf 139101174472891) (lf 14967038151) (lf 202317723713640))) (node (node (node (lf 1122313) (lf 13946297033705294348346) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 3482023) (lf 102816082665643) (lf 102816082665643)) (lf 125907840344261) (lf 53332690001999)) (node (node (lf 11610988677) (lf 70927023808625) (lf 11610988677) (lf 11610988677)) (lf 106114751733905) (lf 120410416439435) (lf 13134604255219358924836)) (node (node (lf 1237015) (lf 3293461) (lf 1237015) (lf 1237015)) (lf 8120639541) (lf 123709085556881) (lf 16980418733)) (node (node (lf 794641) (lf 3227975) (lf 794641) (lf 794641)) (lf 69823350956091) (lf 5973385289) (lf 68727597867061))) (node (node (node (lf 92918464454791) (lf 70926889558109) (lf 92918464454791) (lf 92918464454791)) (node (lf 95119232770189) (lf 3424633) (lf 95119232770189) (lf 95119232770189)) (lf 12027736550504451858438) (lf 123710025162959)) (node (node (lf 25840603750407) (lf 141304359002337) (lf 25840603750407) (lf 25840603750407)) (lf 3825639461) (lf 13758980293) (lf 16577781959)) (node (node (lf 729145) (lf 3260711) (lf 729145) (lf 729145)) (lf 1531963) (lf 1744981) (lf 69826572574767)) (node (node (lf 125905692598437) (lf 3490125) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117051) (lf 1794139) (lf 1135041811574325428)))) (node (node (node (node (lf 9463472261) (lf 1144050110474928310) (lf 9463472261) (lf 9463472261)) (node (lf 127005338427527) (lf 3318163) (lf 127005338427527) (lf 127005338427527)) (lf 4362575929) (lf 1810525)) (node (node (lf 10403029131) (lf 70927023726687) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 3473791) (lf 97318524477583) (lf 97318524477583)) (lf 12101532535098123517960) (lf 12987084341976450695256)) (node (node (lf 113811198828687) (lf 3187075) (lf 113811198828687) (lf 113811198828687)) (lf 7986421815) (lf 131405666967695) (lf 1925227)) (node (node (lf 120958896783508) (lf 3522863) (lf 120958896783508) (lf 120958896783508)) (lf 35738222026797) (lf 5973401671) (lf 131407411798191))) (node (node (node (lf 79187223900077411688054791) (lf 9445854497302812229816) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 828759099802157192) (lf 3457381) (lf 828759099802157192) (lf 828759099802157192)) (lf 1153027620096901296) (lf 15101305045)) (node (node (lf 9887652990688889487364) (lf 140203773386943) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030849709) (lf 2064508) (lf 132503030849709) (lf 132503030849709)) (lf 58829979623499) (lf 876645)) (node (node (lf 792713258540826760) (lf 3244301) (lf 792713258540826760) (lf 792713258540826760)) (lf 9076653869361651826838) (lf 114912858317001) (lf 16175161549)) (node (node (lf 855771350710796430) (lf 3375425) (lf 855771350710796430) (lf 855771350710796430)) (lf 12953559221) (lf 16577650839) (lf 16175194321))) (node (node (node (lf 2751537159) (lf 140204713140411) (lf 2751537159) (lf 2751537159)) (node (lf 1053944579064422538) (lf 3195253) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 117111747289221) (lf 69825498701855)) (node (node (lf 1171471) (lf 70927023743041) (lf 1171471) (lf 1171471)) (lf 8855301943827497320616) (lf 1053962173398212746) (lf 16443547813)) (node (node (lf 118208171532423) (lf 3277079) (lf 118208171532423) (lf 118208171532423)) (lf 8120639529) (lf 132505178546321) (lf 1135039063198040236)) (node (node (lf 29140078370853) (lf 3375433) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956079) (lf 8120967257) (lf 68727329300565))) (node (node (node (lf 110510650499205) (lf 14020102025499227619388) (lf 110510650499205) (lf 110510650499205)) (node (lf 12685025453) (lf 3187075) (lf 12685025453) (lf 12685025453)) (lf 113812943986823) (lf 123710025097375)) (node (node (lf 81605370651179753903570950) (lf 141304358904033) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 3557072917) (lf 14832771277) (lf 66528037642343)) (node (node (lf 10671579275) (lf 3408169) (lf 10671579275) (lf 10671579275)) (lf 4228341803) (lf 7852499029) (lf 61030076637231)) (node (node (lf 1368103) (lf 3457359) (lf 1368103) (lf 1368103)) (lf 106115691307167) (lf 6376087627) (lf 69827109511223)))) (node (node (node (node (lf 10000375941) (lf 113643749955258445950943288) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 3473761) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744829) (lf 53332555767885)) (node (node (lf 13624270987) (lf 69827243532351) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 1179664) (lf 131403384971431) (lf 131403384971431)) (lf 119310502109321) (lf 123710025179345)) (node (node (lf 1187857) (lf 3260675) (lf 1187857) (lf 1187857)) (lf 7986405415) (lf 122609439694991) (lf 13355992209000575352874)) (node (node (lf 1302559) (lf 3277107) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 6376054807) (lf 140203773255855))) (node (node (node (lf 13355786375) (lf 2056315) (lf 13355786375) (lf 13355786375)) (node (lf 58827026571307) (lf 3391851) (lf 58827026571307) (lf 58827026571307)) (lf 42336097181701) (lf 139103053717709)) (node (node (lf 11610988683) (lf 9445881521099197104318) (lf 11610988683) (lf 11610988683)) (lf 132504104607919) (lf 50033081278475) (lf 1925351)) (node (node (lf 936845489248239752) (lf 3375377) (lf 936845489248239752) (lf 936845489248239752)) (lf 66524816023607) (lf 132505178595529) (lf 15772262573)) (node (node (lf 999903581552427150) (lf 3522881) (lf 999903581552427150) (lf 999903581552427150)) (lf 16980123837) (lf 6510288983) (lf 132507191877809))) (node (node (node (lf 22541129293829) (lf 140204578660539) (lf 22541129293829) (lf 22541129293829)) (node (lf 33538124898317) (lf 3162487) (lf 33538124898317) (lf 33538124898317)) (lf 1026937276696404100) (lf 52232641437727)) (node (node (lf 17043571204103) (lf 70926889590849) (lf 17043571204103) (lf 17043571204103)) (lf 483383) (lf 51132458688525) (lf 7986864231)) (node (node (lf 117659959222406) (lf 3178789) (lf 117659959222406) (lf 117659959222406)) (lf 106115288703145) (lf 712789) (lf 1135039062795190444)) (node (node (lf 55528894308389) (lf 3539273) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 136903762043081) (lf 139104933028069))) (node (node (node (lf 900799099506311300) (lf 16980599029) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 3309947) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 127008023109831) (lf 140202699612319)) (node (node (lf 113809185431691) (lf 141304224751841) (lf 113809185431691) (lf 113809185431691)) (lf 12416622757) (lf 1695823) (lf 66527500754985)) (node (node (lf 14698373275) (lf 3244331) (lf 14698373275) (lf 14698373275)) (lf 12819341499) (lf 14564368581) (lf 110621361574202983892762670)) (node (node (lf 56628540153895) (lf 3195219) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 104576584825608357357895706) (lf 13798705064517816729654))))))
set_option maxRecDepth 524288 in
private def p688615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119c5fa850f0ee6225435c8823145a1f744908a5897eb035c0738aa707ee1edc1564bf38246039c55383bf07ee10ca5f8c93f128624d449689f312f2276c1148495092e076c233846908ca2c0c2b284b501ba280c28789210ee62fbe51686b897c30afc16882cb154e2a8c55280e70efa1c540598123127e250c49a892d13e6276c288850f17c2125a5f6c7e1107a0d841ad82e9075e1f1458e4be980d215bc55c8aa1118e2ad45f48aa310e22fae58e8b7b123f0fcc1ad843490e30afc1658aa7154a039c3be80b3024624fc4a08935125627cc4c389e90a22143c2348465096212d4581856509d2280c438892104d6247c0ec8000945728ac35c4be985a20d9421a883d07e60fb43f282e88b0f2a8433c8ab90cda19cc2b686b3162e161c55b88c7156a20f4419835b102e1aec35f86e90f8e0b2c3ae4be78cee2aba5f2c4650a212f8e1f6817903752f86234846517bf12c425a8b0297bb0fcc21a4bdb83ee1bd24a7c3af07da10c231fc13b027e03ec5a9462d8c7e18b42b64925924a253a5ecc4710002273453d89189347268c2b28929140d267e4cf82e097af1c4c24b4bd591822ae25e9c39510f92b6656c82e097932f2426584c90bbe11f25cec0fb17392576498895c924f000449489268f331e6455c4bd1923627325e7c40305d12f3617086b9133e2f2e5228a2c9793132c26484c708fa17942b6492f925e277256cc00115b2267a155c2ab154d2f1e19a815e978b05dc0ca4b39925e2ce25e1c7710f652eee15d8bba917722ec55c4a2f8a762efa491c923142e28ba5e0ca4f13ed2efe0848138977b253c50b8a5a9777041c09b4bb994e2276a589c5f910f10f561e583d507ae2c4c550420d85620ab4155820d049e0ba25d5c0011756270a5dbc70f0f692ed64028ab89767194c45647538ea62a925d8cb3d136d1d2e556874b15492c4e55c868516252ebe170892913452eb654989f2975729dc48a474b8e962aca598cb310f612ea63b687b284a7094c5534ba78e4e1b025d2c7c910f92e8e2968aae974307dc1484b9f8ede1ec25cec10100112d4e0378b528c8319045564b9b85221ec45ccc9911526291a5cbc57d0b0e20f25cac2bd05aa0b3c5538ab315462e4e3b78b918e221eb259fcafd06b62cfa5c7cb7d10262e0a444c889156d2e365a68aa48e871cdc3a14785954e1e143e34b8b8e721b025c4c83f10f12e1e2a98aaa970b16ec2ec86b10aaa2aaa594c2fd06fe2ca25c1c671117a0e145a24b81926a24fa5bfcaa3041a2a9a48ec91d00012df61f783f505d11e0e3c187890d812dee1d683b705d10ea64d583a896f31e3c1ff82a696ef27cc54989d68e871d0c3604b5b8f0e2d6a3c6c78d0f8d155e2ab8aaa96eb1d245524917922e0dbc4ccc99905c12dce56c800096e31a043c6852a93fb15944a58a7713f91e163c587850e8a1b025b7c27b045d2db63c587850d812dae53d8a1096d3224c3444b678b6e16c40dd4b65906a16ac41e4b63949e25124dfc931137d2d86527897a96bf20ec55a4b5d922e27f42b24b5b8f021b025acc83315692d5e41e8ab496ab2a4c4c84b5380ea00225a8ca631339191e2b3856b0c8d29365278a4c969f2abc3c68ab2969b0f041d882e8969706ec0de810102bd2d265118a208c772ac431d8aac968f1d8459d8aa7055a0a9c07e872704a92d1633888bd11821ca44314b4394a6089c5a0c93112f92cfe406883a967b2a4c5484b3b8ec21dbc55985590f8d2ce652687b0966f292459aca87150901de03b8aaa96671ed434b8b31949a293c50f4b2f907e2cb645e8ab89657192432981bd02122aba594c32305d12c9e38987b4964b0f2c1ec8aa1020e06fa591c329064622f2590c8bd105a1ab258fc6370ad92c76219843707da0fcc1b082e896372c6c35886af0c522bf258dc66d0ce62bf458b86b2963319d43cf810b0a8a14ca586c27f154910163f087e30fbe15b4174879b0ce2201420288c0960f22443f18b0d07ff0ffc5834b018ce22c0258bc6350c5215b258ac6711627201445e4b0d8fbe2c343cd880511752b162aa863d15892c462aa85e709551d3e3a78aa4961f29dc4af4b0d8fc21f7c2b6879b0cd622fa585c3c507660ba2584cafd0d3e215445e4afd8bba2bf245cc8b91182215c583c40505d12c160be8194960710fc21d8adb80022b6c2b24b01900a16e257fc6af0d66169c3358afd8bc615b257ac10301fa0022013c04f00ce01a45518aab058e1f1c39c87450e962bd436086eb0dda129c118857f004e118257dc7410e6a1b023cdc7950f361b0257cc7cb104d262e527898a88fb12b4255844f08a21b0423e800895ef21f44138a85150e29b257ac721095a12ac3698af38dd61b021fcc3f9154d2bc654389e895df076c1324747956e1d1c5564aed95661e3c3e34aeb8472099a574ca2f0d712b9e11d828e95cb29dc52a4ae38c4e15b2570c6cb04d52b7e4b38add800224944914adb94062b66522891e95af22e455c473b955a1cec55b4ad586b20d7c1744ad38f0e1f1a568c785154d2b3e1b1835d05d12b2e3878aca959b239c38888269597239c4134ac98bb617842b64ac78e862ab2562c5e711fe1aca561c58f061e1fb2108caa304222a9a560c53708a214ac2658008846708cc5514abf813e135a55ec52b0a66027c26a4317904e207418b88009577125c247802d08e1) (ReplayFast.packedGroup 6 0x16ec57e8ac9156a2aac1d88195033a06b40d381af072a2d341e083c707762adc55488df06aa02142ac8075020e04243578aa306da2a9c55788f70e2a2ae41eb877d083226dc4dd8935125a26445378291104a07dc3f88336876301fc01c8009003215a400b8195033a0ec40c2407f8ad2159c00280bf124201fc2ac8af3032a2e7407f85830d661aac47b868a80ff001c0028a9f17de01fa5f8c7cb10f92fbe2a9856915922ec63598b8b921e2dbe0e68aa8924302fc04d8af3014602840038005061215a45b78ac90aa6248403e82c717621644251818908ea09fc0f78b8a9763114c24d87830a5d2dbe003800500fd2bce2ac82cd027524860bb85690ace2bcc47b868b000e001449086aa95e7001c00286b31243154c2ac807e88bb1d1422e47b792422fba3a4cbb108310c263db858f0b020c24484819d169a0ec43a486b290771f1c39c8af28e9324242a9855901060b1c567883b06662dba042c1cd153d020e042800301050c263db858f033a0c243a4495582a615944aa8bed94f627fa491c6b9124600025d8cbb117d125ce32486aa8fd7176438484968f6f005c05f8009007e03242c0858b0fd61edc00b80bf001200f413e82c7045d1ede00b80bf001200fc01e83030b021d1439c87490d82242441586f50f6e1aca494c92912e52fae1708153133629ec4aa4be9915622b4420884317c31fd43f9889497bf119444c4bcb849e0a925c0c2c7121e0eec2198ad50712065a3f5c0850aa6128a3a4c7490e8a1faa59fc49515cb24bc5394a9d8a1e246e0918b8113e523ae54f81cd03862aa4550890f059628b4359855301090ade15b8ab29183005c00446778cee1aaa44cc4b1096622562b286b91796280a419c909106521be33c88be8dbb1dc43d74699917e2ae2280c6e50dba12520c7caa1155a2a7c554818f0a021a6457e866d0d5e2fac3e2c7c5156520561d1826a900b07e41f082908f7f08ec1ee828e8d332acc5508aa90d322a9c2dd8ab5100a2b245558069102a0b4455183570f7e19dc33c8aaf11322ae23dfcab3155221bc1658aa501660b4455187150d1a1abc2a187bf155e039c0918943125a25e44ed8a6f0452125c0eb86cd0876226455c83fb112922661688aa30e2a0b2c55280b301ce048c4a1892d13b612542328be10cb2226244acab911d6230454e87f11236208c52b87dc90df0b2c55280b305a22a8c38a88c7157219e41fd86af0a861efc55788c101ce1fc40918941128624ac49689e912f2276c5378227092e125441181fb08ca21bc5ef4815956a2a845548ab3102a1abc44a8543155e2b9443388c715720fec21a843305fa0dac1738329164623043c0886295cb2ad4551871506ae01a45548aa115662adc3a48aa501662fcc4a1892d13b612542328ae515720fec1df843295cb1df4073806901662fcc49f893513e6226432c84b10a1d22664a1892d13b6125c21d8979044e07ec49f893513221df40738bf11606226444bc23d051d20560348ab50c9219cc33b86790ada2abc55c856f01ce231c3be8ab717ea2a8c3a483570e2a2a940598bf3127e2fc449a84b113e6143a34cc3f7057e10cc34c8ab5102a19e455c88c7077e2ada438c92b13d2139a40acab5057e0fdc219843505fa22541b58329077e2adc4638ab90f1e2302402c5690ad619b42f685530d5d1a66219843505fa2bf448f85dd0cda0ba41c186988a0314040c74699837606f4020815e8b0f0eac1da82e88a0315f434c8aa115522acc2808ab50c7a2adc4638ab907f6161c2b686050c0e22fc45e81bb0f0e0cd440a458787f61a642b585ad0b562f8c5a245018c562bf20c7caa115522ab455985870d621ab42a985430c2e2aac557806910e2063c15f82d105961efc5538aa3154a039c0598123127e25044a18935125624b44c889e913b6140455a88051572226444b86590cba0a3c148823d03f62fa2402c3fb100914062ec8715092a1404273418f9542161c3568beb031e2ad24a9c1530fba2b944a9487195662a8455485870d62154c55580690a862abc3568617155a2fdc55a8b3f07e60fb41fb83fb05d22a9c55c836101ce21c458e8309107921c61b082d105962a8c552883d01661f8c0918ab7128221c4495843b13d213a259fcab31552161c3568b3f17d92fe625884b517d32c0c2744b3f9542161c35886ad155a2fdc55a8bf91572154c55580690a862abc30b8be9167e2dec58e82bf05a20b2c5538aa3154a039c43880b30876048c2748af112812cfe2b58b3e97d32a8435886ad17ee2ad45fc85531556150c5578be90c5615b25fcc8050f7e2c7448f843506c20ba41c28383117a2c545fc4805918222fc40388050c0a15b45cb836105d20e445fcc1bb037a01045e34bf78f8a063a5efcbdf09cd063e44a818f08660fec55c88c717db18f455b418f9032063c1f983ed07f60ba455c83b9118e2ada0c7c43505fa0dac193818f0375225640c8a2d17ea2adc4638ab907f610d456a835907060e1445f88bd0f0e2d9c40a4587955a2a8432486730cee19e4336856d155e2ae42c38553155601a45f48ab717da2ad42ec8be1112a2a8c5faca2d07720ebc1748ad517b928b621b843307da2b5244acab5156e1d2455280b30e2a0d5c55c80690bb22f8455b856f17e624fc4a18bf1126a24b425889f312f2276c5378229044e12540ed81d703ee)) (q (ReplayFast.packedGroup 6 0x2ada21bc437155110c62188aa8885f10bc554408189120874040455d89fe1ea424484d9023e15722adc68d09fe13643d484890ab5126e24d8aaa80e72aac0398aa280f72aac54f807b154504960928a9e826304c454f412b82562a7a115c22b154501de03b8a9e80f32aac03c8aa2825f04bc54f4075954601d454f406f953e01bc5514135826a2a7a03ec21d023e01f2041c21d023e122404142d985021ea408f821d04b20b6216bc21d08220a0412c87a905ad07ce10e81f289db13b455644d189a22aba269c4ff09b2134a26ac4d909a9135e27f84d6899b133455644ef89de2ab2267c4cf155d13d627a8aac89972ab42658aae89d713ac55640d584b2136408f80d482330a0427f811f0231046e140819f023e13fc08d4137826e2a7a0dec1bd154107060e08aa0837f06fc550413982722a7a09ec13d153d14c62988aae88c31364230445f8912117a2efcaab0bbe2ad22eecab10bba2ad20abc157154105660ac8aa08ea72ab43a98ab684e709cc55243bb95520eec55243c187822a921e3caa5078e2ada1decab715520ef455240cf819e2a92066caad153e033455242c5954a2a8c1628a9e85632a9c55282b115450b2e5528aa905962aca164caa9153e0b2455242b3954a2aa41598aa6818b2a7c0628aa4856b2a9454f82b5154d1a2e27f8893033e1a2a08ec28109fe067c08e413b82762a7a09fc13f153d2c7655a8aa1163a2aa227bc4f7155903460688aac8a772ab454f853b155d14e65568ab10a722aba27cc4f9155902f655680bd153d031e55680c7153d2b1e5638ab28a972aac54f854b1559153e5568ab10a9e2a7a3a3c747156515365568ab30a9a2ac22a8cab3153e15445564afd956a2bf455844fb89f62ab2278c4f1155913ce2798aac8c6b2ac431a8ab68c87190c55b463d956e18f45584b17956e2c5c55846a58d4a2ac2313caad0c4e2ac2319caad0c662ac234ec69d1561221e4438ab68d531aa45584639955a2ac431c8ab68c6318c455b462f8c5e2ab2340cab90d022aba337caaf0cde2ac2338cab90ce22ac2342cab90d0a2a82335cab90cd62ac234dc69b15611a7e34f8ab096371a3427f8b688cfb2a8433e8aae8d072a843418aae8d0f2abc55c8687154119fe55c867f154119e65588ab90cf22a82489cab117ce2a82339caa10ce62ac2336caa10cda2ac2359c6b315611aae3558ab08d631ac455843c98822219c12c83c8921b219c40c841111261ea448948f595422ad455b8b1b15610afe5538aa9057e2aca15cc2b915510af65548a9f057a2a9a45fcab5157223d4554479795522ad44868ab085a32aa455982d115450b565598a9f05aa2aa2344c7970f3a1b020dbc1bf036e183434440c9953e0324552483d91da1f8c41e48bd94e229ba322cab70c8a2ab2448c8bd117e224440187df0e421b02590c62b10be2c8215ccaa305722a9a616c8530f2622fa615c6b10d6619bc58b4c298bce01a45554c2781ce1efa48dc91b0a2130961b0835b05d109fe1e583f307ee0ba4553830b051e08e413f4bed8fea1fcc237856517da27325d4c8cf1751308e3e687cb17c130864818b170d5d307e0fe81fb124514b6265852c926324c44cb473f8e7e2a9260ec4c90a59306e239852c983329444a3ca23128d24ae3d68a4912562a1460bc87910fa3056422884318271f343e789a2918302544604ae38c662b8a608c5490d5e1ac43138ac8981f302402381b6981b04fc0638b9d02791fb6448874d0fd9268e4d182e09817001c0e18aa1021a30260db81bd0b66057a603c235045e006c0fa42ad8d7e085415382ad013a0952602c26704d608ec11f81d703b62f325e5c1b715412e5e5cb8ab48aa707ac1884369821a06041fe81bc83770da42a98327037511765e58aa68867117456a83ab07de10ca5bbc43716ee10d24adc93112b5300e1ad858694bf29dc52f4a0394061592600c74516b61f1a5ffc27f0e8a0bfc0f941b983722a825fec1bb15412fee48786b097ef231c5f4407f8c6e01fa5f9c0fb02752fbe4f68a4f15152f7e420884311292f3e5d88bce831f237c0c74bdd87ae22aa5e7c58714592ec61ac8bdc96ef0fcc2c34b6b8aca199c5b589fe96df119c37e8494961f10f42744adf8a222ddc24a487188ce1194475889910e227d248acaf113b123ae2878bdf0a2106d65878a5e836706cc0da82ac88bb10dc21a83b516f90db64488ab686130ab455342c790862c0a0c3c915000102160028007010101fe03f81a7153e02141848adf08ba23ac0c3859106da0b1c0e18aa0858f0b1c0c581a7153e28b45b748eb80fe069c54f88eb07762dba475c085002e01fc0d381970b0623aa5c5caa70aa70ff45e7445d8aa60214069801708b92e062198aa88aa72b7c2b48ac90aa61aca4a4c123124324c44a4408592421f04042440388062a9a042c9210aa601fc0d38083058e021455483bb08662e040cc838915a9021603f81a701092e061dd8436924301fc0d38a9f12422b7c16386b30b06073455483bb170210da5a6c2c70f8d2bce03c807300112b7e03f81a717162a7a154c2a9154d24d6487890915520d5455a472b8a5a14cc39584d4925b1f1c3a28782924301fc0d3836d12410abe1578aa69243069c5d88a9e87632b7c0f4436d8ad22b2404141a781922bca03fc07f061215a406b80390012007400b80190b22) (ReplayFast.packedGroup 6 0x2a8a11ac23515450d7e551835f15510d66554835915452b565518ad515512b3e55a8acf15450d9655a8aa306ca2aa2569cab315a62ae223dc47b1555120e2418aae80e32aac0388a9e83030604550418383062a820bbc17715410a7614e8aa68a37146c55741af835e2a82292c525155d14a62948aae81fb2a9c07e8a9e82072a9c0818a9e820b2abc0828a9e81ff2abc07f8a9e8a2f145c5574115955e045455340fb953e03ec550410d954e04345504111954e04445504101953e04045504113955e044c550410f9542043c557410795422a9c0838a9e8c6f18dc55847e1956a1f8455b467595622ae433a8aae88e72abc2398aaa89932abc2648aac8a331464557451d8a3a2aba28fc51f155d14862908aae88ef2aac23b8aae89031204557410b955e2a9c0858a9e8f132abc3c48ab2969f2d3c55c4791955e2acc3c88aa6822f2abc5538117154104265578a9f02122a823c7cab9154e1e3c559412d825a2a7a14dc29b154d04a60948a9e85772a9c55182bb153d0b365528a9f059a2aca161caa515520b0c55142b7954a0adc55342d395662a8c1698a9e8f7b1ef455942c1954e2acc1608a9e859f2aa454f82cf154510ae2158aa8885310a4554462b8c562ac2263caad098e2aba33dcab90cf62aba334caaf0cd22ac227ec4fd15592bfe55c8ab515fe2ac2356c6ad15611abe3578ab08bb72ac42ed8aaa95932aac5648ab089431284555449f893e2aaa24ec49d1555179655a85e51555178e55885e31569126624c8aaa8bc32ac42f08aaa8bcf2aac55885e7156917a634684890bd117ae34688190bd51d36556874d156d1d46552875115591cfe39f8aac84ef09dc552488f911e2ada445c88b156d220e4418ab6911b223455b4885910a2ada43fc87f156d1cf6552873d156d09c61388aa484f709ec552473795661cdc556473595661cd455b474195661d0455b47b98f722aca3a2cab30e8a2a9239ccab30e722a92069caad01a62a92065caad01962a7a13ac275154909be1378aa484fb09f4552427984f22a9205fc0bf154902ee55280bb153d04ce0998a9e8187030c54f4127824e2a7a05cc0b9153d03060608aac8c532adc3148ab095eb2acc5ba8ab68a832aac54f8541155d14f65588aaf0a7a2aaa28ac515155d14de5568aab0a6e2aba2a4caad15621524555455595622aac2aa8a9e95872ac45c38ab28a7f2acc555853f155d150e5598ab10a862aba2accab31562156454f454595622abc2a28a9e8aaf2acc2ab8a9e8a8f2acc54f8547155d1a863508ab0883f107c55446a38d462ac23e0c7c115651eee3dd8ab28d4f1a9c55848b191622ae2479cab5156223cc55c48ff956a2adc47f8ab091df2ae455888ef156d242e55a8ab312162aa2484cab3156a242455848fd95662ad447e8ab691db2ae455a88ed156d240655a8ab712022aa2478caa9157223c455b482f905e2ad2482cab3156e241455448f995662ae447c8aa891ef2acc55c88f71561240e5598ab112062ada483caa9156e241c558490f95522ac44878ab291f72aa455888fb15711f0e3e18ab2902f206456145ed903212242f641f584b207d23d4caa715ea2a7a3d0c4ff0f52224c3d047a59126205a242c4890909121e27f848685030a043d484ff0f491e8e14087a911261e8a57dcab315f62ada3cdcab90f362a9a3afc25910ce1ea426c875e8eab219c3d484d90ea91d76433825909b21d723abc86704b21ea43ab47ef90ce1fba297c52f155d0a9e1538aa688fb2aac23e8aac957b136455e8aae8eb3096426c87a90eb1218e4338862957f13fc55f47a7850213fc44987a690c3219c449886090cb224c432475b90ce136412c87a90eb5230e4618ab8962b2ad455c8b15156122e655b8ab911722a9a584cab5156e2ae45848ab084ab096412a425384a62a92136c26d15490a8e1518aa6852b0a545534251954a094455342578502095a14fc29f154d0a4e1498aa6841f2a9c1078aa28433087410c4297852e2a9a10bc217154d086e140821a842b0854553421384262a8a207c281033e224c207415d833e05720adc19f02b50ffe55c83ff154d0d9e208821d06cd0dae40c821d06d50eae55283ab1551093e553824f15490ebe55b83af1551217e42f8ab890b7216c55b43f595520fd455c41b183622a82210c4211551107620e8aa88837106c55442a185422a9a1f7caa907de2ae214cc299154d0fae55383eb15510fc655483f1154d22ce4598ab8835b06b45504425884a2aa2211c42315511036140841111261032205c2810822067c205440995722a842048aa68807100c55044019572100455043fd95420ff455343fb95522a841fd8ab887f32aa41fc8ab887ef2aa455083f7154d0fce55483f315410fb655483ed15412c0655a8ab916022ac2295c52b155d14ce2998aae8a6b14d45574b1995622ae454f8aa716322aba22cc4591559113e556844f15552b065568aaf15822aaa22ac45515591136556844d1555115e22b8aac88a32ab42288aaa88a7114c555445b89b2122422d491190ce206434688930f52244211bc237154520de41b8ab4885b10b45544435886a2aa241cc839156920d641a8ab4895312a455544a7894e2aaa256c4ad155512ae2558aaa96232ad45558a9f16222ac2251c4a315551f1e3e38ab2960f2ad455c8aa7156e2c1c558474f8e9e))) (q (q (ReplayFast.packedGroup 6 0x2a941c5885b18c62bf4632cb810f8a1aca631c5e9154a0e2c4428c5f97021cd60e782d48bd3220c4428c5f10fe2bec39a87470e822bd45b2883516ae1bbc6318431071621942b486130bd1318e43f8b5716ca221457e84370c161f1449a45e9886e06640cb82d105aa1f1400f846101aa17a4003807d094d31860cc8197003e224a62fcafb0e822d6c4018c5f06da22ec3f18b7c98bf21fc42b8c5d954a20d24bcca7112f1313e138824f189d316e304852e8547083c12782a315aa08bc0f581ef05d231143604c5787d6315a62cc5330a5e182426a4c5787e20ba262ac3f90611314e1548309070e0952628c731071e095a627cad5045d313600c8552989702fc06780089893093c1378ad50459230601c88c08daf2efc36b822e988f2294434882082bb05740264c458dd208d419bc03b066d310e376821898830d843f1890116ad30fe25384ab0afe118261ec84310f130ee3438530987301b438982290f6625e45388a4a986f120c3604c35950e261a619c23d183d23f647e87c69863184c4324c2f8b761aca616c43909d130ae0688008953724c454d4c29833a025c0cb4c2595a62bea610c03d043530763218c1b8c6215b2608c7c7181f1e2457d4c0d86060c341174c0b87960f5c1ec8107061130262b585a71579301e05c80c300112f763be8bdc860b0bf4182822c980705dc0de4c0184620bfc11a4bff818a1ea25fdc25101762c325fac8d317c71fcc4564b6d88ca1422557c4e908762aba590c71f14922a1c51f4a95949e27b2537ca6f14e22a5255cc0c516a600241078230956f1bf44124ab5814e04da4cdca7b13360b82557c4e909ce10f444c4aa78dd21e92550c211045d177e2ef85e50ad9224e187858f02991a3605380b30c8a0662344cb81086e0fac56a44ff955e1a2455341b7912613fc34681b7154120f655a8ab7107a2ae2448cab51572224455b4ab1956a2ae45908ab095672abc55b8c2d15712ab65578ab718562ac2554cab518522ac2552cab5184a2aa213fcaa1154a09fc554493595662ac46108ab68a5b2ab42968aae90332aa45528c03156901fe5598aa500fe2ac2208cab3126a2ac20ddcaa7082220640dd8aa095e72acc5b68aa6923f2ad4550891f15512aae5598aa917f62ac2551caab15e62a8a54fcaa915462adc5fa8aa092e725cc558478395522f8c55041a795622a9454f81a7156513665578c1b1555063e55787831565047e08f84d9031e2ac2395caaf09b21caa5adcab916b62aca419cab1156620cc55a47ed955a20643f68ab697e730245504be7981e2a825c5cb8b1541154e55185531549117622e8aa48b0f2aa42c38aa490772acc41d8aa488672aa455c8aa308662a925e7caa515522a845e78aa2925b2acc552892d155d21be55c8ab318022a92156caa1156221bc55c4259954e09641564b4d95662a945a68aa2843b2acc552821d17fd06ce55081b3154d0da6553836915412f265508bf3153d2dde5528aa916ee2a825d8caa915422ec45514a2d95522a845168aa2978b302c5534bbf84b2301c551494f95522adc4a78aa097772a845568c0d153d19de5588aa10cee2aba571caad183a2aba244caad15c62ac2042c21d091202125c7caad1562304455548679572219c5548b8f156108365528aa7041a2a8a5a9ca9f16a62a8a5dacbc5154118fe54f8aa30c7e2a821eac3d515692e7655a8aad15562f245574b95953e2a845df8aae970f2a8c5538a9f17762a82517caad155e2a7c5178aa0970b2aa45ca8a9e8c5b2ab43168ab697072a7c5ce8aa0963f2c7c5584b7195662ae45b88aae8e872acc3a18aac96fb2aa45be8ab896f72dec5544b459572219c5a28ab096f3219c5588b8315712d9e5b38aa096eb2a7c5c28ab095db2ae45768aa68f0b2acc3c28aa496772a7c59d8ab08f1b2acc55c878d155d2d1e5588a9f04b22d1a5b2cb6515692d2e54f8b4b15412c8e5918ab8964b2a9c5928a9e96572a7c5958aa095a32acc5538b791571191e34684d910ce191a013cab3004e2a923ccc799155d1e76557879d154d1e1e559878715711e2e559878b154d1e4e557879315711e565538795157122d65688ab28f032ae43c08ab290bb217455c485990b22ada429cab710a62ae2404c8091569203e4078ab8910322d455c481190222ae2405c80b1569200e55c8803156905e60bc8aa082f705ec550482990522ad2415c82b15691f9e3f38ab68fbf2ad43ef8ab69027220455b41ab83562a820d4c1a915410a961528aa6901b204c55c4807901a2ad23f4cab5100e2ae20aac15515410f161e28ab68fc72ad43f18ab68fcb1fa455b43b78fca2ad20cfc3b7155106160cf81848a4f149c55745238a462aba23cc479155511d65558475155d11fe23f8aae96d32ed455a48559572215455b479f955e2a9c3cf8ab8880b2ad455c8aa71562101455b48b7916e2ae242bcab910ae2ada203cab9080e2a82418c831156920b64168ab486bb2ad41ae8aa286c72ad41b18aa286c32ad41b08aa886b72ad41ad8aa887872adc1e18aa4876b2a941da8aa887732adc1dc8aa896172c2c55b43bf956e0efc5544427884e2aa21d9c3b3156d0eb61d68aa8958b2ad45558ab7153e2b1455841ef954a07bc55141f183e22a8a252c4a5155508be1178aa2846308c4551422d845a2a8a0f5caa303d62a920f6caa503da) (ReplayFast.packedGroup 6 0x2b1c0e180cb027e04ec0e3890f0c761abc3598cc51592127424f860918f9331601c8ce3023a002400c801d032a13f43088cc499c7027c04d84fd13e616340ca4af3804e070c3a1878b15e6046a670c6af0d66169c2f68cdf8ad21a2a66ec6af09fa182426b4af38196330c09f813b01fa1ea45a98019033a064c317818505ca0b9c1f5836b08591d063a08af30f8d336e1fc8cc911760c2404e838f04a90e061c0825499b30e540cc4a9b847e21043ba88ab15360a3a66bc451094d33561ab822699a71fcc4124bd18d7211bc5e88a2899a311bc10489d3142e25c2667cc5f199b07f40fc8bcc98f710dc63d84349997118c2534cc987f20a9a4e2ca451389331e4028c04998b06540ce84fd075a132c0c24cc396f60eb41f8825897572eac2244cc18d7e1aec3ae4bdb8fe22f6a3e0c5a70bd504961d68184804f009c09287390596046c66087c116ee2f3c1dd80c9017e0fdc1f683f306d60bfc18089449983009c0928739059632f2653c66d194d32e609e8cb9027d32fe03880771706002405d813a997b0eec064813f0276041c5c1801b00322c344a2838d032532ee31f8811197303145c14cb5818a0022502c0bb01fe04ea4edca050ac9049601381250543071c2ac427b8cea14ca10ec32306d60b9420741258e72009c4a4812505960eec0648437170204ec10e83870542027412b41259292009c39c87450d820b2c5a686ed04f62b541d5881117020e1c092813f04fa08c2092c22b024a2c3213dc22f04f610da4a4c1c7121d218605d80c5020a002240cc4e7096a12cc4914811827a04ec05d8b52804f1ce43a286c10596070c01388f907f61e1c0e7867917022f544088586817f0eec5c0402783860b2c08d81cf121e009c5e783570596243c5bb8bcf0e721d1436086d90e962bd408d83bb17020fdc1f683f310c20ba417f83011032251405380bf189600ac4a449919226044c299494993222b0c2a18cb701ce25244f84991925a32a407384d30246250454389e9196e2b24315866d02f618524a2cb0d032605dc12b48198796231c30b861d0c4a06740cb80a7189606c401586af0d5a2b0c2a185bb0e2a1df40738123128a24fc4a18a4f152629c4539899113b60ed4412828f092e1fd45f08249160517a60bc8ad4876b1c2c57c4027804e01a4561411b996a046c39c87450d820b2c2f4890b10320ed265bc4e709d212cc25a843d087e248a10ec13f161a006c10e481990322a941b282cb1216032464c8389070e064c586802304390ed61da8436996b046c165890b038632965bb881916391b1e36686c6876b161c1da880b16be20d42c087ee990b0eec21b4c8399022a9440c83eb1701320621b843507e2161a63dc3f116f5263e3c587c68237242c08d82bf02b920262a187910f8d1cd64e0898e82bb32641f583f1154a2dec21b411b99061d0c56387350a9a17a448588090bce178c57e85dd0c4e2bfc357866d0cd231ec6428ca51902030406880cb106a046c00480830de2202c377815c990b242c16887c70dd21bb441a8c0d177d20ce0ed870d130d20263a1854d0bd2242c35984890c6620246428832994b18ec35786b30bce178c57e860913eb18344f9c4fd032a25d6012845e90e321c463b8adf13ea27cc2e18a87152627a44ba8ca4996707f41134cb1827632be01c811c930f261c1354c3398660a3a641c7351216320c0e18cab0f8a32b664c8c9107da2a92655cca915fa18ac33686ae99531acc35886370c56329e339856c99071cd46414ca5844e07f45574c8385aa15646414ca3993e2bf4650c62b0cd21aba64fc6b30d6218dc315866f0ad9327664c83f516fa2dec64dc361086d326621a8b8106b62dea641c7350bd2242c3e387210eba1aec3688c990bc62bf43158c830d5e1e9c3344c998d661ac45ac86010c6e16c42b64c978bce12b2009c57b0026051262fc39b0476099a40ac1d710291cd6485873518be2a924d0c9a105c1325625184ad007e121a62fcc5f1927071c1f64c5f875a317a39ac90b038e1cd4648c437123e2dea647c17b17f932365be87e916f610c2645c6010c1a065a644c6d10fdd321e1978b5e990b2d7c36883610fdd320e6418aa5086e10d40cf8b7c99070b941d68c7907122e0263dc361154a0eb463d4c818fde0c3c17282e3033e065c218840f02f531fe2b585a707172b5c5ea838b10c531f625388c109f931ee2b6862f02fe31e60cc8197003e053263bc8710a2131d650d8a1f150e293c4f489dd092a119c2328aae930f08a44c38a8712ed31ce1a08226933329dc4cc418794ee061a637c3fb17a931b622684a298670a44445c23f186517a64858afb111631bc636863d0bd22e5c21b8c610f8a1abc359860d15f931c6334856c98d30fb46344b51874e26b61708b51135931be44683af077220d440582e898db222c48581cf05aa31ae1df8436983710dc48f894f07720ba25cbc36d16ca2e5c60d4c6987e60ba2632c17b18c1318e2518c6909551b1e36382289117318c5528afb18ca222c48586310c8615b44048b590b4e16b40e3878298cb2a941d7890b18ca17a41b64c65954a0ebc6328c6298d300742304c6598c2071c0bc4c63954a0ebc57d890b18ce319463186b306da1f145c0838918c1319e4188afd0c52216c1b64c65962e222c4048b5898c70ebc441838b18c917a644188850bd2)) (q (ReplayFast.packedGroup 6 0x24ca170ca6305c12476531891c939f298c4e7496394c6258a4d4ca7b1351246653d8918800329ec0004a0b94f629e24e5ca7b14ad258653d8960934f29dc4d349c194ee272a4b5ca7712d50bee4e082fa93df288c4f749f9944627e2504ca4f14111b9e53886e693ff29c44ff45a594e21692190ca7106411c7e543871e8d9f2a1c36745ff950e17fa1beca8706f9281e5498a0694032a4c500499d9526267201bca93006d1c7e51f871e9413290438f4a07947a1c7a373ca3b0dcd280651c86e68d9f28cc36749ff946a1b3a35cca310d7126a651486b8934f289c35c45ff941a17fa4d2ca0f0bfd169650585a4933b28242d24565940e1592499ca010ac924664ff856486fb26a41be4321934e0c8217dc9a505f50b864ce82e0806f24cc01b40019232000213fc3ed04fd1d264668748984f231c6234ab18cd62ac2151c72d0545219e171886684db09b4627440591da1012448c8ed1121084e1098c44968b15ac5a24b798ad62de2612c77d184d306e3d88542960f23b45834b0991da2c2255cc2bb1571047e462811e97f7128463e4bf9997e32e25f4c2c919792f3e2d58c7e978f240460d4b9d91fe319a5bac53717392ad60598ab49657195c5954b478ba630ba36bcc0d0dad2c961eb8b249677194c4b9425985ce096258ac5d716e92b361a98acc93f714f44fd487191e221c24ecc2b913b11a2615c868896030b1465d4811858a204257fc2b3190529d61598c8082bb0af40ae4a218f2e05724fbc8bf193910ce161843291eb23fc47a499785862f3a4bec0cb145d25ee4798afe8f0b177458042b7856e1e12407c2b517f51e2605c8bb48f0f23cc58a44bf8b6e2f1a241c3f705550e2e0c7802702361d1c3a18737039e0b542a88bbb0906175c065838b027618fc3c3878b01ae2e0c1ab800b00ee006400e84f50c2e12fa1c5c18f039e0b54241855117761cdc3a18747004e046c065813b0c7e175c06b810717060d5c00580770032007427a86170c5e190425f8685101e23e41c544bf8e2a2374329877d15be119434b8a25143e28844e08a4f144625f44cb89f712f629d411387bf100a143c4138c13097e12f460f44f5832a13f40bd8abe890715445dd874302121e2409d80c7017a13d4241800895e719243298c6e95db075c1314a9182220022060c0c118551906320862f0ad92a3e6098826946f0fdc08b83089183043c00444f589ea230429749f38ad205ec26389f292f728dc4bd87cb0e16076c36386ce950b15b40a4819c94db07e4113418f831e070c16a4a6b90ae0db24fdcc9f19422b224f6c5830ad927a60eb822890e321c41dc83af16fa2b5421a488b911621c24eec1f504610a861918199033a0e2418082e8831f063c0e182a093b331ec344835916f5263e2d484a692930ee41d782e8902f16ec2e986b088370db440b8196831f106c47c818f18490c1635986af032319ac564418f831e106c47c81c3027a04fc6038043060a0114082810315e6009c08d87c716b61b0c36984a700da0642182c871060a2dec5be83590869106e08d841b031e070c09e813f12922bcc0138c07020633ac08249858b76175c35948b780c607644c3441b831e070c09e813f004e301c06180430462300436a81f4831f063c47c841b184921c621b8b8106be2df23aec4690929106e579818f11f22bb4013804f0386046c3ae841b010a1f1c5a78b5b0d8632c40c8c0f30ec21c541ab85d9014e301c0158985038e245421d88710cb622dc3248b8103221aba45bc761079622dc35786370c5615b42c98b03047a12d414784e715e2264a48ac4e9122a125a4c2c7610c2e188c31286af0c9222dc56f8b8108ce0e545bd88eb0626338c4fd441b96a602e409d809b0836222e5bd835907ea10d23aec18f11f2070c0388077180e002409d809b038e106c5bd819f07ea10d4194875d0c6e18ac5bc856c8ebb06541f586b2883710dc5c0819306022df21f5c5830299063e0c78afb1292070c08d8c6b077e2e041f58ce7131d0fae1df8b5300ea2b541af80b9071206640c986430299063e0138af3023633b42ec8949009e070c674871507d6029c603802b038e1f1c3b08721031e1d743318ce10d86185c31b862b032215b45c085930796106c404cbf909cd106e46389ed13d2293c5438a9713b22fa410ec43b092d063e08d80270f8e1d84053871506ae231c2ec8c9f1012063c1f2821d0d860e540c886af0c9219bc2f6856f17d22a445498a6b19a626121f5cced19d2021408d87150bb225240278af30386009c09d80d70072071c004800b0032222c331811d19c231ec30b86370c5615b42c983eb072a2dec1d6841b06260c945a38c1715be2a2c23389dc87d72e040c983eb0309222e09d80d70e2a0d5c46385d9193e042c1f2821d072a2dec1d6831319de185c31b85ed0b262cec60b8a8f150a2704543897d132e29b4113828f076a222a677c1950d5e18340c24ce9804e2bcc660894903862d4c03a80b902761ea467480fe93bb293c4fb89dd13da143c24b84dd155d33b60e18071180e070c09d811b1292070c03d80770f5201c400480ff004e2bcc675cce7198233a63d387c6982f231c60b47a78e421e9a10ec21d086d339e63583bf043b08745c04985930a29ac6028ce58fee2092671c7351809331624484fc98fb01c403b849f001202f427e4af395e6) (ReplayFast.packedGroup 6 0x366e114822703f635226ccc4650b8612525c7cb6917a906460c88b8f0ce212226cbc7f30fee082a0e4c0cb0392073408d4d9583aa08ca6c6c7e1194d2f6e5b48b5e8e8725ec24486710bba1ac227dc6af0d6619c42f641c981961d0c6c6854d1afa13ec35786790392063a3dcc7cb10ed06465c781910d651d0e3a380cb039a36546be8d8d0a9a1ee427d8743118e029c27a82d1057e063c03587151ac61abc2dd83570c92244c3be80e702462b7c4a1846312f222f45ed4d9589f636342a68d7d0d5e1acc56481c30cd9364e0eb834d0451364607080db16e5363e2ef847c9b1b073c06547b98f7213d242fc7c9104d0ede5b487e90ada0edc174460b90be182c17487e917a9362e3428bd494db0d0c5364d8982f606e26c3c6850ad9361633f817b1b07323c02081bc9b0319fc6474d7f812a04626bec7c309e935ee4b7820a944f170451345cd8f9a17344134a9988ca1fd428888ad13f22a623a5c74b134135e65fb877b15d135de38581db0d9d35be0db85a7037d35ae11f82669abf1dd46b54d4794de22a2692c1db04d51d2e11e8adc89eb13d43a54cc392c225b2122c001048a266a27ac4f50386351c2a68cc31a4a23dc33c863b0d5d330e27a81c309ea35bc0e683f717021d0c3c58cc29a4b357c6a3854d09ea35bc0e68d7301ce1df43a1873703861b646b180690c761abc2d3866d0ada15fc2c18bb5014e048c4a0893f186a2d5466e839516f6331c5d84cdd9a4a2e025dac63b176a33726bacbb116f628b26b9c1c30c7635c648986ae9adf13d46a381cd121d35b64df841895f31c2457c4d6b847e210438f4d69846208dc192821a9acf13f4295845718e1359642088789ac7243c2a68aab0d6619cc2444d5f89ea07346af449f893e133427e4d61994e1aaa685cd0b041131c63378c709abf351c2a684f5121e070c6aecb8f0ce619b42448ac90d65356e0578ad880fb0014003807c9ab3118c2524d57908622926aacbe1103d0df6422837c9aa708f41464d5187ca22b26a7cbaf1a353536114822703b6307a6a5c843115535260ec81d715b1351e0e784f49a8b05dc0cc4d438dfe2f7a26cc68309b135065c5820c9a7f0ce441a4d3d88ce11a457481db0452089418a820a8daf0cac19786d7106934ee22e82e89a73100420382e899fb209467e84949a6f342c1054d3592d22722699c1ed046d34c61bb82669a5f24a41054d2d938e25c2695cb7f061134a63e78d2899c311942348ce09a530d344134d27847e1eda22cc459001119f633e86830ad934960d881969a470a0c1324d219386112a68fc7cf179b21144208bcc9a3b1e4451b4d1b8c42186c2b24d19920a2a7a68bc6c9150d34562258d13938a280a688c20f02220c22687c6510c9a268a686c001030e27344e184710d6a1fcc543881c9a1700044b64d09876a209c57489c7150d341e23288949a0b132c2984cfd8b422002679c8ab19e622b2674cbbb00e201dc05e8b8302752f262a884890bba19cc35845518d661abc3368afc89eb032c67e855119d22eec5e4813b17060424520801909e9340e4988c3289eb18ec39b84f492af054c105896f12ad340611b81ed170533fe1c6825499fb07442a88ce91776013c1c54c3d8c3630f267dc77917e933e6231851099ef0c1c0a64cf5908a22aa679cbe10e36099a678c13f027633be03b87a899db18ec675cc9f0d5e19a457e4ce9838a063a55bc9db17c22adc5744ce7904e308c4124ce38fba112c4e38a5a823b000c002811c99c32dcc310861b1405334e0ec826a93bb30044ee4cbf847e248a5edc22717b620924a8c95114d132f633c86ae997711c44e98a6699632ebc5348800990707e46414c3b821230ea650c3a10c89327611f8262990707f440040fd827e04ec07e8b52990307641144c7f91b61ec263ec8fb111531ee338866b0ad91a2e2b385690afe1a2c3554c6f924e279c2614a7594ea1a241ac858698cf1fa45af4c4f80d217646174c478e222ea2622c6b30d5e182457e4337807a0cda617c70f092d290601c8a4098570a9415586ed0f412f5e027807100de17545eb4ac18ed61d9c5744ab996fe252421740bd818e02f400447938f321e4c3604ab193b6299c3ff49958522089c4bc899493ff076c4ff4a93820a03fc0044a4395ba249c574884b0ac91dfe3bf8a0d14852a1e2bc844a8a3714dc295853309962a8c28d4a7b8e0a1be43db4a798ece1ec20fac36512022d7c6208b5714e21f7c19986f10436308400181f5046d29de4d3846d030d04960ce8125032929c636b8b5694c71e5c57e8a4e94af19a42638ba2949f1acc51186b0948b2d7423589a6948300740044a3f827604fc08280ff147b01dc0044a3b827604fc07f8b529473236c3e589ff8f5a27fc5254a3580121b042d686ed009928ce3cb8afd0d6128c61b28236945723145db879694531714513c7f51049288e33784888a37146c28f8a231582129a511c04308ee288c22784a69447131c26486c10956129c37a844d0b5615b250bc44b1002297c4e14a1591e62ac2151c2b30545219e47d8866936b02ec55c411f91b6047a4a8c9b512a125a64da8968930726d44c149db942e276a507ca171429279650b89e493a7285c4e949c7942e271a4acca1712b1278e52289e293a329144e84965948a259249eca45127925be522896e941b298c515493394c6)))) (q (q (q (ReplayFast.packedGroup 6 0xe0415248598f520b0418447ed8e7e1d4436045158ede1db408b4099820e2dfc18482a50e5a095413a8099037a04ec28a87a10d762efa151c3f7057a10d200bc3bf002d0a663f08836852736644ed81b392e234f20d5cb170d59005e42c83f7120e10c414981b3057a0ae400b863d053205dc3f6819d05460c9c0d586ad0d5e16b40af8b6109f10a8e42c863d07ee06cc15c82bd0526241c21887ed033a029c14c817700ce0ce4388801710b600240158111037e19e46538913119e311c2b78a53149624845a088bd02460a8c11380dd03ae07644ee485b90b218f41fb81b305720af4149890708621fb40ce80a7053205ec03383390e22005c00580d110b619e46538913119e311c2b78a53149624845a088bd02460a8c113802f01ba075c4eec1db15ba25c452d8d970fba207a42dc1bf0d5a1abc08b855d15911fb614c817b02ee05e431e830106d60ca4193885b0292329c2b681bf0d5a1abc08b829d0bb6362c2ae87ed0e76219242dc89300120db40888723037e219433c42998c7a31840cc819706da0c0400f872306d6053417383270ad2219433c829890b306cc0e782bc852f035c0914295822e06fa149c1b307ee240414a8297052610c4552835b07222f9a149c1b3052a0a4c1fb8901086230dc552429587ee240442c890103660af414a81cf0c7a05e42dbcc6106d90e3e48981bc852b06cc14a82bd10b60e4448081cf071e23d457e863d0aba16ce48986ac8b633634356438f839e23d431c84f903310c7618e803317d50a5648083f710b20a5448083f705ce16c442b885b071e0e4415785b7037a16cc5e545b78ada2a9c3f345b1852a24040d982bd07ee2774218882b06da16c40e78b168b6316c42db81be8bcb1794624c7e116ad2a8633f8d8693bb06cc15e89010fce0a540e783f7194e05e40de429593ba05e414a49dd92020fdc42ccaa508610a560d982bd022e0a5414e811101ae240415c801707ee0b9c1c9885710b2216c3b685df0d1a019c5508bfd0c92246c23189dd0b621e9458d86bb11ea1d642a44aa1897e057c2da89dd96b21bd43ef86c08fcf17943f08b588433247449d42178eda1ec210ac94714a21ec20dbc05100ba2b720d9c3f71b860fdc6e08017020e10b45c088f1042a2b540d98bcb037e0e340c082a509062d4c1078137027a002406380210a2a06dc6b7855b0b5e12a20d9c35915aa0fdc0bc8107037a2fcc5f381b3000600ec152872d027a14543d086bb13b908561fb8b81120210b40838017042a085c184872d04ea2f2c193821904aa154e0038bf284330c9c172836a842f08541fb8017085a041c192821704321afc5f98275814233fa10bc007008e2f2c1c6872704a908561fb8b8111e210b408382a509060c943768274802f0fdc1de82b31b8a005c10a82a509061bb410b842d17020c9447882758432011c01e81bf027a14543908c2a842f005c15983f71b8a085415284830ec207dc05f88c512021c443d98a531682019c66a421585660ef41fb8dc30aa60ef41fb82b3049e09446e2842d1702241c10a83090f3a1f9c0048275027604dc10b80708fcf031409d813700ee085e2ad8752842b085c10a800905d2031418088870339154e12987e685470ce40338228802f371415983f7002e154c1288009054634422a9c2b307ee0a9424182111891005e15981ed1542005c6e385530906312639087e78e9e1b022a9c3f703da2a8400b8c4916fe371c00f83bd049e094c14f82e90d821f9c2a94c49856631241524aa185660ef4586874f0e7a093c3608ad51541371e10882b30461371608382b3077a0fdc6e1c1cf1b83241c5c045539a822b542a94dbd8c022c6a6dbc71500d6125a6bfc64d0ca2276a67bcc21045d2a460868a90945f043c5174c45812a35fc5b0c00301a92b1e5b08a728bd717ac4d049f594da366a2f5c9c7089115362be85ea89eb08fc35c434396f610b2190c34303f2074e3fb8320839333dc56381d30a9a13d44848db703921abc3598c450bc627d457e4d7d8bce1aca3a3c35104510c3e18788368e6f359435c44f589ea1cdc0e9854d1afa36dc3a382d50d5e071433c47479b7a35f467b81d30a9a1cdc6db8b4709ea0b4c16a82c1059a234c1eb877d0e8e19243574dbf8cea1aba6dec4f50e6e074c2a68d7d1b6e0b543578dbb838a244a67bc1d30a9a07246be8db70d5e1acc56485e10c12183427e8199032a114467b4db999521abc2f08ca69ae705ec5644737839a1cda6b1c6e1104925664ac81e8976b2e8c460c11311810a665fe8299037125664ac89668e6f063c6b98db703a6243c2a681c91ac61abc653857f0b061cdc5da4db783a618ea6b9c1d3121e15346b94d8b8812362a6dac3fb1b1536ce113822903fa076c5744db18fc634e26d7c3d103f20a426d6c855157d36ae69c8bd49b5305e4552498f931e12b26d3ca0300a201745b94da58d3216c445d474981e207ec14847478e8e1c541a983a1083226ec45e83b50b9a1d226d1c0d7186536861cb89a0986f05e41c9438b82f206620e9c4f503a6074416a41d383a613d41688067071528f60ed8228945f05dc0dc445980e228f222ac4590ada115c22a8c37001111ee23d8071095512060278a2e88b311fc24084590d81367e33e811302ae06fa1bec3dd04760e6c1be49a3908a210c4d14d778f9635da6cec3dd19e9) (ReplayFast.packedGroup 6 0x1592662c98f0a7614cc2988473098e1324265856d08b215f423e498f89de071c08444ef8a763aac2778ead1526031c228898f19893ab629d8eab09de14bc23b8473017a122475644ef898e13bc56484ac9d5b14c427e844d18e13aae29d807700e2116454980bd099614bc239849b19893aa623984a48ffb24cc3fe8a0c98b7316c298847708ea183400486c10e4e0292537ca6f115913b622684ed0ada11cc2974ea78c8213f2752c6f915d11cf639e86c09d4707f40fc87fe9d4321b445545c79a3615942e3869681df03bc0fd8b989d3f029c06b81389d3b0efc2184e9b8fc620da74cc71d047a130a6eec53b1bb93a5e19882349d2b2cc434b4e938e261eca748c0f30a1d32c60fc81fd196138c63ee89db14b51f9e47687e6907b20f47184e8f8e0e1bec44c4e8d8c3212c4273448789661ddc287417d82fa02e40cc41c1890e011402481c09d171fa460e88ed1d0b2c2c1b64e4394f6267a720c73b1c86200c7204e438c5a390c42a8e8d1d09390e721862d11da20d4594836d03a218e2721c8ed1d16390c5ac47438a9e1d0a745ce430c5a3a2c42a8e8d83a22bf2745c8ed0c5a2cb40e88c5d8cd62bf2316ce4311da18b41d78c5c9d131dc4232864f0a213a1e2258a45138534de1ed89a08c5b3a1c72188ed18ba215c1f7836d0c5a2cb2045c26304d6022c3a58d368c5b169c3164e879c863a164768b589c87200c7214e838cf236aa6aac2ef1aa93a0616884349cff14e427e4e7d8dda08ca4a7c907129d39ee35d87a29cf3145c0df4e779cb2065a73ac7210ea908360f581ef18ae0832664c8bb07f23324184809d0e620952739c26504ce0bcc0f3420d89fe0832738c6b9174f1fdc5d74ab9849a260c35c439390aa1a6445d86010c1a200c3f4836d05d21f7c5d3839294e3240415c8c4114e2315c55c4e6f8e420832736c0d705490ede5ab83b716bd39ae3f1883495d70ae41f88b7f085a0a941ca8aea9cd309ac0ea822c81cb039460c8ba89ccf06140c94e6591b61ed22cbc00115ba2734574846f0f961fd42cb881c9cc702c402f8122895714f423984aa9cc31b9401a8bd09cbf0eec159842c9c8f14f47234e5d8a7a375a72dc8c5042e243a71fc0a7016638fa72cc62b163d33563158cd49caf139427385750891395642088a6981f15e422448fd8a86303c47e41df8696077c1144dc995ba249c57489d50e1a3722729c395180939463e6887c9aab078c17c8d548047008c1164e4f8b5e12aa726c61709ce18ea725c7f50cc222b2724c7f7062a2092723cc710d55391648389fa9c871cec720c74d0d8138fe1dd8198840738ac57482030dc626843e7881e9c7b1b8c4124e3b9352388271cc501092a26a44e684709c6f23245cf4ded814e02cc6f64cdf8ace337a60ccc190245085610a812292e71ec465a84e88c171aac638856f0bc225cc5fb440591fe182c20240a1871a02840c24e358c220612719c46908ce34da718cc6705d138be47987429c5b26f452687ac9c570d141a789a09c5311a456f492b91b624aa689c7cd1a262a1a713c65f08ca2b7a712ce2311592ce659c8a8a9c472ce454b4e2192da082270fc1ed0459387622884fc832315240c84e1b8ec61eb270cc979117a089c6cb881e9c2f124c24a857108953856159824f1619384e4d38c1f12be3842217c42f18ce161a36dc4f70d5900b636d802d12453846113822505de07a25ecc7df16b111b6372803517b10c5e0e4870f1406276c4e28b7314ce112c23686c9062d383e29a84eb0a6538363b686630a21382e33c86ac9a0f119c6834e09809e125422c4aa7908a0e6c5538c5e9c0f14cc701867c98b3001c23b8c589c0b188c2744e03895615fc2534e01980e04ea087c10f18051f0e3e181c89baf19a431586aa8b3f1fd42cf88ac8f8712ac03f8c628a47148c2938e008a7f14fc6eb87c3172936861ce8da09c0306e419681bc9bff0b4468c4b95800601dc6038b949bfb175c08d4dfb9406271422447c3839e1f0a6fcc2d30c7d375e6eb87c29bef37d4355862b0ad937d631b86aa9be718ac0bd81948f8727ec29f890f0f8607346e24df1804a00642534c5b98b614ca6f7c1c5021137b61e3819c9bd712ac00e84a29bd322f44dd4de7939629826f2cb6f19f9378e02d875c9bc31424287803108dd377e3ee8d9712d629526eeca9302711ce639c87450d81376e05381389bb326846a48add016a09aa6ebc1cb031d37561cf89a09ba702ac56e4dd18f9e209a6e7cb7f04690e1e5c0843706460e1a6e6c8f905a2222a1c3c387081d372e21f84968de71bcc02584869b9311c421e84929b8f04f409d8071180d371651f8c0700e2041409e47758eea2fda6e1c39516f60c4c68fcbf110f2347c43e4d8d8c460efa6c5c0f318650dee1bd839b133e2dcc25a80ad09cd26ce3be8d9d133e2dcc07684b50a1d0f9e1f382e11365361e3a5826304ca0e6c0568ad89adf0bc4176887c97330a445cc87b29a7b294c498828a99ff189456d4cd58cd623ec356499d8b8211943fa899c835723fc0d54cb593de294261bc3d907ae041a5f5c55912121aca1bdc26b04c621e4056837b15b119fe33f8d3903792dc605d8cb496c304240de474b84761d2a599c0c9078e0662553c87913162a2a4eecad70e5e2dc245ac6171665216e2f885750ac913ee27d897a90b31ea442c82c1116a)) (q (ReplayFast.packedGroup 6 0x22050c53b019604e409d801d0a5a18ec319844f039219246388b430fda115c2648b750292160c0a58009149e00f44648713172e066471a80a107120abc3b783e50f5a291c5258b3d117a22ac42088430b7207143cb4b9784ee10a41c083c905ae0dfc1574b75833a06541c18e3488af14bc73f803f08ae00225a1c53b019604e43198085089d28ee13b86bf0ead288e35f898f8d761d5a278c44f039218cc389801d0a761eb44c78a9302161dbc33a88fb149e1abc24484f10b5219a24c7c53b0c4e007409d8b850cea23ec4c7853093e70b5c3a9482f8cea19ba319c6330a76032c0d0432b86560ccc5ea479d98a22c323ccc6bf1ad118ce0e886328d3b042c15d813c8cdf23bc31c86ae8c67032c29d86331bde04e2319c53b14760b1400e844f039204a45a9806f099613b42978c710cde18cc24284fd0d7e1aec2c6857f0eae293c4448c288cd3359c511852a8c5b2e9441c45b98bb2339a296c4c70cd214c2294c1f7046513ce3828ea489db007429d80ff1a09056e2f88b12818f1f84720403986ca08d200ec0cb039214ec22784ed003a1c4c01c81d1034100e622781c909da0074389870f00721bac35d86bf0a7618b40ad8afd14ae2a4c06387991475056e22781c909da0074389870f00721bac374853b149e1e7441c835d0a52122434e85b909e60424082815a89e7113c0e484ed003a1c4c01c86eb0a7614b45d18b5309e604e2294c44f039213b400e8713007218b435d86bf0a7614a23cec53b149e18b422781c909da007438980390d761afc3ce85298d5614a43ab88108f3b113c0e484ed003a1c3c417862d0e2600e437586ed0d7614ec319869d0fde0c346068e7d025214b45a947998eae0b12316c44f039213b400e870f146913b601c87990a76072431684ed1192235c334871a83430b3c51d401d80721afc29d801d0342071c5f4879d003a032c01c87990d761afc227853b039225f43ab8645077e24044f98199033a05e400c8865154a224c5cb479d8ec2113c00e81a1019600e43cc879d0d7e14ec0e3810912fa2fa409d804f059e2a1e0e487b3149622f41ab8a2914a62d042ec8bb9092e1b1c4138229002a2a1c4e1857916ba364c53684951492129c0fd8e391a1a1d2c260884b0e3d068606580390d761afc29d81c90c76298c3ab83bb059206840ce813f00322a4a531c63b019614ec48383bf0e36327c0ce858318e1007606580390dd61e7429d81c903a200740e2810912fa244c531401d839200e43cc801d03a218ec29d81c512261abc28ec90d0ea500765a181d1019600e4375853b0c76007457e86ab0a3a14a46388e7f027616345ba401d8c76032c29d84c714ae39fc549801d004a04fc5bac27703392d0e01c86bb0d7e07240e887571469298e09d852d05ae2d4a51ac53b11fe33b2313ca630f2e19a431386ae8e3718e448386ae8ba71484238859b0b4222b2290c03500620a420d0c2c9027500e601c897d0196068224dc1fd0445072e148828f03fa349a0d0ca35089e1c6c2e981c90e1e072c24d84ed00721d8429d813f1bba04e416482bd059e002c06b85210f6611d45298a510c2e24c45a486970cae06843c986c3186528d60e5849b0a76071c53141cb83961c6e01c853b019618ec09c852108e913b60e4862d0e36235c27687928e37231429d81c914c6236c46786391b7d00e601c871a89db072446b84ec8e371c6c4898b428a4f082c49486b8807314ec38d80390a3a31c431980cb08e900e6293853b00721c6c01f8ae314692d0e29d8527007e00e4571871b007607240df80cb0c7604ec14d86af0f4622ca51ac1c9038a032c31d813b0d5e0af43d188fa8fdb14ec1a8835714c51c6e0e387610a4e18b40e8803f007600e4027853b0a9a1474065871b08e915360e48ae3037e0fec3d183f68a4f1fb40e885270996002400c81c909921b0428e8521017a126c29d854d0e9a04ec15e87a3024a06740ca83fb08520e0c0df8863097e2cb23f6c5270392132428e8521017a14ec3f6813b057a1e8c47d898f89e21aba3f6c1c90a4e132c5a984c90d82147429080bd093614ec2a687ed0e9a04ec35586af05ae2bf4486879e8a9b13c4293c54d0c5a14ec05e84750ec2013c293871b889e17540e486170a7604ec38d871303a20b3a316c1c911ca238446a88e90c5a1f063ef87928e371ecc5258a5117722d2424a869708c618063248ba28a9b14ec05e863b08e9149e29d80bd08ea04240e3863a8a3300e401f8ba28937032c24d44ef94f61eca276c1c911c6239c3ef8e408937131c2b5853b0c8211d627e87210da61b0222ac6d308bd113e23a853b08aa11dc05e844f0a4e04e2227c47508ee02f4239844f0a76126c75344a78e220d5c5a187ac89471c6c4284475889e14ec2518a9308ea380c636857d17f5128e03b8cd688fb1bec6594475889e14ec5d1867d038e31c2227c4550a76131c26485210996146422c84a708fa380c228844f146a15b222ac53b09de263c23a84c9099613b422a84590a6611f470187c088eb128c4c7853b0a5e11dc23980bd09fa1144227844d18b615b222ac477017a11d4239853b098e1324265856d0d82115422c80090daa12b42c1802889db132c22c8b748947263c277853b198a1804276854d094611cc3204ead907210ac5ac454d8c02169c2a685de9d5707ec60f8927108e) (ReplayFast.packedGroup 6 0x19e43368907172e00b43f28c68805b241c65386350cda19e41df8b970b021acc2c789131d3a2e045528ad5026600b44a38a51188e1f122c7c199033a05e42c78b9786da1c8c432402d805a0afc16880e700ce048a016cca70ade19e43248907002e1db4073812300a201a402e8067105e265c01686dd14a6291c4988bad167a1efc28884870a1e12c425a89271502159442785a1115e22941e588cf06ca3a72016c0170cf21924483802d06ca2e5a016c76d119e1c0c3d88a47175a1444243850f096a00b25cbcca70d3e31225cacc2b0e420aaa5c7c23b079a0a3a24dc9db1c62299c0eb849b10012dd60fe86ff044d2db625984e696cf2d9c596403788d2016c01b483b91d6197c32d89da8f87179c3a2883b0f852d96166855717f12d0e5b48e828ebf08bc11b833318411d6e35681bd02f62bf2245c75f0d7a1d6a18bc48b062d026604c82e88b2f231c2cb4aeb86b22baa579ce53077510163f184049533370c1df4a87918e347a535c65d15311496464852494c7231c6734a579cb623ea1c9c8ed0725293e3648d129473239c5db46d786461b5a515c70314711a2e515890e8b0b16143454a458ee23a4a41ec8ed107928fe2d48c08947702cc6ed4a35919235924f9c8c91c35267632e899c86430f8419048cb919630f232ac65515e5219e2b588668e8723cc3a143ab875638524f2c5411b89263e2a08b9492fb153c5e4492d91f632f245cc5671b3d21fe15f8d1c905f15246ae480b8a72295a313c5390c4d03f615d80fc8fdb150451f47938a9633a2150cb290541047e46e811e8e7b0e4461846f5887a1c3424b45c78ca610b41e58c6907ee22ac1758d9d044a210c42081f913422ebc4f285c709862db2112c9311682089414581d50ddf08e458646d391e619e435846bf97062f2a0f9cb0d0daa07ca340cbff027919a63898555192d18ce40184848aff0b342a3892c8a770b342ac813e8a4b1db4749451f91da0db2278c40d037913b669c82e9070606f2265c7f1107112163a7873c88ff33ac556862915f9113e00e844f08fe1206480883516ca0cbc3d286bf0d761d6223fcc931549115e1b687230eb1113e3f181c718d10ece3b78e231aa10cae60e8e848623215c59642af855e23b418887e30fbe1f843c9817f17aa2b5c45c8b7d1a72214c42a885708161b042b6832b08fd05fe3f087df0fc62da440187e90ada3074360872510fe0ba40bf861486230abc1888457076623b442b844e876723b459688350766071c200445791da2da43f4856d183a2c2c42a836c862323b432180ff08ae200c3f48b0b05d20db40a588530d821b4c36a8591105a0c4222bc8ed0c8603fc227c83507670744552433791da2cb41b68b29106903fe1d98a6a81431b1c224401d8196113c0e480a10c661c4c00e853b01fe000c0058337021212042ea81d1027604e416482bd0032115c3da8a4914962cd45dc8497092a118c299852f0c921a1c33e84af099222d42b7819d072a0efc61e87571abe1b0c74344578392238422b447f88fe1bd222fc7e31c81115e0e488c511aa239422b8e41018e1f8c2b68b7d0d022e3a22bc67b0ad6131c42a852b15ae1bbc2424337838e028207fca93089e072405086330e26007429d8ddd0276013c07f8337000e132c29784630b5e190424284fd0d7e1aec21c845f092616345dc819d149609dc3da875711d20efa19bcddd01fe192429d8a930276028400e8009007e14bc25784c9055e071c341867d0c8215bc276819d032a06c40e883950392028446a844f0baa013c319871305920af45bd83bf084e1dbc74983371492292c5438c35166a357c5dc880b187a38245eb86c10d86291422b44ed8ade07242278633014214ec09d81c711aa007401f852f099212bc2ea803b009e1c4c0a581d10f6a0b2415e8c691492291c5258a510ede2a1c5e58c35167a2ee45a4818902f238245eb8697154a0ba4218833712021fc43ab8d5f0c3622943618a4510da115e4e1844b03b2004413542af838e1a1a07fca93003a14ec27682ae8143007429d80cb014219d427680ff0a3d0abe278800881ff14ec31d80a10cea1abc47d80ff003207144be40ff814214ec31d86750d5e23ec27680cb0c6607240ce80ff0a4a0abc0858457027e14b616b82768a4b14ec31d80a10cea1aac065801d021237cc29985a90ad903fe065863b033a06541c180030a76028433a86ab09da20bc00e844f0392159c2b4857f030a39fc0848e01099214cc13b898f090902860508a631b76032c00e853b09da03fc28fca9300123774278c03f0a6503fe07f84ed14c6032c319853b03920abc085845713e604fa22bc63b148200645ba8e7e855f13b431d80cb003a14ec09c853100322dd207fc53b0c761aac35784ed146a032c00e844f021225f4299803f0b5217b4004814911120672050c63b0196007429d81c901420424489897d0a5a04ec27685330d5e1aac01f8afd0012243400c842903390286065801d0a76028454980ff0a4a147c33440ff8142041407f8a930c76032c00e844f0a76072435582af0a5639fc2d486d314820094242813f14760672157c53b0c761aac35780a102160f940e4876f1526002c07f80d71192032c31984c709922dd457e8019121a04fc16484f10eae294c3618d02814318ec065801d0a7604e405084ed0a6214cc5ba803f0032))) (q (q (ReplayFast.packedGroup 6 0xf94402874901be0a441478d4903fa1ae438381df0dba26643a58dd9149226ac05a8445074e2bc4367887309d1096e1ed863b03220f9440280df052207f435c87071b360d5c10ec7971af9064647d8190824b021438983b3030a18ec12d86b30d5e13ec33585830249061638986710dba0114334403981e600e42ac854f0aaa1dc40c282cf059201b438986dd14a6291c5258b4112622eb45dc865f0cb625b42b285cf043925b61ed882312da0d045d743db87b62b9a4b6c229044e076c0ec81f918660f6c5d74823869627a232dc4b10cb6143a338c7130dba292c5dc8a47175a294c4988b4100da1dc407983570bb2364c5368b750aa61bd44118c2e830b00e42ac87710aaa153c07981850b5e01b438983b30dba294c5258045168224c45dc89f706ae17642a986f50ce230cc05683db13e916be2ac85550a9e31f42cbc59706ca1e5c2458c6a8b2f198c3b880f30bb21c3c4b680591c51061601c85590ee215542a780f30776032409b811d030a31f433183e5032a1c3c4678513120e1aa40cc87ab02e6294c5238a4b12ba2eb445e81a5090e143c0b084b10b71144e1dd8c8517022b541af82a1071218dc22dc14d032506561b28797086d061608e80c9077606143cb89f7190a0e1c1b081f2830b03241dd8043190a2e0415083230c560dac17283010326026c0c240438ab2241c28988fa807300e416480c9027d00e622d80390086065405380cb0b2e063c07987110dba292461a85af120e23ec62f881507ca0d322d7c7110dba292c45e8a47175a0d5c07985af0d5e1acc4c286491592121c2f7866b14c627fa41dc1db1999165e603802b0196029c2ec87150b2e063a411c43b186620ec69b467186ae29245298c35168224c45ba8a6d04522bcc0ec8b81079630ca2cbc06d01e61dc41d98e270dba29245238a4b15e22eb45dc8809092e185c26d86af0c92143a0cac03908b6010c1ab80f3027e0b543b88711032a17640368e270b2e1b745298a4b168224c45dc88bd1b2629b42a98229044e378c24b874b03b60a3c1ed8cb1175e20944118a5d11b615e43ee45978e2201145d443b3918a23ec0228a44832b00e422d8043027e0b54388877101e60654462890711f6050c33183e5170a2a6c5298a4714960ecc0778b4112622eb445e87f30f7e0a3c288834d047a165c0318d92832b16bc35786b3159217843068199032a067c0a645af9cb2176c72786b088b7030c08e813880871e5c01c804305aa116c2f386b30d6239642d78b1088b7116c334c97b1cb218ac3388a3288b71c4c12dc6dd008b0f94389806d0ee203cc5298a4b168224c45dc87bf100a1d24148828f01be08f46cd834b199a1d2c220816f092d010e3cb803901e627dc09e813f0efa0f940538c07008a2c440c780430e261b7421b8c6b14920e544648c351ad634945cc8815199d010e3cb818f027a04fc6038045162200ac06580a713ee0f943be8c99007203cc19c8aa506c22ca41c48a7d0c2e396431b845b0b2619a40368809132a27c40fe81f90e6a2d044988c050452096c1474039859e04f409f8c07008600e4167813f180e00ac63e83e50efa198c0798a0b031e233c3d883b314a6291c3fa87f30fee24c45d6829119a23832505c2cf027e301c01580cb019231f40c7896d8bb20f943be866301e6233c38787b107662e645298a4714961fcc3fb820912622eb459e88bd12da1efc06f850f1156282c4d4899b096231141a78af894fb1abc66f8c78941b34a40368baf092e10ec2b2465f8cbe2f924e7c76b0dca2e6238cc2cf13c9144e07983e50eda198c46d871101de2e643da81fd03f2294c5238931175a2cf414785110a1e367472588ab0e32024c125897f139e0b8448e8a0d08de07742208a2a888f10f46bb434d91b61c443b787ad14a624c4524828f0522201406f81fb199a1d2c2228d7682871c443b688db0f5a29245298a4714962eb459e88bd1262198c1f280f30e9235446ce8e4b11562a6c14788050fe6210c60a823d0286144c5f68bd10b2e111c6bb4143847a352474c8c6f13c20b8449983a3069a050c17d49ff81e6198c388876f119e0f9407787b31732294c52381fd12622eb459e828f01be1efc2878e4b115608f42fd89fe8b93172430f869693ff1c444278a7d123a283449987d1088e27fa074c0e91a92348c111441b86da1b4420d472f8e5e14aa06fc23f0ece0a3a06cc0df01b22b72674c3bf120210c2673c2391cd9335e6e78342998f19c458b4cc58e261b7249cc3dd13411da616183cb18d2107c14781eb0ddd03e6000892715ba24e435c8ac10ed203e265ecbb9185d32ce0308015092d324e56e874b12ce1fdc0f386cb10392cc634b876d1661316e00a8c5a98e315d47284b138c362c4c34b4c5b815e09aa406c80d1b693126070805502451dd63ba8d78912f024444b4c458e32213a61ec9cd0ba530c63f984709853039c0914c218f2e10d2244c4890a9e1aaa606c4af09f930265788b3509d221d43e5844897ff33341134bfb822e1e442414bd7896212d456d46998ec21dbc34c4bb785b2005a5d2cb75198d1f964878e808c6b001408c458f8796109463483f706161dbc5d0822c8aa71c44640402d994e18d448986790cda241c1df858f005a0b9c1f681791702065c0a485830d6613e43e282790266005c622855301a900b61df8ca70c6a) (ReplayFast.packedGroup 6 0x3a346fd84e885f7208c114883b044d0b7e06e88090c3a2c0a0eec2cb017d01866548db90bb6396202ac7790be62f8437e846713b624cc53f89e10986137c26d80550926277c4eb892f12422d0459e8a0114e6018461481dd040f038c09141dd93b625c44698bd7040e0d4c7318229103e140c0ee8e31182a2292030c8d30be60b7c1e9833f114e207c4348c4480ab01540308bd6855f00140a641698e223992045c08b01d2071c0b441a3816a02b456e417d8862319c5bd416982d2279416a808b01d203142a0810902fa0abc2278e9d06b62a940bc81bd17e619f403884771c0505f64c7810902d2279416a808b01d200742a088e10c46068c03884770272029c1be8a4905f62bc42dd817c86fb1ec43b08e0685f729245288af11692139c34b84af0c01068e00e862305aa238415e8c07001205dc1a6876f03461ec45288b4905f61a5a1a6c3fb061f1a1c08741a382ee301c00e82d511c2042415e876f0f62291c59e81a305f719245958a2f07e610740af86470331068e2dd81a3079610742108c69115a064c3f8830e83472f2c5f9833506b62d7a0b4c9e505aa022c074801d057a231445f8425085224043b786230f6229245288af11692071c084898f02d21a5c2dd817d180e00240bb810f0332064c2c4867c82fb150400e807108ee04e425280a7185905a64c781090a820074324817d165503a63cb89fa8117007406289e505aa0af438c83570e22022c4fd8e45118a23ec3b78b851492294c5238a4b186a2d044988b3d117a103c1f281a301d2035c3df8291051e20141a681fb047a35246c98d290f9e0e8c0b482fa81d30f943b789fb118a1c4400e8541027210bc0538c071bae205462f802b0b760d3441287f701d1068e1f2876f0e22013c22c8229044e29b42a9808703b607ec6a48c331b3a068c1be442f9592150409c84ab180e396423b860b094a076c21c8a2a881f27944fd84250a8200740848913131e05f41c7408b8a8200740e38109131e022c1fd868716c205f6087817b001211dc395408b818a1c644f282bd05aa00740e381090e2223942eb83570f6a292c45e8825104e29445a48a47167a294c4988b4114922cd45788c350a821dbc51487f301161a5c54c840f0ade1f342bc84e909c6029c257813909b2116460e817d0ad9103e44e88a10c9a1fdc578801d1afe280c4f1840f0d6e1f4c36489a109d2138c3df80890989103e49e8be1039608fc38f828b112e07ec07b408b8fe61fdc30f86190c461a3c5ae89db14aa022c3ee8be103ae0bd464e408b86ae1adc0ed87d31b66088c4d0805700c6022c1edc3dd06eb0dd445543b386661bc410d40c5859203121d3c72716190e1e03d81ef046d0c2e45f842e84b71f2441b41a587e20a941928434818b1fb42a08a05018a1164549813c830b11dc0af417396f622fc2188aa506c205e40cc819317e61624001814c82c32f1c47086230d2e194c4fb40a18ee2058450189db138a02842598e8f1b65028627384e3016a02820b0c4b11d1a143c2718089016a03c43638baa8287298453389d3028612c448c41438a1e142437080f108dd027e24d82db1c6102765288b49148e2cf45d680cb0f26152c04e86170c821a5c2dd85d7013e2e0c09c845900e205dc09283cb07f6107421084251766064c3f88893106d04965c18bf302b21afa04fc54b00ee114409c84a501ae33e204ec54b0196291c5d68a5312b6026c09c80d71706143c2288c0c81371e4c065804f08b201dc3c481770282224c0cc8427083a067c5bd84290d7e05340a783350b0620dc1ab85d702e101164fc8a508087032c2a5813e8073071c0c78039013e010c1648135025e049401c8043026a0b2404f81430ee2013c07984fb14a6291c5a08931167a25b438886fb0e0e19a4562821d0cc60f9446488051cb2072c6a8859314ca1ffa021c09f02861dc401c804f008611642aa80771b8e021c05c809b013a01140b08199032618dc0a682e505c60c041a18437081e23ea0b0c3bf02c20d5c38888db094e1eb40fd8a53124e2d042a9416196f61e5c64c85e706b6321a04fc1430ee200e402780f3059e01bc63e807516a601ec6038663013e021c16783bb0a2606540f988c50bb21c3c4088adf0a9e11a449387ab087e32f452541438ee200e4079825b028601bc63e807516a601ec603866307ca06141dd8513032a231448385d90e1e07cc408854f0d5206643d5817314a6291c525895d175a22f40d2865b090e058453141f3813602740cc8193161a18dc0f5814c830b00e40a1807b04b631f40378c0716a601d404fc5af0276027c2cb863b09fa161422a414384b600e402184590aaa01dc6e380b90136027402281850c76064410e819902860efa0c2c25b0072010c03b8459017215546e3809b013a01140438771009e03cc2228a4914a630d45a0893107b60e9c1d989f6808b0eec0f9819306162c32021c039010a06142a78131008a0eec1c38043190a2e0415083230c560dac17283011ccd0e1e1dd879713ee32141c38361161a006c0f940458e2619c436e804513ed061601c8085195e04ec06481850195096e167825b14a6331427dc039026a0b3c222c7710dba1ec4388866911922b1212dc039025e04d416482cf0ee2013c0798735168224c41ed812508b2021c12d83a70cd20ece1ab871113e90e9e079877107b6)) (q (ReplayFast.packedGroup 6 0xd6c3f4842f072a2c4c60280110e96098c0ed866b0c423452335ca511692292459a869710f21924597438183921c4c0368293039e23843da8a531682171c00e8a4b177236645288b49148e2cf43b880490ca60e046ce86971046353a2e3c1f918e50e060e488e10526073c38987b514a22d24024801d0ca61a5c30b8a47167a2eb452989310ee2032c03682c9077606640ce8179154a10b42e380ed04fd0a4e0e780cb003a0724470804900da1c4c15e8107027604dc042829306ae06944888381164e294c5258b41177222f41138553092e2dbc6cc83b50b9a209418f8a1687030fdc72f83bb07020dac18084f703390e061fb8327064a06fc4588c54834b041c1fb82bd017e2e041518b7b064a0694184872d07010a4e1fb88e1009201b438989f70ca619a445a8b2714a6292c5288b4117722d2424a86970c3618841498717185609d41c081988cd30fdc72f8aa506b6197e0bc8be708b916360698199033a05ec26b84fd0ea216344ba465b8f2e2bfa23acaf90895052629b801d09fa11d422684510dd6070c0a4465787820e9a319c8bb1652147a2bdc0130af627f2316c1fb00ae089a30ac76f0ee219ec42a86988c170ce41ab88bf086115462f387970c76152435940e1839e03843d840f98f2e20ba070c7710ede23ec59389fa81b32b043b380d901b6038407c44d387a20cec20c432f910a223447f832f18ba2c2c3f48b2310690d2e4a487e907ea2cb219bc2cf08690cbe1df888d110a0cdc2ee8b1715fa0e5447f88d707ae1ec452989bf083207340e28551161605ec4be866d0a8a185439284d31a7e001419a832f0d7d0cde3b8876f0bba2c5c33a8afd10aa0cdc1a588291d150d2e47688350f822b5a19bc82d10620cda178ccf7046d0bbe699800885db198c748429797b639620b0c34705de0bc417682eb06720d3c1a5860b18d20a5c08d84cb0c46238443e8a8d16921a5c32481cf059e27dc0b0842d16560424087818b16a604da14bcc690f2e10d44cb87e505720b3c059826b131a30d44c5894714922a2c71b80b318d21e5c33c862d0c2e1ab43ad8aa9052d18b643d883f191a2cb2305c34b069e0bac19c81c70f2e182c62b82b90869182e0c78339069e071c3cb834b03860b3c21a82eb16fa182c464876f167235ba305c6170c46070c3cb89d9007215146754601887a1b3a2cac4650b2a12522ffc2d50bef2c7448f8948898301946e541758ac21f7452a89a7030e266442584c102ea17fa2ebc63316b117562b48b1b0379172e06581388b7f032459981370b5f05dc22c45978162374a2c2c7650f6115061a3833d175d0b7616e86b70eca21243ed87b1166e21da289c771051d0fa64cd89b107d109be5b889b5041e09bc15244fb87320e7c5d744cb83a20122261caf109ce138c2618af1166a138c3648874898702c422444b787323752252c21109090ea64cc83a888f71d9c53c8847096e2c82230c6490cae2ed208ac2b1022a083c11a8231159e07bc12784ff0551115603d84ac888b02d4669442b812217dc56d4149918219f45d140a18e9e1e6a025c00701f62fca024c5d700962a941ad83610baa2dec02488bf0856240421181cf011602840e381790f26191c6de8b4a8143071c0bc845518f101260e785d700960d840e38c6919322a940bc835b16f617542dd80a118f2065c0cc81490b1a301c09781330d7e012425240a188c237f42eb815d0baa022c3b8804b06c2071c6348c9905922a940bc835b06ca0ce42e585bf0c2e111447087b11492294c5238af116822eb40948641169605b432480a0825315ac5b486470d0a2cb42a581bd10ba03ec0948d8e888b215c60e84450d0a2cb2230cdfd0bae05742ea808b0ee2012c1b081c718d232641648aa502f20d6c5bd83650672172c2df88d51656115463c86170f6229245298a47013a2bc45a08bad02da028222ac5670ad22c6c5a5444590562da4195442f838e0e1e1fd843082870fec3438ab28097175c2dd81c7009624046208c691d39012e1c38dfd11c2050c0e3804b0baa172c2df85d70b760ecc329876d0f6229445248a5313de27e461a8b351682073c04e862302da05bc05083f7020e0af41a1842d08aa0c4c1ca82a510f221f411c89a305f2098a1d9c8bf07f605f21c3c5d5039e022a0a1c04b1bfa0e1c2ea85cb0b7e175c2dd81c7039e1a5434882c9018a03241dd89f70f261db421687b1079631a42178a53148e1fc44988bad1072050c1868ea3161a08e41454387838e0c2e1fb8e5e8097012c2ea844483eb0b0c1c3807b046e08d40f581ed0422315c3d48e6f0d81012e2dd85d70baa07d418582c309f607b40f784c3039e01ec11a86f106660ecc3d2804b0ace11ec25484610a95130e0fa84fb03de07ac2dd85d70baa130c1618b5f107224043f785670b16132c11a86f3095113ee2eb85d503ea0b0c51884cb839e01ea185c2c3117e0c2c5af83f916fa200c0f5875e898707d42ea81cf0189126e16183cb18d207ac586822f047207dc69e87b083eb17540fa84458572071c0e783f700f6335a0facdfd03ea23842ea85d70b76071c22287710f62292459a81cf0d261a44167807b046e08d422a8c69085e0c342654455868610b419983950c59113e1fd88bf086911162ea81cf0e3110be1e583fb0ede38920fac5d70b7629c40fa81cf059d103e6f588c086fb) (q (ReplayFast.packedGroup 6 0x10165c5811117950b763b3876b0d7105a647383d9097a2ea20a9c40502d2054c22f83530392239c217860905ba1634244854f0b450b760e4842f003a054c22f88e70c12291452588bd17721dc40b483530e2601b42ec8c39104e30bc17986cb002a0b72304c42f003a05a40a9845f06a60724473871300da07442ec854f0b462ea43b68a53149630e45a08bb9117a089c5b78de3185e209c724820b002a34b468b45a38cf219ba2cac495104e209423282f9196116363b783d7097a3a4a2bac8ef1c150c6618c831b044e2b1c41244bd9ada294a0b4c405097a10bc00e815308be0d4c0e488e70e2605a43da8a5314962d044df8bb9117a10641e683d700da17646cc8227104a34a4658429590fa21e42fd8c1282d310bc08384890a9e12f400e815308be0d4c0e488e70e26032c2e5813b009e0ad40b48a5314962d044df8bb9117a089c2a98419063217646f18c2f16de209c14a8d16897b054c0e2842f02a60e840668395003a12242a7863b033205dc39f858c891307440a9415b8b2a056c5b5445f88be10160e2815287ff1f8c42b83ff0809117e0a9842f08be07441c0445f82a6117c21780cb003a01b41a881c90e2612243b88a4514a6291c5258b41137e2cf45dc85c7044e36640e8854f0e8618ec1eb8419072a13ec0cc8a6902f63a8c57e8b3b115912260a9845f085e032c00e806d06a20724389810703a2153c3a1813b0eda0ad43d98c39074207640eb81db14a6292c5a089bf1772089c20c83cf07a6267c4b789c51c2e119c234820a88bf072446288e311ae23a465586451c82117c33c817f1a722c24356442f839a054a1c0c8ff12f90226046850f011e0224133408d811a024c133431191e6382a123c5390ced054e123838102a610bc483801d0c72153c35783110d66169c2f68cdf0ea61cec3a686c100720af41fc879b086a09645c082fd06d510be0e383108703070c188c24702a607241c0831111ca233c31c854f12590c460a981c9002e0e0400e8771048e0d5c2ec806d0e2630e45228a5314962d045dc88bd185e209c363801506210e060a981c9002e073c483838107f61d4c16c83af877e2e021c0c1c9048e0d5c2ec815300da1c4c467876f18723a4c5298a4b16822ee445e8c4f1966209c363831185f20b762bc8ce2848f091c1d7801d0072054c48082dd07f6031c7208aa1062210c4409834a86232404552882b06210b761d78153120225f402482dd048e072400e877100da1c4c46a8e930196294c525895b16822ee432283bf0332208c6cc817b02f20e045cb87e318d10ebe0e4824702a6240416e82d9038617da16ec1530ea5091e0a98901048e0572149c435075e2a92123c153039206ce0e1801682a701b40e4871303660b7446d85d906ae054c00e87b50ee229245298a4b18722d045dc88bd0b8e2dd46178d991a52209c00a8a4f1a2e342442384bd13861c7c123899882a7070c16e83570bb2072446d81b300da1c4c070815314a6292c4908b41177222f45ba85530c5a313c24a83b5104a173422585a1138627040c383e708e1054e14982dd06ae17640e488db036601b4389863b01a60eec070819d14a6292c0a0895b16822ee445e81710b8e18b411484951a520ed42d181531966256216ec1b305261e5c16e801d007225f216ec293039206cc16e82d903861e5c65642dd83860a4c12dc7970c76034c1dd819902f605e457e8aa50d5a06c421841b3852601b40e4871304b6236c2ec835703660074217816914a6292c5a08bb9117a154c1138c2f0a02378c1da88250b9a0b74225442f857a00742a780cd027e04ec0428a410c7613f439f8abf0ad615a430485ed0911096e149879702ba06ce0e181b306ae17640e488db00da1c4c12d816914a6292c5a08bb9117a089c2a98497092a0ed441285cd0a02112c01a82dd863e0a564e1896b0415096e0d98293056607241ab85d907ee01b4389863b01a60eec72f80bf033a0c0447d814106d60c4c193825b188e294c525895b16822ee40b882271bc636645b7895684b7244c14a41b3852607240d988c90cf21e5c1fb863b14421ab43ad8afd053a04446c084bf17a906ce12d81c90526196c3cb897d0c4e0fdc0368713164e29245298a4b186a2cd4490895b16822ee44118497092a378c6cc863b07020e545bd8c5b06260f9c56e8a5b0366268416e88490aea21e21f3c0a901ba048a1c0c43106722a94113836f02f20c740cb814102e1096e0e482930f2e2f242dd825b119219e436d425b8b9e170c2dd81c90526196c3cb862707ee01b43898b271492294c5238b3516822cf4411863b14421ab432486790eda0e041ca8b7b084e0c4c4d188a510ee1fc412d43818526189c0e485bb0f2e25f431d86ad0cf21db4324806d0e262c9c5298b4102de08a40ec8227148e2cf449085cf0b8610c4552836f02f2066405380c1024600ac06e89271a92159418c831f108622ba149c1c703922384024806d0e26073c00e82930f6a1dc45258a51177222f45a484971b320e041ab8c39104e0054527861b0c961a5a1c0c1c90e2601b414981cf11c21ed45298b410b8e00740248a4b177212542338d991bc6125c498877101960e041fd88bf13ee0b24411862116f605cc305842f01ae2e0c3638aa500160dbc1f38c328c43073c4fb82c9117e29445a48a49166a30d40e488e10092) (ReplayFast.packedGroup 6 0x54c15d81d102b3153c5dd863f00de02f2057c2b907ee0d9461040a982a607240e68069039e18ec0548017077e241c2c289970a9a1dbc07381590e1e176446787b314a6292c4908931177222f41f38123184a125434680af08d205ec0bc8add172e38ac42f4159839a073c31d80a9120e054c1df858506ca23d44a78ce909f231a40cc87e301a305ec5cb40a9839e18ec0e6806903a6054c0e480a907f623ec33c858513b2265c2a686ad033e2dec07387710b76219c068870f11b631fc2f68a4914a6291c525856f166a24845d68bb9117a056c1f38123189e366424a850f015e0c5c2fd85f310f1034631d86790d5a056457e8d85018102a60e781cd00d2074c0e488c9080a1dbc05483bb16f60c4c3d88a4914a6292c61a8b35124224c45dc88bd03521c3c2ec8c4f092a316c63880d107ce30942348add1c5637444d040d1833e31a40a983ad15aa0eec31d89130a9a10a422580d1031623041c7444b8a72118c21c81c911921dbc3d88a53126229240a98e7f095e13246af87570d861aec36a844b0f4608bc4e1853303ee29dc06b8d528353072446484050ede073405483bb0f62291c59e8bad14a624845bd8313033e31a40e7863b00d21e5c31380e707ce048c05380af02b2192465385110ade119c2348add16e6299c2328a030ffe355a0acc6ad0eb62bf42f18df3191e0534020863481530724202876f1192073c0e6806903a619dc38785d90c161ecc5248a53149630d459a892112622ee445e8c4f092a316c63880a907ce30942348add030e38ac4e184748153072420281cd039e19dc30588c90ede1c3c3d98a49186a074c5258bb9189e316c03485d9092a22f45238b3d14a624c4490863b02a6244c0d4861b021e19ec17480a901a203044608155037d02a60e4815303a6073403481cf0c76232420286770e1e1764305876f0f66292461a8a531242292c45e8bb9189e316c4988a47167a12540d48913021e19ec59a8c710872056473f80d70e4a12bc09187571abe02a43618a771a4119ee1758147014e3124091826b04ce036c6494147833206740bd81468cef0724202876f1192073c31d81cd00d2054c1b287970c4e10c407387b114a6248409180a7033205ec0d8867195fa1ab2202c1c91192073c0e6806903a6054c1fb82b913b2288438784050bb20eec1d68b7b16fe1a2c5248a53149630d459a89211772313c24a8c5b18e2118c33883e71b3211a45b981871406270c4218d1710ed19c608b89130a72043c5718255054919be3f48b088cd7342c1454639852210640fb83390459051e0a581470ada22e4004431d8a821ae20acc1bd037e05ec0bc82e902aa056400486411509074e0e9831d02a60b3c00e83950392032c1c5863f0a9e18e432281ad833205dc0bc8b5315aa04dc0d6842c8c730e5427b877100920b3c51688c507361ec45238a4b14a22cf445e8b490c721c3c48883fb085a0ce456a8359104e20940bc887300961a5c5a9864b0c9e04dc60980d706360c7c5cc463980920e541b289f7085a194c1e58ea10d2d13de1fb8489170e2b541ac8b5302f2012a18ec1d3003a0e540a981c903a2153c58083a1073a0e5c65083810b46032c0cc819d11ce1c3c1aa876d175203f40bb81410bb2294c52583d716a6256c49888bd0b96289c41280d717061fdc5cc851300160c743a5805902e10e2e0658b01058a0e2c09b8b5302ee13dc0cc438b89d60b1458080cb170603ec0f68b0d074e13dc1c5825689d70b1458080cb020e04dc5a9817704a213ac052462183da0eaa12dc345175d074e0e6839502a6072412d81cf0b0a233c0e945858c760fec47d86790c4210c20e9c395039a096c20281c9039e182c31d85d90e1e01a40a9876f0f66294c525892112622ee424a81d3120e1534073858507ce2dbc234812307c202bc12f8d0b0519153629c8d7083a7072412d870f039a17640348395080a1dbc3d98a4b1772125452981cf0c1618ec0a9854d1226074c310c61b15a915361d1839b1242039c2c283e708d2048c1f08d5a83a70e540e6825b080a07240e7860b07460e6c38785d900d21dbc3d98a4b177212542318c4f0872291c59e8a53126224845248c3502a6244c29c81a90a9a029c06880c1024623044c88ae3037e1e8c0a7803b0db239f40ea8265050a0a0c2e989cd13a6266c71581d28a9b07340e78913021e18ec123839504b610140e4860b00d2054c0cc819d1cfe05ec2c187250ada1d5c2d688b90daa06fc00480d70032048c119825f03ee0a320d4c5391226118c21c81c90ede01a41e585210352029c06880c1024623044c880db17462b8c3d184af0db2357c2e989cd000211044d441a98a72244c31d81c9033239fc0d681a90e4a383c3ab86bb0a99186e1f681790f0606640de80410181182e31d81530392265c16180d3118a23ec0cc876f02f22b54304c49b085910162ec81c900d2054c344848906722b541af817909de073c52b863b14a606640cb895b01820504202814f02e113be1fb8017022e0e3c0de89110d0d096e0e68069072a054c0e48365091212f43b784ef039e1e5c12d863b195610c41e58c690b0a294c3d888c918822bf427c845e8b0b039c49089310246097c28944ef839e189a25ec8bf070d12261fb82b90859117e0bd8198885f1db41cc84fb1346267c2b2865911562a5c526858509dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ec06080731b06072e20f84230b1e065a0ddc17b1be606640cf841f07d604360de80030c69008e008809d0c7615243558ac902f6176c0d883f70572323c0de8111021a2a44060815f154637cc5bf8359004506c6008809d0a92018404d81c903761a8433c8ca7121a06c40e0c1cd019506ee0528129013a00442a480610c76026c0e486ab1592176c0bd81cd00f6032c09c8df303322e0c183845105ce222448687571be234e435d81c083630044226809d0a92018431d84ad1112351455140a5813a18ec008854901a6029416183bb033205ec0bc8ac915aa1aac0d8842c814b027400885491602034c09480610c76026c0e481cb0d562b240bd8df3014a06641e083c707d624340018005023219fa052c011013a18ec2a4806101a6072c3558ac902f606ec03c8aa31522094426680a48397027404d81c90a3a19e20ddc2b101a6027431d80110a92026c3558ac902f637cc0cc83c1171a06ec1f58b7f1c3d04a604e863b0022152412389131592131c09480c108ee044c5d141298022027431d82471592131c489814903a5027604d80110392239409484550e22073c0e38793003a152c265835703a20af406587710f6602745298a4b0c92194c327864b168224c445e83fb0c5a20943f8851b01ae2e0c005845103961914478873b09fa36b459641cb904a209c69483b50f9a280c4ed8a6703960c6c3a5880103fa0a3228dc1d1038e073c00e84550392026c472871100221e4c15e87710f66027432983fb0c92152c2e585af037911560e381cf03a2109e16780bc85cf1c9427e41d3802214dc28d853108e623043208e1c82a70f3c5d74129838e073c0e880cc81f30bd41d440cd859202f2022c77101ce0112063c77101ce1442051c1c30225026e00880a30a72028c04d80c7039e007406681d300720efc32280f88137072447081d3039e00743b880a3019a22fc00880390f260fec16787b114a602744ad8649013619043178b691b6a2cb4394886302f204a204dc0cd0146073c00e81d300720fec00887930196152c45f815301362dec2138b830fd2319c2288b2d0bbe183c27e40f99542054a066c2e703a2028c3a140459786011428640a3819a028c173801d0072074a051c2e7003a0334051861703a607243b780f911aa012413bc6531d29033605181d10c75028e00882e70a96153410e81c5002215342f382e70a9600740e981c901f21e4c355866d194e113422a82d7019a13f4392827709ae028c0cc454d838e0744173801d0ca6072446a81d30ede004405e82cf013a1ec204dc0bd059e00442a5809b0b950b9e0e181cd039e03e20e9c1d300220b9c2a845398a9238ba275cbad0a15074e0e281d287e325fc12641f586ca07d2021c2bd0022152c6e38cef00850f2615c8689086a0fc44a4438187460e6c4d042e7838e074e00881d30bce03e40e682e707010c5e008854903921aac6538673089a288c64a42e780221e4c15a81070a9218ec06585cb1ac211640bb87890332052c1e48b8b05ce012a07cc01101f1074e0e881cf057a02f20a9c8bf070e186c55240bd8f26004618b801103a6007401c831702a6074c16784eb0a9e03f405e806f09f3040c09e44eb838e0042227c8fb0865110619c83cb1cbd0e2e2b585690bda375a18bc1c500210846065854f01f9074e0e1801082b713ec35c41598d6a342a054c363180208dc10881f10d8100460ad815301520b3c00880cb0c8a0efc0d6401182b6054c05482cf02b2012400e81d303922384227870f0a7213ac3da84f91492292c5288c35166a2ee445e8b4907162c4c2a68137009e2d4c6178d99092a2dbc0438c71062e276c22080111ad62ba22a6c70f11c21ed45248b3514a22d245898a4b1772112c45e8a47175a294c4988c350ee2035c5c18e89001616144b489270a9a08f416d834504c62be40f345859a3639442b2454d9252249c11e808d051a1434233820889d707240a980a9003a056c1678159089e1c3c29c88e10092074c08387b51492292c5288c35166a2ee445e8b49019613dc2758b8716f6013c5a98aeb162630bc6cc8495010e31c400883168a7324446ba444f8152056c0a982cf06ca113c054801d0392054c0ad85390ee213e4167815911c201240e986530a9a1ec45248a4714a230d45d68b491aea022434b86170b0a04dc03a806f16a605dc3c48199060e107c0a681250ba9161606b8b830a22002c670454d82a602a40ad838b87760e2a29cc1c901330d9415188bf0912041c1fb82cf0cd20eb40cf809889f302a4065415b8152074c0a981c902b607442a7838102b2168c473870f05760f5c3b787b314a626fc264c3550831056e054801d03a6054c0e488e302b61c3c0e8854f02b22c0415d87b51492294c5258c35137e2ee445e83470bb20d5422583d108322be41eb83cd133e2ebc4b28a69099201946f244c983ce1d2c1314475971e3a7c62f444b80b21d721e8c7cf06922b2a1a3c33f07a210620adc1c911c602a400e81d302a6056c3b881d10a9e38bc58083d70f62294c49889bf083205bc0b5833d068e032c31d844b08ea035c2e58b5302ee1e240cc830707920b9c1bf804a88eb1efc06f8e42889707243b887b114962ee45238b3d149212546cc849708ce10e427e84af0e4a357c3ab86c30f6e29944cf84058ffe211445341a9858a340409b415b8152) (ReplayFast.packedGroup 6 0x156c008451d8c8e004228dcaaf002113fe3aa801089fb1d6400840d581aa004208fc11f002113e6395801089d3226400844e791d6004226ec4dd002102ce059801089b7136c00844df89be0042270c4e1002113963128010887710ec00844e38c3e0042258c4b10021135e30e8010899b186400840ad815a004225cc4b9002112d625a8010815702ac008443d887a004225dc4bb002112ce2598010816b02d400840b18162004221fc43f0021110e2218010898f188c00844ad89c6004224fc4e50021126655e801088d7139c008445f9606004222ac6590bfa22aa228cb3d0b3e2672226c0110962196454e441d858e0cfc20e442780221874312886d0aca2e9c4534055802218743128565074226e44de8c3515e22d8c135812307ce038c16f892709ca07942598054883b004440482c713e20f4c6b6401d8022189430e87730ef22f5c11b89db09ca2ba44f58a950e121f2c45e8a8b00390eae232865d12350c5e3bc8773133a08da163c011182e2fbc404405580aa2262072c1cf058e073407288c5062e236c467863d077e06642f48386862f004416380e5118a07341b28cab0aba05f446483aa858f073416840e5839e073407282d1062e0d943cb8d75132e0b1c1d5c3bf03810b1e0088797195615740be876f122602cc03482c718360e545248a53148e10c45788921167a0f2c624812301ae036c1b886171cb239342748593087e10ec2158d4b160505f63cb8cab07f60e1c0be8b7b033e2bf43f48e8302f6145c33f42c780221e5c655855d122602cc034876f183629245298c3515e22cd449082671892048c11e80d706e2185c72c84e910f2164c16343718f2e1ab43ad8afd083a117a18bc01101ca073416880690e1e176418b80b30f6a29245298a4b186a24845dc88bd1892048c61784950982036c21e818715ba249c4af8e73047608fc7158d630d710c5e00881cd0bb20b4438780e500d20b0c4cb83bb18fa241c3b787b51492294c5238a4b166a24844988b3d177222f4617849509820c5c1d58371067218221b8c825104e1fcc3fb87cf07d60dc41b9852105160a3c06d8d0a87d726b41d243ab8ede265c161887d10f228d43e788451086298c19c8345085a267c6c88768862f004407281cd05a231f43b780690c2e187427081991892048c0bc80e701b62b540008b03085a273423583cb0ba50b46168890f1ae90b9e0738512856f13a400842a785f209aa14fc0e7002224fc5d6894115e21ae4259848709ca139c286859b10b509ce1e28b0b1a7219ba138c63d0d5d09b60088c3515e2099c404823d0c3a33fa123c28f052209147104237802210f421d8894845f10646f48a628457004460b86251346229c40d8876842707ac32b4211874e2512072c0e5039a073c0f7c01103de005c03483f7057202cc057870f0bb2236c3da89d918fa29245298a4b186a2bc44908bb9117a048c627849501ae00c4575834306722b54513817905be13ba0f7c1cf121e27620e9cbe70549072648981170379070600888ff037618f4655817b0aba2bf42d941bb8c7a06620c8c08d04990556354819c809b0ac40f581ed009a2e2c5488d3a81cb055407281cd002d01365bf8b8b056207bc0f68a911a820a943cd84ff04a2094c02687a082ab03940e6812980220ac40948e7503de0eac56a822f16fe0a7c0aa412987ee0ac4688812909060a9c5488b7f03da05562c38b0c82530044158825104a6093c139826d04e200243aa8ad516fe1b4411b8c4d05d1013600486eb02aa084c115804c81cb073401340d392120ada066c6170339032e43588a6818300442598841140d02f600885d9087a2be457287ea814b18b45148ada814738b420c409d8ba2298a04dc45909f1010e3f98e7080471d8c4f988411641007640f889b10ed0046008809d0a92026c0e480230e22007405380cb01a6030401580a300860d5c0338191119e1db462380e514a6291c525806112422d0459e88bd120e048c1f38553044e28a4073892715ba25c470c8d970f9a159432c8d568147007406080cb013a18ec008854908ee028c4058ac918da391a021c1c1003b027431d80110a92029405e801d0252010c01c8061019a06ec4834129813a004405285490386018435080230392026c05e809d0022064400e8c47148e2eb43b680a50c9218ec2a48ca70cda113417384fd09ae12bc03e8d590a1102f60e2801d014a027431d80110a92026c0e480610cf2329c336890d089a0b9c27e88891a8a135a00ec0a5013a007448940a5814a04a405e81b10386010a05ec011013a18ec2a481290d562b242dd80a5039206443b6871b11921abc011809b06ae1c440bd8df303320504214841f017a323c3d68067029e294c0a4c95b02e104a60e28129014a008c04e863b0022152404d81c900c21aac56485e102f637cc0cc8307000a05340018889121a19fc08c852d0f2504a60e2809d0c7600442a481cd0d56041c56485cb093e1162052c09d0c7600442a486ab002202742a48ac9098e052427e84990a55008e052809d004604a40d881c3042106c60e180388253007401140a5838a008a00ec1c300390016002814d1609008e04e863b002215240308129014a06c4483802303771a8404e8316804707240d88427002202742a48061118a04a40c8876d0f62294c498863b0d562b240bd802301ce)) (q (ReplayFast.packedGroup 6 0x37ea04ac0e7090e0924091865d1b4d01761f88007000a1db43d88a49039a01140ac805d138e080c04a80a70166165c1dd824a812b1db43d88a4b117a294c4908a4915e230d4311846b096212d40e9812301ae039c07182b907ee093c56e8aeb08860d0c4ed8339145101761f88007000a1db43d88a49166a2bc452381cd008a26bc02e82af014e02cc04a824f06162a443108ad4812b073405983bb016202ac05383f1000a1db4022811900560252157c00707e20734002876d0f62291c5248af1166a26bc02e898102b2292c45e8a53124230d4022862308d612c425a81d30246035c07380e305720fdc1278aeb06860ce456a8a6306de142c126801504c9093e1fb82b906162b541ac865e83a705ac0b68a6282b30fc400380050eda1ec4529892114922cd45788c35148e073402286f71532056405380b303a6165c125c02b0252046605982c3014e073c24d842d15aa0d641af81790bc62fcc0c98637055e0462101cb35000e2104259840f10e9074e4d7805d0949056638186f70c4611ac25984b5094a1ae40db89830246035c07380e305720fdc2448add15aa0d6400a836f02f209340e98265049d02560e683bb008a0b0c1f884a51302001c002876d0f62292c45e8a531262039c24d842d15aa0dbc12582e7051a0f840ac820280bb1db442084b3146a030443a846b06e61f3c05983a4800b0734022800707f6017430b84c711f619e44ec86ad159217842ed8d8502f636040de815f02320254171800480bb0734022800707e211543da8a4914a6292c61a8af1124222f40e788fb13b210cc07380b308d6182c0918c5f096212d402e805102d605b40db8927104e29fc4e487cd10a2186222ac6f70e06073c47d89d90866039c3b880b30f6229245298af1124211ac3058123096a06dc574440f8f9a130a065c4130195081e3b284b30a1901f62588659108611544d24045800e0fc438887b514a6292c4ad8b41117a0d5c0338229044e01f469483b5104e1f340c281c30089061605580b1016607a44af8967030e2494019805f828a05c2022c00707e21c4403e81cf0f6a292c45e8357104e1f341da8067008a294c5a0892114922bc409181cd01ae27ec47d8a29013a12bc235849f09ae017c6fd409d922614f426c8df71ae6061203ec1c3008a132c29e85bb122637dc6eb8473095601f420784f8808b0fc400387110f6a292c45e8a47175a294c5a081cf039a0d5c03382290386089c0ea81f7040e029c05880b3077601141fb82b3017e2c341d388fb09fe08e43b68a290d861aec06087a10612035c730850d09620274274c60f040213a2022c207016602c405583f1000e1c443da8a5316820d5c0338229149622f4316847d0b2e249c4b389d5008a34a41da81e8808b0fc42e885c50c1e11bc0224207839a001c1f881cf0e221ed4529892100ce070c1ab8a4b117a2d045248af100a6048c06b80e701ba0fdc103861709ae13942918a290cf223ec0de8d730d59148e1fb871106ae089c0fb82290aca249c2a9801503c20acc24f80bf06120a9427488fb04a61b643d0420780ce0fc400387110f6a294c490812301ba014c5a08357044e292c45e8a4915e20adc235805f0d8e12cc28589271c7a1ae2029c053040d017e02f80150451142e2b884b5124e183c4e4859908921f2c40f41858a6206e45d1852303090fc60e681cf121e2b0c0c78060801314c4299847308ee00242678ac91bed023661a808d04d6205422286cd0bd50b8628588a30a19023661a8af1102a099c24f82e1011a12cc1f8464186022e2a020c041097d18be31e8903158636e22feca5d0aca1fd4412862f1041128625884ac88370d4c1ce8397133e35244b7822904421bfc105421b8b9213344ed40c7873a1d2a003c1cd000d007e29e8913039235cc3554007877e190400381cf0386391431e8907003e031c33c86ad159205ec42a841a818f1c44073806706ae233c5c98a53148e292c4908b41175a22f42fe812308fa18b451480ab0bc600040bd89cd159211bc3568649018d07c63858a3c803f241456181c300c1001e32083bf039e070c31e89071bfe01844cb80b3005a1ab456485e10bb612840bd8c6518f239dc0dd845705c60d7c0f8801f0d7608cc06a80070435126e4cb84230935191e493823d1ce519060e781c3002e1902322c3bf031e241415f83f7170119064818ac3031e0afc1fb8b81111e36e231dc9030e8118d60c78d188c5f1b143ee44a58dee1c0c574404d8562129402682308c4f07ac25282308c4b241c29e89131ae211ee35886291591004623d80108c4725cc008416182c200422cbc5970021068e0d180108c3f381400846018c020042261c4c30021187650680108b9317240084447888e00421bec37d002113062608010888b111400842df85be004230dc6f50021186660480108c1f2f5c008460b96da004222bc4570021120624080108917122c00845fd9cc600422fdcdc90021121e24380108be730fc00845e99cae00422f1ce3f0021175662c80108b9728fc00845b39bb200422d7ca3b0021168e6f680108b3f2c3c008458f936600421bdc37b0021161e6c380108b0b3634008455d98ea00422adc8090021154666080108a9f2064008454d98c600422a5cc770021152665b80108a73245400844d589aa004229bcab5002114b62ae80108a57) (ReplayFast.packedGroup 6 0xc03488db017a17643878b271492294c5238a4b15e224844ad8b41177222f41138229189e130424a8a270b9a34a472480350a0206144d18123004a03643b18526808f070c00180690672236c3878d7513b22b5407284210ede05e405387b11492294c5258af112422ee445e8c490246313c51380d700830b7c1c74025800601a424a84c1044e08a401a818502460b7c71c846d011e02445034007954236aa002c1bd00822ff2001c3f1000623140028007008e00941df83c7161623a43f480a110a601e2050c047004a0efc0028007000623a446285e716161fa45ec863d078e02843f08c7b16462d7a050c8370c661c8427e4025808e001c00188c5000a073c01240958a3e1b4427e87e30fc21c845be83931b4a15b2012c5e70c7a0094039885710aa214c1db80790fd22da4401882b05d215b4360830108a6164203cc5e717b213f2039c63d0a3e1f7c3f084fd18f61c840bf8ad6804b179c3a7802510ae215442986c1076e200c3f38b590ada1f8c23c82e9064e1e12012c0a10c7a02542f380e90a3e04343f187e1090a31ec4018ad716be1bac3768b2306ce102c1c480250336312c13c827d00e608c2012c14d00f20094254410d8a3e36c4074c51f11221f8463d40958bce03a40868095162e2da43c383ef16fa2a9474d410d92920d2c1ad87e9053231ea074c857154a20f204ac51f0fc61f845be8c7b1121011e0038003118a001447188e10bce011c04a8cd513ee03a416c83bb03860fec18884bd0c6e39641b08b6916861e1c39482811d5a1aec3f740e986ca2d7c64682e5076d011e002800311c2179c4718007118a0fe40238a20800f000c46280051192235446b85e7038603a42fb8bb7077a001c053810c800f000c46a88d7038600142f388c9118a0442001c1cf0006001c00285e70c7a070c18840a191da0f1c2f3863d160e02841ff85d68007073c00180b3000e0f1c05380050bce043631e88ff038606ec356817b02f2329c3f08b96800f073c0e68005000e23cc08c8003012a070c1fd810d00c104660e78005000e179c47981c308120c4431b8e5916d22d145ac82e51911001e00280070386073c06ac90901a9001e0e681cf000a000c05380b3000e070c3b781190f62291c59e8bad14a624c405885e70f2e27ec65480e7100a04341e58c690a260a443a482eb048a07f42cb858f14c2268432e8404821b1e5c05983bb014e10c41b08aa502f2178c0c986370d3604340a6411987760d941618608800f000c05980050566001a001c1cf0005019e42b8855154a177c41e4003800a179c0338003038618f42ba40678006019c00281cf03862b0c47a4115822a0ac41774067839a073c03340e181c231a2033c1c30006005c3b780050c4a039c07480670429044631e802d0d5903a62f3890106ca1794620894f16be329c1748807035503863f1848081ab2b0c65540cd921232aa001c1cf000a000c5618909038632aa001c1cd000501762c789d515ba197423784b50a1901161d0826a800700140228067039e03a400180e101ce3062001c005039e1e5c2f38a2100060fe4023c1c30cf20c441d98e5906c22a945a18179053a06f2001c04500ce073c002865b01d21e5c3b682171492294c5238c3515e2248459e805302460f9c0e180d700c2000c2228d2504ce249c48e89c912fe17a42598503049a0ddc67a400387ee196c3cb839508620d6c5528179178a06f45f9869b0006035466c4045800a0d9402281cf0386179c1d94045800a0d94022876d039e179c3cb8b5716be276407381c30f62265c5248a53186a24844988123009e011c218839516f609ac1998d94808f0f2c6348291061a14a2022c005039e03a2003c1cf14410016003800511be047c46d818e800b070c02380b3014e001402283f1000e073416183bb132e017406681111222126c29e8913021e10b45518ad502f2178c0de81930d4e396446080251d5103360e7844e80a3181c5644047800e014426380051226185c29e86ab159205ec2ed85e113f601141f880cd121a04443d88a4914a630d449089310232035c04e838f0372133c63483f3084a2a8c0af8047180104660bd89130246013c0e5838f191e044c0af82e306b20cc463c8395077610a473440cd800e014426380050c2e14f40e6892c80a30014022800707e203340e681110f6229245298a4b039e2bc44908931117a11ac257809d01ae045c4608123001601440b5816d023206dc25d809309720a3c14681d307c21bdc3818e3a8233046441288270fee1fcc3e78939048d046637b84a509761c74147828d07c2342a088c7610a2a1dbc15c83f713b228dc24184ef16fe0e3456a8342819b073400281cf012b23ec4fd405d849e04446258128800b070c0e6804507e200143b687b114a624c402e8617012a029c05981210bc60b0c1dd8179019a2b5413f842c812b0734003805d09ca135c30b83f1000a1db43d88a4b117a294c4908a4915e230d45238045023202540e9812301ae039c12782b907ee2bac5bd834315aa05e45f98bc50332000c06a40958d6e025208cc00700ba139426b83f1000a1db43d88a4b117a291c59e8a531242292457881cd008a1bdc3818095094a2f8435c89db0b8a19745fb88a5184e0de40b0825a812b2eb43b687170966030424f8239012a0ae41fb8c2b01ae2a44287800b0cba))) (q (q (ReplayFast.packedGroup 6 0x196c3b787af14962ee45298b41124229245788cab0a5a244c1dd80690246035c06d828300aa31a4175806b0c2e1ab42dd84970982186c26d80231c2501ae001859f056e10fc1d840558f2e10c46d4838e80a70b0c012879706ca3212012c1cf004900a63268174804b0734012802911ee070c33c83fb00a609c41df87c51701014e07c835700061764029802901fe02cc38a806b0386009408f812901ce048c4a08943186a25e45dc88bd18be050a029c0250052073447b80e480530734014402d8742261c419841903ae26e44dd8c3512f235ac62f8bfe805300a407c80ff0166000c03581c3004a243c1ab805500a618f401686af0a86039c3be8123128224fc4a18c3516aa25e45d2405380aa03e41ab802901fe02cc001871500d622dc02980e70efa048c1d58941128609b44bc862c80a7070c08f80ff004a243c01480b31226150c02986af0c2e2a9a02ac0f906ae070c012890f005203fc05980030e2a01ac02a802d04e2150c073877d024624fc4a18b5512f22014612882303e22dd45d7829e80ab000c2ec802901f203fc059871500d6070c08f839b00a6039c3be81230756113449f894316aa2ee445e88050c39014e07c83570386009448780ff0166000c38a806b1226150c6b88aab0716185c72c85a90b5a28bc27c80d7024625044a18af112f211ac019ca6d1b3612ec17d4029839a0094014890303860afc1fb83ae805303e407f80b300061c5403581c3023e045c01483530742261c01989bb1286106402983e707a60f3c6a4403381f203fc001806b00520d4c05987150742261c0eb81d91066045c0e1811f12f22ee445e810d044e04642e684e900aa048c0888083127e11a40198659175a124c18b850c80ab03e408b8bb9023200a407f83a1016604344bc800300d60d4c38a89870386047c07180dd083a015406c40838006048c088893f08d213aa014c1c301fe03e405980030e2a01ac012890f057e0fdc2ec8357010610d45c0839516f6261c192832703aa05645dc81471b6e06fc5fe8439152206240c5802882b302cc4c4894304ce339c09141478386329c2b78649004a243c15f83f717022dec18980f906ae000c38a80ff01660e5445b806b023e02f42ec811712f22ee411384951b32112c71984e9058e037400e8a9c822f070c07f8025039a1e442a18913022e14c415f83f717f60e3c3998274828708a42ca8226825323dc33c8543169e32a43578e590b5616a44ee8bce8233000c38a806b0b82119424a41118006048c49f8b63175a26f420c83cf05c2267c2338d7a821b000c38a88d306a622f42e68a2700d625e411387f707a607fc40f84190f9626dc4de8bdf167a2d8c45488a70a0e048a07fc1cd004a009a07cc1cd0386009416840e9846e125a072c2bf07f21e3c21a8b8116f6067c1dd8329064a2b4445d873119b5011e4cf860b0f6d00960e681cf008e009405983c701d223c40e1838707f6039405380030c7a06ec33c85a3125a15d40bd83010a5a160c1b5856d064e39e440640e981ca0d5c07480030bb2011c01280b3078e029c38788cf03862e4c0e78a4b120e18f40dd88bd02f605e441387c9172d039602380a70006070c07240e9804a06ca023c1cd008d03661a9841b1a920f3c20c40cf88260bcc1ba83a881230cfc3fb881f144e209445688a70ae617e44998a130cc9017e20b837301f22b2a023c1cf008e0d5c01281c3002e000c034870f00be277c5dc89211682292c091822705121eba02fc1c3004a011c48383bf000600b4138852d00be0fec5c08bb7069a0e1c0a1863d06ae005c2ec80690e1e130424a861b08c602443d78a531242256c5a08123189208a406b80db037e2b740a7896702e20bdc0f440918ec218545ea84d5065214d41b588c1019e051a02fc04706ae00940e1801700061764034870f119e2e4c5298a4b12422d045dc88bd0246089c2608495144e036c2364047839e00941df81c3120e18f44cb805f008e0e1c63080ff15a9017e01281c3002e000c2ec80690e1e233c3b787b51492294c5238a4b186a2bc44908b3d1772048c6248c4f0982125406d843d08762b7449380a112ce39cc11f828517c62ba2020c907145900960e681c311b6000c38780690bb2009405380e506ae2c9c05e8a531496256c5a088bd044e08a469485cd0309009600185d900d2070c01283fb11b61c3c3da81cf1492294c52588fb0cf22bc4490895b177222f40918c4f0982125406b843b037a06fc0a780411b22253402383571a52017a023c1790006039456a818b070d010601888fb000617644ec8357104a1fc42d08bd505be1e7a012c8db00061c3c0208047121a244403485d9004a070c07280a701221dbc3458a4914a6291c5258af112422cf45dc88bd1892048c62784c1092a036c21e843b1b222b7449380a11b3a2fdc71583e1104e1f3c4cf40a18b3610ac42d846a8123000c0f7830a811f135c262849e808f073401280030386039405385d900d2236c38789d9132e1dbc3d88a4914a6292c61a8921177222f462f81231892130424a80e701b62b744938e2b13aa289c6188824804b0d5c012404191b6000c38783390386011c4868911084601a42ec802515aa03940bc80a70d1629245298a4b15e224845dc88bd0246313c24a8a2701ae00c40204079887a07a2023c1cd067200940e78046804b) (ReplayFast.packedGroup 6 0x58e00182c882b3000c3d4414980060b020a3c003034d050e00182cc827f000c16a413d8006203a09bc0030579042e001810a820f000c083413380062c92096c0030f11049e0018b14816f000c05b40f7800603da07dc00301f5048e001812c8243000c099411f8006049a05cc003017103d600180f480ef000c03b4075800601d208cc003026d045e001813c822b000c09f411380062d4c12882b5172904461b18b8a821b2104422831c81ff10ec07cc5cf092d0196032805915b9032e53486b90ffe3952048c09103a2009a051c0030afd024600180dd004e032405183d7012215641668b65034e14ec58080d71706042402783530e2a1764005801900361df405e899514d607e40fd80cb072a10644db89bb175a2cf44bc88bd045234a42e681e90b1e257c32c8b5c8197000c064819302f20842048c02701460f5c06e890d0ede039c38787ad14a626fc2648003004e0374051890d01ce1dbc38787ad149622f45dc8a47167a0f5c1cf83990196151404880ff1601039e001855500c1028e00180c901ba009c15a8107016202ac0d3876d0e1e1eac5248a4714962cd459e88bd01f2114406580e70eda1c3c05140cb8eda1c3c3d58a4708a2292c45e8b3d073e105c2e6842f0fee032c40f40f98e1e009c20983d3079e105451385d9182e0f445d7807881cf0cfc1a4822a81c3000c08382b50ab232e409d807f16e2329c01d8b2481bb071401340ab8006032415a80da8137000c15a809a804f000c16480ab004e131c02483bb0192037407080bf1216039c3b78113022a3a4c389806d1492294c5258a51166a2ee45a48a35119621e424a84970d2e166c44f823703fa0892073c0030592041c33440dd804e038406e80bf80060eec16480bf02220fda070c1c7004d03660b08dd0807326746cc81631451009e00180ab05920eec064802701b202cc07c811101c2176448783570e2201b43b784a7017a3a4c61c81fd03f229245238a4b03aa2cd445e83a7161a2a1c51485cd17d208e426b8ab701821512013c027000603241dd82c90072196c04d80db0bb21c3c331876d0f56291c5258b3d117a039c27284d7021a11444558bf713b621147158af8821b000c1dd80390592032406d866301ce135c3b6865b01361c3c3d58a4b117a17641e583df07c6397c19c8a29151d039e00182c90192036c3b6865b01361c3c3d58a4b117a291c59e8a49166a02ac5f8887d146a21e43e6884317ee11042dc40bb8c2206e204dc0030aaa02c405d809b16e102ae01380030192039c02484c701560e543b7810d0222244408981151d261c4c0368a53149629445a08bb91692130424a84970c361a5c2cd843b0ca619346bf8a0312ce274470881fd03f611c208ac00301920b241b2842d18d20fcc0f5821309fe1aec178411380061dbc02482c904ee1fb2088c00301920b245bb8b8118d20fb418082ff042104360e380e7804e000c1ca80ab01c20324164876f007202cc07c806d1d260d5c05e84a7148e292c61c81fd1772075417983a7161a039c5f4823912be151406089a68073000c070876f01920b2401c83e5018a1514749813f0276294c06b8a9312620a3c00d86ee81c3000c06482c901c200e44cb8b010d5206b207fc99912be039a07cc00305921e5c65240e78e2601b42ec8357017a13040f48c3881c70d1467240e1800615144088861034102ae0018395059202ac08383f70cd202fc06c80dd9222009a06cc003059203240838137009e04ec185833907ee02fc33484f70166036c0d386a30d52176429281bf033a294c0a78141029102ae0e3865b004e000c16480c901b6198c05580b100da17641ab8711017a1db42928a4714962cf445e80d90b9a2fda06dc0030216151409d40b18006155467840ab800603241ca82c901fa063c05581f5032a14ac05840ab800629d40c782c91222028405586630eda176438787ab148e292c59e88bd01b222ac4568841108621143fb85b9069e0faa06cc3cb07be0f8c72f83eb06723742059c0030aaa2fe2058c00306ca042c106880f16a60452055c00300f61554340813e8143000c08585451021020e380870d0e6d01e627284d70ac9000e0e6800280d72d7c40182f080ab2bf41db405384ce11ac3058190804b08fc7394003839e009408d802500aa24040298003038617dc47a8bb70a5a0d9474e80e102f901560128055023501a661a823f1ad61ddc259886d0e3d01562458053839e000c03480250f2e014c0e1865b194a0b2c38983bb195614b402a876f00f201ac46487af067205841a08a53148e292c2188931167a2ee41e58083016205bc0908495051e273c29082451879020e001876f0f5e292c5dc8a47167a294c4908a4915e223240348123189205bc06d84970982125421d8d91124e02846ce899e80f3070c00180250f2e329416583bb04f2070202ac9130f2e32ac1fd838700aa0d8455281130a2e1e0c25f8e8280d700943cb81c3194a0b2c0018cab0a5a0eec02987130cb601a43b788c90f5e30e45248a53148e292c59a8b4112622cf45dc85c708fa18b4113806b015602c42cb800112ce273404183cb18d2174c17580790925020e05580b116e6000c0128797195614b44898069086201541ad8aa502260dbc0bc878302be267c2f1859305e6185c51a85fa80d7000c02980250f2e070c65282cb0e26)) (q (ReplayFast.packedGroup 6 0xe2c069825b010a00fc27c4011804e00441d0807f06a2008c16b858d0499008e03f801106a2009c1d080cb122604240d680230e262c9c0368a53149626fc5dc8419079604cc08781c902f613e423185b5092a16ec6fb4023922604240d68061049a24342f38dd71bee11cc29984f90536043a008c07f004e032c0d6808b0e26008c593806d0ede29245298a4b16822ee445e88230b8e04bc1ab84a70bb2111c51385530c5a38e424b874b1abe004425d845e825f1e5c65541258e2a22f451385cd12f221e443e8c171082210c5ef8c2303f229b455b877b091a1b9a08ec213035a04e40db84770baa1af42f9410d835a2424651410b8c562bf2077c1ad0292042c3c880d301b602e40db803d007e0aa462987330a5d032e0e280ca8127099c23580931571032e0c7807f011601b40138713164e29245298a47186a2bc459a8b4112622cf4411802307ca1dbc2e380ef019611143a5858704ce0a2c0ed80ad183e357c26f8a3481971dbc1f2802707360e045d7809910da01e433088aa8133068c2358623112e10fc56e402380fe009c5938a4b117a2ee45298b4114921c4c03681ad026e036c51080d3017206dc1ab85530bb2111c51482470056089c71c846d048612ec011408f83ce258c4bf407f80fe074404c407f813201fc01381ad0196244c05583d701ba04140b68b9f0ede29245298c3515e224c44df808f08310416097806f02fe01d40bb810f145e0cb4206815f05ca0dfc2b3845a811f058408481390512029c0db80451ad6099c015823d067a15043a589e7002a023c31140dd8212034c037825a81a7045408b8105036d032e0e28098815706b40be80db04ee01bc0db409980fe009c13f81c100ba06b40cd84c7009201f40848d75122202643b787b11492294c5288af1166a24c45a48b1310f21a5c3248651113e0244098806f02fe05dc0878a2f07e6107c0af851d0331028e0e08d2b068501fe01383a100ba06b402484c703360704045839500fe04246ba891106ca0264216876f07960fcc3d88a4914a62944578893116921a5c32486510c9a0244098806f02fe05dc5178cd90a3a057a048c1190a6e06dc15b846b0056225c22f407f804e0e8403ec05d038e06b202ec1c1034202e40db817f020a045a013c02703a2017203bc0c90275017604880ab00ba069c0a18909014603240a380cd04ea32bc03b80850f8501de064827500fe069c06689090146051c657811d02862d340f9874507822e3439c87ef06ba1ba441a405d804e02ac1eb80910ede034c3d88a53148e292c5a089bf167a2ee403e835108320e7c02e871300da171c6cc847d09f610bc06585cf0c35017601380ab0ede034c3d88a53137e0f5c03e835108320e5406e80c90356017409c807100ee092c0bb812480bb0e7c1eb876f0f62294c4988749148e2cf45d680d7039e2e6c6d7800b03fa13ec02e84b680fb009c05583d70ede034c3d88a4d148e2cf403e8a53137e03745258bb9126203240e5815b01f2013c037817f00ea021c0bb8125072a2e3420c831302de04346cc84970896117a03ec4d700f90436013876f0f62294c4df83d70832291c59e8a49166a024437c8705021a2f7443c88a70cb219742728ab0824b064c0cc8589029a396417282e3081a04920adc1cb0232035c0e7851303da08e431c8395161903e60d5807b0229034e06480ab0ede009c1eb8091035a034c1a880dd021204e402780f90b1a1c4c749808514a6291c5258b4112622cf45dc847d0b8e13ec4ea85d3048e124c2e1843d019503e64898109035a179c72e809d049637d46fb84d108e6126473d854c81a7072c106817f022902ae04880ab034e034a055c1c3004e0374083809b019202ac08c876d009e0a341a887130a4a30e45248a53148e292c59a8b41137e2ee41138d9903ee056c20c83cb07a60f3c0c282a50472094c06087a10db20a7442180f90c36077c14c429d90f221dc03c82f9175d056e01383510e2614945298b41044e07dc5258bb91b32291c59e876d187207541ca839f161a0e9c11c84ff01821b0c35d87a1030a056c45381ff108603e20ffc50103fe0a662e789a281f308dc07c8bde82b71b8c18f815a851b041c0bf8113171607ac1e0813c8007000c5c34289800611d2142c00309ed06a600181a88133000c04c40c580060312141c0030bfd09fe0018718824b000c092426f800609ba025c0030095069600181a48117000c045427d800616fa13cc003066d09de001869c84eb000c29d41a180060682136c0031bf1096e0018e00849f000c6e3424d80062792125c00308b1091e0018e08848b000c599423180060a8a115c00317d508960018858842b000c61b421380062a4a07ec00301f908460018c3a841b000c502415d80060572101c003197107d60018be883df000c40841d380062c02038c00300e1041600181048207000c081410980060422080c0030201073e0018b82839b000c59540c38006030a064c0030191072e00182c48387000c15a41c180060b3a037c00300dd01ee001807a825f000c09741b78006301a0d9c003169506b600185448357000c2aa41a7800615620cfc0030aad066e00185468257000c0954131800604c209ac003026906460018b188313000c31f41858006302a0bfc00316a505f600182ba82db000c1694139800604e209dc0030275) (q (ReplayFast.packedGroup 6 0x9c01083a100121db43d88a49186a11145238bad14a626fc0d58351083207141e983cf015e185c2728b3b011a022426f85090a1e00c4065c21901e902be0108027074200243b680390f62294c4df835108320f3c1e98215148e2eb45a08a49166a30d40d58a3510f2227c04480af0196029c09c804f0e8e089c41181db1a9208045e640cb8f62292459a887d0c4615e404640af8df61c1c55c8aed179902960048021004e00e40d583a106a62434388816900c100e60be80b0804705f408380ee804302bc0c7813f004600844858cac804702bc09f80a4804300240118653098e012434b8a1d117a287c4978a1b166a2bc450c8021004e1c5401c80e31a52112c0658c16815f00240758022814b063c01bc19f0229008e0138023006e00240d3813f028d00de011890f034e0024052811b006e185c35786b30b4e17b466f8583025a069201bc021004602940368009006e04fc0d383570bb21c5405e8af70f9a02bc43c8a8b15062a2449788bd089604bc01c80e3058e041c053813a825f008c0c740af9082210c5318d07167d029609f80b0806f008c487813f072a2e040c783f68047008400480270eda1ec45248a53149630d459a8b4112622ee40578037088a0564011871300da36642e38823014a21e403c8927175e0f743a440a580da366442289a30b66173c6f14023804e0084004876d0f62292461a80af006e05642228a4b117a294c5a081ab0046185c27284d7043a0d5c38880a4804705440d58037015e008c0974159815a08f4133402380121db401080270f62292c45e871106ae28a45298b4114922cd443c887d146a2fc460b8843108a008c17d81650641054605781b1001100de05780090eda008401387b114962ee45298b4114922bc452383a302a21c4c0368d990b8e032c0fd8de301e218b40b3803682a30024057802703620e8c1cd876d00421ec452588bd148e2cf45298b4114922cd45788c35035604bc1ab871114520544213807907c22eba0a8c02106ae18b401383a3073600240a88261016a088c0fc837a82a300841ab862d0012009c23582b70c1612c453182fb00c6142a08ac24f01f6073c12580c3022902be09b80af029a2884010806d00121db43d88a4b17721c4c6cc88bd0bb2038c4958b6f094e112c6978078829b04dc05840af826e00243b68021004e1ec452588bd177229245788a47074602c451087130bb2112c01c80e30195008600481c1015e131c32980490d2e286c50f8a1915e22cd45e08b3d029a063c0108151030a046c01384c710f2210443e88cb00121df43298bf10f9e06043e680b51a0e2fdc0ac8510830b054400481c1015e194c26380490d2e287c5e0814d031e008450c8b3d14362bc40138395074628b4485818104c206143e587090c010616004877d004e194c26386971432286c5788a1f17822cf41d1818104be03046ce8a1d117a010c4528bb310d60f8440e86fd17990606004877d0ca6131c30f859f087e10ec5fb854b02b30f84078858e82a300240e080af0ca6131c0248697143e2f040a6818f004224bc50d8b3515e2287450c8027020e0564465887910fa21044ec890b17e21f346118d0702a2029c29b8285009e2dbc54c4151917a00240a886fd089600e42ad4151950e146c2a481510b4905661fb810703820e545168285017206dc0bf8d110f76045a010c19f00f6062408b80d7020e073c3be8021199614420a6c009015e03ae32984c700922cc2057c1c10012009c05780eb034e051e48781258f8e15443d340eb81d6070409280f706ca1e5c6484125838203e407780c3039d043e0f38d35089102be07581c1020e02bc1fb80ef01ee069c48787e5022e2ec456a806f02fe06045f940f78bb20024013876d0e1e1eac5248a47149630d45788b35177222f422580390982038c06c80cb182e139403c89a312d2249c5d787b9015a09040f3826881970e6c06540ef835601ec08b40eb8382002433180ef0362063c51080b10eda176438787ab1492291c5258b35175a2ee445e844b007213040718c1709ca01e4307892701d6143a077c1c10012009c1ca839b074606540d8818f0eda02c42ec870f0f5629245238a4b15e22ee445e844b0072038c065c381175e068c03c855a816306ac058824f0186056203fc91d127603da011c8410f9a350c5314011831e008a004c00903a2004202dc3a1083226e461a8445137625e401680ad1a9900ce027805b0b5e099c15b823d08bd0046008819b0012131c03f8027031e0124045813f0236042403687150276034c12d80a7018600f401f853910fe10ec553803308d627c45788735102a032a019c357095e118434b8a25168200ca065c977143629b46878696802300240e8807f004e0024263804901161c4c593806d1492294c5258a51166a2d045dc8b491046125c34b843b0ca235fc00885c713460e0443c40118012131c024807f004e022c5938a5116921a5c036871314962ee424b843b1afe296c324861b14a62d044118a49166a00441fb8137021e07340d2817912222a943ed8bd3085900460e3800980fe009c065801101de043401183a107ae0d4c20c89b9136e26ec59a8b3d117a002438a85cd144e111c09284d71232276c50886650ee900264898109035a018412687bd0a7e0022099c473093a37da011c10d122604240d6808b027e) (ReplayFast.packedGroup 6 0x125c412844b09ba2284065850e8067014c15b846b12fe10ec2588932804f05f406d81ad039209dc04b817e804300240be83cb0826007648384351b820d644a44015879605f400a83bd1b8100561e5817d042a0f6407080a1022609bc001400980420744019801509ae13940138021003a0f5c004877d074201a402289b9136e26f461a8b55175a293422281590e922e7c5b981a71406197423284510a2203cc06640698066005426b84e50c2e009c010801d07ae00243be83a101ea30d42228159008a26dc4de8b55167a29343a48b9f16e6280c32e88ad0fea179c115404581fa00ce00a84d709ca009c010801d07ae00243be83a1006601a44dc89b7137626f461a8b35175a2cf445e8a4d173e069c0818451140601d404187cf10ee21040478045014e137c176826c811f078c6aa86fd0f6d020e03c8b3d09ae1394010801d07ae00243be80270742268c5d78877114e08ec0608c2280eb185c010801d07ae00243be833f0fee229c4568869167616ec4104069801200cc00a84d709ca009c010801d07ae1df41d0841900ea020c08187b11492292c5dc806909c2137c6af816b02de124424b87051a0d01a661a816100d2317c5d7899f00f229ec0b58d988107008401383a1003a0f5c26440338356005426b84e5004e008400e83d700121df41d080ef186a00cc4db89bd175a2cf45268b9f02da040c07c8115014e06dc33182ed1c9609ac0158cf303ca183a019c03301de30d403d81ab002a185c0138021003a0f5c004877d0742106406a833902c21ec45298a4712622cf41448baf00f2197445687f10fea179c64b88390d5607142c58ca6806706ac004801d0efa009c03a89b7137a2cf45268b9f02da040c08a87f70cc6354200ac027004200741eb80090efa0e8400a80f70066043c61a8b35088a056443c887d1082211404789b713762d544bc87490b66249c6a481610fb2020c60f8222811f009c01083a1003a03dc1eb808e821f03d407b403381ee002400a8027004200741eb877d07420b6c19d84d303f216344dc89b71376069c61a8af1166a2d544bc844502b221e443e8749100a21044218b7315ba249c06b8a59010636cc111803303b6157c22887da81ef0024010801d07ae009c1d0810f166a049408889b7137a2cf452680f7173e040a088c027002a043c61a8af100420e8459a887d10f2210c08880b5024a2114420801d02b200241eb877d083205844cf8b7301e204bc081816f0f6229ec5258bb9089504be0048021003a0f5c3be8027074229ac60b4111804e00841d0826b05f20442092c02700420e840878b3510f2210c43e8af1186a002400a801d07ae1df416d8111014e01d44db89bd167a29345cf81a7020609b45f887cd0cc62fda03ac027004200741eb83a100e904460138021074200740ac800907ae1df4135859f056e10fc21d81e712be25945ae818714b203c453587da821f00240138021003a0f5c1d089b9149210645cf8355020705b40d38909024903f60138021003a0f5c1d0808e81ef305c543865d19f503560138009003a06ac0b6812500420f5c1d08411083100560138021003a0f5c1d0801501ea2cd443c887d108a03dc047802700420e8400e80f5186a056422283d700121df44db89bd16aa29343a48b9f0b661f3c3ec8d8b01a903de01380210742005407a8b3510fa007461a8159088a2bc40d583d700121df419d84d303f226dc4dd8b5512f21d24402828b030e035c4e180f7014e097409c804f044103de15b8ae1181d03d60138021003a0f5c1d089b9011f0d4420c40158356009c010801d07ae00243be83a100f6023c0778c3515e22cd443c887d1082211400a80a7016a04e407c80d702da2e6c3d88a53148e24c44df8bad0a26106412e81610b0e2ebc29082050d7214443eb865d13450056153801481df01ec0138021003a0f5c004877d0742264c4dc8a4908322e7c19c816d01de08d406b8ba0811f01ec0d58027004200741eb80090efa0e8416d808f186a2bc459a887d002a029c07c813902da035c3d88b9b14a60c546b6401584d60adc3658579002a043a047c027004200741eb83a1137201d619e8418807313a4113401d803a07440104031820e0aac1528bcb0662310a00ec075034e008400e81c50199007601c803100da00841a880750292069c01380090742176438a808f020e04ec12d80a70056261c45b81d7011a107426b8079003a249c0758419045e26dc12180c081d70f4c0a9408d9b322b945144075807200c40138021164e292c5dc8a53137e2d045248b350e2600243b683a106a201b461c8419044e366441181db07a60f3c14e81ff179900e603a81a7007101d6004876d004e00843d88a49186a00c40478107011a03dc30b8039015e04c4037817f00ea05dc096819911260c1c5c580a4815f041c0be83a1000614dc0db804504ce083c0ea8239045a0444152408d801200c404781070eda009c01087b114962ee452989bf14922cd41d0887910fa28d442287c901ee00e404680a7000601bc0bf8177014a0f2c5c5841905d60cf40b789a1133e068c53d844a814b2fcc5e581bd06ba0cd4351869f106d023e0e28020811b0e843d88a49166a21f45788c350b3e188c0228053087e0be4047403982fa03f405c81b702fe040c08b4031804207440188149016100c605285e70072))))) (q (q (q (ReplayFast.packedGroup 6 0xefc31e809900da17645938a5314962d045dc88bd104607c46178a29104e038c050c43b0f9238c43ee845706da17bc52a86bd122e219204cce45012f06c40a6409180122bd400a835700121c4404180490122005c3b787b31492294c5258b41177222f43168a29104e038c41287f3012e01b4260861b187230bc17c8029887638c42668028812f005438883570012020c0248091002e1dbc3d98a4b117a20945298b410c5a29445a48a47175a058c06286530b921a5c30b84cd04fa2fb406b8510812300240e3808381920ef40b189071b8218f41508c6a80eb351c412402b834e23d200ac009002a05b403a8d1903a200aa020c21b0d2d00ae00a816d00ea00860d38189036e01bc0808116802b01d4004804100560744004863d0122010447f807511ea025c58580150fc2026465381230d5a1d6c57e832d1b1100560048075008200ac00a8021042e294c4df83d7012e0e5420c863d148e2cf447f876f0106192419786ac81332c2c1ae83c50c7a23fc3ef87e1194e1ab457e8bbf0dae0cc46474097801218f400a8075008200ac0108217148e2cf447f83d70ede024c1b6883f1156229c32487f10d5a20d45ce8ace812718f447f87e118c2329c0bd86708123002402088ff00ea03241e380458c7a06ec0bd817915fa16c45cb404180820744004863d002a01041eb80750ede011401087b1148e2cf45d68a53137e0d5420c8395008606ac03e80910c922cec56485e102f606ec63c811f05ca0b8c2784091872e0e741eb800917ea2f7445687f70fea00766d08baf13a62a0400e8de080871dbc3d88a53137e0f5c1aa8419072e0e7452588bd1772291c59e8bad1262292457880090bb21c3c2288acb01c6112c0218da1175e026432c85770bf901f60d58114808300543b7804500421ec45288b49148e2cf4529893100ea00240e083bf0082194c26585c90d2e185c266807d079631a45d982eb0fee1fcc3fa89db12e2268411d87bf051603c4104407d838210b456a835f06b205e463c856700cb15a458d81b2808b072c01080150ede01d4004804507ae074405980c9078e1c3c0dd8ba902ee294c0bf8931137e056a022c1cb004201d400a8009077a265c0e980410a5601ec064811901f6073c0f683a7161a221c12b8179048900860048075004200940e8802b83820d945e34025835a23d2010c02503a2024c0128355002a0f5c03a81090ede002448981ad01ba18f408286ab027216ec0db80b9005601f4387838b147213e45248a531496118c4df8bb9117a125420c84c114522094071839d072e368406380450042019425d871e80fb04240d6807d0271009600a809300ea04243b78009038209fc54f85d90e1e241c3d88a4914a6291c5258a51186a2bc44988b3d177222f45a484c1012e009434786510c9a0244027817f185e1254043852108bd009600a88ad0d2e17243f987f5099a276c501896713a22aec21e823709c2009204bc009077e038c03a81c1153e241c00a83cb07ba10b419c8ad506b228a4413882502f222845f986970b9200ac2668a0316e6013417a8158812701d4084809303a206b40f74093839601d40848009132e032408c817f02ee221c122408f82da066c6084045883220941ce804480431fdc5d78bb9008a212c0104075838a01d203ec1ab036e030c23b811d0be61af473d4075802a06c403e40279716041c5bf82e902f22f9a00ac015001205f401381d10c69009e0048027002e074400a404d80122ebc2fe4027838e005200ec4b1188900560be8009002a069c31d40158012007400a817d01561db410b8a53148e26fc59e802711fe013408388f500ea106431e805301061924356875b15fa17745c5840302f60f1419581bb0e4604c40544083801223fc45687f11a7d01d602681070012009c47f80ab042e291c59e876d002a0e5431e805306da20fc39188ab114e1cf432487f1037a065c320883480a718f408388ff0fc61f845c58ca70eb5013600481c50039009e004801d0156085c52989bf002a13240138009003a02ac10b8a4b117a2ee45238b3d175a2924578876d002a05f4058870f08a2010c32c83550bb22b2c0718825089636843f981a30a9215dc4ed4043872e0e7400488ad11561fdc6d080430966212c28489db08d210ec0d1849e80871fdc5d78a810086213c21e85f50941009e0048af50012009c1e181eb027a05fc0be8626804f0284004801d038a009a022c7f31342010c4e9843d157500ce5378824804f041c5c58113009900860048bb9117a123c21d85fc803b05f4483801d07922ca4344401582fa00241e58015003a08541ec802102fa069c0c4811715f605fc3c58259012e012a010c3cb001205f400e83d9004e00841e78215002a085c5248a47149630d45788bad17720114019861711fe009c3b680230eb61924653867301121f84029823904ce02d426f85090a1e11a4065405382fa0aac1528c2b0e522dfc195403391fe23d45d6817d004e1db4011863d0eb6192465380890ade1f84019853700de05fc0bb80a480671db401980530c16167c2b184650b8625fc4c080930ffa019437c850114010116004817d0796007420a800902fa0f2c00e83d900461c3c00a8027042e292c45e8bb9148e2eb45248c350eda008410a804504ce08e45ca406981d61592022c17d015a02d429b804f0bb2) (ReplayFast.packedGroup 6 0x46021803f0012233c4698010808700fc0048043008a235c466816d11f9011601f80090236232401440438012231446788c7011d00fe00488d90012234446a811a807b36840638add01da0a3a00fc28b01da32fa00ec5110a1203b42598922802b11942de8494801300f40e88043003e011432e8659002a00f4004803f003a00ac3b688f503561c4c3d98a4b1772291c59e8a53137e2d041a8806d01fe01241138919107e2984453831f0dc61ffa021c043003e011432e8659002a00f4004803f003a00ac3b688f503561c4c3d98a4b17720d4461c806d01fe075c0344045802a00f4004803f003a00ac00f876d11ea06ac38987b3148e2cf452989bf008a22ac41f804991fe0d4420c83950c7a024c1b64045802a00f4004803f003a00ac00f876d11ea06ac1eb83d3079e010c38987b314962ee45238bad14a62d041a88c3900da03fc11381d903b6075c6cc84e9133e143c284896f005e119c1054043807a08541eb83cb002a002401f801d0056007c3b688f503561c4c3d98a53168223fc0e1835100da089c0fb845d0c7a014c1e382450eb618345cb403f838a00f600f801d0012240401e8283007e0124329821714a20efc5a486970c2e0114674804306c22a942b3817918f1011601f8049003e194c004801d120200f4141821714a22d2434b8617148e2cf43b683bf079631a445587e3107e0db2021c03f0092007c3298009003a240401e8283042e29445a486970c2e0efc674835b06c22a940bc806518f101060b18ca4807f002400e8901007a17dc47a8121077e011201ec1c7003e007400481b10067240409b802518ae0ee464d402592020a4c6e0401f804a074400f4025803e007400481c50049007e00e80150012046c480808b0e2601b400f8b271492294c5238a4b14a230d44ad8b4112622cf45dc8b49104600a402484c10c36125c24a83bf02ba10ec3b781c70b8e00cc19c8431079630cc290807f0e9602b4132821f051500ce00a801d00122404024815d0b8e071c3b7882308fa18b401986510c9a15ec4aa817080670074004890102ba012400a869709c230141ed8b50805324040d6847e803f0074004801f00120ef400e890102c6071c58e401f877a058c48081ad086e2ab45ce8aa4803b00740e88028803b00540148353001218f4020801d034e240c317827119522d1c57a871500da19243368ca7122602342b785830b0200f41eb877d00661fcc00f8395083226dc4dd8b55167a25e45dc874917ba07c42608a4301da30ca00fc01f032d00f608381490276045c12d80c3007a00ec01f83fd08062c2c5cb403f820e04b45e58225003f05e403a401d8082002400a802906a61c4400e803f0ede3a4c5298a4b16822ee445e8a27003e00543b78e93149622f45dc8a47167a294c498802906a616341eb8711001201b42ec804301c630e424a805f019e1414289401f8c7a042448981ad0d5616ec00f403f803a00fc00a80290e222ea452588bd1772294c5a0876d06a6002403685d9187230bc30d82271bc62b3441282f90876377a01fc041020e007400a87110052002431e8353122606b451c86ab14a6292c2dd8b41177222f4513801f835a01b41c584c1092a089c231846d010e13e200ec041001218f40148015035601f400e82d7019209140bd81771592092c35581af0271007600a80290e22002431e8041003e2ea452588bd148e2cf45d68a53137e2924578876d013606ac1a98a29007e10641ca839d072e007432c8b3b0b762b240718acd009a05ec2bb85790376029c15b401d80520e5c1ce8009003900fe00a87110052002431e8041003e2ea452588bd06a628a45238bad14a62d045248c350eda026c08381ab1b720f2c04c80a11ac22cec2b7803f03ae208c135804f014e04e201fc02901d6275401f40a195921a840bd81bc8133104c014403f8aca12c401f86b51bc100fe52e801500520d4c00485650fba12c440f87f31bc1007e083807d0356244c00f809d0d560a6c564803f099e092a048c24309721c7a00eccfb115a22ac3fb801c80830714014403f835604e4061811c806b070c0838913035a083406d8203189600fc01d8519017613e2014c01500120d5c0488099009200a409f8905031e19141df8c6b006e2e0438a806d079631a41f682eb06020c0c01a804100ea185c3188c1d0142194c3be86970066286c5128a1f143a1fcc5a0892f117a18b40f884c1092e209c21d81751c61028601b81090336034c12d8085007e1a0c27c407581a2065a020c015005204fc04c818f006e01b438a80090c8a01245368ac701c500d6014813f001224146358099031e0efc5c08c6906060c8c1e58015006e1c5402483570b2619443fa832b107e01d2014c0990092024400a835700121c443da8a4914a6292c5a08bb9117a28a441380e3104a1fcc020806d092a130430d8823044e30bc01a80288083024404c8049002a1c441ab87b5149622f44128a2914a22d245238bad14a62d04004808b0eda071c32980170b92010434b862d099a2fb428484b30c1e018c6d94099802a00244838099027e069c1df863d18d63704357832306d60b94180830319162e5a04cc009120e024400a83570e22026400b876f0f5a294c5258b41177222f451483bf0c7a039c03685d90c36171c4118c2f0142209a04cc091002a1c44004890706ae)) (q (ReplayFast.packedGroup 6 0xac01ac3530e1e1eac52989bf1682292461a807900da0e840ac85c71b360f3420c402b8012000447b801100060d4c010870f118a23bc3d58a53137e292461a80250cf2102408381bf029e00d41d08023888a1064004870f0f56292c45e83530b9a2ee4529895b0bb201b41e884a702e2140418c814512a233f2001c0090042009400088f711de2314008800300ca1c3c3d58a4b117a2ee452989bf149230d41aa8023074205641a380750831008e1aa870f0f56292c45e8bb914a626fc064802b068e10641e68069010e05fc08c8101039e07b43cc84ff0d7635a2001c009000223dc47780250cf210240838023037a03240bb817f00050086012807c8003002401080250cf20004009c1a704e100060048021004a19e40288011002618f41388575035a16ec004870f11ce1ecc52588bd1772294c5a083550982112c5658825000201b461c85c7044e186c28080ff19fa0be46f387dc800300243e4870f11ce1ecc52989bf1262022400083cb1a7210641e2803d08ae0c7c3fd86c3003f007c148400180121f2404487f10e1e239c3d98a47175a294c4df8a49186a2f54596885305021b6435d86ed08ae0e5458583c5068e10640ac8bbf079a000456e832714c226840df88010faa1f4c06b859d09cd02261e380c9048a0db40bb8c5102fe2c3408c81ed039d01460d5847b00bd004e004801111ce009433c80210812041c0de81bf00a2053c38783550bb2022431e817702f215d42d6856d0ade02340368c390f66294c525895b177222f40b88c2f0c362b3417b8013177a1f72046c009020e10240bf8003036e03241078d11054a1e5412a4089801215ac2b486290bda15d202fc00903560c12019c26f02310086004801111be009433c802106a6017c0d386b10d5e01fc07387151cb201b42d685ab017a00cc1d080830796106401689b7014e02d45aa8da30275020e004867917fa05e45a24033801200ca03fc0090cf2069c3578409020e06f40c6813a80bf00441a988df0e222e445248a53186a2d044df805f01ce01fc1d0815908320d1c1e6806d1b3501fe00880e700be01e600488df1722292c45e8bb914a62d0438883530bb201b461c84c10c360f4423e8a6d03d206d467e405f801219e42048107037a014424580358022237c5c88a4b117a2ee43888353006a17640368c390982378c30d882507a2129c5b781e9063e330c1054051801219e40d586b100a21aba010c0250042009400888df00be0e8401180e7147229245298a4b186a26fc5dc88bd02b20d1c264806500eb0f34034c70f0bb2130422583d115b101960d680dc8047002400883a10cf2237c2048107004606f438787b11492294c5258c35137e22f40bb83550bb205fc20c83d1104a14dc18d8d3107d1017e00480250cf2004446f81d3016606b438787ab1492294c5238a4b166a26fc5d68bb9117a017c1aa85d9005610641e8844b104a13041a383cb079a1fc44cf8baf165a2dcc41f80ed096a21e4287850d0b3601e2015c70f11be1eac52588bd01922ee452989bf1262292457885d91596112c41284c110e600ac209815b02fe021c48e8937016d017e004867911be102408381bd06aa176441287f117aa2cb43ca83910c26218a019c1a710dd00ae2a487f90ab500a6004886e804b0714008c009002200ac0148033004a06c447a86790246048431e8370804b002447d802507ea0fbc4a48aa5086d00ae004801111f600ac33c83fb008a27dc091812106e205cc352835b18cd00ae02f81ad005606c409b405f8012004447d897b005604dc0d8810b193d00ae00489f70023002447d802b002219e41fd805d077e18f45c08575024604840de81bf033a05ec2d689ec80bb002433c88fb04e1013600483f9026e2e02008c01103620132029c009038221c2026c009005623ec1fc8137075d00ae004801111f600ac33c83fb024e01140d381ab11b61c3c3d58a4914a6292c5a08bb9117a130422580d9009201341ab806d0b9a209457c8d9916de171c61c87f110022cb45308961107e24644d48001012207a2026c00907f619e447d81c104f22b541ac8a2d07060e145b381b2809300241fd81370462041c5c081bf05fa0c9c276404580120fec33c88fb125a1ac42be80430ada16b42d587831689010e00486070c0a00fe0028b2c8057063c004801111f6236c01581ab0bb21c3c3d58a4b177222f422581b113b20fe409b835700da2e045b78b7b0626129c67e820b125229a2015c0110362002401585d900221c3c46d87ab14962ee426088bd148e2eb45248c3511f60fe409b8b81086a0e5419c88250fe22de472c89d907762dec357806d0626192424a80891c66129a015c0970023002447d8675035a1abc31e8009035a23ec33a86af0d6201742be8127011617b42c985a9032200440c7812880230024036871506ae236c74984a7149607ec0fe81f9177222f467e8cbb0929002601f80090086004446b88cd038a00aa008c04302360114021804900220024462804d077e18f40d880930bee23d422b836d02421af439e81ba809b020c022c043008a0022024c00900660116464811a8087004400488c5119e234c463813f034e010c0d883bf0c7a09c45c08cdd194e052c63440438012234c467813f118e010c1fb83bf1b81010e00488cf11a6063a008c009007e004402288d70219) (ReplayFast.packedGroup 6 0x16a00fc003031d004e0048003034e23dc000876102da1f1a008c0090006069c47b80010ec205243e3400f8012000c0d388f7028600a2006c227044600340f4400583462b7412082668007002400080050cf2000c47d80490ee206b4003c04500b9000e004800500021d840018771035a042413d8463000e003c008824d08ee0b5c0db807b0271004638785d9147229245258c351772123c24a84c1087a01b402c82dd1582068c4b48646801f00240008761000a000c3b88109035a09ec33c80c9027204cc00480010ec200140018771021206b40648139000e074c108838b010a1c9426a4007801200043b081ad04221b4c4bd860315f9000e00480050cf200043b08409020e06f400388e706aa00840bd81790e1e17640078a391492292c59a8bb9117a20943f886df17aa230c477883f10c60e8457c88790e2e1cc426b877f0556000c036817c801f002433c8107081206f40bc8177004206fc00087610192070c03b81190612023401d8081066212fc00c8b8d02aa2f52003c0090cf2102408381bd00021d8447982ad17aa184c5b48afd0ada18dc1884005801200043b081c511f600143b88675035a327c3578e590b5616a42e5872f15ad001600483f9026e013421a83bb16f60eb419283291991000e6cc80e8800300040128003034e0332001c00100260024012800111e632ac001863d0aea2bf40bd885504e616da001c009004a19e400088f300061024083875b037a06fc72c817902ae12fc5a2400380120004479802501ce0014389806d0022238c3d88a4b177203fc6cc8a53137e2d045248b3515e20d4461c862d08fa171c00183110c2e3964003800f0c1e12b421e801f09f612dc2b286b915ba0924423871e803f106443c883f07a9000e004800500da292c5dc80ff1b32291c5d68025000216ec57e80030c3617bc0768b6b09cd004e00481ad11e6328a003c7af196a156a002c009000223cc0128679000a069c0b68ad30da625ec03f87c715fa2d6c02186d51a72101c1b182f0800b0024012800111e600140d68caa800b0024012800111e6001c65580050c7a15d457e885504e601ca002c001004a001c00888e307421ec45248b350026002433c88f3159e100450a817915fa00141888b2d0c2e2e22009c0090022001c1d088e30f62292461a8001004a19e44798cab002605645258bb914a626fc49880e70046007c1e58d3908320bac0b5833d00061be401580df1ad608fc07880b50cd500ae53d84f3133e08ec62f8b8f051600bc0d14023801223cc14b8310803f002433c88f31956007c57e85dd0d4a05ec647875b0366048c74b40138012102400f80ae800f00240128679000223cc0e580070192004c1ae8acf171a10040bc81bd009600140e78b2d03da1e7200fc17f0256300a009c0090192001c0e581d30cf223cc0d4806f02fe04ac0bb81bd037234e420381eb00d617740af40078012072c33c88f30812041c0de803302fe0da40c18acf00a9000e6cc85bb15fa112c24b85ef08bd0006004800311de009433c80130012009433c802b000e1c540088353000623bc00088e70f66294c525895b16822ee445e801f05ae18f413883c7019215d40d6819d0b76112c0a0806d18722b3430d817101fe171c6cc82f912a5007e00480010056001c38a801111ce1ecc52588bd1772294c5a083530006070c2ec806d159a186c41284a701fe364c28087dd063e379c67e40078012000c477802b000200440b6817d0396239c38787af1492294c5258c35126226fc5dc88bd004a19e431e82710aea06b409a81210b760d54260844b159620943e487f1000e05641a38419124e2dcc1e583cd133e2cb45ea82f90fa6214c14082630db213d2003c0090fe20e540ce836d08ae160c42986c30d761b54140800717aa0c041e58233007a07dc3fd801e8007002401580010022237c012867900060d4c38a802311ee069c0a18149025232a435788170742185c72c8af700da164c2d685ab0f961f3404183cb083200b402d89b7137a02b405a84b3047e28245aa8eab0515008e001801111be00ac01a80090022237c00080031722294c4df8a49186a0d4c01286790056102408381c3037e0e840a780228057002401588ef00120144663805e80570024008800306a6237c0d58001004a018447b8711172229245298a4715e22d0449889bf175a008416b80c9008e106401580d7050e04e402784a6805700240d5802500c223dc00080110006008416b80c911be2e4452989bf06a61c445248af1168224c45238bad008e10641e58069079a0d1c52588bd166a19e403285bb159200ac41388250bde081c2d08c1280d30024084830f049604e2023c009004218b40d5806111ee00441ca8399073e01a403a8139009e092c23e85c70452021c0bb84b703322b7430b800f03c2011a03ac0090022035c0e78daf001612dc4e389d3141e2b7425a850d0a1e166c23786670be21ad42b08449095901a600483950356018433c8109013a04e4125830f02ee28bc26788b303322c7c2da827a8043002433c8409020e00840de8177049501966fb86ab0b26185c14a887910fa143c2fc8c12805716ec56480d9104a209c2f78baf0f96304c3fc86b8804300240d580610cf204e40df80a1036e055c6fb4003800205b424581ca800300240088001118a23bc47b80210006))) (q (q (ReplayFast.packedGroup 5 0x30d41fd86970c92192c3278655165a214c14086d9000e249c11e80ad15de153a003c5650af21f4400340058002001400f88e50996000c1ab871100161ed452588bd104e294c5a0802314a22d245248af1098e0ed43e686970c96193c2b28a0306fa27140568449124e12b402b8038800b0004004801f11ca132c00183570e22002c3da8a4b117a209c4128a531682008c5dc8a49186a01b400a8b6f089603fc0f8822710460c7c4008a6114ce272c4cd87dd07360012005c0010012007c47280030e220d5c008800f099602fc47884c7003614ac00587710dba00ac5298a4b0c96193c5a088bd104a209c69483b50f9a15944ed896914ce320c006401b80220eec0b180c9001e01dc10181f5039e006c1d3401f80120004007801107f6132c45f8041003e046c00989f702ba1dc40108025005200ac1ca86490862009c1ad81bd0366047c28e8cd8804300040048011117e007c08d815d0ee2003c0208013099600843248aa100560efc3218094805700044708e948043002400888bf004e0082014c001023620fc01288e10f622cdc43c402780120044007817b02f2177c55283b2804b0024033401f8022007c08d40218012003c00883fb007d007e0048001000601b4008800f117e01042658713002605743b886dd1492294c5258af116822ee42e38823092a125c260844b0c36005407f84670e96183c2a780ad0346117c4d08ae9109a1c7a003c0070d71002e004800f081203240078003020e070c08c824b00e209440bb803080070024007801100061a1c084802880070024000800f0022014c26381c107f6132c00f800311ba00945248a51186a2cd45a486970c92193c01380290202073c0db800b00560e54010402b8002002446e84c710fa2fc443c8b130f9e1f344ed8a7f12ce079c131823b094500a600481c107f606f40bb817902fe2b5408c818b0859009e00480010996003c00880530382000c46e84c7004a29445a486970c920fec06483bb004310b456a835902f20082012c009000200440298dcd003e1dc40e0800311ba1ec200fc0090022070400783fb020e007c44588b10612028c1af80268043066428e81b2803f00240be8107081206f40bb81790119004e0008009117e185c2638585012a215c5528ce916fa2204735401183a20002007c1c70001001e25984ac800700244fb40018012000c0d3801f11ee19e435886af00021d8400389350b56220c56b40078012004c00780110006069c00f88f70cf21ac435780070002009409480e71cb21ddc2d685ab00420f2c04140258012000c0d3801f11ee32aa00fc1c5003d008e0318c808043237c1aa871500da) (ReplayFast.packedGroup 3 0x3c00883fb0996007c00288f9027e10d45c08585077e2dec1d688dd064e0ca46c080070d2e192432a8b2d0f02218a003c0090002007c008800f07f6001447c813f17020efc46e81dd0b0a0e5400180370e2a01b407283570996286c512855d166a2d0405680b510f227d44248d4c800b00240008003003e0d5c008800f09961c44472800b0f6a294c5238a4b16822eb445e8023104a209c3e4800511e20efc00b87710c5a001c30b84e3099a115c361809f0c9e1fe42d0801c800f002400080030016007c1ab871111ca1ed45298b410022003c00280170c5a23c42658a4b117a20943f88827004629445a48a4915e2)) (q (ReplayFast.packedGroup 2 0x1b942d0894b14be2002005c0090002003c002868700220fec08481bf000603140b180c9017e0eec08c88f1085a00ec04083270032057c28e819c800f0004004800f000a1a1c00883fb021206f400188bf02360104045817900261c4c5528e9d086223843da839516f629243f48b3517122cb2002c0010012) (q (ReplayFast.packedGroup 1 0x1c1ab800f000a1a1c00883fb021206fc0a784cb0e22239400587b50116294c525806d12b62d045dc88bd02e2008c411822701fe12544128145063e) (ReplayFast.packedGroup 0 0x240088005000223e409f819b0f19000600080090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688615 : (runProg 6 (evenMask 217) (s688615,get4 s688615 0) p688615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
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
  intro h12 h14 h16 h24 h40 h116 h118
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u78 := (R Z3897 u14 14)
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688615 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R Z3025 u57 57),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z946,Z3701,Z946,Z946⟩,Z1595,(R u105 Z2303 105)⟩,⟨⟨(R Z191 u76 76),Z3191,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1148,Z3872,Z1148,Z1148⟩,Z1809,Z2425⟩,⟨⟨Z331,Z3303,Z331,Z331⟩,(R u89 Z1317 89),Z1988,Z2638⟩,⟨⟨Z658,Z3524,Z658,Z658⟩,(R u89 Z1478 89),(R u105 Z2146 105),Z2815⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3075,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1010 u24 24),Z3762,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1637,Z2341⟩,⟨⟨(R u65 Z237 65),Z3230,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1188,Z3898,Z1188,Z1188⟩,Z1862,Z2467⟩,⟨⟨(R u16 Z355 16),Z3324,(R u16 Z355 16),(R u16 Z355 16)⟩,Z1366,Z2019,(R u118 (R u113 Z2708 113) 118)⟩,⟨⟨(R u16 Z734 16),Z3560,(R u16 Z734 16),(R u16 Z734 16)⟩,Z1515,(R u41 Z2184 41),Z2834⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3107,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1050,Z3806,Z1050,Z1050⟩,Z1728,(R u78 Z2373 78)⟩,⟨⟨(R u78 Z282 78),Z3262,(R u78 Z282 78),(R u78 Z282 78)⟩,Z1237,Z1891,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z459,Z3393,Z459,Z459⟩,(R u12 Z1402 12),Z2063,(R u118 Z2771 118)⟩,⟨⟨Z776,Z3620,Z776,Z776⟩,(R u78 Z1543 78),Z2231,(R u118 Z2880 118)⟩⟩,⟨⟨⟨Z154,(R Z3153 u121 121),Z154,Z154⟩,⟨Z1112,Z3852,Z1112,Z1112⟩,(R Z1763 u97 97),Z2401⟩,⟨⟨Z306,Z3278,Z306,Z306⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1942,(R u49 Z2589 49)⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z3489,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,Z1433,(R u41 Z2086 41),Z2787⟩,⟨⟨Z899,Z3665,Z899,Z899⟩,Z1571,Z2260,Z2984⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3033,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z960 u17 17),Z3716,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1599,(R u105 Z2313 105)⟩,⟨⟨(R u1 Z195 1),(R u118 Z3199 118),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,Z3876,Z1167,Z1167⟩,Z1818,Z2429⟩,⟨⟨Z335,Z3307,Z335,Z335⟩,(R u89 Z1321 89),(R Z1998 u40 40),Z2642⟩,⟨⟨(R u78 Z703 78),Z3530,(R u78 Z703 78),(R u78 Z703 78)⟩,(R u89 Z1485 89),(R u105 Z2150 105),Z2819⟩⟩,⟨⟨⟨Z87,Z3081,Z87,Z87⟩,⟨(R Z1015 u24 24),Z3767,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1647,Z2358⟩,⟨⟨Z250,Z3234,Z250,Z250⟩,⟨Z1197,Z3904,Z1197,Z1197⟩,(R Z1868 u116 116),Z2475⟩,⟨⟨Z385,Z3328,Z385,Z385⟩,(R u89 Z1371 89),Z2023,(R u113 Z2718 113)⟩,⟨⟨Z762,Z3591,Z762,Z762⟩,(R Z1525 u14 14),(R u105 Z2198 105),Z2840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3114,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1058,Z3827,Z1058,Z1058⟩,(R Z1736 u33 33),Z2382⟩,⟨⟨(R u78 Z287 78),Z3266,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1241,Z1900,(R u49 Z2530 49)⟩,⟨⟨(R u78 Z503 78),Z3399,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1407,Z2067,(R u118 Z2775 118)⟩,⟨⟨(R u16 Z785 16),Z3641,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1548,Z2235,Z2946⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3164,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1120 u54 54),Z3857,(R Z1120 u54 54),(R Z1120 u54 54)⟩,Z1772,Z2410⟩,⟨⟨Z314,Z3284,Z314,Z314⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R Z1950 u40 40) u54 54),(R u113 Z2612 113)⟩,⟨⟨(R u12 Z580 12),Z3496,(R u12 Z580 12),(R u12 Z580 12)⟩,(R Z1443 u76 76),(R u105 Z2102 105),Z2793⟩,⟨⟨(R Z908 u17 17),Z3672,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1579,(R Z2271 u76 76),Z2991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3043,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,Z3752,Z969,Z969⟩,Z1606,(R u105 Z2320 105)⟩,⟨⟨(R u1 Z207 1),Z3207,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1173 u24 24),Z3880,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z1840 u40 40),(R u16 Z2442 16)⟩,⟨⟨Z343,Z3311,Z343,Z343⟩,Z1340,(R Z2002 u40 40),Z2646⟩,⟨⟨(R u78 Z717 78),Z3536,(R u78 Z717 78),(R u78 Z717 78)⟩,(R u89 Z1492 89),Z2169,Z2823⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3094,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1038 u116 116),Z3774,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z1655 u80 80),(R u78 Z2365 78)⟩,⟨⟨Z260,Z3245,Z260,Z260⟩,⟨Z1228,Z3910,Z1228,Z1228⟩,Z1873,(R Z2486 u80 80)⟩,⟨⟨Z392,Z3339,Z392,Z392⟩,(R u89 Z1381 89),Z2027,(R u113 Z2725 113)⟩,⟨⟨Z766,Z3608,Z766,Z766⟩,(R u78 Z1534 78),(R u105 Z2208 105),(R (R (R Z2864 u24 24) u40 40) u54 54)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z3131 u57 57),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1071,Z3831,Z1071,Z1071⟩,Z1751,Z2388⟩,⟨⟨(R u78 Z291 78),Z3270,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1245,Z1913,(R u118 (R u113 Z2553 113) 118)⟩,⟨⟨(R u12 Z520 12),Z3420,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u12 Z1411 12),Z2072,(R u118 Z2779 118)⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z3647,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,Z1558,(R u12 Z2239 12),Z2960⟩⟩,⟨⟨⟨Z174,Z3174,Z174,Z174⟩,⟨(R u118 Z1128 118),Z3861,(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R Z1791 u33 33),Z2414⟩,⟨⟨Z319,Z3294,Z319,Z319⟩,(R u25 Z1292 25),(R u118 Z1958 118),(R u113 Z2616 113)⟩,⟨⟨(R u12 Z589 12),Z3505,(R u12 Z589 12),(R u12 Z589 12)⟩,(R u25 Z1448 25),(R u41 Z2119 41),Z2797⟩,⟨⟨Z924,Z3679,Z924,Z924⟩,Z1584,(R u41 Z2277 41),Z2999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3052,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z986 u81 81),Z3758,(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1628 u24 24),Z2331⟩,⟨⟨(R u65 Z226 65),Z3221,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1182,Z3885,Z1182,Z1182⟩,Z1846,Z2462⟩,⟨⟨Z349,Z3319,Z349,Z349⟩,(R u25 Z1352 25),Z2015,(R u49 Z2698 49)⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z3553,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,Z1504,(R u41 Z2173 41),Z2830⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3102 u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,Z3784,Z1042,Z1042⟩,Z1712,Z2369⟩,⟨⟨(R u78 Z275 78),Z3258,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1232,Z3916,Z1232,Z1232⟩,Z1880,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R Z401 u80 80),Z3384,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1394,Z2058,(R u118 Z2764 118)⟩,⟨⟨(R Z772 u80 80),Z3615,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1539,Z2221,(R u118 Z2870 118)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3140,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1095,Z3847,Z1095,Z1095⟩,Z1757,Z2396⟩,⟨⟨Z302,Z3274,Z302,Z302⟩,Z1250,Z1924,Z2575⟩,⟨⟨Z557,Z3428,Z557,Z557⟩,Z1425,Z2076,(R u118 Z2783 118)⟩,⟨⟨Z895,Z3653,Z895,Z895⟩,Z1563,(R u12 Z2243 12),Z2964⟩⟩,⟨⟨⟨Z183,(R Z3182 u54 54),Z183,Z183⟩,⟨(R u118 Z1137 118),Z3867,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z1799,Z2418⟩,⟨⟨Z326,Z3299,Z326,Z326⟩,(R u25 Z1297 25),(R u118 Z1966 118),Z2634⟩,⟨⟨(R u78 Z647 78),Z3510,(R u78 Z647 78),(R u78 Z647 78)⟩,(R u25 Z1460 25),(R u41 Z2125 41),Z2804⟩,⟨⟨Z941,Z3686,Z941,Z941⟩,Z1588,(R u41 Z2288 41),Z3007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3030,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,Z3703,Z954,Z954⟩,Z1596,(R u105 Z2307 105)⟩,⟨⟨(R Z192 u76 76),(R u118 Z3192 118),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1160,Z3873,Z1160,Z1160⟩,Z1810,Z2426⟩,⟨⟨Z332,Z3304,Z332,Z332⟩,(R u89 Z1318 89),Z1992,Z2639⟩,⟨⟨Z659,Z3525,Z659,Z659⟩,(R u89 Z1479 89),(R u105 Z2147 105),Z2816⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3076,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1011 u24 24),Z3763,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1639,Z2343⟩,⟨⟨(R u65 Z238 65),Z3231,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1189,Z3901,Z1189,Z1189⟩,(R Z1865 u116 116),Z2469⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3325,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u89 Z1368 89),Z2020,(R u118 (R u113 Z2712 113) 118)⟩,⟨⟨Z739,Z3561,Z739,Z739⟩,Z1518,(R u41 Z2185 41),Z2835⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3108,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1052,Z3821,Z1052,Z1052⟩,Z1730,(R u78 Z2374 78)⟩,⟨⟨(R u78 Z284 78),Z3263,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1238,(R Z1896 u33 33),Z2522⟩,⟨⟨Z479,Z3394,Z479,Z479⟩,Z1403,Z2064,(R u118 Z2772 118)⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z3632,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,Z1544,(R u12 Z2232 12),(R u118 Z2881 118)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z3156 u121 121),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R Z1117 u24 24) u54 54),Z3854,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,Z1765,Z2402⟩,⟨⟨Z307,Z3279,Z307,Z307⟩,(R u89 Z1272 89),(R (R Z1945 u40 40) u54 54),(R u49 Z2590 49)⟩,⟨⟨(R u12 Z573 12),Z3491,(R u12 Z573 12),(R u12 Z573 12)⟩,Z1435,(R u41 Z2090 41),Z2789⟩,⟨⟨Z901,Z3666,Z901,Z901⟩,Z1572,Z2261,Z2985⟩⟩⟩,⟨⟨⟨⟨Z35,Z3034,Z35,Z35⟩,⟨(R Z962 u17 17),Z3719,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1600,(R u105 Z2314 105)⟩,⟨⟨(R u1 Z200 1),(R u118 Z3201 118),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1170 u24 24),Z3877,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1820,Z2434⟩,⟨⟨Z336,Z3308,Z336,Z336⟩,(R u89 Z1322 89),(R Z1999 u40 40),Z2643⟩,⟨⟨(R u78 Z705 78),Z3531,(R u78 Z705 78),(R u78 Z705 78)⟩,(R u89 Z1486 89),(R u105 Z2151 105),Z2820⟩⟩,⟨⟨⟨Z88,Z3082,Z88,Z88⟩,⟨Z1029,Z3769,Z1029,Z1029⟩,Z1650,(R u78 Z2359 78)⟩,⟨⟨Z251,Z3235,Z251,Z251⟩,⟨Z1198,Z3907,Z1198,Z1198⟩,(R Z1869 u116 116),(R Z2483 u80 80)⟩,⟨⟨Z386,Z3331,Z386,Z386⟩,(R u89 Z1378 89),Z2024,(R u113 Z2719 113)⟩,⟨⟨Z763,Z3598,Z763,Z763⟩,Z1528,(R u105 Z2199 105),(R (R Z2861 u40 40) u54 54)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3119,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1067 u17 17),Z3828,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1737 u33 33),Z2384⟩,⟨⟨(R u78 Z288 78),Z3267,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1242,Z1901,(R u49 Z2531 49)⟩,⟨⟨(R u78 Z504 78),Z3412,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u12 Z1408 12),Z2069,(R u118 Z2776 118)⟩,⟨⟨(R u16 Z787 16),Z3642,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1553,(R u12 Z2236 12),Z2957⟩⟩,⟨⟨⟨Z160,Z3165,Z160,Z160⟩,⟨(R (R Z1121 u24 24) u54 54),Z3858,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,Z1773,Z2411⟩,⟨⟨Z315,Z3288,Z315,Z315⟩,Z1288,(R u118 Z1953 118),(R u113 Z2613 113)⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z3498,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,(R Z1444 u76 76),(R u105 Z2106 105),Z2794⟩,⟨⟨Z920,Z3674,Z920,Z920⟩,Z1581,(R Z2272 u76 76),(R Z2994 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3044,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,Z3753,Z971,Z971⟩,(R u16 Z1609 16),(R u105 Z2321 105)⟩,⟨⟨(R u1 Z213 1),Z3211,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1175,Z3881,Z1175,Z1175⟩,(R Z1841 u40 40),(R u16 Z2448 16)⟩,⟨⟨Z344,Z3312,Z344,Z344⟩,Z1341,Z2003,Z2647⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z3538,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,Z1497,Z2170,Z2827⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3099 u116 116),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1039 u116 116),Z3776,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z1656 u80 80),Z2366⟩,⟨⟨Z263,Z3246,Z263,Z263⟩,⟨Z1229,Z3911,Z1229,Z1229⟩,Z1874,(R Z2487 u80 80)⟩,⟨⟨Z395,Z3340,Z395,Z395⟩,(R u89 Z1382 89),Z2028,(R u113 Z2726 113)⟩,⟨⟨Z768,Z3609,Z768,Z768⟩,(R u78 Z1536 78),(R u105 Z2209 105),(R (R Z2865 u24 24) u40 40)⟩⟩,⟨⟨⟨Z147,Z3133,Z147,Z147⟩,⟨Z1072,Z3832,Z1072,Z1072⟩,Z1752,Z2390⟩,⟨⟨(R u78 Z293 78),Z3271,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1246,(R Z1920 u97 97),(R u118 (R u113 Z2554 113) 118)⟩,⟨⟨(R Z538 u9 9),Z3422,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1412,Z2073,(R u118 Z2780 118)⟩,⟨⟨(R u16 Z797 16),Z3649,(R u16 Z797 16),(R u16 Z797 16)⟩,Z1560,Z2240,Z2961⟩⟩,⟨⟨⟨Z177,Z3177,Z177,Z177⟩,⟨(R u118 Z1130 118),Z3862,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z1796,Z2415⟩,⟨⟨Z320,Z3296,Z320,Z320⟩,(R u25 Z1293 25),Z1959,(R u113 Z2617 113)⟩,⟨⟨Z618,Z3506,Z618,Z618⟩,(R u25 Z1452 25),(R u41 Z2120 41),Z2801⟩,⟨⟨(R Z933 u81 81),Z3680,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1585,(R u41 Z2281 41),Z3004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3056,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z988 u81 81),Z3759,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1633,Z2332⟩,⟨⟨(R u65 Z231 65),Z3222,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1183,Z3886,Z1183,Z1183⟩,Z1848,Z2463⟩,⟨⟨Z350,Z3320,Z350,Z350⟩,(R u25 Z1354 25),Z2016,(R u49 Z2699 49)⟩,⟨⟨(R u78 Z722 78),Z3555,(R u78 Z722 78),(R u78 Z722 78)⟩,Z1509,(R u41 Z2181 41),Z2831⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3103 u116 116),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1044,Z3787,Z1044,Z1044⟩,Z1723,(R u78 Z2370 78)⟩,⟨⟨Z276,Z3259,Z276,Z276⟩,Z1233,Z1881,(R u113 Z2506 113)⟩,⟨⟨(R Z403 u80 80),Z3385,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1399,Z2060,(R u118 Z2768 118)⟩,⟨⟨(R Z773 u80 80),Z3616,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u78 Z1540 78),Z2223,Z2874⟩⟩,⟨⟨⟨Z151,Z3141,Z151,Z151⟩,⟨Z1100,Z3848,Z1100,Z1100⟩,(R Z1760 u97 97),Z2397⟩,⟨⟨Z303,Z3275,Z303,Z303⟩,(R u25 Z1256 25),Z1929,(R u49 Z2578 49)⟩,⟨⟨(R (R Z559 u73 73) u76 76),Z3439,(R (R Z559 u73 73) u76 76),(R (R Z559 u73 73) u76 76)⟩,Z1427,Z2077,(R u118 Z2784 118)⟩,⟨⟨Z896,Z3654,Z896,Z896⟩,Z1567,Z2254,(R Z2970 u57 57)⟩⟩,⟨⟨⟨Z186,(R Z3183 u54 54),Z186,Z186⟩,⟨(R u118 Z1139 118),Z3868,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z1800,Z2422⟩,⟨⟨Z328,Z3300,Z328,Z328⟩,Z1314,(R u118 Z1970 118),Z2635⟩,⟨⟨(R u78 Z648 78),Z3512,(R u78 Z648 78),(R u78 Z648 78)⟩,(R u25 Z1465 25),(R u41 Z2126 41),Z2805⟩,⟨⟨Z942,Z3688,Z942,Z942⟩,Z1589,(R u41 Z2293 41),Z3008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3031,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z955,Z3704,Z955,Z955⟩,Z1597,(R u105 Z2308 105)⟩,⟨⟨(R Z193 u76 76),(R u118 Z3193 118),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1162,Z3874,Z1162,Z1162⟩,(R Z1815 u97 97),Z2427⟩,⟨⟨Z333,Z3305,Z333,Z333⟩,(R u89 Z1319 89),Z1995,Z2640⟩,⟨⟨(R Z670 u73 73),Z3527,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1480 89),(R u105 Z2148 105),Z2817⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3077,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1012 u24 24),Z3764,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1641,Z2346⟩,⟨⟨Z244,Z3232,Z244,Z244⟩,⟨Z1195,Z3902,Z1195,Z1195⟩,Z1866,Z2472⟩,⟨⟨Z380,Z3326,Z380,Z380⟩,(R u89 Z1369 89),Z2021,(R u118 (R u113 Z2713 113) 118)⟩,⟨⟨Z750,Z3570,Z750,Z750⟩,(R Z1521 u14 14),Z2195,Z2836⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3109,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1056,Z3823,Z1056,Z1056⟩,Z1731,(R u78 Z2375 78)⟩,⟨⟨Z285,Z3264,Z285,Z285⟩,Z1239,(R Z1897 u33 33),(R u49 Z2524 49)⟩,⟨⟨(R (R Z484 u9 9) u14 14),Z3395,(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,(R u12 Z1404 12),Z2065,(R u118 Z2773 118)⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z3637,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,(R u78 Z1545 78),(R u12 Z2233 12),(R u118 Z2882 118)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z3157 u121 121),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1118 u24 24) u54 54),Z3855,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,Z1770,Z2404⟩,⟨⟨Z309,Z3281,Z309,Z309⟩,(R u89 Z1273 89),(R (R Z1947 u40 40) u54 54),(R u49 Z2591 49)⟩,⟨⟨(R u12 Z574 12),Z3493,(R u12 Z574 12),(R u12 Z574 12)⟩,Z1438,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2790⟩,⟨⟨Z902,Z3668,Z902,Z902⟩,Z1573,Z2263,Z2988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3035,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z967,Z3735,Z967,Z967⟩,Z1601,(R u105 Z2315 105)⟩,⟨⟨(R u1 Z201 1),(R u118 Z3202 118),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1171 u24 24),Z3878,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1827,Z2435⟩,⟨⟨Z340,Z3309,Z340,Z340⟩,(R u89 Z1323 89),(R Z2000 u40 40),Z2644⟩,⟨⟨(R u78 Z706 78),Z3533,(R u78 Z706 78),(R u78 Z706 78)⟩,(R u89 Z1490 89),(R u105 Z2152 105),Z2821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3088,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1036,Z3771,Z1036,Z1036⟩,(R Z1653 u80 80),Z2363⟩,⟨⟨Z257,Z3236,Z257,Z257⟩,⟨Z1199,Z3908,Z1199,Z1199⟩,(R Z1870 u116 116),(R Z2484 u80 80)⟩,⟨⟨Z389,Z3333,Z389,Z389⟩,(R u89 Z1379 89),Z2025,(R u113 Z2720 113)⟩,⟨⟨Z764,Z3601,Z764,Z764⟩,(R u78 Z1529 78),(R u105 Z2200 105),(R (R Z2862 u24 24) u54 54)⟩⟩,⟨⟨⟨Z139,Z3125,Z139,Z139⟩,⟨(R Z1068 u17 17),Z3829,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1749,Z2385⟩,⟨⟨Z289,Z3268,Z289,Z289⟩,Z1243,Z1906,(R u49 Z2532 49)⟩,⟨⟨(R (R Z509 u73 73) u76 76),Z3417,(R (R Z509 u73 73) u76 76),(R (R Z509 u73 73) u76 76)⟩,Z1409,Z2070,(R u118 Z2777 118)⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z3644,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,Z1555,Z2237,Z2958⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3168,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u118 Z1125 118),Z3859,(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z1775,Z2412⟩,⟨⟨Z316,Z3291,Z316,Z316⟩,(R u25 Z1289 25),Z1955,(R u113 Z2614 113)⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z3500,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,(R Z1446 u76 76),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),Z2795⟩,⟨⟨Z921,Z3675,Z921,Z921⟩,Z1582,(R Z2273 u76 76),(R Z2996 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3049 u121 121),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,Z3755,Z980,Z980⟩,(R u16 Z1612 16),Z2326⟩,⟨⟨(R u65 Z221 65),Z3216,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1177,Z3883,Z1177,Z1177⟩,(R Z1843 u40 40),(R u16 Z2454 16)⟩,⟨⟨Z345,Z3317,Z345,Z345⟩,(R u25 Z1343 25),Z2011,Z2648⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z3539,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,Z1500,(R u41 Z2171 41),Z2828⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3100 u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1040 u116 116),Z3778,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R Z1657 u80 80),Z2367⟩,⟨⟨Z266,Z3250,Z266,Z266⟩,⟨Z1230,Z3914,Z1230,Z1230⟩,Z1875,(R u49 Z2490 49)⟩,⟨⟨Z398,Z3341,Z398,Z398⟩,(R u89 Z1383 89),Z2029,(R u118 Z2762 118)⟩,⟨⟨Z769,Z3613,Z769,Z769⟩,Z1537,(R u105 Z2211 105),(R (R (R Z2866 u24 24) u40 40) u54 54)⟩⟩,⟨⟨⟨Z148,Z3134,Z148,Z148⟩,⟨(R Z1093 u81 81),Z3842,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1755,Z2391⟩,⟨⟨Z296,Z3272,Z296,Z296⟩,Z1247,(R Z1922 u97 97),(R u118 (R u113 Z2555 113) 118)⟩,⟨⟨Z555,Z3424,Z555,Z555⟩,(R u12 Z1413 12),Z2074,(R u118 Z2781 118)⟩,⟨⟨Z883,Z3651,Z883,Z883⟩,Z1561,(R u12 Z2241 12),Z2962⟩⟩,⟨⟨⟨Z179,(R Z3179 u54 54),Z179,Z179⟩,⟨(R u118 Z1131 118),Z3863,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1797,Z2416⟩,⟨⟨Z321,Z3297,Z321,Z321⟩,(R u25 Z1295 25),(R u118 Z1960 118),(R Z2626 u116 116)⟩,⟨⟨Z638,Z3508,Z638,Z638⟩,(R u25 Z1454 25),(R u41 Z2122 41),Z2802⟩,⟨⟨(R Z934 u81 81),Z3682,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1586,(R u41 Z2282 41),Z3005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3073,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z3760,Z989,Z989⟩,Z1634,Z2337⟩,⟨⟨(R u65 Z232 65),Z3223,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1184,Z3888,Z1184,Z1184⟩,Z1853,Z2464⟩,⟨⟨Z352,Z3321,Z352,Z352⟩,(R u25 Z1355 25),Z2017,(R u49 Z2700 49)⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z3557,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,Z1511,(R u41 Z2182 41),Z2832⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3104 u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1045,Z3801,Z1045,Z1045⟩,Z1724,(R u78 Z2371 78)⟩,⟨⟨Z277,Z3260,Z277,Z277⟩,Z1235,Z1885,(R u113 Z2507 113)⟩,⟨⟨(R Z404 u80 80),Z3386,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u12 Z1400 12),Z2061,(R u118 Z2769 118)⟩,⟨⟨(R Z774 u80 80),Z3617,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1541,Z2228,Z2875⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3146,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1101,Z3849,Z1101,Z1101⟩,(R Z1761 u97 97),Z2399⟩,⟨⟨Z304,Z3276,Z304,Z304⟩,(R u25 Z1257 25),Z1931,(R u49 Z2579 49)⟩,⟨⟨(R (R Z561 u73 73) u76 76),Z3467,(R (R Z561 u73 73) u76 76),(R (R Z561 u73 73) u76 76)⟩,Z1429,Z2079,(R u118 Z2785 118)⟩,⟨⟨Z897,Z3656,Z897,Z897⟩,Z1568,Z2255,(R Z2971 u57 57)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z3184 u54 54),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u118 Z1140 118),Z3869,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z1801,Z2423⟩,⟨⟨Z329,Z3301,Z329,Z329⟩,(R u89 Z1315 89),Z1972,Z2636⟩,⟨⟨(R u78 Z653 78),Z3515,(R u78 Z653 78),(R u78 Z653 78)⟩,Z1471,(R u105 Z2144 105),Z2807⟩,⟨⟨Z943,Z3697,Z943,Z943⟩,Z1593,(R u41 Z2295 41),Z3016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3032,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z957 u17 17),Z3706,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1598,(R u105 Z2309 105)⟩,⟨⟨Z194,(R u118 Z3198 118),Z194,Z194⟩,⟨Z1165,Z3875,Z1165,Z1165⟩,(R Z1817 u97 97),Z2428⟩,⟨⟨Z334,Z3306,Z334,Z334⟩,(R u89 Z1320 89),Z1997,Z2641⟩,⟨⟨(R u78 Z702 78),Z3528,(R u78 Z702 78),(R u78 Z702 78)⟩,(R u89 Z1484 89),(R u105 Z2149 105),Z2818⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3078,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1014 u24 24),Z3765,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1643,Z2357⟩,⟨⟨Z247,Z3233,Z247,Z247⟩,⟨Z1196,Z3903,Z1196,Z1196⟩,(R Z1867 u116 116),Z2473⟩,⟨⟨Z382,Z3327,Z382,Z382⟩,(R u89 Z1370 89),Z2022,(R u118 (R u113 Z2714 113) 118)⟩,⟨⟨Z761,Z3575,Z761,Z761⟩,(R Z1523 u14 14),(R u105 Z2197 105),Z2839⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3113,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1057,Z3826,Z1057,Z1057⟩,Z1732,Z2376⟩,⟨⟨Z286,Z3265,Z286,Z286⟩,Z1240,Z1899,(R u49 Z2525 49)⟩,⟨⟨(R u78 Z502 78),Z3397,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u12 Z1406 12),Z2066,(R u118 Z2774 118)⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z3639,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,(R u78 Z1546 78),Z2234,(R Z2891 u116 116)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3158,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1119 u24 24) u54 54),Z3856,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,Z1771,Z2405⟩,⟨⟨Z310,Z3282,Z310,Z310⟩,(R u89 Z1277 89),(R (R Z1948 u40 40) u54 54),Z2600⟩,⟨⟨(R u12 Z575 12),Z3495,(R u12 Z575 12),(R u12 Z575 12)⟩,(R Z1441 u76 76),(R u105 Z2101 105),Z2791⟩,⟨⟨(R Z907 u17 17),Z3670,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1576,Z2266,Z2990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3042,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z968,Z3738,Z968,Z968⟩,Z1605,(R u105 Z2319 105)⟩,⟨⟨(R u1 Z206 1),(R u118 Z3204 118),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1172 u24 24),Z3879,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1839 u40 40),(R u16 Z2439 16)⟩,⟨⟨Z341,Z3310,Z341,Z341⟩,(R u89 Z1324 89),(R Z2001 u40 40),Z2645⟩,⟨⟨(R u78 Z707 78),Z3534,(R u78 Z707 78),(R u78 Z707 78)⟩,(R u89 Z1491 89),(R u105 Z2153 105),Z2822⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3091,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1037 u116 116),Z3773,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1654,(R u78 Z2364 78)⟩,⟨⟨Z259,Z3237,Z259,Z259⟩,⟨Z1200,Z3909,Z1200,Z1200⟩,Z1871,(R Z2485 u80 80)⟩,⟨⟨Z391,Z3335,Z391,Z391⟩,(R u89 Z1380 89),Z2026,(R u113 Z2724 113)⟩,⟨⟨Z765,Z3603,Z765,Z765⟩,Z1530,(R u105 Z2207 105),(R (R (R Z2863 u24 24) u40 40) u54 54)⟩⟩,⟨⟨⟨Z141,(R Z3130 u57 57),Z141,Z141⟩,⟨Z1070,Z3830,Z1070,Z1070⟩,Z1750,Z2387⟩,⟨⟨(R u78 Z290 78),Z3269,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1244,Z1912,(R Z2548 u54 54)⟩,⟨⟨Z512,Z3418,Z512,Z512⟩,(R u12 Z1410 12),Z2071,(R u118 Z2778 118)⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z3645,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,Z1557,(R u12 Z2238 12),Z2959⟩⟩,⟨⟨⟨Z173,Z3170,Z173,Z173⟩,⟨Z1127,Z3860,Z1127,Z1127⟩,(R Z1789 u33 33),Z2413⟩,⟨⟨Z317,Z3293,Z317,Z317⟩,(R u25 Z1290 25),(R u118 Z1956 118),(R u113 Z2615 113)⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z3503,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,Z1447,Z2117,Z2796⟩,⟨⟨Z922,Z3677,Z922,Z922⟩,Z1583,Z2276,(R Z2997 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3051 u121 121),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z981,Z3756,Z981,Z981⟩,(R u16 Z1618 16),Z2329⟩,⟨⟨(R u65 Z225 65),Z3219,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1180,Z3884,Z1180,Z1180⟩,(R Z1844 u40 40),(R Z2456 u40 40)⟩,⟨⟨Z346,Z3318,Z346,Z346⟩,(R u25 Z1345 25),Z2013,Z2681⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3543,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,Z1502,(R u41 Z2172 41),Z2829⟩⟩,⟨⟨⟨Z113,Z3101,Z113,Z113⟩,⟨(R Z1041 u116 116),Z3780,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R Z1658 u80 80),(R u78 Z2368 78)⟩,⟨⟨(R Z268 u14 14),Z3257,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1231,Z3915,Z1231,Z1231⟩,Z1879,(R u49 Z2491 49)⟩,⟨⟨(R Z400 u80 80),Z3375,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1392,Z2057,(R u118 Z2763 118)⟩,⟨⟨(R Z771 u80 80),Z3614,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u78 Z1538 78),(R u105 Z2212 105),(R u118 Z2869 118)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3135,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1094 u81 81),Z3843,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1756,Z2392⟩,⟨⟨Z300,Z3273,Z300,Z300⟩,Z1249,(R Z1923 u97 97),(R u113 Z2557 113)⟩,⟨⟨Z556,Z3427,Z556,Z556⟩,(R u12 Z1414 12),Z2075,(R u118 Z2782 118)⟩,⟨⟨Z894,Z3652,Z894,Z894⟩,Z1562,(R u12 Z2242 12),Z2963⟩⟩,⟨⟨⟨Z180,(R Z3180 u54 54),Z180,Z180⟩,⟨(R u118 Z1136 118),Z3866,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z1798,Z2417⟩,⟨⟨Z322,Z3298,Z322,Z322⟩,(R u25 Z1296 25),(R u118 Z1964 118),Z2633⟩,⟨⟨(R u78 Z646 78),Z3509,(R u78 Z646 78),(R u78 Z646 78)⟩,(R u25 Z1458 25),(R u41 Z2123 41),Z2803⟩,⟨⟨Z936,Z3684,Z936,Z936⟩,Z1587,(R u41 Z2287 41),Z3006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3074,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z991,Z3761,Z991,Z991⟩,Z1636,Z2340⟩,⟨⟨(R u65 Z233 65),Z3227,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,Z3893,Z1187,Z1187⟩,Z1859,Z2466⟩,⟨⟨Z353,Z3323,Z353,Z353⟩,(R u25 Z1356 25),Z2018,(R Z2705 u54 54)⟩,⟨⟨Z724,Z3559,Z724,Z724⟩,Z1513,(R u41 Z2183 41),Z2833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3105,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1046,Z3803,Z1046,Z1046⟩,Z1725,Z2372⟩,⟨⟨(R u78 Z281 78),Z3261,(R u78 Z281 78),(R u78 Z281 78)⟩,Z1236,Z1886,(R u113 Z2511 113)⟩,⟨⟨(R Z405 u80 80),Z3392,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1401,Z2062,(R u118 Z2770 118)⟩,⟨⟨(R Z775 u80 80),Z3619,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u78 Z1542 78),(R u12 Z2230 12),Z2876⟩⟩,⟨⟨⟨Z153,Z3147,Z153,Z153⟩,⟨Z1103,Z3850,Z1103,Z1103⟩,(R Z1762 u97 97),Z2400⟩,⟨⟨Z305,Z3277,Z305,Z305⟩,(R u25 Z1261 25),Z1933,(R u49 Z2586 49)⟩,⟨⟨(R (R Z562 u73 73) u76 76),Z3488,(R (R Z562 u73 73) u76 76),(R (R Z562 u73 73) u76 76)⟩,Z1431,(R u41 Z2085 41),(R u118 Z2786 118)⟩,⟨⟨Z898,Z3660,Z898,Z898⟩,Z1569,Z2257,Z2983⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u118 Z3189 118),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1142,Z3871,Z1142,Z1142⟩,Z1808,Z2424⟩,⟨⟨Z330,Z3302,Z330,Z330⟩,(R u89 Z1316 89),Z1977,Z2637⟩,⟨⟨(R u78 Z654 78),Z3521,(R u78 Z654 78),(R u78 Z654 78)⟩,(R u89 Z1474 89),(R u105 Z2145 105),Z2813⟩,⟨⟨Z945,Z3699,Z945,Z945⟩,Z1594,Z2300,(R Z3023 u57 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688615 ok688615)
