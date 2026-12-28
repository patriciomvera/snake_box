import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s652023 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 32409245359) (lf 3589) (lf 3589)) (node (lf 7926987291) (lf 202083) (lf 7926987291) (lf 7926987291)) (lf 16543255) (lf 44629)) (node (node (lf 22722974341) (lf 66448093) (lf 22722974341) (lf 22722974341)) (lf 29972311695) (lf 8740173341) (lf 30255983305)) (node (node (lf 73231) (lf 220433) (lf 73231) (lf 73231)) (lf 23532490375) (lf 25954185889) (lf 12774579743)) (node (node (lf 9716666119236100) (lf 205107) (lf 9716666119236100) (lf 9716666119236100)) (lf 32123999911) (lf 29180138121) (lf 16936995753126))) (node (node (node (lf 43324037) (lf 125557) (lf 43324037) (lf 43324037)) (node (lf 29442784923) (lf 219505) (lf 29442784923) (lf 29442784923)) (lf 8739122713) (lf 56994501)) (node (node (lf 19667467) (lf 62065) (lf 19667467) (lf 19667467)) (lf 25946308241) (lf 25953662621) (lf 24950299)) (node (node (lf 23526186635) (lf 197915) (lf 23526186635) (lf 23526186635)) (lf 24876765833) (lf 13575162373) (lf 15353758981278)) (node (node (lf 7390114327) (lf 220481) (lf 7390114327) (lf 7390114327)) (lf 25950510737) (lf 31598681803) (lf 29152843))) (node (node (node (lf 37556871) (lf 15998955063) (lf 37556871) (lf 37556871)) (node (lf 9998691925764108) (lf 210303) (lf 9998691925764108) (lf 9998691925764108)) (lf 33468804761) (lf 22842903)) (node (node (lf 3896777227) (lf 13519336232763456) (lf 3896777227) (lf 3896777227)) (lf 6050564613) (lf 8879474759260316) (lf 12506143261)) (node (node (lf 7258857692533894) (lf 204069) (lf 7258857692533894) (lf 7258857692533894)) (lf 31587130027) (lf 15696548432516) (lf 15491735330976)) (node (node (lf 12528191090310) (lf 204107) (lf 12528191090310) (lf 12528191090310)) (lf 28213) (lf 11759152057324614) (lf 66446053))) (node (node (node (lf 9802355205) (lf 33484288184) (lf 9802355205) (lf 9802355205)) (node (lf 4167839247) (lf 114784) (lf 4167839247) (lf 4167839247)) (lf 16021019) (lf 16263720521)) (node (node (lf 27552717451) (lf 215971) (lf 27552717451) (lf 27552717451)) (lf 15692245061797) (lf 16539167) (lf 34016180949)) (node (node (lf 28093784713) (lf 208171) (lf 28093784713) (lf 28093784713)) (lf 49636013) (lf 31058660999) (lf 125669)) (node (node (lf 24870465173) (lf 205139) (lf 24870465173) (lf 24870465173)) (lf 49640117) (lf 30253883081) (lf 29679211)))) (node (node (node (node (lf 69253) (lf 32139746991) (lf 69253) (lf 69253)) (node (lf 12229294619) (lf 212325) (lf 12229294619) (lf 12229294619)) (lf 50164407) (lf 110293)) (node (node (lf 27017945737) (lf 63071) (lf 27017945737) (lf 27017945737)) (lf 7821947101064334) (lf 8740170285) (lf 33477208729)) (node (node (lf 4165213703) (lf 208149) (lf 4165213703) (lf 4165213703)) (lf 15829951401606) (lf 25952608929) (lf 24948255)) (node (node (lf 24333593221) (lf 210231) (lf 24333593221) (lf 24333593221)) (lf 6697148857535630) (lf 14871377054856) (lf 16267922985))) (node (node (node (lf 51714693) (lf 34022484693) (lf 51714693) (lf 51714693)) (node (lf 15005851399818) (lf 201079) (lf 15005851399818) (lf 15005851399818)) (lf 8739121689) (lf 64338645)) (node (node (lf 19682827) (lf 57921) (lf 19682827) (lf 19682827)) (lf 30241274521) (lf 34006726301) (lf 58046155)) (node (node (lf 27821153927) (lf 206107) (lf 27821153927) (lf 27821153927)) (lf 12668050425992) (lf 28642218693) (lf 30257560281)) (node (node (lf 11685080583) (lf 209221) (lf 11685080583) (lf 11685080583)) (lf 32392960681) (lf 105037) (lf 12745141264356394))) (node (node (node (lf 39657095) (lf 33485074103) (lf 39657095) (lf 39657095)) (node (lf 25408386709) (lf 201089) (lf 25408386709) (lf 25408386709)) (lf 24877814425) (lf 56995527)) (node (node (lf 3896777221) (lf 201607) (lf 3896777221) (lf 3896777221)) (lf 13566757381) (lf 8740695599) (lf 16801638989)) (node (node (lf 74257) (lf 204071) (lf 74257) (lf 74257)) (lf 88621) (lf 10622373383) (lf 54887)) (node (node (lf 14730437144198) (lf 212301) (lf 14730437144198) (lf 14730437144198)) (lf 93877) (lf 11759152057322510) (lf 66445997))) (node (node (node (lf 9804456457) (lf 13308230401307706) (lf 9804456457) (lf 9804456457)) (lf 10069194215795726) (lf 50166459) (lf 11967697433)) (node (node (lf 23257750149) (lf 210183) (lf 23257750149) (lf 23257750149)) (lf 85543) (lf 25954184863) (lf 34016180893)) (node (node (lf 7330465535302796) (lf 216365) (lf 7330465535302796) (lf 7330465535302796)) (lf 6626779844921484) (lf 102985) (lf 60132005)) (node (node (lf 29173822103) (lf 210263) (lf 29173822103) (lf 29173822103)) (lf 49638053) (lf 30253883025) (lf 15195754063)))) (node (node (node (node (lf 68101) (lf 16524812852398) (lf 68101) (lf 68101)) (node (lf 9928185474463242) (lf 209257) (lf 9928185474463242) (lf 9928185474463242)) (lf 50163351) (lf 109141)) (node (node (lf 7047339141565572) (lf 56895) (lf 7047339141565572) (lf 7047339141565572)) (lf 7824008685366414) (lf 16794286621) (lf 33477202585)) (node (node (lf 10615529999) (lf 205079) (lf 10615529999) (lf 10615529999)) (lf 14107824677) (lf 13288409751712) (lf 30257557199)) (node (node (lf 28635904661) (lf 217403) (lf 28635904661) (lf 28635904661)) (lf 8386960926002318) (lf 14382045771) (lf 16267921993))) (node (node (node (lf 6907426824589445) (lf 34021419701) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 8194897429) (lf 214393) (lf 8194897429) (lf 8194897429)) (lf 16257413673) (lf 64334485)) (node (node (lf 44898955) (lf 32830017) (lf 44898955) (lf 44898955)) (lf 25946305169) (lf 25953655453) (lf 58570395)) (node (node (lf 23529856651) (lf 215325) (lf 23529856651) (lf 23529856651)) (lf 14373640747) (lf 28641168005) (lf 30257554081)) (node (node (lf 21380804231) (lf 206151) (lf 21380804231) (lf 21380804231)) (lf 25950507665) (lf 22825220474892) (lf 120491))) (node (node (node (lf 6977933276680327) (lf 6777679273082794040) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 21650287245) (lf 80926) (lf 21650287245) (lf 21650287245)) (lf 33470902953) (lf 64863959)) (node (node (lf 10342375949) (lf 205711) (lf 10342375949) (lf 10342375949)) (lf 10280715588487684) (lf 17071663) (lf 6273380153014397004)) (node (node (lf 36511685644) (lf 213289) (lf 36511685644) (lf 36511685644)) (lf 20623907902500) (lf 13847268871) (lf 120551)) (node (node (lf 11951943189) (lf 210255) (lf 11951943189) (lf 11951943189)) (lf 92725) (lf 8389164252632262) (lf 66427565))) (node (node (node (lf 22720877191) (lf 33750103226) (lf 22720877191) (lf 22720877191)) (lf 21650814607) (lf 50165403) (lf 16265818649)) (node (node (lf 27555863173) (lf 210187) (lf 27555863173) (lf 27555863173)) (lf 7392742919) (lf 13150432353438) (lf 8881678085888156)) (node (node (lf 3898878469) (lf 213295) (lf 3898878469) (lf 3898878469)) (lf 10633247847109646) (lf 11546531175368712) (lf 29150759)) (node (node (lf 6484940155332744) (lf 205149) (lf 6484940155332744) (lf 6484940155332744)) (lf 64318117) (lf 32405562061) (lf 29152847)))) (node (node (node (node (lf 18106885) (lf 63299281) (lf 18106885) (lf 18106885)) (node (lf 25139951243) (lf 211313) (lf 25139951243) (lf 25139951243)) (lf 64843415) (lf 24422933)) (node (node (lf 7048439728771716) (lf 64121) (lf 7048439728771716) (lf 7048439728771716)) (lf 30241275549) (lf 16793229853) (lf 24951387)) (node (node (lf 10611334663) (lf 213273) (lf 10611334663) (lf 10611334663)) (lf 10421728490833928) (lf 11428729413) (lf 29987020447)) (node (node (lf 14592728181380) (lf 211265) (lf 14592728181380) (lf 14592728181380)) (lf 32392961709) (lf 14382044683) (lf 16270021161))) (node (node (node (lf 10235399) (lf 126583) (lf 10235399) (lf 10235399)) (node (lf 9996488740972556) (lf 201607) (lf 9996488740972556) (lf 9996488740972556)) (lf 25952611993) (lf 23375431)) (node (node (lf 53288587) (lf 31777377) (lf 53288587) (lf 53288587)) (lf 6766484524183696) (lf 34006723229) (lf 8811378331456666)) (node (node (lf 27824823943) (lf 217375) (lf 27824823943) (lf 27824823943)) (lf 10492234943190538) (lf 15696548434117) (lf 15491736383696)) (node (node (lf 28896996999) (lf 214345) (lf 28896996999) (lf 28896996999)) (lf 6767586187497616) (lf 53843653) (lf 63297229))) (node (node (node (lf 5509485063) (lf 33484826840) (lf 5509485063) (lf 5509485063)) (node (lf 7753502637241484) (lf 98368) (lf 7753502637241484) (lf 7753502637241484)) (lf 8738943295645848) (lf 64859799)) (node (node (lf 10346576397) (lf 209815) (lf 10346576397) (lf 10346576397)) (lf 24337795717) (lf 16545311) (lf 30257034909)) (node (node (lf 28097979023) (lf 220457) (lf 28097979023) (lf 28097979023)) (lf 20623907899404) (lf 31058662087) (lf 27576869)) (node (node (lf 9855475836790792) (lf 221519) (lf 9855475836790792) (lf 9855475836790792)) (lf 16017957) (lf 8389164252630158) (lf 17349581838508))) (node (node (node (lf 27022135943) (lf 13378667733366844) (lf 27022135943) (lf 27022135943)) (lf 29972313751) (lf 65894043) (lf 33479307991)) (node (node (lf 7189451020506244) (lf 213265) (lf 7189451020506244) (lf 7189451020506244)) (lf 10351222040580135) (lf 25954187961) (lf 25476687)) (node (node (lf 7121152517) (lf 220463) (lf 7121152517) (lf 7121152517)) (lf 23802498703) (lf 29178040005) (lf 62770855)) (node (node (lf 7612490269928584) (lf 220075) (lf 7612490269928584) (lf 7612490269928584)) (lf 16544311) (lf 32401363601) (lf 29150767))))) (node (node (node (node (node (lf 5637) (lf 32409243343) (lf 5637) (lf 5637)) (node (lf 12221954587) (lf 204131) (lf 12221954587) (lf 12221954587)) (lf 14437911) (lf 46677)) (node (node (lf 27017941637) (lf 66448061) (lf 27017941637) (lf 27017941637)) (lf 29980704407) (lf 8202770973) (lf 33479307989)) (node (node (lf 4165213707) (lf 198933) (lf 4165213707) (lf 4165213707)) (lf 31050257063) (lf 25954181793) (lf 24950303)) (node (node (lf 21112367749) (lf 207155) (lf 21112367749) (lf 21112367749)) (lf 25681546895) (lf 14871377054916) (lf 15194181193))) (node (node (node (lf 51712645) (lf 13096848483985460) (lf 51712645) (lf 51712645)) (node (lf 29442782859) (lf 221553) (lf 29442782859) (lf 29442782859)) (lf 7664849433) (lf 64336597)) (node (node (lf 11279883) (lf 62049) (lf 11279883) (lf 11279883)) (lf 30241275537) (lf 34007775931) (lf 23893531)) (node (node (lf 27821153931) (lf 199963) (lf 27821153931) (lf 27821153931)) (lf 12668050427044) (lf 11428727301) (lf 115297)) (node (node (lf 11685081623) (lf 222127) (lf 11685081623) (lf 11685081623)) (lf 32397157039) (lf 29448050315) (lf 29152811))) (node (node (node (lf 39654023) (lf 13167217497123894) (lf 39654023) (lf 39654023)) (node (lf 21650290325) (lf 211867) (lf 21650290325) (lf 21650290325)) (lf 25952610985) (lf 31239703)) (node (node (lf 6044260875) (lf 197891) (lf 6044260875) (lf 6044260875)) (lf 13567808037) (lf 97855) (lf 13043542605)) (node (node (lf 7259957204161670) (lf 207141) (lf 7259957204161670) (lf 7259957204161670)) (lf 25144678027) (lf 101959) (lf 15491466895520)) (node (node (lf 14727214345862) (lf 206155) (lf 14727214345862) (lf 14727214345862)) (lf 30261) (lf 11758050531118094) (lf 63294157))) (node (node (node (lf 9804452357) (lf 128635) (lf 9804452357) (lf 9804452357)) (node (lf 12758824471) (lf 122992) (lf 12758824471) (lf 12758824471)) (lf 16545307) (lf 11968221721)) (node (node (lf 23260895883) (lf 218023) (lf 23260895883) (lf 23260895883)) (lf 15691170269828) (lf 25954186927) (lf 30257031837)) (node (node (lf 28097979017) (lf 211245) (lf 28097979017) (lf 28097979017)) (lf 46488205) (lf 31060758151) (lf 117445)) (node (node (lf 29165432469) (lf 206163) (lf 29165432469) (lf 29165432469)) (lf 48589477) (lf 32401366729) (lf 15195756111)))) (node (node (node (node (lf 71301) (lf 32138698415) (lf 71301) (lf 71301)) (node (lf 7926986251) (lf 221541) (lf 7926986251) (lf 7926986251)) (lf 48590487) (lf 112341)) (node (node (lf 27022140041) (lf 61039) (lf 27022140041) (lf 27022140041)) (lf 7824008820896918) (lf 8740170269) (lf 33479307977)) (node (node (lf 10607664647) (lf 197911) (lf 10607664647) (lf 10607664647)) (lf 15829952974470) (lf 6803665794982048) (lf 24944159)) (node (node (lf 28628560517) (lf 214327) (lf 28628560517) (lf 28628560517)) (lf 8386960926004390) (lf 14871377053832) (lf 14119899689))) (node (node (node (lf 43330181) (lf 34022484661) (lf 43330181) (lf 43330181)) (node (lf 15005851924106) (lf 203659) (lf 15005851924106) (lf 15005851924106)) (lf 7664325145) (lf 58043029)) (node (node (lf 4794436536768141323) (lf 49729) (lf 4794436536768141323) (lf 4794436536768141323)) (lf 25946307217) (lf 25953659565) (lf 58046107)) (node (node (lf 23529857679) (lf 208155) (lf 23529857679) (lf 23529857679)) (lf 87595) (lf 30789702341) (lf 30257560273)) (node (node (lf 11691376151) (lf 201031) (lf 11691376151) (lf 11691376151)) (lf 25950509713) (lf 12502472261) (lf 122603))) (node (node (node (lf 43851399) (lf 33212181686) (lf 43851399) (lf 43851399)) (node (lf 29703354005) (lf 73744) (lf 29703354005) (lf 29703354005)) (lf 33468803753) (lf 64860887)) (node (node (lf 6044260869) (lf 201987) (lf 6044260869) (lf 6044260869)) (lf 13567805957) (lf 8740695583) (lf 12504570397)) (node (node (lf 18693983049736) (lf 207143) (lf 18693983049736) (lf 18693983049736)) (lf 8199099941) (lf 13843598855) (lf 47540915300)) (node (node (lf 78361) (lf 216397) (lf 78361) (lf 78361)) (lf 95925) (lf 32136601287) (lf 63281837))) (node (node (node (lf 9808650761) (lf 34023003835) (lf 9808650761) (lf 9808650761)) (lf 10069198377858070) (lf 49641131) (lf 16263719449)) (node (node (lf 27552717445) (lf 211867) (lf 27552717445) (lf 27552717445)) (lf 7394316839) (lf 25954180767) (lf 34015128221)) (node (node (lf 7330465535302792) (lf 219437) (lf 7330465535302792) (lf 7330465535302792)) (lf 89647) (lf 14116229703) (lf 118375)) (node (node (lf 24872563337) (lf 217431) (lf 24872563337) (lf 24872563337)) (lf 49638037) (lf 32401366673) (lf 29679183)))) (node (node (node (node (lf 3412485) (lf 16455422287022) (lf 3412485) (lf 3412485)) (node (lf 21381854859) (lf 210283) (lf 21381854859) (lf 21381854859)) (lf 64847543) (lf 23374405)) (node (node (lf 7048438653193348) (lf 48703) (lf 7048438653193348) (lf 7048438653193348)) (lf 21650815641) (lf 8201198109) (lf 7896240252620952)) (node (node (lf 6316367371) (lf 206103) (lf 6316367371) (lf 6316367371)) (lf 10418427941898248) (lf 13288408703136) (lf 30257557151)) (node (node (lf 12390483700356) (lf 198973) (lf 12390483700356) (lf 12390483700356)) (lf 8386960790473870) (lf 10623424011) (lf 16267921961))) (node (node (node (lf 69127) (lf 17350658476212) (lf 69127) (lf 69127)) (node (lf 12489864725) (lf 215971) (lf 12489864725) (lf 12489864725)) (lf 16257413657) (lf 8600134121523348)) (node (node (lf 53287563) (lf 32825953) (lf 53287563) (lf 53287563)) (lf 30241272465) (lf 34007775917) (lf 65910475)) (node (node (lf 27824823947) (lf 217373) (lf 27824823947) (lf 27824823947)) (lf 7930664459) (lf 30788651653) (lf 30257033937)) (node (node (lf 24603603607) (lf 209223) (lf 24603603607) (lf 24603603607)) (lf 32397157033) (lf 22827234530316) (lf 62772939))) (node (node (node (lf 70153) (lf 33485089497) (lf 70153) (lf 70153)) (node (lf 6625678181607564) (lf 86056) (lf 6625678181607564) (lf 6625678181607564)) (lf 33470902937) (lf 58568343)) (node (node (lf 10346570253) (lf 206083) (lf 10346570253) (lf 10346570253)) (lf 24338846373) (lf 17071647) (lf 6273380153014396956)) (node (node (lf 36511685640) (lf 214313) (lf 36511685640) (lf 36511685640)) (lf 20621893847052) (lf 11477126249221638) (lf 61459684)) (node (node (lf 7656975881) (lf 213327) (lf 7656975881) (lf 7656975881)) (lf 16020021) (lf 7825252091006094) (lf 17349581850828))) (node (node (node (lf 27015844487) (lf 129661) (lf 27015844487) (lf 27015844487)) (lf 25677872783) (lf 65896123) (lf 16263713305)) (node (node (lf 27560065677) (lf 212235) (lf 27560065677) (lf 27560065677)) (lf 7394315783) (lf 98881) (lf 114271)) (node (node (lf 7121154581) (lf 215343) (lf 7121154581) (lf 7121154581)) (lf 10633247847107598) (lf 11547630686996488) (lf 27037223)) (node (node (lf 7610840062175368) (lf 207763) (lf 7610840062175368) (lf 7610840062175368)) (lf 64318101) (lf 30253882001) (lf 29152815)))) (node (node (node (node (lf 4686138626356023301) (lf 63299249) (lf 4686138626356023301) (lf 4686138626356023301)) (node (lf 29442783899) (lf 213361) (lf 29442783899) (lf 29442783899)) (lf 8668436978551958) (lf 22317589)) (node (node (lf 71179) (lf 64113) (lf 71179) (lf 71179)) (lf 21650813585) (lf 5696917197384345644) (lf 24426059)) (node (node (lf 10615528967) (lf 214297) (lf 10615528967) (lf 10615528967)) (lf 24874667657) (lf 13576213061) (lf 15423150599374)) (node (node (lf 14592729229956) (lf 213313) (lf 14592729229956) (lf 14592729229956)) (lf 25950510761) (lf 11618139153929738) (lf 15194165801))) (node (node (node (lf 18624007) (lf 31780439) (lf 18624007) (lf 18624007)) (node (lf 9998687764228108) (lf 212349) (lf 9998687764228108) (lf 9998687764228108)) (lf 33470902967) (lf 23375383)) (node (node (lf 44906123) (lf 31777345) (lf 44906123) (lf 44906123)) (lf 7892384431026320) (lf 34006719133) (lf 113245)) (node (node (lf 27829018247) (lf 220447) (lf 27829018247) (lf 27829018247)) (lf 10492234943714826) (lf 14595962014340) (lf 7931769028452512)) (node (node (lf 28904862359) (lf 216393) (lf 28904862359) (lf 28904862359)) (lf 8456436047761552) (lf 54893197) (lf 63297197))) (node (node (node (lf 9808646663) (lf 33484826808) (lf 9808646663) (lf 9808646663)) (node (lf 7753502233798796) (lf 102472) (lf 7753502233798796) (lf 7753502233798796)) (lf 8738461856125080) (lf 8670640305179798)) (node (node (lf 4830535840238408708) (lf 212229) (lf 4830535840238408708) (lf 4830535840238408708)) (lf 30783394469) (lf 8470158879) (lf 29719632541)) (node (node (lf 28089588361) (lf 203051) (lf 28089588361) (lf 28089588361)) (lf 46488235) (lf 27835862663) (lf 30722597)) (node (node (lf 9857674860046344) (lf 197971) (lf 9857674860046344) (lf 9857674860046344)) (lf 16017941) (lf 8389164117101710) (lf 17348774959276))) (node (node (node (lf 20573393541) (lf 66451189) (lf 20573393541) (lf 20573393541)) (lf 29972313743) (lf 8809175004828826) (lf 30255984281)) (node (node (lf 7189452631906954) (lf 215313) (lf 7189452631906954) (lf 7189452631906954)) (lf 10351222039006726) (lf 25954187953) (lf 13044063775)) (node (node (lf 11416119813) (lf 197939) (lf 11416119813) (lf 11416119813)) (lf 32124526247) (lf 27030030985) (lf 64868039)) (node (node (lf 7612490269927560) (lf 221537) (lf 7612490269927560) (lf 7612490269927560)) (lf 14970407) (lf 32405562001) (lf 14925209135))))) (node (node (node (node (node (lf 5639) (lf 32409243311) (lf 5639) (lf 5639)) (node (lf 7926461963) (lf 207203) (lf 7926461963) (lf 7926461963)) (lf 31223319) (lf 46679)) (node (node (lf 27022135941) (lf 66435773) (lf 27022135941) (lf 27022135941)) (lf 29980704399) (lf 16793237037) (lf 30255983257)) (node (node (lf 6312697355) (lf 205077) (lf 6312697355) (lf 6312697355)) (lf 31052354215) (lf 25953661601) (lf 24948303)) (node (node (lf 24334643861) (lf 208179) (lf 24334643861) (lf 24334643861)) (lf 32128196263) (lf 14320680929416) (lf 15194181161))) (node (node (node (lf 39131781) (lf 13097123361892404) (lf 39131781) (lf 39131781)) (node (lf 12803070047882) (lf 199029) (lf 12803070047882) (lf 12803070047882)) (lf 16255315497) (lf 56994453)) (node (node (lf 11286027) (lf 62017) (lf 11286027) (lf 11286027)) (lf 30249665183) (lf 25416260253) (lf 32290331)) (node (node (lf 21378702983) (lf 203035) (lf 21378702983) (lf 21378702983)) (lf 12117354301576) (lf 13576210949) (lf 25475673)) (node (node (lf 7388540423) (lf 198981) (lf 7388540423) (lf 7388540423)) (lf 32392961681) (lf 16108059989642) (lf 32298539))) (node (node (node (lf 43848327) (lf 33485082327) (lf 43848327) (lf 43848327)) (node (lf 21650290317) (lf 217471) (lf 21650290317) (lf 21650290317)) (lf 25952610969) (lf 6165082517614136342)) (node (node (lf 10339228171) (lf 199555) (lf 10339228171) (lf 10339228171)) (lf 7124306437) (lf 8740697647) (lf 16802691661)) (node (node (lf 7259959083474570) (lf 208165) (lf 7259959083474570) (lf 7259959083474570)) (lf 16103756617354) (lf 11697689159) (lf 52837)) (node (node (lf 14730437144727) (lf 209227) (lf 14730437144727) (lf 14730437144727)) (lf 30263) (lf 11759150042745870) (lf 63294125))) (node (node (node (lf 9808646661) (lf 32298555) (lf 9808646661) (lf 9808646661)) (node (lf 12767215131) (lf 127096) (lf 12767215131) (lf 12767215131)) (lf 15488539) (lf 16263720473)) (node (node (lf 27555863179) (lf 220075) (lf 27555863179) (lf 27555863179)) (lf 15692244011652) (lf 25954186911) (lf 34016180941)) (node (node (lf 6203464102779016) (lf 212269) (lf 6203464102779016) (lf 6203464102779016)) (lf 49633957) (lf 15834254773894) (lf 117413)) (node (node (lf 24870465161) (lf 209235) (lf 24870465161) (lf 24870465161)) (lf 48589461) (lf 28105872017) (lf 15195756079)))) (node (node (node (node (lf 71303) (lf 16524813913294) (lf 71303) (lf 71303)) (node (lf 12221953547) (lf 201065) (lf 12221953547) (lf 12221953547)) (lf 64844471) (lf 112343)) (node (node (lf 27022144137) (lf 61023) (lf 27022144137) (lf 27022144137)) (lf 7824008820896910) (lf 8740166173) (lf 30255977113)) (node (node (lf 6316368399) (lf 200983) (lf 6316368399) (lf 6316368399)) (lf 86569) (lf 13288409755824) (lf 30257559247)) (node (node (lf 28635902613) (lf 217399) (lf 28635902613) (lf 28635902613)) (lf 8385998717799566) (lf 104011) (lf 15194180169))) (node (node (node (lf 51718789) (lf 33484557013) (lf 51718789) (lf 51718789)) (node (lf 80413) (lf 205175) (lf 80413) (lf 80413)) (lf 16255314457) (lf 64334533)) (node (node (lf 37558923) (lf 32830065) (lf 37558923) (lf 37558923)) (lf 30241274513) (lf 25953659549) (lf 58570443)) (node (node (lf 27824824975) (lf 211229) (lf 27824824975) (lf 27824824975)) (lf 7931189803) (lf 27567426181) (lf 30257558225)) (node (node (lf 9787172569755142) (lf 202055) (lf 9787172569755142) (lf 9787172569755142)) (lf 32397157037) (lf 22827234530372) (lf 128747))) (node (node (node (lf 52240007) (lf 127609) (lf 52240007) (lf 52240007)) (node (lf 25408386701) (lf 77848) (lf 25408386701) (lf 25408386701)) (lf 33468803737) (lf 56995479)) (node (node (lf 10339228165) (lf 203659) (lf 10339228165) (lf 10339228165)) (lf 13569903109) (lf 17071671) (lf 16801638941)) (node (node (lf 18693983049736) (lf 208167) (lf 18693983049736) (lf 18693983049736)) (lf 8199099917) (lf 11697688071) (lf 118501)) (node (node (lf 3361483273) (lf 218445) (lf 3361483273) (lf 3361483273)) (lf 95927) (lf 32132402831) (lf 66439885))) (node (node (node (lf 9808654857) (lf 34022995643) (lf 9808654857) (lf 9808654857)) (lf 10069198377858062) (lf 49641115) (lf 16265818697)) (node (node (lf 23260897933) (lf 214279) (lf 23260897933) (lf 23260897933)) (lf 6319001095) (lf 25684696735) (lf 34015124125)) (node (node (lf 7330465535301768) (lf 220461) (lf 7330465535301768) (lf 7330465535301768)) (lf 14914706983) (lf 14116229701) (lf 27577927)) (node (node (lf 29167530633) (lf 206169) (lf 29167530633) (lf 29167530633)) (lf 64322229) (lf 30253882057) (lf 29679151)))) (node (node (node (node (lf 9710085) (lf 123505) (lf 9710085) (lf 9710085)) (node (lf 25140476571) (lf 212331) (lf 25140476571) (lf 25140476571)) (lf 48058007) (lf 23374357)) (node (node (lf 7048439726935172) (lf 31252063) (lf 7048439726935172) (lf 7048439726935172)) (lf 21650815633) (lf 16793233965) (lf 8740665182752920)) (node (node (lf 10611334667) (lf 208151) (lf 10611334667) (lf 10611334667)) (lf 10421726476781576) (lf 13288140267680) (lf 30257553055)) (node (node (lf 14589506955908) (lf 203069) (lf 14589506955908) (lf 14589506955908)) (lf 23802501801) (lf 12234036747) (lf 14119375401))) (node (node (node (lf 6033927) (lf 17075373451444) (lf 6033927) (lf 6033927)) (node (lf 12498254363) (lf 199555) (lf 12498254363) (lf 12498254363)) (lf 16255308313) (lf 110167)) (node (node (lf 40705675) (lf 32825921) (lf 40705675) (lf 40705675)) (lf 30249665177) (lf 34007775901) (lf 57513627)) (node (node (lf 27829018251) (lf 210207) (lf 27829018251) (lf 27829018251)) (lf 7931188747) (lf 30791801541) (lf 30257029793)) (node (node (lf 28898570903) (lf 211273) (lf 28898570903) (lf 28898570903)) (lf 32392958609) (lf 11687544079550476) (lf 61707947))) (node (node (node (lf 3359904263) (lf 33485089465) (lf 3359904263) (lf 3359904263)) (node (lf 7751578088450188) (lf 88108) (lf 7751578088450188) (lf 7751578088450188)) (lf 33468797593) (lf 64859847)) (node (node (lf 6047406597) (lf 207763) (lf 6047406597) (lf 6047406597)) (lf 23264053893) (lf 8471207455) (lf 30257034957)) (node (node (lf 36511684616) (lf 216361) (lf 36511684616) (lf 36511684616)) (lf 20623907902476) (lf 11477126250794502) (lf 117349)) (node (node (lf 11960332823) (lf 216399) (lf 11960332823) (lf 11960332823)) (lf 14969381) (lf 8388202044427406) (lf 17349581850796))) (node (node (node (lf 22722974343) (lf 32815677) (lf 22722974343) (lf 22722974343)) (lf 29980705439) (lf 49108635) (lf 6201181820950194248)) (node (node (lf 6062451602035844) (lf 198925) (lf 6062451602035844) (lf 6062451602035844)) (lf 13836766727) (lf 17070649) (lf 25476699)) (node (node (lf 11416121877) (lf 216367) (lf 11416121877) (lf 11416121877)) (lf 23802500775) (lf 11547632701049864) (lf 64872167)) (node (node (lf 7612490269928596) (lf 213345) (lf 7612490269928596) (lf 7612490269928596)) (lf 8597930794895508) (lf 32405562057) (lf 14926257711)))) (node (node (node (node (lf 37032581) (lf 63283889) (lf 37032581) (lf 37032581)) (node (lf 25140475531) (lf 215409) (lf 25140475531) (lf 25140475531)) (lf 94777) (lf 6128983214411515924)) (node (node (lf 3938827) (lf 64097) (lf 3938827) (lf 3938827)) (lf 25946308249) (lf 5696917197384345628) (lf 24426011)) (node (node (lf 10615537167) (lf 217369) (lf 10615537167) (lf 10615537167)) (lf 23800924809) (lf 10353936901) (lf 15423150595230)) (node (node (lf 77335) (lf 215361) (lf 77335) (lf 77335)) (lf 23802499729) (lf 29448051403) (lf 16267907625))) (node (node (node (lf 18632199) (lf 31780407) (lf 18632199) (lf 18632199)) (node (lf 9998691925767180) (lf 213919) (lf 9998691925767180) (lf 9998691925767180)) (lf 24878338713) (lf 24948295)) (node (node (lf 53294731) (lf 31769153) (lf 53294731) (lf 53294731)) (lf 84517) (lf 6768412433930396) (lf 13043545677)) (node (node (lf 27829026447) (lf 198949) (lf 27829026447) (lf 27829026447)) (lf 25144679083) (lf 15695473642116) (lf 15491736383648)) (node (node (lf 24603602567) (lf 221513) (lf 24603602567) (lf 24603602567)) (lf 8457467243092112) (lf 7754883078391948) (lf 66442957))) (node (node (node (lf 3359904261) (lf 17144231342264) (lf 3359904261) (lf 3359904261)) (node (lf 7753502637238412) (lf 104524) (lf 7753502637238412) (lf 7753502637238412)) (lf 95803) (lf 111193)) (node (node (lf 21110266507) (lf 213919) (lf 21110266507) (lf 21110266507)) (lf 30780246661) (lf 16543279) (lf 34015131293)) (node (node (lf 28097979021) (lf 204075) (lf 28097979021) (lf 28097979021)) (lf 45438629) (lf 31060759239) (lf 26511909)) (node (node (lf 9857679021583368) (lf 200019) (lf 9857679021583368) (lf 9857679021583368)) (lf 13912597) (lf 30253883085) (lf 17349580265644))) (node (node (node (lf 22720877189) (lf 66451165) (lf 22720877189) (lf 22720877189)) (lf 29980704411) (lf 96829) (lf 33477209801)) (node (node (lf 7189452631118980) (lf 216337) (lf 7189452631118980) (lf 7189452631118980)) (lf 10351222040579590) (lf 25954187937) (lf 25476639)) (node (node (lf 11422411269) (lf 199987) (lf 11422411269) (lf 11422411269)) (lf 25682075279) (lf 29180138183) (lf 64868007)) (node (node (lf 79387) (lf 197987) (lf 79387) (lf 79387)) (lf 14970391) (lf 7895689420968080) (lf 29138479))))) (node (node (node (node (node (lf 34630798340) (lf 32409231023) (lf 34630798340) (lf 34630798340)) (node (lf 12221429259) (lf 209251) (lf 12221429259) (lf 12221429259)) (lf 5588619561984085014) (lf 45389229140)) (node (node (lf 22722978441) (lf 17419646122172) (lf 22722978441) (lf 22722978441)) (lf 6696047194221710) (lf 16793237021) (lf 33477208777)) (node (node (lf 10607664651) (lf 206101) (lf 10607664651) (lf 10607664651)) (lf 31050256007) (lf 25953657505) (lf 12773531167)) (node (node (lf 28629611157) (lf 214325) (lf 28629611157) (lf 28629611157)) (lf 32123997839) (lf 14870436743304) (lf 16267923017))) (node (node (node (lf 43326085) (lf 34022484709) (lf 43326085) (lf 43326085)) (node (lf 15002093303434) (lf 205173) (lf 15002093303434) (lf 15002093303434)) (lf 8739121705) (lf 58043077)) (node (node (lf 19674635) (lf 57953) (lf 19674635) (lf 19674635)) (lf 25946307225) (lf 34006726317) (lf 58571483)) (node (node (lf 23526186631) (lf 205083) (lf 23526186631) (lf 23526186631)) (lf 12668050427016) (lf 11406619797654020) (lf 24202299619416)) (node (node (lf 7390113287) (lf 206149) (lf 7390113287) (lf 7390113287)) (lf 25950509737) (lf 16109670602378) (lf 28087851))) (node (node (node (lf 52236935) (lf 33485082295) (lf 52236935) (lf 52236935)) (node (lf 21112892045) (lf 219519) (lf 21112892045) (lf 21112892045)) (lf 33470902965) (lf 58569431)) (node (node (lf 6047406603) (lf 199939) (lf 6047406603) (lf 6047406603)) (lf 13569905189) (lf 17071675) (lf 13043538461)) (node (node (lf 7259959083209862) (lf 200999) (lf 7259959083209862) (lf 7259959083209862)) (lf 16105367230090) (lf 13845172807) (lf 54885)) (node (node (lf 14730435571334) (lf 211277) (lf 14730435571334) (lf 14730435571334)) (lf 41085856820) (lf 11759152057324558) (lf 66446029))) (node (node (node (lf 5509489161) (lf 32290363) (lf 5509489161) (lf 5509489161)) (node (lf 10066995192540174) (lf 129148) (lf 10066995192540174) (lf 10066995192540174)) (lf 5660817894048289818) (lf 13042493977)) (node (node (lf 21110266501) (lf 222127) (lf 21110266501) (lf 21110266501)) (lf 15692245060228) (lf 25954184879) (lf 30257027741)) (node (node (lf 7329364009621640) (lf 215341) (lf 7329364009621640) (lf 7329364009621640)) (lf 45435533) (lf 15834256346758) (lf 64342693)) (node (node (lf 29165432457) (lf 217429) (lf 29165432457) (lf 29165432457)) (lf 64320181) (lf 32405562063) (lf 29679207)))) (node (node (node (node (lf 36244612) (lf 16524813900974) (lf 36244612) (lf 36244612)) (node (lf 9928185473938954) (lf 204137) (lf 9928185473938954) (lf 9928185473938954)) (lf 50163367) (lf 57257172)) (node (node (lf 5921439234722948) (lf 56927) (lf 5921439234722948) (lf 5921439234722948)) (lf 7824008820894862) (lf 16794286637) (lf 33479307929)) (node (node (lf 10611335695) (lf 202007) (lf 10611335695) (lf 10611335695)) (lf 14103629349) (lf 13288409755808) (lf 30257559199)) (node (node (lf 28629609093) (lf 212283) (lf 28629609093) (lf 28629609093)) (lf 8386960926004366) (lf 12234562123) (lf 15194180137))) (node (node (node (lf 51726981) (lf 33484548789) (lf 51726981) (lf 51726981)) (node (lf 3899402765) (lf 207223) (lf 3899402765) (lf 3899402765)) (lf 8739115545) (lf 55937685)) (node (node (lf 40704651) (lf 32830049) (lf 40704651) (lf 40704651)) (lf 30249665181) (lf 34007775925) (lf 65912539)) (node (node (lf 27829019279) (lf 212253) (lf 27829019279) (lf 27829019279)) (lf 6320051723) (lf 30791799493) (lf 30257558177)) (node (node (lf 9787172571328006) (lf 204103) (lf 9787172571328006) (lf 9787172571328006)) (lf 32392960657) (lf 11687544079550476) (lf 120523))) (node (node (node (lf 43855495) (lf 16271594073) (lf 43855495) (lf 43855495)) (node (lf 29711743643) (lf 79900) (lf 29711743643) (lf 29711743643)) (lf 25952604825) (lf 58568391)) (node (node (lf 6047408653) (lf 204035) (lf 6047408653) (lf 6047408653)) (lf 10280715587439108) (lf 8740691487) (lf 16801634845)) (node (node (lf 18693983049736) (lf 211241) (lf 18693983049736) (lf 18693983049736)) (lf 10559440846080012) (lf 13845171719) (lf 120549)) (node (node (lf 7656975893) (lf 221517) (lf 7656975893) (lf 7656975893)) (lf 48852148) (lf 32136601231) (lf 66439853))) (node (node (node (lf 20573393543) (lf 33888785626) (lf 20573393543) (lf 20573393543)) (lf 10069198377856014) (lf 50165419) (lf 13042487833)) (node (node (lf 27555865229) (lf 216327) (lf 27555865229) (lf 27555865229)) (lf 13836767783) (lf 25683648159) (lf 7896515667400860)) (node (node (lf 76309) (lf 210223) (lf 76309) (lf 76309)) (lf 10629947297647630) (lf 11547632701049924) (lf 27577895)) (node (node (lf 29173822089) (lf 203101) (lf 29173822089) (lf 29173822089)) (lf 47532693) (lf 28105347729) (lf 15195741743)))) (node (node (node (node (lf 18098693) (lf 49421802600) (lf 18098693) (lf 18098693)) (node (lf 29435443867) (lf 205711) (lf 29435443867) (lf 29435443867)) (lf 64843431) (lf 24422981)) (node (node (lf 7048439728771718) (lf 13448829780671550) (lf 7048439728771718) (lf 7048439728771718)) (lf 25946308253) (lf 16793233949) (lf 112219)) (node (node (lf 6316367367) (lf 211225) (lf 6316367367) (lf 6316367367)) (lf 10421728490834952) (lf 100933) (lf 29988069023)) (node (node (lf 14592729231509) (lf 209815) (lf 14592729231509) (lf 14592729231509)) (lf 25950510765) (lf 14381520395) (lf 16270021193))) (node (node (node (lf 18616839) (lf 17350251358388) (lf 18616839) (lf 18616839)) (node (lf 12498254357) (lf 200059) (lf 12498254357) (lf 12498254357)) (lf 25952612009) (lf 24949335)) (node (node (lf 44899979) (lf 32817729) (lf 44899979) (lf 44899979)) (lf 30249665169) (lf 25414687389) (lf 65910427)) (node (node (lf 23529856647) (lf 215327) (lf 23529856647) (lf 23529856647)) (lf 14373639691) (lf 28642216581) (lf 30255981217)) (node (node (lf 24602029703) (lf 213321) (lf 24602029703) (lf 24602029703)) (lf 32397157009) (lf 22827234527244) (lf 66446059))) (node (node (node (lf 9802355207) (lf 33484550841) (lf 9802355207) (lf 9802355207)) (node (lf 7753502637241492) (lf 89134) (lf 7753502637241492) (lf 7753502637241492)) (lf 6768137019150488) (lf 56462999)) (node (node (lf 10346568197) (lf 208131) (lf 10346568197) (lf 10346568197)) (lf 30781297317) (lf 16545327) (lf 34016180955)) (node (node (lf 23798817423) (lf 219433) (lf 23798817423) (lf 23798817423)) (lf 10559440846080012) (lf 28911178439) (lf 27576901)) (node (node (lf 11960332821) (lf 218447) (lf 11960332821) (lf 11960332821)) (lf 14969365) (lf 8389164252632206) (lf 16524141238444))) (node (node (node (lf 27017941639) (lf 16807934525) (lf 27017941639) (lf 27017941639)) (lf 21381328527) (lf 65894059) (lf 30255984329)) (node (node (lf 7188351508878468) (lf 211217) (lf 7188351508878468) (lf 7188351508878468)) (lf 13838863879) (lf 21998972991544) (lf 13044067871)) (node (node (lf 11415071237) (lf 219439) (lf 11415071237) (lf 11415071237)) (lf 23802500751) (lf 11547632701048840) (lf 62770887)) (node (node (lf 7612489329617032) (lf 217441) (lf 7612489329617032) (lf 7612489329617032)) (lf 93751) (lf 30253879953) (lf 29150799)))) (node (node (node (node (lf 39129733) (lf 32408969392) (lf 39129733) (lf 39129733)) (node (lf 29435442827) (lf 218023) (lf 29435442827) (lf 29435442827)) (lf 8739122729) (lf 58045141)) (node (node (lf 11278859) (lf 64065) (lf 11278859) (lf 11278859)) (lf 30241275545) (lf 25953662637) (lf 24950347)) (node (node (lf 21378702987) (lf 220441) (lf 21378702987) (lf 21378702987)) (lf 24874666633) (lf 11427678725) (lf 15423149546654)) (node (node (lf 4167314951) (lf 217409) (lf 4167314951) (lf 4167314951)) (lf 32392961705) (lf 27836913291) (lf 6489413298765219880))) (node (node (node (lf 4722237929827078151) (lf 31239735) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 5119330265992800268) (lf 217469) (lf 5119330265992800268) (lf 5119330265992800268)) (lf 33468804777) (lf 24948247)) (node (node (lf 72205) (lf 29672001) (lf 72205) (lf 72205)) (lf 7125357093) (lf 8879681321920668) (lf 16801642061)) (node (node (lf 6132957785691270) (lf 202021) (lf 6132957785691270) (lf 6132957785691270)) (lf 23533541003) (lf 15696547383940) (lf 15491736379552)) (node (node (lf 28904865431) (lf 203083) (lf 28904865431) (lf 28904865431)) (lf 8457467242565776) (lf 106063) (lf 66442925))) (node (node (node (lf 5507387909) (lf 33484812472) (lf 5507387909) (lf 5507387909)) (node (lf 81439) (lf 105550) (lf 81439) (lf 81439)) (lf 16021035) (lf 13042495001)) (node (node (lf 23257750155) (lf 214277) (lf 23257750155) (lf 23257750155)) (lf 30783392389) (lf 16543263) (lf 30257031885)) (node (node (lf 23798817417) (lf 207147) (lf 23798817417) (lf 23798817417)) (lf 49633963) (lf 31060762311) (lf 12533621908080676)) (node (node (lf 9857679021582344) (lf 202067) (lf 9857679021582344) (lf 9857679021582344)) (lf 5552520258781464596) (lf 28105874065) (lf 122479))) (node (node (node (lf 27015844485) (lf 66451133) (lf 27015844485) (lf 27015844485)) (lf 25677344399) (lf 8740173357) (lf 33477209753)) (node (node (lf 7189452631906948) (lf 218385) (lf 7189452631906948) (lf 7189452631906948)) (lf 24607806119) (lf 25954185905) (lf 24950351)) (node (node (lf 9716666118187524) (lf 202035) (lf 9716666118187524) (lf 9716666118187524)) (lf 32124526223) (lf 29178039945) (lf 60657319)) (node (node (lf 4168365579) (lf 200035) (lf 4168365579) (lf 4168365579)) (lf 16543271) (lf 8458639374389392) (lf 32409245391))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47591ba4e893922e48b8e2db96ff2a48a8a5bdcb1e2c995595b8c9d228943e315296e255c83e23a18e7e3428e1e30743e315283e222288721e78946272903a28856f32a185d23c043e32f38bea5b8854a5ba96f23428e5a30783e20d9879e25796f50f8d6ea5bf83e25c087d65bd57031e789d22898516147874610b843e0cd80120a156ff5ba96f6257879e2748a26145851e1d1843e5bec0820a156f740e8a295bcc54a5ba957239e8e1e30796f25bb83f15bcd6ea0d985061e7895e28756ef0fa803e0c3831a049801a02096e55bac9462728a1d5b9c4521e789d214356e31528c123068cf6389836a39e8e823748bea2f396e20fc83ea00f81260cd801a020879611485115b8c88a21c879e25189ca2888516147874610e828600480820cd83e5041c2d20b6823e57540ef03b8106007520f46a920d5b7caaa003935651c918d5aac0d60a9530b4c28c0e46c93c9571d3021e34f8f5aa94ba3e395c55b6c2162a482a62b8960b5ab91f553fd4fe1e34def37b960a0c0424b08f82495b5d1ce49d51af00391b246b56d34649355277c9de1e756cf1e38e964c096cb50b94055b1d03e3e48f825508ef23ba864642d905617354ff00394fe4c0471f1c794ad5b0c8320e356bf46993e650256bb344905231956b7344905243056b349c966350f93a930acc2a5a7453714d96615abd4664dc45ff1ca87221c785fe19e879d5aad17e5314fa33e894a95a5d4ba5a594a9584d6120bf56a759491ed5a8c78e46c93095a7d60a0bf569b52193a147ac00e47a946a46156973e594c55a4c3ea570968f20c90bd598d66203782d91a0c68252b568b2e994bd03dc0de03d56875a195c1599d666526424b092801d575c0e2575568730f8c1d599ccfe0da83e9598c2d20b6823e03d562f20e95e730f8c52430445f05f845e579962e52782de0fe855e12a8dd25338dc636c8c1e129963656b95b3555887656c55a715789d2569562f05f82de0fe845e52795e652c962e59884b558bc45e52c949e599962e3e1d13e52c4f733dc8f855a0c2a61b8967f57691ed58bd4ce25d94aa06994ba454962d59ed4ae400d00240f56773dd8ea559cd3e6494566f08782a559acbea52d566759994b1566c7c22349599599d5e6117949e0b7817e0fe949615684aa598cdd2597d13e53356535219269579d4c2579914e53155f347591ed579d5f2594845e52782de05f83fa579896a12d8dda52e81a6586565b5149085588c41e5888c0d595d4a617f94ad594d5ee530564f17686dd592d19600356470a995bf56f89ed590d1c647e82a558fcaee2b88eda2aa563b003961f107961e4654fff3ff90063a95637250895a1e7525746c92551fcc34213787f20ee5633492841d58bcf8e531562b51593bd589c81e3c0536b4e894864da4f873e18ea557cd5f2117949e525855657955fb57e841e588d3be587d4564924bf32fc94b5586cf9252a56174bd878d584d20a583d4fe0034997265834e137560b303920651a93b5400d00a4008f8a3a956071b28645580d00a4008ea557fd46a490411b04694a557eccbe3338c0d325d0b632590c157dd43e47e55bf56f91f94d0d1ce4d055f30b7817e117949e0fe84a653095e625a95ef44e94cd4aad23a50f92a957ad0be53255e7530915652c55e342c94c9577d0c253255db52192dd575c0fa00755d3107878e573d24a572d4564bf55c745b94cd25bc96e252879d570c3ea0fd80860e455bf50f933d56ed46648d55b747392b156cd09242f437721c837656a55af44c94c9520d48652055ab33d83e9569cdb23718c1e0df8e2614540ff03f94b5568cd4e30f959f3238c1d03dc0f6007559b204879d043c10e52955972968b15564d55642f558f1e5879a22b558b307957237194ce248949d561ca2228a89ca274888e1e755835608e8239f8dae55555833878e2655595723a1557f3a08e7e355955555ec6d252a557715983f10e6c39a0e88aed55ccdc236b8c1d55bcbee374855a535556b2fb8d162c44f9f3e794a9254c972254879d559c3e2526556341390b5555ccf2555555f0b882ea540555b28e8a32540c00e5408c0d555cd0630755530938242007554f080825e1368e1652f466b19a82261b8554b54d8b0a3108a81551c0a603380d252994b61d4903e3dd8f8a3e595363a98eee3bc8b0a1928c420178a81550cf823db8ea554fcc9e307553b11d8d963608c0d54dcf562c58b123b195333bb8ea554bd47a4e4552b16186a5549cbd63938df652f55235338f8e52e551f19586a9546d40a3a5551719686e1544d46a512550f36a8c1d542d4fa40f4eb73ad86b1541c00e46a91a5540d3c253fd42e4674f7b52e8f7a53354fb3d586521938eca3bc8ea553dc86e221879d53cd00252b54ef51e925d53ad0c242f9056423879d539c89621f879d538ccee3408c1d151c54652554df3e194b9536cd1634794b652680da0ef54d73458e85534cc621f99069181d4a618194ad2b7cba22ec81722d3406f2bb8ade01b8aa9) (ReplayFast.packedGroup 6 0x1768846203449f24f89561e7440f394949a528854a53295a612794a628889d652b9132533840e586505f52c94ba53187461d9875a52b94a652a905e5329116103c86a06980ce32e95723748c6a33b949e52d8f3a0aa91ee47d91d647091e248d92a64dc83ba0ef862e2ba880601c82e20ba85de0d7921a4889192468918e4ee935e0038c0e2aa840e2c9820e1978155417d4c652c875a52a81a61d994a6033874652b8e6635d94a2152958255594ce34b8db252789320aa91ee47c91d646e931249792ca11e84821aa814a23284220b882e60ba924a46691964bf93be003878e30385da211834a41f89ba203449752694a252c854a52e94c61258e8239e8bea2f38d7652d94be034905e44687461d9875a52b94a652a8222069829e47b91f247591ba4b79392449911e37f8e0a1b886e619785da51d511b52694a215284963a08bea52d80d22f394be39e94ba5bd94ca33995a6529849e21a8f3a2888a2a26189d227588b652b87a20888ffa44c911a38294ce374949e068829e47b91f647591c24b792364a9937251886e60ef83ba18c8aee42885d617682ea3ae835e412951248556f7561971e58d96f61e7894627288da145851a024838e3048c1a37856f7561888e5cb505f52694c652894b215284963a08bea52d80d22f394be39e8d7652e96f6532905e27489ca275879e52b888e088971a561972f1f690c15c6c88e1d9875a52994aa43081a6415829e53391f25c691ba28c93922db505f53194ba52894b215284963a08e7a5bd94ca5268bea52d80d22f394be35d905e53395723748c6a52781a25cb958625789465c7879d5cbc7460aa94ae47b91f20888ffa47591ba4e893922e48b8e2a4972b2c78b2651dd55a2db505f52884961528e8239e94ba5bd94ca5268bea52d80d22f394be35d90e64178c123068de251d963656187461d9875a52b94a652a82225c681a628c829e56ccb6e54b91f151dcc1a56c505f528854a3a08e7a5bd94ca5268bea52d80d22f394be35d905e3078db2355949e145851a068809251d971e0e356f72fa94b62f394be40e949a33980d215295a65298f3a1278a2226189d652b82223fe913253395723748c6a52781a20aa91ee47d91d647092de4e893721b98b8e2bb85da5bd449f426849e27489ca1e7895e445449f28987c222d879a20585161478d56127816a11455a75c9911744c94cd125d4ba528854a5268de63898e2a3878c1e52f84962fa94b6034905e53395a65328ce65bf91165299727513895e251879e53d96e1513ca2a28889ca53d511752694ca5338f9252a81a63ce886a0348ce65bf8c220aa91ee47d972247591c22c793a24a99372518863218b8aea161857e1748a8e5c98b8e3f891163a590a2501904a468944d5c9c20208894ae27590321c8572347b91f647591c24e892a64dc86322ba8aee1618a8e2a48a8a5568c0e2c9820e4f08b8e4688fe25c0d4063a556ff1d187661d694ae52994aa0888ffa3ce81a60a791ee47d91d647093a24dc8b922e396fe2bb55a741490c222388761e7894640e9585417c0d230894a244c94ca5c094a65c695865c7905e20e888e569879d5c7c9d221d8a255c6c7461d694ae52a82223fe81a60a791ee47c91d646e93a24b293922e48b8e2a48a8a2c78b265568c0e2db93c243a91a21ac919e160800d569c8ba03488fa58d893e52794aa0688d9e0aa91f246e925e4b2939211e86b22d98d4605384221618b2249295a64668f165c2d4023a5505f03490c2417879e2728a1e289963652781a236794755c0c7662288a2643089d2272905e1e744975288e1e3898c1e1528e8655c8c52533913212594c9569c8ba06894a2033947656188fa24f94aa0aa91f247d91ba470925e4b293924a9847a12086aa2d9862e351814e0b88422492924e46691a246592ba00385da19d54771d182aa52b91ee47c82223fe9701125d0c242c88764258e9a3a88eea40f875a3ed43e338a94bd0ddc376152889e1d98a2a28989d2272879e25787da53391325328d1e430437715294ba0f894ce0dd8e1e1258e7a34795ad125ce1e34b8c1a30583e25338d7636c8d5652784960d995ae34788a651d90be430906e3a6909551dc3e25338496569888a0d894a615294963a083f62fa8bce029812652d94be00594761468a261d1828551dc1a226189d652b82223fe91320a794ca47b91f243091d646e90421f692de4e8939251d8a2a1b886e61d685da52a89321978b6e43c955a44497072a28b91569c88a0f187e643095ad125c54a14589d2272879e22291325328d1e0fa87e6430437752e83e253394a615294965c1970a3078cf60da8e7a37897120dd830a12595a61e743770dd95aa5c5c88a1e75713272842a145570b52594a60f894ce5c1854a3428e7a5c2970f22995ad5c2d5e656b57071528de63898e2a30794be342913253288a65798e862fa94b603590c24178c620fa8366141879e2898a1e24f874625094aa52b949e06982223fe8d9e0a791ee47c9703)) (q (ReplayFast.packedGroup 6 0x25bd06625b4ba72e98bb23d98b4d419c752297d03e3e28ffd25bc12e121817a21e896e0c3831e3178132419801d25bc12e121887a1b08c6625b8a5e3c847271c994ad3c8cc163048e8639c85323904a5f294817a04b8c162978f762d3496f04b8486252c87a562813121ecc165388d0a04c44870768f2104bc17a1b08c16020801e011803a00f8c6655594ca04b853212e897625894ce10cd16252c41c740c871504bc6c205e8082007804600f8c663428c16538803a071855a04b827e1d48e6e40041c712a84ba252845505ec1c605e84321568bf612a8c4a3a14433071817a10c801a00581220478752121855e52c887a25b84b542fc4de136833e58e496f25d965d21ecbea30594e23178b063e29531124c3420cf94fd121cbea30594e23a14433154830e12a417b071801a005817605a84323c8817a25b879e0c884ba154811e1d485a61b4417b071817a3e5816a3c8817600680161b08c1642f887a5388bea1219606297811e319875218f84921b4487b0068016048887a04950bf3e581c605a8f2205e817600680161b08c1642f94e22fa8486581811e1d48a5e3198b061248ab21b485ae59d4a5f2978af63ff8ba9581cbea30594e2562c5523a150bf00680161b081220498d0a154830e0fa8752319882a29e85ae1914f232fd875e5d4448700680161b08f22319830e1218e862fa8bf60484f231098c163048f22416ce4239c4f230058bea1b3cf8a29e46c33118c621b386c215484ba25b973a220968e0fa4c5b3f88fee3a5473346897011b0c6ce3188c46316873241690523c8896e25296063a1855a42f81322c186c254cd03e3dd953142fc752539903e56290bd581cbea2fd81321d494e642f882e581574f5a984d93c8cf22533558b3dd8eea3a94f2312e855e3e147335268c4631694ca5d3875a1d4875e1cc94b252594ae21981322fa8f2204790670238b053c8cc5a1b38bea3188c463058c1202980120058f2223e90663a68b062b3975e5288532562575f267821a591413304c801204b574f1b38c62305974e5cec7da5ce575b0d79757303921a51c93b95afce965af800d5d4c55a0b4574f12d8f2205d86d21f897395b2cdfe3828c0d58bc21e38597453c8c4b612e853211587965ce48b33398f222bb46cf58b803a071801e02381da3118c5a5b288b200e81c6007808a1b3875219150671f6897641948b358b803a071801e02381da3118c5a22c96c94a6d1aa2b891a628e800d46cd1b24a6574b1e3835e4be947248657470a691ee47593a22e48b8e2a3973f2a2957d22ccc625cf87ce22c94e65ce48b352c87ce1e688b2414965d5d0c67a1c4573f1d4855e2588a2253d88e212b56cb04c8bea2c1562f00e81c6007808202181da3188c46154962e5cf896e252849a2588812220850e52c96ca532573f311855239e8e862f38c6212b87ce5cf8c16304842a390573f1e788825cecf923e290655cdcb8e5ccc29e57cd5f24e8572f1cc94c55c6c5fa5bdc78e4a394724be56cb3148c623118c161158e862f881ee07c84ae25d9162533562f0fa83f6021810300e801d03ac0ea040801d569c3ea526558b38a8e7555fcb1e2c8919b3038e965b293c1462c54a289505f3f7902d125cc1e562962e591440f3b98ede2ba437752894ba531949652c854a0dd949a125840e46694ae41795563458d2e38794b639f80d240e8e66561971e27288fa58d849e1e7949e52a895e5338d9e462503b40e94c524ac92a1ac551317589ba1b954773648b6d4c4d40646786e21b9865e19885da177800e3a5859648dcf2a18c51c319689ae1b8505f53194a252c919a52b8cba526854a532905e53894b603492361d994a621a931238a91c14c4d4c652c854a39f8bce470d4be1d994a63ce875a52a81a6088829e47d91c24dc8aea2a296fe37f931148dd4ca52894b215294c648d8e7e5698bce52f913253294a63ce949a21a80d253194ce3e494aa06982aa47d91c24dc8aea2a28ffa08880d206982aa47b91d64e8931237f8b1e2e3531347d91c24dc8aee28c92a618b85da47b91d64b78ffa0889722556912619786e148dd49a03494ca1528de63898e2a30794be308822244c8ffa53397265298f9221a8f3a52a81a60aa91ee5c891d62c793a22e3519b32e949a15289d61d18a26288883a39994ca41794e252d80d24668de63898e2a30794be3089132533896a5c9896652794a652a81a23ce82aa5c891f22c78d82485d1ba4e48b65466d4ca1d189d62888a261f095a622d879a2058516147816a114896a445505f3058c1a3878d2a2fa8e7d399c54a2888a261f095565c78cf2387879e2369199103c49652694a252c854a52e94c635d8e52399905e103955655f8d16561971e33c8d2e36c94b623e949e034849e52a918a52b89d6466c51614680920e3518b06882aa47b91f247591ba4c4925e4b2939211e84820b882e60ba86b21aa8b6e3ae865e1968422490924a462919a49e91964bf93be003878e303907e26e859e446c34a) (ReplayFast.packedGroup 6 0xf9c3e65264e3b4fc91fd21ec87a1e3410305681012facdbe5434a232f68e7e3a08daa538450f224809e143497f0b681d609282d5248d30a1e34893143851a329838d222c21a270968121ccf9257b475319e89c61c546d3020816e0074637193864601085cd145ce3a3068e3d10cc6aa1ac865a198857e16196cd0fac8725c541c714394a104bc12e30f8c564008bea2fd8e6a071817a04c8f9610c8042007808656c83e910cc12e36f8dc64008bf62fa81c605e851604c8e6a5278c1255c94ce10c88fa24886d252c8a2a21c888a28888de1e7451700e81ed10cd0022fa8bf6071813204b8dbe52e8dc652794960688e6a3958c1255c94ce35d8432145970e52c45170f2883a52580a60aa91f247e91ba471925e4cf847a27b83fa261851626994a110cd0022fa8bf6071813204b8e6a3049572533843252c9162125d5e6532443330f8c560fa8c163048a261b288225a141c704b8c1255c94ce3148c1607186365328892305812e31490020718636532849639a875230495725338a2a10c46cf16987e918dc8aa3d94497071812e371900239a875236f8c1255c94ce3158c3e12586361b3889322784311b3cc5630f8c1630483ea5a188221e68a2625f46371e4889257044972fd94ce40a84be44541c704b90022fd8c1255c94ce36f902a56b84be071911653241c704b8dc65278c1255c94ce400875239a95ae14294b22488bea2fd8dbe390949652e81a22f394be3958c5235d8c160298f6622594e618d81c652b82220a6849647c898646e925e11e83fa5be8519071c6ce19e81c556bc12e37190022fa8bf636f968e39094961d48bce52f8c1255c94ce3148c1602994a21c8821e56b94b245894ca3d994e618d8496261899e5c0d74252b55af04b900239a875230495725338c5230597023d995ad5c0c63e53d893e28888de1b446cb28a86ca28956ef48593695b9d1ce48f50033e5900240f50b321d849d400cf9604b8c1255c94ce30f8c5229790023dd90263ba90b256b56e310083fe53f558b0d19589597d3c230355cf1b495b33e287c6172451314494a154cc33a475c51652851931528e813e5c75a52c812e3049572597411b0469499332c34633283b914dc5365284f873c882a9390c01656c47ff0b88035121c78e573842104bc48607994be3e5812d142c6da1ff41e72f3906504bc1e612187522df812e5258bf657581be3e494ce3908e7e15b8f8504bcc1604b949e121850a52d81e655594ca30894ba0688292186902a0298f763e48f8a3a994ce3b58d9e17c91174588375390cc163048e5e0418e411ffc49e51346db21b96e11b2c9d212741e704b949e4458be252e8f925338d9e3e28f763a98ed60798bf652581a230584861428bce52f94b61d4861a30880a617c94a254c94b2513893e12786ca53d860a19141e74458be252e812e5278bf652581a230584861428bce52f94b61868c220298f763e48f8a3a994ce3b58d9e17c94a215281e517cc21e0a691ee47c91d646e91d249a93922d98b6e2c98b2228d8a3a3a5957e4ff940a3838a8a46491aa5d1928e469800e0d4807e13787fe1b685f15a3c03a56c81ed3c3ca8e3c38ae959dca362db51171218e723a190663e4911653355b30068121445cc163048e421528f85142c75202994e22fa811640f9066525900252f8f963dd8f923e294ae52e94ce3a982220688d9e128829a28b95b1121cc16121850a5388bea3a1450b1218c1614281322fd8e8655594ca3e49115562cc0e4f0942e0cf919e003536b2e4936a2ba52172a38a8a38a957e48593a5443c4060ff9559416d52e4db4e2b2e3973e2e4496f2c98b1e2a29501142c4863428e862fd812e2f38e7a25b94a214281e5277d10e533450b05e8d0a305875a277850a14189ca5b9888a5bb49df288918a21c849d25bcc12305894b12f8e4121ed3064f993c51c8c0820a0448f2a28c762ba4487123887a1218c16304953252c856a15281322fa90591b0c1a20aa44a33bb8b05126c72252b448f15b81e5121cbce12182be297448b005801a04a44872f3812e21e8e7238a848615c875a297448715a81e754c94b105ec016006812504bc12e121958a05e8bce419894905ec12e121896e1b08f92533817a30581e6128848a123849a319955621e94ca1d489de11588e22888431277c752126848a3e494ce5138431128cf9253384a227789623e149df04b8532121958a3e494ce12b830e04c87525138f85276d4ae1b3c9da27744a325b8c1630486ce31284a23908e791b3c1e61b08f925338c16319955653286ce12b855e10c46cf2588431079d58a25b81e600e86cd581ca2252c4883220889a1e7558b25b8c1630494e22fa8e8639c853239086c62974f23473920125bc96e2f88bea1b08f225268d0a0c38c6601186cd3c8c96e2fa812e121839604c875254c94b215789622888f2212c88e253d55333e4965d3d9d5564304f23157896228a496f25b8c163e494ce3c8955656b40f304280f2007471b1c694ad))) (q (q (ReplayFast.packedGroup 6 0x43990dd409c6d62df9025407c6d62df902a4074fb34398b521a4902a3ec44531168451113c4be116844d0c9c45a0e5832512dc4b652744af12b949d129c4a652744ab12a949d12cc4b2527468f1a4868d1a0c68252a46b71ad94a91bbc6ee52b467f52a867e52b46871a194ad1a2c6d61a486891c3c70e52b470b1c294ad1c0c70252b46eb1ba94ad180d4ae18094a5184c61a18446f31bc94ad183c60e52b46f71bd94ad185c6d6185460b18294a5278c6d612f89e10e4c4be0e4438b0e584be0e2438f0e5838d0e0c39612f83810cbc396116832d260c45a439869226048af0e589e618688ad22dd09a186839622d494f533894e52a493f52a893e52c467b52b867a52a4947533894652c50db43694cd10dc436527444311094a113ec4fa52849ff27f94b127dc9f652c49f327c94b11c1c70652b46fb1be94ad271d4ae27194b1273d4b227394ad141c50652844e713994a113fc4fe5284a0728194b1280ca0252c49fb27e94b1275d4b252889d652b49d352c89d252849cb52c89ca528457311689e60e5829212f85712e8cba252f554b52d8b525524bb32ec94bd2edcbb652f4a5752e8a5652d4a6b29a94b9294d4ba29494b529bca6e52e4a732b48b5229c4a6329894b5296d4ba29694b5299ca6652d4a772d48ad229d554f525954e52b465319494a50fdc3f652643ef0fb94990fcc3f2526557352694c255d9495542d4a654294c5285ca1652c4a2728994b142ed0ba53250b742d94c92c3cb0e52d54eb53294ea5334b0b2c294b52c5cb1652d4b132c494b555ad4ca52d949655a94c12c1cb0652d503f40f94c53e7cf9e5334a2b28a94b1287ca1e52c4a1b28694b104ac3962b4861a04a4bff2df902a2b48b520a48bfd2fece460a48b522b48b7e2fe4af72bd94b5045d4b6525811652942b70ad949518fc63e52943cf0f394990f6c3da526411352d9496044949903fc0fe525410b52d810a529463b18e94a5046c11a52d40fb52980fa52540e352580e252942bf0af94950b1c2c6525411f18683960a4811d04cc61a0e582922b48131048c2920e58ad204847771b5902a0a4861a1a48775172c61a17245c7186869217154db53094da5324b4b2df8b522d24b4f2d48b4d2dccb7252e4b472d194bd2cfd4ba2cf94bd049c2922b4861a04943870e584be0e141fb1a4845a2d481f907ac45a1a4829207a41f31a48b520a481f10a0cb7e0a484be0a0427f1b584be0a4827d0a1c6d62df82920a1428b1b584be0a48b7e0a242cb0b29495146c51a528452314894a1147c51e52842cf0b394950b5c2d65254baf2eb94bd2a0cb522a0433711683350ccc3960cc432b11683960ca4a7f2b48a7d33ed4b633e94c933cd4c233c94c90dfc37e528436b528836a5264fa352e8fa253346bf1af94a9258d4b252a8962527497752794aa25d94cd259d4ce52c896652a41db076949d1cad4ae52a872a529475b52a94b21d694c51d5d4b2525875652a472f52a94b21cb94ad074d49607494a9252cb7e252428f1b58b7e12f828d1dec6d640a89e60a486921de47731b589e618682921a487710b4c2d252542db0b69495555d4ca528958652c41e352e81e25274bbf52e94962ef94bd2eed4ba5308bba52f4b772dd94b9070d4ba0709495075d4ba0759495537d4de5314bdf52d94962f794b92f9d4ba5308be6525552354894c52f8d4ba5318be2530553b53295565304ddb376949d370d4c237094cd375d4ce375949d374d49e5338dd253051a753395725304dab52e8daa5304dbf52e8dbe5304dcb52e94c237294cd377c45a2d48e463774dbb5338dba5274db752e8db65274dcf52e949e37394c1388d4be38894c1394ce525304e5739594c1396ce5a5304e6339894c1397ce5e53045172df8e4612f851538dce462df8e3538bd4a238b94bd38cd4a238c94bd13ac4ea528450314094a10f8d4c20f894a1389d4a238994c1387d4a238794c13a1ce865304e7739d94c139cce725304e833a094c1378d0e61168b52378501752894ca5339582530474752b94b21d194c51cdc73652c474352c94961d094ad152d4b2528854a530476752c94c61d994a51dbd4c6525876e52c456f52594c215b94b1130d1a64f1800e0b883b60d184c254e501340490163a941db52581da52a50c341590c1518d4665184ddb5338dda52e57172f08e855c3c2aa0a880ce08687355bec2a60aa821e06994be2ee94b95a3c2aa0a880ce0888737529873652b56873428cf630755ef03580ce52d8d1b3469499579c0d20aa55b32f08d163a055af3a08e863889571543c7ba0bf530b3458d1e52d80d252651e308782a1473c22247051cb35790e1471d7322e451bb22388761e751ab55c8e7d060c2060605003033819e24c829640091fe18b91ca4ab51a3497947a48c5003033829647c91ba497847a120840610082ea0b98c0e4f093c646891aa467930600385e21e3418306083fe0a5815647b94864784f9717785da5af4f9347392f13d9c9a638fc21e38584dd) (ReplayFast.packedGroup 6 0xe5848905ec61a2b4829205e44bf0a484be2df8721288d4ba5308a2252d561b532949a5ae94cd17fd4aa52b85fe52955d752595d652940f752580f6526410752594a604194a1570d4ca53396b65264537526853652555ab0e596c1565d4ca12f969252655935329666528558f53194ca53396c6529424b525824a528558752684be5704f735318f7252e558352e959652d5577527963652c556f531967a52a556353295925304c9732594c9551d49a56a94c1279c61a0e589e656354f3531954652a500b531900a52b50d753c94c542ad0d653343230c8949d0c7c31e527508b42294c9423d08e532442b527842a528442f527842e52850a742994c9424d0aa532504f532904e53344ef13b94a113cc4f252847131c494ad418d092532437b0de94a125cd49e25c94cd415d4ca41594cd256d062533445b52c895a527444b11684be112445712f84550c5c31652643075268306527430f526830e527430b527830a526431b0c694990c4c31252643635268362528436752683665284b9b2e694bd2e5cb9652f4abb2ae94b52acd4b62ac94bd2afcabe52f50af42b94c9227d49a52c889e529487f532887e52948975328896529489b532889a52648ab53294a622a94990f2c3ca526488f532888e52c4877532887652c43c30f094990f4c3d252648a7532949a22994b1255d4aa25594b1257d4ce25794b1254d49e25494cd25ad4ce527896a52c4943527894252c4a0b28294b1554d4ca52d94ce527949655b94c1348d4b65328d2252645af52a85ae52945bb16e94a516dc5b652955435339562532464719194a5192c64a52945a752985a652a45ab52a85aa529464f19394a516cc5b25294887529888652c486f52c886e52954f752994f652c54e753294e6529410f526810e52548a353294a622894b10dbc36e52643730dc94992b0cac252f40e752d80e652540df52680de525443b10e94a110fc43e5284427527842652846ff1bf94ad13dc4f65284b9f2e794bd090d4ae0909495093d4ae0939495094d4be0949495091d4be091949509dd4be09d94ad09ad4ae09a94bd08fd49608f94a1098d4ae09894a109bd4ae09b94a109cd4be09c94a1138c4e25284267528826652f425752894ae0959495371d4c2371949d414d4ca41494cd344d4ca3449499342d49a34294c125ec45a279869225e4aaf52f8aae52d4b432d094bd2add4b62ad94bd097d4be52b825e525500752f9006531500f52f94c640394ad09ed4be52b827a528425b52f949609694a10acc2b2525464319094a50abc2ae525473b52b94a61ce94951d7d4aa525875e531474f52a94b21d394a5538d4aa5cb94ad1cfd4ae531873e529476b53194a61da94951d2d4ae531874a525476352c94961d894a5284ca1252c4a0f28394b136cd4c236c949d2ced4ba2ce94bd386d4be38694c12decb7a52e54d753094ca53594b539ece7a5304e7f39f94c1346d4b634694c10f1c3c652643df0f794992becafa52d4cff5268cfe5324cf75308cf65264cef5308cee52d4e4752d94e25304b032c094b52bfcafe52d4d1f53294c23479499343d4ca34394b5341d4c234194c92bccaf252d4d035308d0252d4d1752d94c234594c9349ce460e58ad23494f9b52e8f9a533553754d94b5442d10a533510344094cd43ed0fa533510744194cd43fd0fe53350f743d94cd3dfd4aa3df94cd53ed4fa52946bb1ae94a93dbd4c63db94cd3e0d4c63e094cd40dd036531503340c94c53e2d4c63e294a93ddd4c63dd94a9077d49e52e81de52546c71b194a906fd4aa06f94950aec2ba52541cf52781ce52541bb52781ba52541cb52e81ca5274daf5338dae5305527531961a5334bcb52d94962f294bd2f0d4c252f8bc252d54d353195265254bdb52e94c22f694b52fbd4c252d8bee525509b530966a5314bc753194b62f194bd2f3d4c65308bce52f4bf753194c22fd94952f4d4c252f8bd25254bf35318bf25254bd753194962f594bd14bd4b2528852e5274543528949615094b114ed4b2528853a526453f528949a14f94c114cd4a25278532530452b52794a214a9495149d49e5288526526455f52794b215794c1153d49e526854e52c4557527949615594b1158d496526856252c456b52694b215a94c1151d4c215194a139bce6e53043d70f59499154d49e52685525304567530949a1599495156d4c2527855a5254e6b39a94c10b0c2c2525502b42694d134ad09a2b4839634a45cf1a485cd07fc69211682922d481fd07bc45a2d4829207b502352b9552525477f1a4861a0a4902a279877d07dc45a1a48b520a481f515dc45a391839612f829215d501b2df902a4064acb2b48ac92b3cb7e2b346d71b58b7e40a9021439d4c655094cd3eec692439902a2d48fb93e9d0e640a8b523e94fb743986922d48fb53ead0e61a4902a3ea506f439906d170c61a1a485c129ecb522b48a7941ad09a41a4bab2ea94bd1c5c71652b44bb12e949d2b7cb522b794bd3ebc6922d4902a3eb50df)) (q (ReplayFast.packedGroup 6 0x52a8a7204c8e1647c91fa51e943e4b2939249c948e270816223d87161c7816a1838281058c16223a8686018801e2d2860e35c8f022b18c1d523c21e06c8e3e13683460fe94ca23d846a54751ff57889de41c8eea3be90c623b903e1c58bce5a48ffa2708e1647f912e4fc948d5e0d0ae54e8dae43689dd43fd0e643f96f34699102522d08a57850ff46e8c5e25188a6548952606c90e639e8e862778de640c8bf640e909a2f390925799556581821e47b898627194863fe92de4e88b925bc86e5317c94643e88e65224b0343e90fe2c091ba23990da317855e54e948b581903a3a14c5f2c091ba23c88e623b88a621d88a222390fa43f90f643190e63b59522549948a58184b212b876e40e804a0cc81f23128c5e006815a04788922c58cde5cc548b46e88ba22988a220e8a12155852e06980ce37e82aa47c91fa51e943e4b2948a48e93ee5df8cba33795e241c8eea3be871640f89c22f18ffa44b577f0ef83ba3938c320d1834235e8c0e4f193e64c1878e1ed8c5b15f86b12c0d0fa43f90f64398ed63db95223e0952632590b65778eea4238ef632e97825df854e14b8dfa5cc855640f8a1a06988e631690e21e78e4e30593f634993462c08bc648095b2087978703382995cccdfa1d187661db81a603389c208694b247c91fa51e943e4b2923a49c93ee1fc84da1378e4e10c8d3a0d18d862308c0e4ef93c651593e6492932a4c1893a5cc87b60ef577f28788e6438879e3058d6e5df578343d95de32590fe157953a28a8d5e472d03a46a4c5b43d90fe3db88e646e91ca3258c5a15791aa40e8a29316c8e64398f6e43d91ba42d908e1e787a23bd8eea41c94ea32e90e235b8d2e3058c9626190fa43f90c65488f825498d865df8556281854e14b81a640f8d2637e8b022f195b208780ce0a891f247e947a50f92ca522923a49c912e1fc84da137834630393c64f9940a4c18c5a1e3858623086b15dfca2a12c84ae1d9876e40e804a0c28a8207c8d26006811e2c254bb12c84ae01294b95ded4664a94ed33b48a7d5ddd43e4ba575f1ae867a5d757733568ba95dbcb562b8576727197655dacbb22ea8d5a2d35767273879d5d8c52e0dd575f53d86451b3c03e1b357572a08b0d040c0820404ecf18d8ece19157535d583590e2c38a02846d31c586d21265743020801d5cfceea193808620d573b53d8635048c9c627394f61e7864e19185b203c80ea02081215ccc7a61e387fa13784d6081846a107572f0878b8d5c9c0a603580ce2f1971d124c29647c91fa51e943e4979272120847a13782e60b883fe124487b13684de11984020d183be303885621e571f3488b115c5cef218450c322390c15c4c57a1ac570f51e92c95c0c65e3e556ff31783295becd6e43856eb38794995b1cca646956c332e8ce61598e855aecd1e57756b728b8b6d563c3fa13654cf2c68ba91f8d34648082a11b0d58e1e48796452905653995de56c8c9642d80a64258ea23ba8efa40f87e25338646548952615e81a65ad89de4388d6e4558e6e12b86c224691fe1ac93f24b556b745591a5428c4ba05784ad412d04a42856932f3968f08882a1058c16207d568757d82a1022c08a185567b375966736e8c1d56bd03e40190e5563d6661e595ae03e914a56347e31f087d219147cf1f387e2191558f539958d59acf8246456671f195ae58dd03e3bc90e5580cc1a3238add57bc1ba073801d573cf921b955b31e5905653990b61f18efa43955af4558bf51f1c64a1f1864d533c7ca1f78645532cb6e28c94bd531d43e4e554c351c92fa1e354bf2db8b6628d957d33eceea425463b169860619145b733e8d0e307410b3488d0e209810a2c0832a1fa86ce18e85b65638fae3a8909552ec7e63188331376c17e069819e37684b152bd60628a89c653d501352f901252b50c353290c253354b752d94c25c594bd52cd70e52c54ab5be94c1529d68e52c549b526968653054a357b94c1527d4c253294be56c94b5525d4be53395ae530530b532930a53051bb53291ba52c51ab53091aa53350b352c94aa42c94c904bd4c652a812e530544f52c96fe5315193531960252b488352688825324e6753294a25c794b10e5d4a253083965328e6652c4b5352c94a246494c103cd4b603c94a50ddd4b252994ce5c994a10a4cb5253082920dd511752794b25c494a13ffd4be3ff94c5390c2922d491165304ba752f8b522e94ad30e582922b48e41224c39622494a1143c39614394a1276c9da52846cf52986ce52a475352b94b21d494a9462d70252a449f52c849e52a450b52a94b2528850a529506753194a652a906652f4a5f53194aa29794bd079d4c652a94a652f81e65304873531887252a461b53194aa18695cd1b2d4aa52c86ca52846db52c94a21b694a51a4d4b2528944e52940ef52d80ee52646371a486365294beb52c94ce5ba94a12dfd4b2530918a528497f52894ba25f94950fad49a0fa94b103ad49a03a94a5128c4a252d472352e8bea530448b1868ad2) (ReplayFast.packedGroup 6 0x11893c22f18abe2ed942e0808dfa44791264c482792feccce3378cbe1188bc52bec88a549952206980ce0aa91f651992a647c947a4e490e63b58afa3338cde32f8c5d2bed0e622290322c08dba37e903a058896a286952654881a603382aa47e943e4fb923a47c947a4b28e4e5df8d7639288ba2778bfa53a90562be90a6589879d392c88a2f18dba549952206980ce0aa91fa50f923a0ee833e0d183be47d94664dc93ee47c947a4b28d7a3618c0e37e93ba4ed977e51c946a1e19356481963e28e8301222d52654881a603382aa47e943e4fb91f251e939205890e63e085c22228ffe40f8abe37a8d8e3774deb2d98e4e2c68de62e84ddf4398ed654895265cc8db92afcef62ac8abe42d95ea4148d2536ec16225a8b0214b8a1e2fa89d21e790562b1c9de3258496599488b549952206980ce0aa91fa50f923a3e090e605885c20ee93ee3b5888a42d91064158df23938d8e2b1852e2878bea326c9d21e74ac706980ce0aa91fa50f93ee37c8e4e36391ee52192de48e91f251e92ca5cc977e40f8fbe4739191222c1a603382aa47b94864b791fa50f93ee3b58eea40f8df21d18e4e0888ffa35e8d8636391c6544973232080765d645c332e8cde57795ea4148ef60d2cb062b18b11058d5223e0952620e88a246e88a622e81621708a120d2855614b81a603382aa37e91f247e91ee51e943e52192ca48e92724fb93a25df8c9a40f8fbe4648ffe222972e183865e2c795f9326c8a60589526548883a22891ba22e85c2439834a15581a614b80ce37e82aa47c947a4b291fa50f923a4fb977e32f8cde33391f651992a64e48ed6317cbc639284612b7c67654a44632d98c5e2db434b1708a1205891ba22e88a6228883a0d2846203395265488d8e06c90e63b582aa47c91fa47d947a50f94664e493ee4a98b662db8a2e2b7903e2f18df23938cce32f8c5f55f85862d2ceae18c4adf4398f823ff90321288df232e8e4d118c83a22888a646e88ba05885c2284834a5488d8e54981b24398f821508bf240f9192270846241490ae2d2434b5488d8e54981b24398ed63e080da0d282aa1508dfa1a1903e3ef91923ff823a2ae468733794d22f593ea4fd947a4d1939248f94ca0d183b90d2ccde36391f247e947a50f939248e93ee2d98b6e0ee83be3938a3228d8c7e0b98dea30393c64f9940a4c18e961e38b2e0d29559170c16222991ba228883a3db90e65488f8254985c235d91021a18cde0368ade06c8c3e5788eea3bd8c5e1db903a0aa91f247e947a50f93924fb8b663938b1a3798df22e84c5f4398f6e170910254888a605886865498f8220e88a246e8ade30f95e23ba81b235d894622e9556581903e37e89862718c5e2f58c9308e8ffa2ae4c3f30f8d263068ddd2b7c0da3378d762518ed636e8dd63078c6a42295e23238c92326911637e973239396064fa93f6238947a4d1939248f92020ef82de129817e53282aa3ff8bd62b7468743985c2440868636e8dd616d948a3074687170910235d816246e88ba22988a220e90e65488f82549868626189fe27189ca118cdfa06c8ed63178bf240f8fbe3ff8eea3bb823a5788cba39393ea4fd947a4d192ca4e492f249d923e2db95121368a2e10c84622c280a60ef4c5f37e81b203382aa086849247c91fa249947a50f92ca48e92724fb977e18384de3338cbe1018342248468705888a6548952606c85c244090fa35d91ba25188a220e8f6e43996061d1876e40e80ce0aa91f247e947a50f939248e93ee2db8a2e1a18d5616d8c5d1a1c0ce23d86861a28cba005801a0478b15170c16246e894622988a220e90e6548952617089de2c088e623c81b236396061db903a03382aa47c91fa51e943e4e4923a4fb8b6e28b868632e8cde317d5e229ccef62c1468739383ba3798dfa54c45c346e894605888ba2298876228883a4398ed63db95223e0952643d905242b909217081b2363868629c95565818dfa26189c62d290323178cde0368e4e4fa93f651e93464e4923e4808b6e0ee95e628c834652f8bd5317cdfa2fc8bc6033821a12491e23fe91f6471888a5198a861a592a63c085d21894b4b37e90e65488f8240f8fbe3ff823a2ae95361288ac70118a812aed5224398ed63378e4e4fa93ee51e943e4e493aa5c194c929cc8ba20e87461db903a27f80ce23d82aa1a291f247e8016006816e51e943e2a0811e22492ca48e93ee2c58dfa337977d1a1ced60fe88e2581874640d876e40e80ce0aa91f247e947a50f939249c8b662db8b1a28b860e1108c1e31a86865328abe38c8ba11a1caba2c1460f37e89c208684d9170d4ba0fe842a2388dfa58187461db89c2069821a13696a652c416346e894622990e65e096f205890fe3178e86277903a58188e252e416322888a615b80ce549952215781b2280854a28491ba25197823e0888e1708f6e43991fe43d9052424832e0588e7240f8de63ef91923ff822227091e25a091fa195943e23d927256341630338ed640c909a2f38e62)))) (q (q (q (ReplayFast.packedGroup 6 0x53a90f63ba908a3be89c6238903e3078ece0868d2e0a891f247e91ee51e943e521939249c93ee4b78b662db860e1378e4e2c683fe31d8c2635c8c0e14593be2f19456556937e59386622cd42674398f6e05884c204295c25488f82549874640d87661db903a069827e0e180d622295de57a94ea0fb90f64228ef63638c1e0aa91f247e947a50f939249c8b662c682660ce85c211b8a1e2fa89860868dfa13745c323788ea1a2816e2878d722ea851614e4267570838622280d606982661a285c1222c0d60698cba3478d8e0aa91f247e91ee51e943e52193924fb92de2d98b6e3938b1a28e8a363798df244791262eb82025a088371b986625c045c357084c257790c253a90f60fb82aa47e943e49c846e13ad5a6139c4460cd446f281853a23d83fa18344470fc803e56943ef15a8e850e1cd220e18349099d5c20058a820998d2213a43873bd95e9099c016035817a0e18cba34781a636382aa47c91fa51e943e4e493ee2d98b1a3938de637e8df20998bad0e1d0c20cd83ed09fd522549876e069903a1d990361d190e605884c204295c23b58f822c08dba153821a270823237e82a247c91fa47b91f651e943e52194664b292724fb92de4dc860e13783fa0ce84b212b804a07c801a04d815a059827e32e8d2233f8e4e0358c1e35e8d8635c85162ea8a862b88a3a0e18c0e55693be0d3964e515843222f96310e1c3560d4843200388c2587427f57a83f23bd81260d242333478e85042d0e605884c204282323748b021578ac628a94ba40e8e7e3a18d6254e42334398ed6548952606c82321d187661db80ce1398d82365827e52982223fe91f247e91ee51e943e52192ca48e92de470951210c892611b878e4c193e64f18c0e5b291c63208c720ed427f1398d7608c903a1db90361d1810a4398f6e05884c2549888a54e8cf238691aa1528a0609f90b62778ef63598ba109fd0f641590a60e18f022ec8ba205c809609f43873bf8ac20e188361e784462d18d6a1a288f5111cbae35c844609f44e708c903a1db90361d1952254981b204281624398f8213985c257991f251e93922d98b1a222953a33c8dae38691aa2e88bae1528ef62b0827e42d816a43d8d71222d5de57a96f239c905242286873868c1d170cd162ac95de4148349139c2321db8766033903a1d1952254981b2042816243994a647c947a4e48b6e28b84e634584eb29c95e9139d5222db82224398ed65328a3228d8e0a128cffa5d14233548952606c810a43981621308ed63e08a2a286854a15b898608c821e47891f247e947a50f939249c84e62db8a2e12894ca383834613744a3345909a128903d139cf82042823205890e61308a2a15b952254981b21528ed628684e647891fa50f927248e91f251e92ca033821e2618d823658e1638f84da0d0846a21e843232e89c653a44e7087898606c84e603482c20a68d8236591fa50f927238f834630393ba51c949246044e7345909a57790c258d8ecd0b0c21e034829a17c91f2300947a4e494c908ccffe2f3903d042d0e605884c2548952608c876628a8a1a261810a2be8c5e37e81b2363888a2fc8bd60b0864e3248605042c2324398f6e05884c21d98a1a28a9522139857627289d253a879e41595b232590b60428d2630f8c1643889dd139d52254981a608c90e605884c21d98a1a2618b0236e8dfa2b190563b385d218286063be879e08695ea22e82a232e91fa47b943e52192724fb92de18384de39386de0d18d7a361865e588423343981625488f82549823240d876e40e81a603382aa17091f247e947a50f93924fb8dde3638e4e37c8abe37a42331a1884621590e605884c2548952628a8a1a08c81a603384e60aa90b647c91fa415947a50f92ca49c84ea15d8c9b2728c9913ad52654881a64398ed636e84ea1e789ce1838432230893a2fec78e572932913ac8ba271878e13a8431139c232033952654881a605890e61308a2a286868621188563b58eea4238ef60aa91f247e947a50f92ca4e493ee13990561e788ba27189ca1e3843215d84eb4bd893a51a9325139d52254981a6439816213095de32e84e62c08dba37e89de35d8e4d139cd8e15d8b6639384ea1398b1a37c8bb508cd0e605884c228689862be823231744c3441894625790b6423879d08cd522363952606c90e63b5888a2fc8bd633780da37d94d24fa93f651e9346497939249d923e2d98b6e5328b262c88a360d18e96137940a08c93e6130488b43995223e085c240f8fbe4648ffe3ba95ea08e8bf91a1c162222876e2be8686317c96a1558a291a1d0e63b595223e0952606c8d8e1a185c240f8fbe4648ffe3ba95ea08e89c22fecdf614590b63938aba43d91024fa93f616d947a4d1939249d8b661368b1a0fe8d711a1cbf203686852bec54228a8e662fa895e1e7488b05890e63b5952254981a603382aa47c91fa47b91f651e943e52194664e4923a4fb92de4a9888a40c8afa3638b662c68bfa0ee83be39382ea3798d3e31f8c0e) (ReplayFast.packedGroup 6 0xa38b7a0058a7d0a4c55e3738e7e3a18d16341953a3568d622de84aa0168a7d022c1620a4808a06981b24804293058810a229856a0a483960b0955628989ca26087da5ae42c334782c10e5c56a229839636d4293058856a34788a604282920e5924228a88d2278845a20888263494397347903a08c8e8246095e90a4c16215a8d1e229810a0a482c340e82323a08d4e1258de10a4c8a628a8a2623489821e489e1022c16204290ae132808a15b854a0b08dfa34582662288766577903e3b08ffd099cdfa086893236780ce0a591f247e91ee51e943e521925e4b293924c691d211e848224286b21aa8df60ff84060b882ea16186620998f962938b6a2cd937e515940246593be3a5800e303833e2a8807d022c16202283960a4876d0e5c4ca022816204ad556399810a40f8f563ed8e9a3b0812a27c83963a095e2389909504ace66130408b13290ae058810a124876e04a8b9e4fa93c243f8f563ed8e9a3b280894fac2da0b5815a07e80120a353c3122888a0b4922f020828d2e7c10a34590fe3a18e823d58d4e3ed8de23a68ec63048db904ac10a05890ae124876e1328d9e49f922e43f90063ff8eca022848a22282d20948b9e008812948bc162132810a42b84921db8d9e0b682d605681fa008804e2e7460f18386b12e7c202058927e1db810a24c90fe3ef90063ff8b9e02289c23aa8ec23a080da32e8cf24f0883a4a7922e52192de20dc8361b8522f496922e11e84c60ee529f4ba929e52192c54f0ca2642d882642552eb49a92de13686e21b983fe1988f954a7c0da1aa86621978f961b992de4ba948650f929e48b927218b87f23c5843149fcd1652790fe2e58ffe3b18b05124c932367821a0b08dfa34594b65278de63868e2230789c21258c4e46e908222e849137ec21a24c8d9e03495e647c91ee47d947a521946649792ca4e491d24a9847a120890a1ac86aa2db8b660ff84060b982e21988eba2cd937e515940246592fe49f878e167884637e42c324c8d9e47891f247e947a50f925e4b2939248e92724c6847a120890a1ac86aa2db83fe10182e60b882ea1988a2e3ae82664208a4e0b08ff658b42c308682c1132c10a42b893236781622fd903a4268bce57980d208891f247e91ee51e943e521925e4b2939248e92724b7847a12086b21aa8b6e0b882ea15e86621978a360a484ca0b0d4ca0b08cc638387f210c44cb0888ed63fd808a5d18f9613286e517bd40246592fe3a5800e1e385ee2a393ab0cf807d4e6d2d654e8db24ddce1e39f52d73a18e823718db24acce2630750eb3fe92d637992de4e886e21b9951243a85de4e784324d186964ac86314b5cde64b192d652193f24e8939a43a50af05890ae480c76e2fd92014d2d28654e931336c92f33868e7d4a1ce863a08dc636c8e2230751ff2238a2943acd763538b6e3078a3228d8e2608e88c142bc16242b91fe058855e042903a4268bce5a491f251e92ca4e492424a190ea36d528746e89ca43ace1643a5243289960621d9575485cb1e2c9962143ac2223fe91c65cd8a8e2a28a922c78b265328d9255f8c0e4f0942e467800e16590ea1ac51ff05890ae157810a48087664858e863a091fe3538dc630f8c1e1e58792116888e38989e2287521754e8d2e36c82aa39f91f247e91ee3798e1e386947a50f948608689c23fe92ca49c92de5cd951213691c237d8b265745203058855e042903e3d58fb63a68ec247f953a36c8e7e4098e1947fce863a095e2460cd4e3718ca2307511b3458b1542bc10a02990ae3b18fb63d590fe03480ce42688a21d9950943fc76e2fd903d42bc0a6157810a420876e2fd82da0b5903e57b8f56025809a3ed8b0a3b280da1925083029930a034909a2c54edb30d802e0c0490b2428e4b19686a937ec6621978e960038f960cf862e3b6807d37dc57e24a4ddf4c1878d36ecb062c5808e2b34db728a8e6655d4d2742e95a60c38c3d333c42e4754cbf3538d6212b4c930c295a530fcec241b4b4720995e92c0d5e257a8afb3b08ac7223906d2b0c1a60aa443722391ba25084352afd06e1f987961e4845a12b8a1e278842d10dcc1e36d843629cc4b212b804a0cc4a0710d84b1230d2162e4408b2288646194808a1e687922078982286488b00e81f91a2d3ea4fb947a50f93924dd8aea2a38a8a532460f18c92ca51e92a1170c84618b451751a9615130d0b632590950f6c5b62c1427f2cd8c0e58a937d099d34a4d3946a4f993fa46192f64ed92424a18e96003878e303842216789b64209119058d13a042d52654890e605884c2042826635d90fa44090b65778ac65ae8eea3be8d2206c827e1d187661db903a222427f32e8a2a158853a0f68dfa1938e4e0358f864fd426704290e605884c254895260998a2a286856a153856214e8d8e06c8dfa09f8cba34883da39393f64d1920211b89c6273879e56c80d60aa446f08682a109fd0e605884c2042826628a856a14e8dfa548952615381b23638562286898657095de57a90c2)) (q (ReplayFast.packedGroup 6 0x20488b61e589e121ec3420ee46cb14e86ca0fa893e27296051abca2e2c145f317c83ea24f86ad186c75a258854e28a960622783ea27188e2237821a0a8817e1298306186487314b96051ffd13254944a3549816344c8055042d15e015408b03382a9015c08a1d680560428f8a3dd8ea622987fe21c8569015c08a1d684a2015854227c4057128887a0228f763e28ea63b596961d6810a05890fe2fd856e3ef90063ba823a38589c21ff883a22388a246e90b2015960636788de28f817e06f81d200780662a68abe32e8aa24e7938e4e49346521947a49d923e4e8936e13784da536834644382ea0e68f2a2304abf3a195e2314906d2a8cb662db8b222c98a3628e96bd2a6cd16039953528fc2da55e804218647ff1ff8a29015d0b246e88a21d68556076924223888de129957a0158619128c08a1d684a2058854a27cc6ca42c9555255ceba2d247ff127895642395ea42d8c4641b44a321e808a3dd8f8a3a98ed65a5875a042821a27c88a246e80ce22e81621288a5e2708e163fe966e5a091f247e91ee51e943e52191b649c92de4e88e3e13695125cb8b920cf83460538d462c886724ad92be51593e650091964bf935a4948e96003878e2a9841e28d858e06487fd128c21a4268bce0a991f247e91ee51e943e521939249c93a228f8d9e06884a128fc21a15792422618e1638f8ffa136833e0d1972e0538d4648590be5568d920668b6d27cc87a0228f763e28ea63b596961d6810a058898236781a2128903e3ba95ea42d8d0630f87961e489562788a19128c21a4268bce034829a47c947a4e48b6e5328a3628c8e0e1284983258855e28a487b022875a042870a21e913a15a487b022875a1c2810a21e913a15b487b022875a1c2887a21c854921ec08a1d6870a3dd956e3e28ea63b5969604281620a285e24268e6e36781a208780d20a691f247e947a50f939248e93d653283463838cc62a283ba322883a41c95e91c2c5f246e90b21abc9c658145f328a8a26273849d17bd4ee47c44c318886b10e2d00640f41e33378a3a28c8e4e0ef8d3e37b41cb273957504cd00a40f412b15581e1022c162022874604281323dc828a04a81b2072412b042808a1d181323dc854a27595562df88a246e88a623584c240c8129072c08a1d1828a04281ca2298d1e15a8a2628a89c627389821f587da0b0d5a6561829332c90b9072c08a1d1828a042829222881ca15b90fe28991921c28eca19141cb07280a6034909a54241cb24c81323dc8d9e178821e0b0847a0ff840212082ea0b882e60a691f247b947a52192ca4e491d22d98b6e2c8838a40f909a28d85f217b8a8e51592b607286ae15e859e191927a174946a46193aa003438b47c947a4e48b6e28b91ee52193a24648eaa38583890b0d25e499947a50f91f24e5829a2db8a2e420429302287460a482020b0821e178cbce403903d0b0c08a1d1828a04281323dc856e2fd82d20b5803a07e848a2e7927d0a4c08a1d1828a04281323dc8d9e0a4925a4979266521947a50f93a247c93965e1856e2fd82c2464900e3aa8ec63858b9e0e2843728c8b6d0b0c292497947a47c978643f429302287460a2810a24c82920b090d610d44cb4d192d9130ca261c5871e21d809618442c30a4808a1d1828a042893204c8f7236784820ba8ea63aa8ec610d900e38582c20e293464ec443743f903e0338bce59b83971aa970e47c438b3ef900e40c8b922308a863458b050b0c10a02287460a289320a492da1aa429302287460a2810a24c81323dc8d9e11e84060ff840212082ea0b882e6195829251592b60728e8e3d28f4e2d9939e4e5934650f927651f90f2411944a51a91864bd93b6003878e303833e26f8e1213742931d191964bf93be003878e30380660cf80b217887ee21186120a4871640389be3848a9a137807e49c943e47742932618e1241f84de203926e51993150a2c55e078d24227189ce46e957628a41cb367847a10083fe19d41333a88e9a4028fb62f8903d022c10a058808a2f88f725378ed60b0813215a856e157854a086893207880ce0a591f247e91ee51e943e52192ca49c931a4b781c9078c8a213241cb10c834226d8846175880e137912a1b941330b0808a3dc8ed653781622f8810a0e58cba3458d06347953a33c8d2e36a8e7e3798e1e38689c208e8ffa10d84ca13082922af81ca07881de42d828a00781323be908e3bd8389132c76640f8eea3bc90b61f38635130c93203684c216184921ac88464b192ca4b4948651e943e49a923249984de0e784823668879130c4c2160929e4ba884652192c610c44c303686b24b192ca4b392d2521947a519943e49a92ea48c91be49987f20b880361208a3e21e443720e88a210d80da24c84924a782e216083be1ac970e48c44931618f2a18343973dc8be20428e861c88dbe4228b010b0c08a3dc94de0588be2042817e0a4819e15b876e43f82da0b490063ba80820b08e8657895ea36f8af90b0cd16341953a36a8e7e3878d5a) (ReplayFast.packedGroup 6 0x13cbe21f484a20378162439804e3148b010e2c3ee39f810f3869499013c1624398ed62f884a203781b201387d201580a604380f60448f3a04d838a3858db60f7825e28c8a362c0823a3fe96ed0f7ce1602981b235d8d8e36083ee0f78a2a28988fa257894641a879e08e8ffa1fb936a10c8a922a292ca556947a4db8aed36dcf3a33696c23308db635d910a37094ca28a96064e3883a261906a521823a43a4db732e8cda3a040df01387d201580de3e08c5e25a89430fa960623888e625091463744943277902a12b40df013894212887d22f88afa03782d60b695ee44a825104ccd763628d1a0fb40df03780f657b906e0b4404f1f481322f884a201381624398db6314d3ea0e2404f015804e04c87d20b582da2f884a257b824e4618251185ccba3388e85013c1321f482d60b6815a2f884a231481fa013861658d8649185c7d204c82da1288be20b5815a31481fa01380122be86151c3c47a1369652496461740f950a192886e185870d314c1321f482d60b684a257b81ce025864a1f18eca1734abb0b8848128fc83a53d88ba465468b2a48ae9097cb6e4168aed04cc0a62f887d212880564088ce605890e63b5813206c8aba3ce848a22282d20808082007802209793c23858dd61a28e4e323910a469960631a8986532939e4e4934651e92764db954e1378aee0cf910d097cf3a21a81b2339825e28f88fa2578946124860e1e7857e1fb84324b192ca521947a50992324a8936e33283ba18b833e3148aaa2ba4abb04c8be212881b205890e63b580564088ce602987d2575903e04d8fbe401900a385823a3758aba323910a4698a2a31a883a53d94ca22e939e5b99195375cd763638c8d04cc16243987d20158c5e25a960637590f204c4dd725a95d603e94f622181ba23884b21298dd60cc51970ee83be0d0833e0b982e253f51935ca8b65460ca322bb506f44a8245408c0a62f887d2128805604580e603f886a0078136408817e57b81624398ed640f8fbe401900a385823a2708a3e23e895e251906d1b4c6d21e350231f480fe039801e04d8056045886a0298be212882d2080902209189c23fe8e1628f88fa46481b246090e625789463b5906f1e787ee10c92c64b292ce521947a519926a4b793a248c91be13786e61b88cca0cf866241b8b91464c0561f4811603f9022039801e09184a22f8918743c91832be912b40f90ff3d5902528fca3e28a50f3317896a28fca3e58150d703d82d5323ce7e3a18c8e34a908330589491f4c0561f4908242bd14615a508336d89c2128821a05890e63b58f822f881a61f4805640f96363ef90063bb8e16451846e15791f247e91ee47d947a50f9486519939246d92724b793a24dc8e3e13686e61b88b920d0833e0d1866241f80a603480ce2c2864a017954941fc3fe069906e4438aa222c8d965d1506f37e8aa64d5936251c93e6463929600385f60b88a4a16080352c0c13243946d34c0930650b93e646793c62c045b31818646193863616c86d1250c1ca0fa89c6250960541ac9ce27183ea1e7895e28a47d301587d2411d1324394dbb0a791c65cd91f22a38a8a2a48b262c7947a556957e4e49475366cd1a3a08dba34fcc9e2c147d334f8e162f884a2069821e36680563a68afa58d903e1f48fbe3bb91463ed80d63ce829e471973647c91f62a28a922c98b1e51e946655693924dc8b6e2bb8d7632e8e853edcd1a0fb8dc20d24f0f515921d1f4c89e19186361f48a29235c8d61a34ebb4a193125264def24c8d9e47c91fa51e943e49792ca49c847a1208df61ac84de0ff8406160969e0d49611366d03e3ef8c3e1288be2069805636680d23398dee0878e160a691f247b91f651e948651993924e893725cb8b923c38b262c78a8a2a494ca5568d7622c8e7e3a1962e3238c2234a4def0348fbe0698ffe1788eaa3e08eca08689c211b968247c91fa47b91f6198865a51e943e52194664b2923a4b793721b9840e3a593fe501947250b928e4c08dee37d95121e34def174864620e83ba0d0833e17d4d9b40f8f563ef84a22f881a60158d3e0878e1637b80ce21a808a471973647e91f62c8943e519923a49c92a63328d9a4648ea627096823b58e3e2e7833e1a58dfa3c9863137ece962a996d24ff4def34f903e3d58c3e2f884a20158dee02994fa54d94f62218d0233b8e4637e90263a68afa41a894643691a62774dfb464900a3b18eca2c2864a1808acd37bcd3e385821e2f8903e3d58fbe12881a60a691fa47b943e52192724b793a22e48db6270902638f86e63b583420cf83462a985f6378d3624f9929536dd03e0159192366d1323e04d3f40f8ffe0588f81349c5de17596cd337c0120a041cb28a81ca2894c534d5936251c93e64ff918e4be92963a5800e1e385fa19890ca3f98b2e3d44c3f45180552f8c1625484b9f5e191f247b947a52192ca4b78b4b54484312c0c00e2ca8c0d2becea23a68fb51c6c606126871a271868d2afce1e4ac41d3074801d2a6d3c63034a3f))) (q (q (ReplayFast.packedGroup 5 0x50f946649792ca4e4923a4a9890a37d8cca1c6893236782661aa86b2120865e16082ea1188f12400471b332855e18583ba0ef83421e392f64c1946a4f992064f18eda1c68b6d1f4d2864c48e451c6cd7e3648c0d185ccba33986163a08d763718db22db8c1e28b8d3d192c1e2013876e015876621a80ce1d1821a40e84a23dc8ed6192978647c91fa47d947a50f94664b2923a4c692a61c6893210c834226d85d60ee862e427880d1c6c21a5e191fa50f927248e91f251e92ca21a80ce1578dce1858e7e0ee83be37983420b7843223e830312b83fa0c0464b086819e1578dce1858e7e5908de648e92720ef845e0c0c9c213641e3013876e015876621a80ce1d1821a40e90361288ce2042952243981a63b5978647c91fa47d947a50f94664b2939248e93ee4a98cca0ee83be0d0833e10c87b60788d8e17382ea0b886d22d941e30ef8ed60ee834210c87b60c08b6e2d9895630d81e255f8ab237a43031ed8d7a3618c0e4ef93b6515946a4ca920624e830219685821a945cf2418e4915dc49a05b868d11bc57e18c41630d484dd013c05611b90ae013805636d846e05890e63b58f6e5488f820139032128805606987d215d909a2f38ce6034821e385829a47c91fa47b91f651e943e52194664e491b648e92724b793a24dc87f219285ce2708ffa5a08e3e13686e62e486620cf834641f464b06980d2087829a47e943e48e91f251e93923858ce621a83be33282ea5328d8231445cf03486061c6864e1f1864a2808a3e173849a04d8cdd1c6cad212f87191f4c46e0159146157446f013805636d81621f4804e375906a26190e63b595223e084a201581a6250821a11b91f247e91ee51e943e521939249c92de4e891464268bce3858ffa38f84da2e486e601d88061018a8a2a88d965d44dd75818a2625183e9250c96a2508a291f4c04e01587d236dd1462fd4b57173864921bc81212c84ba23887ca1e747d305890e63b595223e0804e128805606987d2451909a2f38ce6034821e385829a47c91fa51e943e4e493d621b94ca41d83462a28c8921bd1f6519937247b94864e880d20698ed63608d96314886e3fe973638a8b5622c4c530348ce621a8f3a5c8486f52b860625789465ce47d3058952212881a6013805625a8a2a581883a26187d247e943e48e9272451909a2f38dd233980d20878e160ef84da0b783fa12b47d3022846e07243df2278a29072c1ca52b886e55d404f1f4804e30f856d037c95e251879d) (ReplayFast.packedGroup 4 0x608c3e15a804e1db84a22f881a61d1821a40e805604c8f824398ed60e2829e47c947a4e4861632e8d1a33d91aa379944d185c38a15a83ee3a08d764698c6a32794ca3ed438b15a81e20c0d49636b949904cc18230f804e1db84a22f881a61d1821a40e876640d80562be83020a791f251e93920e28132385944d04cc56a04c96b6366438b0a791f251e939215a8cba0fb8e8235d8de62db8a2e3098d9a3308a3652f8ff636e430315a81e20c08d1a5268cf63948d522eb8ba20268ac90c0c1a60868e824a18de63888e1a2708c1e0a58c2237b426715a81e21c88cf63888e81078c56a0e24183013876e1d1821a40e876640d84a201580ce21a81e2099952243981a65e191f247e947a50f92ca4e4923a49c8cca0c085ce18583ba0ef91960d0833e0b982ea0b8865e1b48181185c86a033821a069978647e943e48e8cca47d94664a9927247c947a4e492ca3b58cba3398cd618584622ac8b062c48a2e011811e2da808253346171738d763608e723038de64f193e64c1861626d8432249878d185c4da137846a0d084310c0c21a157896a374861639f83be37982de0c04267078804e1db80561d9886a0338746086903a128864a069978647c91fa47d947a)) (ReplayFast.packedGroup 3 0x1231be8121314c0ae5b646b71ad975d182c60a5cf4b6b3fe91cd2cfccba5364ad341a8dd518ec72a18e47cf1f38ecd19ac9aa19a464b14e8649099cbba09947d32f087d1072c73607245f31cb85f11c2c72e1c2412b1d081292b2c5324e64a3f14c92d526dcbc6297450b1d385091d4c72e1d4495714b9115250d4e255b402b00a950d1fcc05a5bf471b32c95a91b4c9d61c7464b5818a2a27283e9109c26e007418312e84b20c1842600741332cf8ba9013c04e1d9876e40e818230f856a04c80a603594a22c48b160fb8e823278c4e185cd4e3074133))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(10,18977859579925),(19,29392927),(21,31514688),(27,1551944902757568103354948),(34,18697207161356),(55,25414924352),(56,18423238672),(57,18423255056),(58,18557980696),(59,18557997080),(60,18557997096),(61,18557972496),(62,18422714384),(63,18422730768),(64,37558921),(65,3753198353377147920),(66,16806625856),(67,15353593764888),(68,18406715408),(69,18406723600),(70,18406723608),(71,4829485113553425),(72,1764659490048934694929),(73,4829485121950225),(74,8254939215888),(75,14655665782828),(76,4294758820202978380),(88,5155431291612306439),(94,9570414252561),(96,2032534194166087301144),(110,18961152016),(111,18961160208),(112,18961176592),(113,6696046522080286),(114,11003718291484),(115,18959579152),(116,9708003416080),(117,18959603728),(118,18936248336),(119,18944636944),(120,7754868416086040),(121,7709486766120),(122,4970497480866321),(123,4970497489254929),(124,4970497489263121),(125,4970490098891281),(126,4970497489263133),(127,4970077782030865),(140,7754877017047064),(143,19229588496),(144,19229596688),(145,19229613072),(146,19227753488),(147,19228548112),(148,19228564496),(149,19205209104),(150,19213597712),(151,960891118021728278536),(152,19229596702),(153,6607558705176),(154,19229613102),(155,19228548126),(156,19228564510),(157,19228564526),(158,19213605918),(159,1912698756662859274),(160,5040866502393361),(161,5040866502401553),(162,6200708726545436),(163,5040866502401567),(164,8599859101773432),(171,23798816272),(172,28097977872),(173,28088537616),(174,28097976848),(175,23798813200),(176,1154252991244050540543512),(177,28097974800),(178,6203463699599376),(179,7329363606442000),(180,7330465534515216),(181,7330465534513168),(182,7330465533988880),(192,3988511431774477336),(193,20033320984),(194,24332482584),(195,28627449880),(196,24332536344),(197,28627503640),(198,28635900440),(199,28627503644),(200,28635900444),(201,12389538871833),(202,14588562127385),(203,14592727333401),(204,14592727386137),(205,14592727386141),(210,4114897281031379528),(216,20302281752),(217,24601443352),(218,28896410648),(219,24601497112),(220,28896464408),(221,6203461263708190),(222,24601497118),(223,28904861214),(224,12527246786073),(225,1092973412750784847974424),(226,7326883514974232),(227,14730435300377),(228,14730435300383),(229,18768482030604),(230,5912386911462501909),(240,24869939736),(241,29164907032),(242,24869933592),(243,29164900888),(244,29173820952),(245,24872555032),(246,7684513393078344),(247,6626778072240152),(248,29955759134),(249,7610839658991640),(250,25013026840),(251,7755433209004056),(252,7612490269134872),(253,7612490268610584),(259,11547563981557256),(265,9845441846302),(266,25139362844),(267,29434330140),(268,2768851194483897029132),(269,11687545154081292),(270,25139418654),(271,29434385950),(272,29442782750),(273,7612490269133336),(274,12802662612509),(275,15001685868061),(276,15005851128861),(277,15005851128863),(278,25414631452),(279,7088653),(280,107927898596164708867937537293031432),(283,5335924988919960072),(289,1623340277273474570),(290,9570414252569),(291,5912387875024154120),(292,932877741730191120392),(293,29718048888),(294,8386960923630638),(295,25414893612),(296,29392940),(297,6625677777377308),(298,7751577684219932),(299,7753502636451868),(300,7753502636447772),(301,7753501829568540),(302,7753502634874908),(303,5040866905046545),(304,5408018042744754700),(306,221997),(312,21649759774),(313,1021989836165184587315736),(314,1996073898760126085656),(315,20843404830),(316,29971263006),(317,29971258910),(318,29980702238),(319,25675243038),(320,29970210334),(321,29980700190),(322,11003717767198),(323,1755725194337095007257),(324,7821946428922910),(325,52225928244),(326,7824008819579934),(327,7824008818531358),(328,7824008013224990),(329,21616932888),(330,21616932880),(331,21625846812),(332,21634235420),(333,7330462820741136),(334,21625846808),(335,21634235416),(336,21625846800),(337,21634235408),(338,21634252830),(339,21625845784),(340,21634234392),(341,21625845776),(342,21634234384),(343,21634252828),(344,21625843728),(345,21634232336),(346,21634252824),(347,21634252816),(348,5669154840654353),(349,1126084921271727211174957),(361,24336685096),(362,22180812840),(363,30779136040),(364,1126057935844047890962984),(365,29316411464),(366,30779181608),(368,5335924918588027400),(369,15690221247017),(370,15692243208233),(371,10559372395821580),(376,12109685496878),(379,146193),(380,11003718293528),(383,4294124264530401320),(384,22449773608),(385,31048096808),(386,2208553940563670404648),(387,960313529166191400968),(388,15829951122473),(389,29988596948),(390,2510777061485199765521),(397,4113769177797909032),(398,8140258641729576),(399,24873603624),(400,24876749352),(401,12668049639464),(402,12942900739096),(403,12668049625128),(404,12668049100840),(410,10633247444450827),(414,25143565356),(415,22987693100),(416,31586016300),(417,15353221529678),(418,5912387943743623175),(419,16105366950957),(420,6626778072240158),(427,14871376203845),(429,6027943662344232),(430,44911148),(431,49632812),(432,6380482648375848),(433,46471724),(434,12103229389848),(435,2253895970293460260904),(436,4293630996131109918),(437,16454854680111),(438,6450856211795998),(442,23801450030),(443,23801437742),(444,23800389166),(445,32124522030),(447,32124509742),(448,32122949166),(449,25679437358),(450,11011239205932),(451,444752118623041405590540),(452,6697148185386030),(453,8386960924691502),(454,33191431193),(455,8386960924679214),(456,29718265932),(457,8386960118324270),(458,23768619048),(459,23773338668),(460,53849148516),(461,23773338664),(462,23768616976),(463,23785921576),(464,23773338640),(465,23785930798),(466,23785921552),(467,23773337640),(468,8386753396235308),(469,23773337616),(470,23785930796),(471,23785920528),(472,23773335568),(473,23785930792),(474,23785918480),(475,23785930768),(476,6232106945761809),(477,6235405480645137),(478,6235407897090577),(479,6235407896564241),(497,12461891194920),(499,8632839211342376),(500,11008021663772),(504,58120739852),(508,26479966745),(511,31776812),(525,1427171052375204763540484),(539,3969900831288924188),(540,6697973597617180),(541,24878313536),(542,5047131663079584264),(543,24878313512),(544,25013055512),(545,24877760552),(546,4970498160351773),(547,24877789248),(548,1755724947632560815129),(549,24877789224),(550,24877789208),(551,24847077400),(552,24861769768),(553,24861769752),(554,24861757464),(555,6521639957451289),(556,5912986970615722504),(557,6521639972131353),(560,413738409906937774252933520396),(565,16105769604141),(578,10563909492431372),(584,3172514652515380),(586,10563908686596108),(591,25416204332),(592,27946671148),(593,25416235072),(594,15353758916127),(595,25416235052),(596,25414924316),(597,7823801295322140),(598,32939272828),(599,25414662208),(600,25383950364),(601,25399689260),(602,25399689244),(603,776189102938478349316),(604,25414662172),(605,25399679004),(606,6662652323715613),(607,3753198352849714192),(608,6486031993952284),(613,5155429778844294151),(621,12109680775212),(625,25684639790),(626,25684639774),(627,25683591214),(628,25683591198),(629,25652386846),(630,25682795550),(631,17212676077692),(632,13150432288287),(633,12875389489689),(636,6203460726839326),(637,25685221952),(638,25685213760),(639,25684173376),(640,25684165184),(641,3970885993975846940),(642,25415729728),(643,25413632576),(644,24876761664),(645,6697974700785728),(646,13081981837376),(647,13081981829184),(648,15277223876680),(649,13081442861120),(650,12944003907648),(655,14871349443612),(660,28640057416),(661,30787541064),(662,26475796552),(663,14317302881324),(664,28640086600),(665,30787570248),(666,30791797324),(667,28640086604),(668,2032967527645034592281),(669,14595004602953),(670,15694516230729),(671,15696546564169),(672,15696546564173),(678,53979163732),(680,3064000227285177473030),(683,28909018184),(684,31056501832),(685,26744757320),(686,5119330265992534021),(687,29986177054),(688,18702044242440),(689,4421564265051516992),(690,14309782469660),(691,15834254478415),(692,6203461263711256),(695,726763736479606675888936970),(700,29177514568),(701,26761040456),(702,31037102637),(703,29177483848),(704,14317306044462),(705,14871376267336),(706,14320277721160),(707,14870033535048),(708,14871376236616),(709,14871375712328),(718,29446937676),(719,5051674850635043348),(720,31598679630),(721,14869090889336),(722,731608921402603915270429708),(723,16109670306893),(724,7825801953181726),(725,2106177620009804651048),(730,10631117140679185),(732,53316172),(733,54860364),(734,7754882674137164),(735,6697698728116254),(741,32136597070),(742,32130276942),(743,266445915947056181081807884),(744,8389164251319374),(745,2051523063031773305933),(746,8388201372261454),(747,8389164251290702),(748,8389164250242126),(749,8389163444935758),(750,28076710988),(751,28071991312),(752,28076710984),(753,28080905288),(754,28071989264),(755,28080914510),(756,28076710928),(757,28080905232),(758,28076709960),(759,28071464976),(760,29399104),(761,28076709904),(762,6592143471706142),(763,28076707856),(764,28080902160),(765,28080914448),(766,42562251828),(767,7361309690860049),(778,1624433191829907972),(783,29409856),(788,3101663398208007),(790,10559441920610828),(791,6486035752040464),(803,1040841974182665972366873),(804,3897596462251915288),(805,32805580920),(806,25682804766),(815,7861189816166428),(819,4006914924807207964),(827,29181657160),(828,29181669472),(829,29181657112),(830,33214540982),(831,29181669400),(832,29181132872),(833,29181145184),(834,29181132824),(835,29181145160),(836,29181145112),(837,29156753480),(838,29150449688),(839,29156753432),(840,29156741144),(841,1913048671935287847),(842,7649743197213209),(874,29719576652),(875,29719591008),(876,29719576604),(879,29718003788),(880,29718018144),(881,29718003740),(882,29694672972),(883,29687322652),(884,29694672924),(885,6697146832158744),(886,3392347018771046925),(887,54239194164),(888,167719),(890,436558746417932547300844411404),(893,10563908686598668),(894,1913121931467460102),(902,29988012110),(903,29988012062),(904,29986963534),(905,29986963486),(906,808082850404388673848381966),(907,29988002846),(908,29986954270),(909,15353758925391),(910,219921),(911,10068167585704977),(912,2256064832194493457),(913,29316399176),(917,29988594272),(918,29987545696),(919,29987521120),(920,29985423968),(921,6450856226488350),(922,29716988512),(923,29180117600),(924,15285308465248),(925,7826077934239840),(926,15285308440672),(927,15285306343520),(928,15284769472608),(929,15147330519136),(941,10563365377169932),(942,7329357416118296),(948,14595013281865),(963,203543),(968,221969),(985,10068167988358161),(987,61667440),(989,61661228),(990,61667404),(991,61667372),(992,60094576),(993,58120738824),(994,60088364),(995,25466945),(996,221999),(997,1913047914542535684),(998,60094540),(999,60094508),(1000,32544812),(1001,16110992024141),(1002,16110992024109),(1003,16110988859949),(1004,16097164433965),(1006,15684847573549),(1023,32137863246),(1025,32138649678),(1026,32138649646),(1027,32107437102),(1028,32137845806),(1029,7329361185259550),(1030,16455422239311),(1031,16455391551023),(1033,16455422221871),(1036,62759536),(1037,62743152),(1038,54878832),(1039,31998435440),(1041,60355184),(1042,466365482272697524846083469364),(1043,32943437944),(1044,32939243640),(1045,32930855032),(1047,25303961345583),(1048,33208233592),(1049,14308704016424),(1056,15353221783071),(1058,33212444280),(1059,33212427896),(1060,33216098936),(1062,28080914504),(1064,7753502634874396),(1065,33216115320),(1066,33750349436),(1068,13012842872876),(1069,33081618552),(1070,16937797120120),(1071,354278554875584761215648797700),(1072,14867732951104),(1077,3753198353671270416),(1078,33746155132),(1079,33750103165),(1081,60356720),(1085,65923708),(1086,65911420),(1087,32138370607),(1088,64338556),(1089,64322172),(1090,58030716),(1091,794599677059715577350),(1094,7331836697034824),(1120,5912387944550011400),(1122,3429327311327484972),(1124,3063819872193850120198),(1126,3736566273453140),(1128,146201),(1129,29718280288),(1130,7825664531036256),(1131,54897675268),(1132,209703),(1134,25013055552),(1136,10633247444457998),(1137,1016267061891960412168),(1138,4006738109586792544),(1141,7824008819584030),(1144,18702309007884),(1146,36107193348),(1151,6627123842314304),(1155,207637),(1163,5040866905054751),(1165,5335820604436400136),(1168,6697146831110172),(1173,209691),(1185,7614139522391068),(1190,1915585279571586082934790),(1194,152345),(1212,7755639384227918),(1218,14928257753609),(1232,222017),(1234,7329360642087964),(1242,520421240262617160227848),(1245,7755639384227870),(1274,257917826894305152718761376272),(1304,215929),(1312,211839),(1317,7614139529740366),(1318,29316399128),(1319,7821941851331656),(1320,14925022110217),(1321,4906149465873981964),(1326,4421281137459476505),(1328,52762799156),(1329,217933),(1333,7754877017047112),(1336,23785921580),(1337,25013055528),(1339,213789),(1340,7326051888013833),(1341,25013026856),(1343,2044411414842372),(1344,3172514639907844),(1345,54360804356),(1348,10633246907585038),(1349,5444222899332078094),(1350,54251801700),(1352,32563276),(1353,32563244),(1354,10562258344628748),(1355,213837),(1357,16453000564808),(1358,29316411488),(1359,29987809479),(1360,16935775434872),(1361,3879580619290755096),(1364,4371121380014096),(1365,6626778086932510),(1366,1624327023068713990),(1367,1624323718078796806),(1368,16934299037792),(1369,6484939752149016),(1370,6975867653754896),(1372,3897594328712753168),(1373,25414893596),(1374,6626779440683052),(1375,1840993006346082891),(1376,7614136310863944),(1377,1996109927694583479832),(1378,1624253486774096900),(1380,3879580619014945816),(1381,1996109926181137038872),(1382,50166457),(1383,29987812052),(1384,58571481),(1385,7612490269141016),(1387,14317306044494),(1389,221993),(1390,215833),(1391,18769157584952),(1392,14661977174040),(1393,53702323252),(1395,15242400590744590),(1396,1623340277272950282),(1397,18557980688),(1398,211759),(1399,32805843064),(1400,33081634936),(1401,18701502128652),(1402,33074278520),(1403,18959841296),(1404,171793),(1405,217873),(1407,199451),(1408,2199385563834055433293),(1409,13081979732032),(1410,168721),(1411,53823933444),(1412,1515040714233744388),(1414,3970675432255189016),(1416,1624327502081046026),(1422,1623338487206382596),(1423,1551944613963553055969286),(1425,1173121464875097096),(1426,52884409348),(1427,5442533016396372999),(1428,211743),(1429,24605645864),(1430,13800536194722870),(1431,53710728276),(1432,217935),(1434,32110600238),(1435,18702309007880),(1436,207643),(1437,11688164568896012),(1438,29718280220),(1439,155409),(1440,1983768502569540616),(1441,57046998028),(1442,7825251418840142),(1443,18702313202188),(1446,211791),(1447,1624327501274688004),(1448,54910282804),(1450,18701506322958),(1451,215881),(1452,171807),(1454,16792279891992),(1455,3736566252440580),(1457,15354145077344),(1459,3736566265048116),(1461,221983),(1463,1840499873618070532),(1464,974609241063820292),(1466,15353593740312),(1469,39609461812),(1470,33750086811),(1473,6020685854425256462),(1474,52909624420),(1475,213805),(1476,20638004697612),(1477,16448426413097),(1478,1839513059391458822),(1479,7331974135975960),(1481,3571080736589226505),(1483,6020685853350182417),(1485,1016267062166838319112),(1488,19229381252),(1489,136415634163953248614003251208),(1490,1551282683235544582),(1491,9611801540703246),(1492,1624327501543124486),(1493,2106827407192564472392),(1494,1624327501544697350),(1496,6200979303185436),(1497,25682804782),(1498,2199385245997601430605),(1499,3026944468675977317384),(1500,4295288037767191630),(1501,217903),(1502,215849),(1504,3915752013915287648),(1505,9572970066615308)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s652023,get4 s652023 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s652023 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x229853a28744e338e944240b44632758e3613892fe275879a11890da23b88f216d872633e852257a8a121468ca60714523328852133ecc1e33e93c1118c4e227584624ee8a1e42489de37c93c745391a537ccca232c851d288cd0e1bfd05257744634ee93c213889d61188e2e146844223a85b61c995e24139011118d3c21388fd645392fe1d087362758a1e22980ce20e93b640597822af8bda1468e7a06983fa10a8d7646994a631a91f247d8e3a53b952e5de944211d902e0ba8f0a11844e34bf87421cd93b6275820209e93c61bf83fa13b84e213d842a11088f2287819e16d883a2298fd603394a647c91ee47d8e3a53b952e5a6977a5108a2242490523078cb62a18b9237c910239e4a233f589de35d902e11d8f0a45382ea28891a631a84614f1c9d638dd1ba4ee8a1d1bfd2fe1d0827a1bb86fe09b82021cd93b6275879a23d90aa4368fd616d93ba2878dda22980ce4f291d637991c62a193c6328909638d8e9a4058fae2f653cb1c6838e32b93c75788f024138ea54bfc9d645392fd4f0cd0e41495e1224c86a2244ce33e690112b3cace2c348930338ce20aa83ba56e91f51a3c01a224417705d868d4efc1a23e852af21a80ce4ab862d4edc72e27593b64eed14e15253b725996054bfc54a58152af4ab8e3a0aa507b3548b4d38ccf3a0358aed109c262109484b05692fe00481f102fc0be1608e320a7480f21285d641e880d489c54648953af49f86254c4ce724c48bad47ece7e47e8e854eaccf23a08ca255853a31f990b92aec1922ae410f1598e7e0438e8536ecfe236e539b17d841e59c92954acc5524ac539714c8a3e4e4ce7e4e3cd022af5387024801d477ce2614f91dd148ccb2148538301392cb15292c94ddc62e18c85de16195194dcc2e2583536f26485d61b953630d980dd0d8c53a0d891d54d7c1125c7423708d85da1b9454f23f8ddd116c54e0c2845a12e535b10a88f54d3c58618c50eb03990e94d1c882149844504cc26a04c532f26e85d6461532318c862e176927d4c7ca8a3318ae94c6c40226a84d94c5d0522af53132ce95394c3d1621db53070138549463ccba39c497b1e4897933fc4de0cf918d139d5c23258cfe0da959241584e54c0ca862e852ff05682854bec03a04752f703080354b5d2d637752eb3fc95194b7c6621aa52db16186b14b5c65e54145f315a85f113ec4fa58152d34dd94994b3c6da55d86914b2c3e239f52c7080821a0f88bad2f8d52244f8be14b0c2de01852bb39489961e3522b48a85f51a1ce221a152b33468e854a9c54a2888e2638787223918e854a8c20e583529f1c780961c55293005801a047528b144851e2388451468d1a20ef4f9718c862e1618f954a0c732546965e106950549fc58215f94fd49dd77649c526f2288a1917fc9da17f526b2a38a92546858618c862a1fd85f92d5c8562d5525f53990b5207c81e20987ce42d51eb462879d06dd1ea06d52174858359494d22a17e4e3318c977a47d4183149818138bce2e38c8c1d13ec4fa12b524714e8dd6192923f27480dd48ec3360048285409ce9e3a6902548cc35e0ed4603180826e126439710a879d082c20a061865e0e582a148ac00e4a3519b2a29199489d2261c88cf23898e81489ce8639f8e1e54e521f0d785fa485cebe488452b14a82d11a3c8ea1a3521308a92030ff84d947ece1a54e51e70b880c60ef418f197818e1aa485b2168b570b983bd0a3c012005828d1f1cefe1f18b55090c2da0b4824257551df33d8e81252cc123058c422528e75476d02a4af51d346e8a19356ce8639f8d5a54e50f302090f1473c7121c78ef240651bf59580de28641eb004801a07a51b707581c2007519f1329445465ca9a5179085463c4da13783fe100834253f51871b9862e5de92e544acc322a64a072288c950dccf1a3c187310dbc54e0dc836e3079576281879d445c7ce5774ed354e8e863b48e8143cc04600742470b482da094824643ac0fe00750d73458e7142cd53a3a04ed33888721017c05e3b450af15890d51c1ca2642c9605048c7060484e434568e41427d32e484507f4cb928941bd32e4b0506b4cb92292a6d3e62a6505b4f993d940ad3e64e150234f99361400d3e64d34ff74f992253edd42e5074f7350b93813d4d42e4d74edb50b92813b3d42e4ae4ebf50b92913a5d4565c24d4f5158d4d1e3d4561e34e535159649361d4723614d3f51c8d3d003d4720034e4f51c946d392d4724914d7f51a8d7d37bd3f24eb480f519880d1efd4661ef407f519807d1bed4661be4dbb51e8db936dd47a36d48cf51e88cd055d47a055403751e8035322d4863224ccb5218cc936ed42a3d44db75048ebd366d4163af4d935038e95361d3fe3a54d7f4fe8e95322d3d23224c3b4f38c39303d3ca3034d4f4ef8c0d34fd3ba30348cf4c788cd337d322233480f4c5880d1efd30e1ef478f4bf878d055d1e6055407f476807d332d1d201f403746d80351bed1be00d400f463800d0e1ce9a0e145b33a685b1) (ReplayFast.packedGroup 6 0x3c8f76069883659f978512ac05a2f18ffe299911a1f4914a157432f0168ffe2998bc603f911a0148b9a0cb914a15b40632f1805a0148b9a01880fe151832f40d82d5018cbc6005805a3ff8a6603b806214c87d103bc0ee3468b15018c0522ac8f760148aae2ac805a3ff80623458ec257895de0abc81a42540632f180522ab8ab20168ffe2e582ae43989320058be207d832e0338d9e30781a22998b9a21a914a2d4854a4b28afe355806214685be32640632c5806232e82de46884810cbc05a3ff8a660148ab20058be203c85ba3dd81f601890360cb87ca19442af01680522e58aae2f18d022d4913e4698e71016c0522ac8aae0058bc6439805a0ab8af23078a622c580f204b8b4e0f88b522f8903e1dc827a12a8bad2d3d13e0134af30168bc63868af20138b512d0c53e3a04afb36c842e4904af30148ab244f90e512dce1a2f1949e39c857236c42af0168bc60148ab22ab80fe2c58a662988ea63078b423868bae40f82ae3a0405b2f180522ac90e6345903e4c38bc640f80522ac8f763918e1a2bc8afe4398be206984b64e087664c1874636c8d5252892c624c829647c94ee5c3971201644b74588d15016c1a60058e7e1f48d7607d92c212040530168bc60118d160149045016c05a3ff913a3e0405b2f1804601680fe50f8b0a2ec9466298959d12acf5e2d3405b2f180520118cba0168ba212a8b0a0298be24398f5e3628ea637a8f8912acbc60168ba20148a663d78ea5016cbc6011942e38b914634340532f180460058be23a890062be8b0a28b8a6201680524fb9602307944e51984aa5158ba112ac2022f890063a88b1a41e8d6a36384aa12d903e4558a0d363cbe236381a22d787e24e754675dc8bb1513cbc62be8b0a29893ee513945750b8e2d513cbc640193ee2ec943f50b82594fbcbc64018ea201180164fb8be12bed0063a88bc60118cba0058be202980fe00f803a2be93ef3458e463868ba241e914a4e0524314c84a92becbe250b8afa4558d8e35d924214b84b92bed0062f88afa37a95252becbe22be916e1284deb2b081a647c95f654b93ee37a40472c480462c1542f455804d50acbc62c494272ac90e51a2c3420d194c259640b702d86893ddcf763e28ea5507cdde49f950606b86b1505c0ce4ff48df5818a2a20488dd21ec84621e462718b86263ac857e5b3541348883594fec14a2329621481c2fe48393fa4828bb613784da0ff8402584835248153fb26f93f92edc2122ed4c5b2498c59481c2fe5a79206482840614589be13584da0d38bb5503cc0228c963d237c8de278540b28e8aed4bdc4060ff81a2443965e4bd960d38dc15238d54072aa8a362b9509f42791ae0ff847a11d89260bf53cf10094054e1c3f60fc815a0129385039c2d60b480e657b424709195ee03982520b552433628d8e25a482315592410a4c8a628a95a60fd80864f388220e487da0a454072418479500c5622298a251ebc47a1eb84814ffc21a0a953fb26c8ddd4fdcd1e57a5363287936214747af1eb96e14fcd10e2db53e70fc93d34508d1d185c3ee1858e814f3ca2a28988d2208879d329d13646946173298615467c1b2417919e1ac53c728a8a1e41dc9e21d04cc339e8d5e2774c8b3308a8a41d8c894eecd1e08c96c63a041d32fd8e8506fc1be07453b744f95254d6d16e54952d719692d5344c30e34483f54bfc8ca05294fd267c99e08e84d949acd3230b8c0d38dcf4e2cd91da19d4ddb4528d1d35bcbce46a4bb7081960d205d6ea14446db27587421508a25027d14e1b68abe0279142341409f450809e1b68abe25191ba1bf46db4ed809e037854a1b6896a2758d6e0ce88160df83662df91a61d08e7a06780ce32e808a47d8e3a56e977a5ab94420ed83ba0ba886a345953a3cd8aea34b93ca2a18dda09e851a35a902e3ef8bb5376d31e2a6929649a4d6f02780de15286da25a8946275851e47582621148dae35b8e791b6c7361b64d6f09e8fd6027896a4ed82560678202528829e38e94424508d1620bcf3640b46f70da83d21bcd1a639e46eb35b89dd027d14202744632778f5a438438f30c83bd027d2fe27584621bc809e4ee852228791ba21d88f2143409f4bf84621bd86ea1bc85d21cd8742275852203393b6376819e20b914e1528a1e146851e20e91ba21d97820fe843a027808a39e838e18491f247d8d763728c6a32b8ed63a894ee54b977a11d8b662db907a18b82ea3ab957e2ed482f20b93c627790524538abd376c52e287935a46e482f4538e251bbc82e3be8ca24254463275846238d44e352e89dd118d3d24bf87361188f361d089d614893b61bb842a23a819e57993ce13846ef4bf87363cd874227585224ed88f637686ee0228e3a510902e3f5914e4f6c54a0f885194f4c46227588ee23c93ce4f453d70f88e794f4d14e4f44ddb067852e37653d327585224bf87421cd93b61528dda3cd84e202253cf3ef8fd609e87254f2cfc240b4df320180725d245b70ee840e20180725c64523)) (q (ReplayFast.packedGroup 6 0x2e8a8233f84de1e089260cf8b9e48a4a833728ede3798e1238582ae2ee80d23c6837239c951a5978cba54182ea01c83b525dc9c20868fda4539136012877a0a891ee57686e219891c237286e659481860f680021f18976454855d1f1cede13684de42f833e0d18342301922a3c792811dec18645391360f6804a3f689c2086817e3548dd21de91ee59495da1b987c6069915225a855e12c83fa13689773798e162ee8e7d1f1cede4538d52374817e00089c20868976454855e12c83fa13384da0cf8342385922a3cd87d11ded14e44d8d52061804a00094164ff80a6034930a02a877a0698976454855e228874e28a477b37481b62f68f7a3a18b125608b161578a561de87c63a9418744d8fda270821a2a086e24bb8e3a0a8818a0618fa12a0c04a086814a270913604f968649c84ce0d0865e3e8813e19b815200283da44d914e3f689c20868fd20a88de638591f247b952e57686e63b786ae3c68f363618d891abcd162f090d635d91a62d78aae1ab4a470ba82e624843db3f6902d0abcdca2f68d1639c8e22386868629483da28893c22ac82ad046ca522968a562dc811a1a18faa2c495363d68ab62ab8bae0078c1e05a8d71046ca522958b722bd86863ea8f562e8404b44d914e086804a35482a247b9152229856a5948d1e57090c257a84ea32c81190c6cc6257742331e4831a561411b45389c2086833a1378de63298e79012d13645385523478dd239e804a45488a60bc404b45385523748d1e39e87a60129152291404b45385523748d1e39e87a6358915225a811a32f804a12c411b1548dd23478e7a3588c1a08c88a625a8a2a33084b24138b761b181f22ff8a823eb87760068ea20468acd291c8a63478c4230747a730490810bcce1a38895c2307427f45091363478dd239e4197381841d064c55e1f440bb1018e0613640271fd88060ec40034538fda270821a00991f247b91f638e94ee54b965257695ba5ab94421b886e60bc8de63848e063858196133880640b9152450913629181923b78006000827e3728bba09990d639c80ba5578f3632e84720ef85f622f87a65bd427f0018c862188f4e09f4a473b78002374855e52791fa39e8f360308bba32e85f628e8de258f48630bd8d9611d41970bc84c6270821a3f6802647b95da1b888ca3858e063848de647d95ba47c952e001914e454914244d8e4a06586622188c862cd937e4e28d4e4958a461078d962db4863001800237282662ee80ba39c91fa32e88621574e4b001861e3e8819a321cb622d98a3a35d8bc2435461f3d386724768b350bccfda0098e3a510902e270802647b821a59484da44d914245483fa137969a47c952e45382f234b84063518d3a54e8dd225a855e3d1928612c8bba05f8b650bccfda47b95da1b98ede1b888ca20191f656e948200180023938f4a44b8c864659086514945e5168e4a5308ff63af841e0bc835a17d81920338b561878c261be4e4f3f691ee57686e63b786e2232948247c970e0008ffe3c68f1e34585f6228928e57a8e4e41c90d244b4fff23280060008fda1cc8d863a5924e571928e4ad841e17d867206489262d2402708682a200993fd3f4c13e052974e0a84fc737b8b913e2ca922a392513d7c84e5714f473f58e165cb4e770cf84dd38bce0e2a2936937ac6e21b986724ad8e9617a8e51354c1a22f8819e3544d8f0cf9229362d28e17d4d6b4568be1355cbe2354d1363e843df15a83dd343cd7639c4d0344d8be1310cca257a4c373458bda15a88a60fb872236a93a930cc72e19e95792e6c6de1b98f4619c492f243892e37748034598be118ac4da20084d1168c62e18a87aa1684b9741395e12d3c19e4ef4b4338e94424174b0b3b9807a5b7486355783b5130cfd63858b9100bcc3600b969d0d4c8622178d1d0bfc21e246819e0bf885e56f97850bfc19e246821e0d482a247c95f638e970e4cf94424b689ee0bf84c22c24353067891a0878be20a891f247b94ee5c3952e5948b4e13684de10183fe10096a22d083525074b432f882a247c952e53b8b412d3cbe23808e0e2bc84025a88b433038d962db8c361204af311e84ce11c8d965d480025a742ff067891a08782a247c91ee38e94ee5c3965251082fe2bc8f0a40b4b0b3f1902d2bcd51a1cc95c610093ce13684723808e0e44a42ff3f4951a1cc86aa1ac920e57188ca16093ce11c8c320bf497b1e68979299ca8e4664a630068ab65da45ef2c48c422c2452b57b852916fc5ee11e45bb3868db239d454f0f88b410cbd0360cb80522f18be23dd8f8a2ac84aa3918b1204b834912acc1638694662a08ba205c97422c2432f4d687590a5c91215340f31d9976103bc76e15082d5018c18e1738421014c05a01894260144063457916e015405b0148ab22f1805a4038ffe3aa8a6601889c20cb80ee03c904644640f32f881a20868fbe008801602980f20a591ee57688363dd40ef016900e018832e0868bc60058ffe29980ee2708eaa0148fbe2ac80222f884aa) (ReplayFast.packedGroup 6 0x3008356481802a1eb89ee079892a0e243a3354804a2f8813e08682a247c91ee59489c2136952e02b93f10a6cbe23798e12385877a07893f211e41e323e83a224681e500bc04a2f8813e270821a0a68d5206582a647c91ee47d94ee59495da5ab80ba00b878a1e184024c684ce3848e160788af223e89020e8c7660f741e31008be20cf834e01f965e3d481e258f83a211c890201341e328d955a19a81b73f992e901fcd960ba847500bc21a270829a0128be204f82a647b965202e91f65ab95da47c952e0658d521ab81b600b81e2384807e133833e0d08dde0d3d02212a407f3848de62f395ba2f889c21318436377834e1198a3644385e601f86e62a58fe654644672db8be10d3cd76119918e0ed41e313783420d18436377402f012829a06581b62f386ae08689c22f8813e0a991ee59480ba57d933e47d96ae57691f254b94ee35485ee00b84da13783fe1fe83560d3955a2db8d7611a89ee078402f2f889c202e8de6384877a1ea84c611d802e2db47ab2f896ae17b89c202e84ce0ff8b662db8a32443965e1798f721b98fe62cd477b2f38be235d8d9e0e28dda39c45ef27080ba37796a2571902a3fd8ebe17b8e1210dca9a365843517bc9c202e84da13783fe17b86e63f98ff22cd8d921b7ca362d845ef01c85f60d68c7610341b708689c20a6804a04f82a647b965202e95da3858ffa38f84da1b981b620185ed1abc21a270829a012813e0a991ee59480ba1e086ae3858ffa38f85ee06d84d91abc04a06581e6012829a0868d5227089260a991f25c3804e1ac87aa59145ef04f821a0a991ee5a695da59489c23858ffa38f8b921b980762a385f62a292150e9c57a191429b0128be204f89c208682a647c91ee47d95f654b965257695ba5ab933e0a681962f3804e41983a6069859a17b8de63848e061ab811a37788420d083ba44f8cba3748e71046d6724088a9a28c8cd22b8963e002807604646af44791c117bc9c213684de0cf83420d184b64a58dde19691c21b78ff217d459b214891227b44b7408841a12aca9a334940d106c41a34e8d465418a3a2d743db2f383a71548eb90e1c4ce23281190cbcede3b98ae50a6c04a2f8813e08682a647b969a57696522708e163fe8e3e5cb8b9213696821b98b262c78a922a388ca201939906dcbe2354829a47b969a2e48a8a2a483fe5568a8e5cb8b2247d96ae56e91f20d0955e06d832e2bb8cd25d192f65628a9a1668ddd0cbd52e3548be20ab8eb24bd8d962a842af361941a3cf41b733988b221696cd061ce9a2ac84aa3918b1104fc21a270818635482a247b965257d933e5a695da065804a2f882ae13684de4c683fe0cb813e3fe972e2e486e21b98b2201d8c8206d432f061821a35482a247b9652270804a06591f257695f64cf82ae13683fe4c684de5a6970e2f8832e3fe972e2e486e62c880763208ee62018dfa2a9935600394c216589261ac432f012804e0618d5208682a257d933e01281964268be2270914a44f891a34589ee525883a15c8a220e190e50abd09a2f889c23798e1604f804e452913e2468d1627b8e7220e8dc246995de2ab904e0d241b73b986722a990224af4197012942d061c04a50b804a2f889c2086909a0618e163fe804e0658d1644f8dd24ac8e721e981b60a991ee59495da5a684de1b9972e2e480763208ee62c88a8637e8eaa0d241b72f880a653c8b120698a860a895f22e44197012914a0134187064913e064914a37487d2154804a064909a34584b639c8e221a18a224f09526206909633e8ab240f85ee1dc864104fc32e26d411b133819613740ab4bb8e3a0a8404b45080030008fda270821a01281865118f223e493421b886e617480aa0cf834204682a250593fe06281a648a80a60e98e8a3a48dea22e88be53989ee1d3864d046c04a02a83420cf8fda08689c206194463e486e61b894325a68f22000914e0a88d5204f81b637394164ff922a02980d24c28ee62f684c22c5811a0ab40ab3f6821a27081865118f921b896d63c8804a00084ce13788ca0528e0608682a24ff8d5202a9639061c04a0008fda270821a44d83da061877a0a891f247b952e59495da1b886e625d87c602e8a8213384de38486ad2a0d58a2bd8d963d38b651abc9c20868fda4539136012877a0a891ee57686e21b983da06189761f1965202e8ede47d95ba47c952e38f84de3798a822ad8f4e1ab8b622d980d22b684660ed4ab73a5951a4df8a9a2cd8d962d94a833c68eae3458bc23438b6d1f1cfda08689c20a891ee57686e63b786e25a6965247c952e000914e2a087c63848e062ad8af613388ca107924a4938e963dc8eae2cd8b612bdcede0cf8342541922a2b3cf1e5464ab73d38b622d98c2e35393de36947c73b784da13788ca0cf834242f87c646b922a3018d3a3518e8e4d48f362938b5d2a0c002270821a3858f461368f4e23287c525dd1363e883da3f6821a270914e44d804a1de82a247b95da1b98ede1b891f656e965206180021988976))) (q (q (ReplayFast.packedGroup 6 0x244891a19d8dd24ad92b20d0878d001c21e06982a247c952e5c3942e385821e06989a60a891ee47d96525a6977a38f84da44f81964398ed6001819a01a807226580762e48fe21cc8f5e189419b0878e1626981a60a891ee59484da38f969a00381b62e18c8206641b72c78b225468e9659c95064ad841e160867624686a1066ce16087972e2e18fe237e4007385821e001800a2c9972e2e18b662d88fe23208c2e4a041970878e1626981a60a891ee59484da38f95f64cf91f656e80d606189ee23e89122468dd206583420cf83461e38dde5a8924a106841e3038b2628c8cd20e38b5d065c0d60878e1626981a60a891ee59484da0fe969a47d855212b84b20b7830607c813606292ba492841e3028c062c797462e18fee3f88a924a0418b1608a3a1be41870ce821e06982a247b9652136969a20e884e20f885e0d482fe1e38dde154924a3fd84460fc8126019835a1068a8a1078b262e1411b0139156003900e046804e016d14a44f8bc6345805a43981865258f6e3e08ab20d28b0628883d64a4811e43c8a61061cbc60168186439413f2b0914a44f94265c9411b06980d650b811a3e19379046c04e26981a6035800e01382aa57d933e47d977a56e811a081821204f891a0e289ee20f941d04fcbce01383da166914a21789ee23e891e3748f6e04f8cba39c8e1a1a1905257789de27990e104fc5b621e93ad046c1a60358bce01382aa47d95ba47b965254b813e5918912246891e0f68dd20628de63848e0639c811a32e887a377418b13684de0d0833e0d184b6377413f54b884e20f885e37781620f640ab28e8a3220d8a9a06d400f012804e0128be208689c204f802a035819600381a60a991f65de91ee5a695da47c970e1dc913e0308e163fe82365cb8b922da80aa544927e2c78b222a28a8e55680ae3ca932227a8b49030cbce56b400f030813e00a80d60128be208682a657d933e47d96ae47b95da59491f254b94ee06589c206283da35480ba05892be066800e002964e17681e22e6878622f88ca2bc419b0f68bce2708e12137931a0d58dde0d3838a1d68a5d003c9c22f883da05892be02e8bce06681e20038402377834e013838b21389ed0d3c91624b8389003c4ce0d69752486886200341e31e285d62e6419b270816202e80060ff84da1338de606681e234f97524d5951258f8fe63fc8a3654641e328c8d965038aee2d793563c58f2a2cb8d85066ccba3a08e7215a8d7611e84762458c29058c0ba058843638484da13783fe31d8c824a6416302e84363848161062c0c204f802a035804a2f8821a0a991f65ab95ba47b95da59489c20628e12381839a06696720d38a9a593833e33483860ba83b5066c39a0628e063848de6012813e00a80d606580c22f38be208682a647d96ae5de91ee576965247c952e27081e25a086e617685de55683a23d38b5a2d88d760668e722c28cba2b843a34af951a19c829a3ca85922328aee18c83aa133439b0628e0638480c204f802a035804a2f8821a0a991f65ab977a47b95da270800a0d381e25a086e619a866e177951a3ca82fa5448ddd0bec8561638631078d11e062c0c204f802a035804a2f8821a0a991f65ab977a47b965247c952e27084da13783420cf83460788fe63fc82fa0a6818a10584b6377951a215858e48d42fb0d1833e5ab80d60668a3a12d951a3ca85920e686f90a6d50646b951a4d98f2a50141e3270821a04f802a035804a2f882a647b965213783460cf834213680c247d95ba52095da47c952e5a080aa1b985de078829a34e8d4a44b8b66035819a11795064bf945e215908633983bd0a6c4da07888ca13783460cf955a2d88d5206690bd078c8ca351861d030c13e00a80d60128be208682a647b969a576965247d89c23858ffa38f82365cb8b92136968202a95122c78b222a288ca55686724ad8f0e353878e394835a0bb858a06686f902bc83638a8d921be82fa5a8402b012942e00a402f4398efa1f3402b00a813e00b80d201280ae38583d902bc04a04f802e034829a00a83da04f80ae030804a2f889c20868ffa02a950607892be49c95f659897760a8972e1b881a62c888be19c40ab0868fd206280aa1b8429b00a813e00b80d201289c208683da3858ffa0a682a247b965257684da078814a1b8429b3fe8e1600a813e00b80ae03480c20128be2270821a06281a6078927259495f659897764cc861a2e486e627b8a8e1fd9229078c13e02b80c2583924e4888ffa38580d20128be2270821a38f84da078841e3028b1e0d6972e20195ce4ec41e31e288ca0d686e22a28fc64bb402b04f802e02b80d2030804a270821a35481960a891f247b94ee54b9652576969a0a684da13783fe54192960e881e200a43a33fe8b921b98a8e20185f500ac04a2f8813e065802e0348bce00a8d9e1de838a1a1914a41488aa5ae402b01281962f3813e00b80ae030821a35482a247b965227080d247c94ee54b95f64cf829a13683fe583920a137970e12083a2) (ReplayFast.packedGroup 6 0x1e684be0df8e661fb901639e851e4758d1634782b20fe8f36067846647c94ee5c384721aa82e616344671e6846621d84be399851e1d8820206782a112fc96a14b8a1d119c9661d391d10dfc9d21528dae37091a62af837e112d1d6147816a11443834f3847a1208406291432715a8ad100fc03e577856a15b80d2157854a354883a28488a228291ba28089de23b80560e0800e57991f638e977a510862e40b8187174818500fc46615b856a033805615283821578d520aa8e3a510902e3f58bc21138c66430911a00f83250e0c56e013894a0e095e2577897628488a228291ba21d8a023cd89de23b90da33e800e4258efa1c54383013856e1128f360e0444b44190c200387365d9926d0e0c04e252905211390f64418ec2430838230784be424856e157804e21b91ee5a6821e15a800e1308f465d98a862c68a1a2c18b0e1cb8bda39892923eb8d723a8844a1e6909512fc55e15b8d5215a804e57a8a1222891ba2808f3603382aa00391ee5a6844e3d188c22c68a862c18b0e398929235c84be23a91ce3d5871d113c6862f08e710e0c04e252855e15b8d5215a897611395ea22888763cd80ce0aa91ee5a683822a188c22ab43832c18b0e3988cb60218381113d0f64418ec230690c2013908a4188caa424800e0658ea61e781b65d98f623cd88f62c39292113497715a95e25778a063288caa2848a0a46e8a023cd800e39c8b0e27788ee2f0929242a84be473494b44091a639a95e22818caa3cd8b0524fc65a26286e124bd04e577492b1778f1218b47b72c88b65153cbce153426327694e217f86023dd8262181801e1c585aa19e87b5245c53239e851a10b9539244c67a1ae87b7539864507fc4760ba847a1ed892107dc1f600581fd1b5c6d63a8901d240cfba3a78fb102aca3602a47931e6879113ecbba4c4418b14b84f9032c0ca062461715a8615234cdae330481f204881d1abcc4e252452736586ad12dcf2e12d43531498351230c21e1304233304823109fd14e09f48b33828c89203c9ba203481714f881521bcd5247848631528be9216c93e30c41030409385091cbca091484f2f99225043cbd2043473b2f692a517ecbba17e42431ce82411fed59a21b47db4578e411f3c8f25be47c728d8f2a2bb47af3798e791eacb222d8479346297161c745cb55e8eca17247873cd8bee446477b3e797551dcc75e2f58a5d1bec31255946f715b8a291abca3233482ea30e41973e781951a8cbd215b867347e949636b953919bd0b632588264258ea23a68fad19ac9de3d68fad193d67a25489dd0d3d6a25718c0e0d38b2a4dc461f33482ea0ef461b4548be1158c8a219343932ef8be207e839244d9152386856e15845fb3b48e1a36a8e7d158cdca39f43932f881fa4548bbe2f8856e4508ed10dbc5fa46c8d910b0cec629f429349f86b107ed14e2f841973df8ea5044c2921db914e04482921d088a61588d1e06582c60ae8bd20fc81fa32c883246980de0e48e7a28789e21e98796187836d07ec8a64fd419734788a64ee83ee3a08dd237091a632884ea41590b9044c2c2065861a2298d2215881120fc95ea32c88320e4809200680120a4875619a8bee30d81fa0b341970a4876e45982c20a488a61588d1e065866a57a8cb232883f20b18e8119acd1e0a488a6158806a3a182c60ae957234495ea0db88320e4419734782c20a488a6158866a06595ea13a8832187c56213a861e0cd80120e4419715888a60b08d1e19a82921d589321db87623cd8742308819639e8e863798bd22f9823a3f7905e46781b23679432161969a230466b30495ea32c84e9187c5620fd95a656182c630486150b0c2921db88a615887921878a1e1f687d64598d1e0b0461f1e4879641d8291186c292459876d0a4c04e15888a6187861a5008a2a1f582924598d1d187c04e187914e347461f5009766229856228a88d22d189e1186c7921e588a615880de4f145ef2c88fea2e345e726489ee1fd86e5164c83e26489ed163c5ce198837257145770348ac25828ae9131c5761c544b73cd925d12ac57e2158b564aa8631119c8a2577445f14f889e32684371d98a250f7d13234743a34c28e790e6c53e0da8cf60fc439745288a90d6c06a12b435714f86f50d4c9da147851a0d983950d3cd3635184750c1cf563e942ff5838b321cc413f5d98f9e3df813d086c67641b8d9107bd54218d41e3004801a07b41b71cd90c2445976646f402b00a856a066d14e013413f18e8ea500ac02a04f41973478c5656541873ef871504fc04e1cd91362b4407711584a501acdb23718c1d016c04e455806a01d800e403805a23f806a53b8bce26981a603582aa45295f644f933e27b883a21783520f6811b4f38d760bc8e7101ad1f201a80d62b040775c3811901ad1f204f4007013942e385821e06989a60a8913e47c91ee47d952e594977a3d9800603581960618f2a4d3400708781a60a891ee5948f6647c970e50b913e2698e16003909a0018e8e161952a1ac8fd2)) (q (ReplayFast.packedGroup 6 0x2f83ea14e8dd648f86f5020c0be0fa801a1b6853a0208abe0428bd22fd8fde2f98bee1d887560ac82ba0b18f36040839a417898632689f64698c1e50d944650c943a1e8845a39e8d2e5c3952e3e481b234785ce08d80ea0ce88b220391923778d962a640eb55985121f986e9020c01a02f83ea14e8c163428dc23a1843603789d20d98dd60b19571006c0be0fa853a0208abe38783e25ba8dc23a1868e10d80de25989d20d98dd60fc8446071845200680ea23c833503ac0be0fa853a0208abe3878dc210d80de2748dd61d99142570408314e80820dd87664f4808214e80be0fa80ea2878c9a0dd876645090c1042d1de46a40eb14e80820dd876603789f60d98102475816a03a84c1020c53a18580be0fa817a02080de25a895e25989d20d9844a37591d6306843e23c8d6e1d1923a0c6408305e80be0fa853a287864a32689d604287ba0c68312472839a47780820cdc126426431b55195a65598d6e23d8d1905ec0be0fa853a0408c9a257864a04285121ee91ca306839a55191de426817a1148309042cc9a257864a14e80be0fa836a4698e7e1ee9039040c0be0fa853a4d840bf14e89ca04280be040831a218894622783b60d5851d0c6c10202f810a272853a44c88a6347852223693da1468abe0c683f607184960fb431719e8791040c102272831644c94010c5c10244d876d040c946252864a450876d02fc10a02f844223684f6526810214e864a0ac8e81040c10a02f88da272853a287889e04083160f187e10c5c10a040853a02f844252684f639e86ca3724103272853a02f88da287889e1488102192915a23c410302f84f60428442526853a39e88da19284ee10e81021e5854e1d1886e0a183e60048c560cd40bf0c580be1e680de04283dd0c5c10a14e83620c58abe14083d10c5c36202f810a272853a0c58e820ac8a250c5c79a0c543631e680be037849e23e8202040810a27288ba1e5853a06783c22af8362475836a3078d2e39e8e8235d87221bf854e0f2845e42680d60a791f253b970e54b86aa2d9847e0f183f51bfc6fe02f447f3d381520b7833611f8016108924e3b38f7219d82862cd46ff1e686fd0f1c7da22943c31e680be037810a0f0913615343c304289ca14e83c20f18c5656983f614081c63a043c704289ca14e8e7a3a1850207183f10f0c79a02f8317229913203740bf04289ca14e83c62af83e25ba85020f48a1e148889e02f83e60c591420f243170208102042819e06885f21ce817a0a140bf04283c614e8abe5ba85020f489ca287889e0ed852220e864a0f88c223878de608081020c58c563a183c2007806609b8ffa4508be2426875a0688f3a03580be5cd896e47143d308f824a03d83160f943c704289ca14e91d60f183d123dc17a21b43d328783d239e43c7272853a475836a04291a61c883c61f685210f1c10a272853a58182b228783d23a043c305b88f5040c10a272879a14e957610a8992255851a0da806a0d684b20f083c604049932af8e260c38359252c9ca252495b459809d252c94614848f725688f5042c9ca04289922518949264d166042490b09e900e1b4410b272810a251890925dcb1e2c99501256cf5a437494b45c8521242d14614848f31dd809d21bc0820a146cb1b2884b44d87591f8c9661b2875a1d587ba45088a51eec3b64f4856a39e91a6374914213946173428dc239e43b715a8abe38796ea3708e860ed83ea10dc4621ee8a1d0f2c1c6029856a2f887e20d983ca0f3861610d8a262878b5204b874623e80de37982223fe829e471973647c91ee2c9970e576890a37d95122d28a9e50747e307191de15a91d62af96ea3a191a631595a644c88a5071c56a1f8909a21291d607196ea21b889e10d486f020817a049828611187462299132491484b1f8856a0f2903a28947e315a87e24758abe5ba9142229831a56947e315a83660f28a1e1bfd13603744c3227856a4f9446700582850edc3e2251854a27296061e68abe3708e1e130903a02782221dd83b63e886c6417846651181a21f844c3251854a27284c2581468f2af8dc20f88e1e25a84661bf879a272842a58184ae0c3831e3128e862dd903a1b182ba027884a1a381f11bfc96a2af8dc238784621bf87bb2568c991bfcabe3708e1e25a84623118e8612f960646e84c34509039119c4b212e842a31884610edc0de287883a5818fda405852246e88a25e08f363c28f1e1ce8bc22fb822203387760ed846639e851e4758dc205a8286004809a0208779119d5564058de63958abe308905227788f21b184b206894a6471973647d957e56e8c8211943b70378a1e2288522033822246e978220e9556405833a0ed8de63958abe13c8c221b184b206894a6471973647d957e56e846731c83b90edce7a1bc8cb20e8d102578437f405879a1fb887639984be287837e23e89661308e7a1198cba3458d1e0ce8f361d8819e0e895e647c91f65c395ba1ac86aa0ed87ba16344c32af8e5a1bf446721d8a1e25988fa) (ReplayFast.packedGroup 6 0x6c817902dd4365c3818e50e96ae5118f223458d1e32e86b257985ce1a8856e28987623cd80b649f40f747791a603d42f3306853e3478e1e1bc414b232814a12142af44d8055055cbe206982aa47d96ae56e91ee5a695da47c952e088893e5d182f228e82fa0ab8b1e3508b8a2a48a8e36491ae19781550abd69a5768be22998b8a2c983124c78cc631f83ba2198852217884257182ae5838ede332431355f897626885ea1b942fb088866226896810bcc2fa1ea82f10becb1e34c8b5d0bcca662b88b8a2b98cc655f8ede26886e50adc54a0ad42c72e097362a492a1016cbe254981a64398056402805a2b2827a0f8891a2ec89ee1aa8efe26186561c942c3334838d06bcd1e07440cb06b80c90add55639980dd091c52e4b340c7031940900bc73e00b9525077cbf21d28b01073c85221096a106ecfde1b8419b3e7901105ccb062778f82313834905bc3922f88002404416b3c28acd04dc72e43089660bc41130d98632073862d03fca3e4e58cee01a40fb17495cd039c556091876e45387d102fc6ee42e409b0d184d5025cf0a3c78d9101dc19a013801a02f80761d5811202580761d580be0268fde029823a00683b651195b63e482c60e1407702f8096155801a01d90ea2fb80fe03981ba05a80fa12c84a637183321f286f503ec96a45695762088d1621d8b4502fc096155876203880fa575811657b81361d885560c9409b025855602680be03880fa57b832602580be045809a03895ee57580fa15581370d582d205c83363738b7a1ab82c102fc09a025855601d90ea2fb80e606e816a02f8dce53584b2456896902fc556026809601d80fe43a81ba2fb80e605a816e02f8136029831250d94465c395b63e482f902fc96217284a61f7957901dc096155801a12280be0ad81de25883c226096061fe881236c88b61e587ca01d43c32588982237888e55e804217240bf025801a122922e15582d207781d9026c762026944602f83b71d8831341782c73cc9136554409b02582c61d587623f780a608e855613295b63e481de43a813602682fb08e8fde0e6801a270951208d83121b986e249f85de3648f1e0be905e14592d650794364c981ae292893a54b8db643b8b6d026c39a0068dce27095120c486e61778d923c7932221a94d5025c23a00680962fd8be62fb8fde02687621d580da3cd905e511943250e95b63e4969a5ab802a0d883863038cd246043870e683660e188465a8439b26a95150e1c63218b858616085d620d89aa5a84367215846d0d8cb1e3808b8d026c0962fd8bee006809a0d581133cd81110d5cbf62f9833745088a22408c5d026c0962fd855625881da0b2809a45082cd0c9c962006898258194f622187fa2388dc60cc84a50b3c8a21bd409b0a381da25885560268982237888e172409b0768962155801a26096061fe881236c88b61e587ca129816a115409715580961d581da0b64097155809a0c68095073c586349409b073828e0b340970258556026876e0778d163a18e8201a8c9e55a41df3cd801a044d05e2708f360368fde08e944650e96d656d8f925ab91c254482361b986e20c4865e4c8885634992d63778a4259c8aee0ea8385026c04e0269136317409b01385560b582da57b809a55a8066077817e2708ffa208809608e801a20e91ba223959a238811235d806a3718a7631a87860369192461939e17785d613295b63e4843218c86961b8409715587620b582da57b8096158831b450804d044ce7e1e98a7100ace0e5c1401b006804e006802a45081110c4c6623f286e10bcd766286427f0b78481099c40211c423f0848206541423325a8a1d00ac02a066801903bc49a05b871500ac01a03b8029057d15a01340ef00680ee0138d1a15a815e006800e450913622990c257095ea5d984ea2878832037415f00680ee003804e15a8d1a450913622990c225a976628740ef006804e03b801a003856a057821e44d914209f896a2298d1e1a18a1e08c9765057d6aa38e94423cd80ee15a902e44d914209f88a63f582f103bc01a00380d635480ee0c985f21d182aa3cd8e3a510815e08f82660accfd640b423f3cd8d5203582aa38e94424f291f65ab91ee59491f254b970e003902e44791223f384da05884020ff92be2b79519057c01a00380ee0c985f21d18f3635480d60aa8e3a51093ca47c952e53b856a0878212099902e3f391422298d1e0578d760bc8e79057cb6e59d8a3228e909e36440ef44d804e00640bf3cd905d006c0ee00640833d48aa9006cbe2020801a1f68055020c0be0fa853a02080ee1db8a2503bd1360064083006913a14e80be0fa8c9a020801a44d80ed03dd2d23a1408308f80f602040ef32680be0fa876e1bd87d62fd853614e80ee42b815e0ac881656942b314183ce3a0406357f80610a8cc1a4a241f308083fa16f82a1071c0de05ed1063de8f9a42d908e3a9401b006810b4538c3d00ec03a07c4103088829d03ad5a25698c5613a408313f86fa092401b020801a)))) (q (q (q (ReplayFast.packedGroup 6 0x16c90e503bd13e59a800244f86c2276805e02891f25c381a645590e63db86061c580ee131865623a88d61aa891a05bcdd214c84b1028c0020348ac1017c05e05b819618180a2027872a06381c1028c72a16985aa02889da10991e9070d57a191894e45d94e5063c16e0658606017809e1ca917624440a359589da1ca85ae16a842617f8712404867e1a080a2406416f017816e000872a063830616b885a53d86465958702070418f275872a180818e1b48716109965616a81c31279579063c0021ca867e1a0867a1af86b61ae801e3e994f65958ec219486ce1e7416f45a805d028c01e3bb837a182863e028405f54989420008f7640c805e18e87da225405f44c8261000c05e00041235ac8b8d045c4f20f940e33f782222e4403f09d800e09c400303881fa1c8803e186856e0008bde36a90b23288c9e36f8dca3458b0657a95e22958ac5041c11655a40e3000803e2f781fa186856e535403f00f8be2003861a45380e100fc1fa000861a06381060708d520068d162f68be23408dca4358de63e88122033803e1a1821e3f591c62a1816e07a92fa2c4416f186801a0708d023e88122033810607e80020638be22f68dca435803e1a1966e38e944247b965247c970e3548de63f5821e4718a865cd8b1a3458b7a28b8a5a316902e3c28f1e2c4811e01981c633f89b205b41c716082e200d416f0bf816e33f403f00081fa2f68dca535861a3458a52414803d070c61a00081fa2f6856e0d594d505bc9be571412307e861a0008d162f688a21cd835657a91161bb90d5041c33218680e31ce800300081fa0388d02186801a041800e070839102dc81e037400307e8be20388d021868106000800e1d882ce02d861a34081fa3728be615b8e85038c61a000873604881fa03841232f891420418122087800218681fa34081ba0068be235495e647b94825a6965237287362288fd638588c22a3816e071926d05bc01a26189ce5d984de13680de1e8905610089de1a290c644b41232f8914207e80021868d023558106372873622885fa06d8e5e3de8f9a05b8ea613e85b209a812106ec55e07240e32f9856e09091b6038824e0b5419f3068c1634a85b9054d65e57182ea0994107067800205487621508376067800205487622008105067c15206e41072f9854625f810603891b5054cbe24508d020e68be218681fa15285fa3f78222006832a000850a06795e647d95ba47b95da47c970e53b80d20548b6a0a98f1a3c186aa1ac86620dc8d920ed907e1e089ba16786e60b880250a9c61a07e854a17e839a006832a2f88002142819e0a943b74f8924e488832a186801a03481fa05495c60b984721208d3a36884223008cd200292310e6c61a07e80022f8835b027915a1cd89d62288b7d0ccc3262f8432b2f8914218681fa3738d02000896a14b88a2405886208c8b7632684b2415842e118430b39e891654e8d062be8cce0cc8092119426f54e8e79054c00223e815209b8762150869109bc15206ecbe23e3917621341532f8861a006815207e81ba3cb826e0278dca2d3830a0a9cb42579426f35a81bb18681fa152801a05480d223e80022f888a217e826e1428a1e0888fde24c892606789862728c9a0a98dca06e968241591f247b91f651184625c395da56e905e234858e1b98cba1fd88060ee41532f89142054430b2ee92c9054c61a14b88fa0008be2228914e3738aca2878c9a44d90c254e8b7605441bb0888f223e4829e1a681b909bc9d61cd8a1506ac53e3478e79060c42e0d6415310b84b1051c53212e81820c3830a09b8abe0d440031868001050d50649f81aa1ac413b0508b8e051813a1aa414305081521aa41c33728be615b8c8d04ad43a41740fb27189ce0378461017d1422f840032f89142340801a0368be23cd805e00080fa04a41334c692760e640fb0e4823a2f88fde1b589c2385914e3728be615b8e7e3a18cba54e936a3578a8602d8be23f789de3de8f9a429905e3a98f0203e944504ac00207e884d000cbe20178d02355877607e80020ad405f340801a2f8809e04c83921d0812a07e8dca2f9856e39f8d5a1e981c201787f20ac9606075ca2625191b9070cfa204a87420e4801a2f88b7a3de8f9a46d81d6070824e0ca85c60ac960623591cd0acc9c6273976646e80de41587e904ccd022f8801a0368f360ed8d520aa91f638e96ae51081fa0ac8bba17e813232e953a3978aea2ce8a863388ba104cc5fa2ee8dca39c8686414803e28b8a6a29b8ae64048a8604c8b7200782762ea43b73408be2027801a0368f3607e855e17e821e0a98e3a51082b10e3c2222d082a50d6c2de0d6438717585c10d5cd0237241f347581f214743373f08fce1cc432745f895902cc5da02c862d0c4cb5621e96a10bec90e1008479063cd163738bda1578e8502dd1063f68d1645480de251887602d902e3cd84b6209817a012854a0df417b15b876228940b74419152037887602d882642d40b723e9152037896a25988761fb80b6) (ReplayFast.packedGroup 6 0x49f4033025906e3c78f0a1cc80320e5965e0d18311011c012454913603f914e34581b600680ce0aa91f254b970e2f0949601188fa44289fa2838a0a1aa844e39c892e195905240480be1c540473458046469844e41493c2288844a20682e5011cbc23048aae1138b0635d8471004d15244d809e03f914e34581b600680ce0aa91ee5a6965247c94ee0a280463f58e160878f460d8835a00489865d98e3e13687a20d0833e0d184021e3834e557932a0e58936120401344d914e45480461cb80fe0a2896634581b60278a1a474888e19e815a1728f7e00480160a091cd056c1e20c5815a0a0404703f870a3458bc201143ff374800e14c816e39e842e10a8abe41484610a2c72e0a2431313484de11a88c60ff86761aa403311493ce0c1827205a80960c4835a3099002086803229343ef3a883ed0b9ce9a4258b9500bc02e57a40e31108c9901fcdd21a38e79002c222033829e47d95ba47b969a47c94ee03f82e62d583b2038835e33a800a108807d125c54a34588a228890c221895ea2af879e41886f1110d056110404703f81b604d887646e8a02066867a1cb87521c7929e00786122ac804506dc8a206d8135121d09a2b2447f24786b109ac0fe01541cb4268941057c73e17840ff03f803f458815e072401f09a803e007403300c86a5038cc6e31c80e1119c54a14243bf0878e1626996525a68f661368b860d0837e0d695d1083c0921c640ff45280fd064c20e085960d045cabe264830e04540ff0ef8466064914603f438f3c9934d03fd09a00380fd064d17211f8f320ef801a03384660e3819111fc466450804e09143bf11983be45c896a013874627588710efd14211f42eb0ba8cd60ef447328b8271119d146452848600384660068172152914242695261258d7611c4497354968e47b95da2da80ce21a91f65de892a0888ffa54491f254b94ee114849618981121208f260b98d25125c0ce21a8d525a391f65de892a0888ffa47b95da54491f254b84522da892618981123c98d25121d146450914a11fd09a0138746275854a581910a11cd3923a1446745291420138766119446f1cf909a2c044670dd914615241731528bc20f892ca3a08dae391400305c8001032c0ca00043630d88001117d3ea00040c70318001116c7c6000403b00e8001115c976000434f0d38001114c7b600041e30788001112c66a00041f707d8001110c66e000443f1de8001106c41a000407f01f800102bc0ae000443b1b7800102ac0aa000429b0a6800110dc5ee000416305880010fdc576000400700180010fbca6200043eb59d80010f7c88a00043d32b080010d2c34a00043cf2a88001097c25e00043cb29e80010f1d10e00043c32e980010edd57e00043a738a80010e6d74600041a706980010e5cd96000439328c80010dfcb1e000437b36080010dccd7a000435b2c980010d5ca3600043332c880010caca3a00041b306c80010c9cb62000430b36780010c1cb6600042ff55680010bcc0022c78dfe5cd42a737f8b8d068c0020a791ee47d969a5ab976e2e140632a28e0a471405f017914e0798056451805f00081e6006805e152850a06981a25798e3a5109142228806200082b61528fda40b82a62878c9a415866d0a9c54a03789f60df406300081e6152850a069801a01782a657991f254b970e53b8d9e24c80610a9c1a245081a207991360a941a307981a209142a725a8195068c00206881e6152801a034805e1d983761428d9e24c8ac247c94ee5c3952e018caba120847a1ac96762d982e61678d460189279091c76609142732db8001079d156079420b088800247b969a47c952e3648b2217b8b622d98b8a31e9269079d152017913e45282720f88bce07e8aca26881e602895f64cf91f254b970e246859a27b883a21082a654e8d2e00081a64398ed608286aa17386625a895c61cc938a2cd86dd0a9cbce577910239c427301789a2000805e09c81a25a395f64cf914a44f93b624689ee20e82a614f82f257084e630742a700081a25a395f64cf891a27b883a47d96ae47b95da034859a21082664108526055c0025a395f64cf859a03491f65ab91ee57691f254b8ffa2da826205582a6377426709995dd0a9ccc61b78b1e2a64273452913e01785323748aca09d816e25c895221f824e3478e5a09c89860c24273452913e09d816e254887e0938d1e4c288fa017822209c964509dc42a10b94e654e824d09cc05e44f914a54980a257d933e16691f65ab91ee57680d220e8842093826732e826300082223fe8b6a1b886e653095c6198928e103873217d8a36314424f374853239e931657740f714f80f5090c5323748e7d07ecd1e153405f01781ea0c9835a07ac05607287360dd8c3e15241cb1f68001071c50e1c441c35468d7e3fd944a0d787822029049017c05e454873d017d152017418f1ac80ef59583a5017c0ee44f805e45583961b089da14f818e40c80f503bd15203b4197000816e37485322b2842e2ff953a4f5418f)) (q (ReplayFast.packedGroup 6 0x9c406f0119526017d13e00f4053455803d012c3423634047454803f00c805645380320158032011803e000804a0ad88f2228805e07d80e212f404b00f800200680d20f48e3a51091f65ab91ee59491f254b81a6012805206e8f364f2902e3f58fce447912201c806e3028d3a34d84d613683260cf82060ca829901bc00200f8e3a51081ba3cd902e3f593ca47d96ae47c952e5c381a601b92da54a843a22f8e3501bcfce3f5804600680020cd951a4f890223698c020e48cd201b407300f800200680d20f491ee59491f254b81a60fa82720c1951a0ca839208f84da137814e3519589014c002012803e00680d20f48e3a51091f656e91ee59491f254b970e06980723cd8c5a4f2902e3f5911e448807a0de839601492da54a843a2418e35014cfce0cd80525978402026407b00f800200680d20f48e3a51080723cd902e4488fce4f291f65ab91ee59491f254b81a60fa8272546832a08f816101cc002012803e00680d20f491f25c3804606980321cd88a201c926e23e818e03740731109765014d51a3648a9a5a88cc621e403f128914e01c8052000803215289f21d6803e25886c6065407300c8052152884a27c403f354803e00c8052152870a00680025798e3a5108fda20b40530038032015801a00f8052215884620e80320a28d521c2872e00080d23cd95e647c91ee47d8e3a53b952e594977a5ab944201c896628689865d9905601e8d7603e89de3578d6640b95de3ef8fd632e8e6e4c08ae901ecd52000801a034807a0848206020840211d83ae0e78aea2bb84d631e8e060bf408300695c61458bb64c989362ae407b0008d5200680d201e84020588ddd01ec4760e784cd01cc0023cd8d520c283ea0be830609c902e57196a20ca8f423b68d923b885a1014c03201580320a28d521c2872e00f800200680d23cd95e647d95ba5de862e18c85d215e9136259805228682b20b78b3e04d40531cb803228091ba2168752056819900fc03e003846500fc03e011d13600c805500fc0321d388a2259813e49b403300f917a00f80023368032011807e06982aa45791f651896ae5de91f254b801e00680523ce886a24a845a38c88920e183f602c8392320975a0d781c20dc92221148081014c03e000807e457801e450805e07d80f100cc03e00080d200c404700f917a000803e336801e450801a034805206981ea0228f3a47d83f622492ae5ab8c8201c840e201921d00fd14a006807a011886a007854a450809201f81a60008f3a035803e1a382422f382223fe829e47b91f6576977a5448b6a0d9838e24a96a2082407b011886a0008ce6024807e0698f3a035801e0f491f657d84aa0fd92ae56e807a17582ea47983ba4b58c825d68df243389ae24184123374093452809100ec53200e8e79024d14200f804601f81a60008f3a035801e006854a1d189d60248ce621a960625a80de0f487ee47c91f612a83f64ab95ba5de96ae2a38a922a282ea479838e16d836e0ed8f8a432866636e403b2af830e14c811605190a200e40934038bce0f8827a2eb8746275890a4f68f6a05d407f45087fd014d1421284047452801e000805e450854a09181f6142403345e8019007d14a0c6401310084d9002c51a08391d5000c0fe00280024558055000c0fe0028d16426803244f80021218dd24ac800e11b8012014900e50a801e43983ee047401300c913e0008dd2002909a4ac80fe121800e11b885e03381ca269821e00188fe59140030048032000913e44240130118032000897a44f800a42680fe3458e723a18f8201f8ca24258eea3bd903e0d28b1228883d6004864101fc03244f80fe3459106578400300c913e00280fe00090fa4268d1639c8e8635780163288c1e4148a2211890e63ba8ef640f8b120f589e619040172e593c254f8349000c03244f800a42680fe345807e37091a60058caa000904e0d2401700c913e03f801501fc04600c913e002909a03f8d1639c8e863e089de43990520d28abe1a18ef6003857257a846e22088ba001404700293b600cc00a09a401734583a1004c7c222b400b03f91364539152345801200384960ad88f2259800a05f8d520ff400b4539152004800e15280fe345913601f80123f680fe44d914e454800e1258172088801a033829e47b95da54491f253b82f20ad88f2259854a4058d160028d7637091a63958c6a0058a1e2618c9a5a087a2052847a22f81fd005cc6a00680fe46e89fe22e81fe0fe851a475809232b8286005929210f400b0048fda03f91364539152003849605c822200680ce0a791ee576951238e94425a682f20ad88f2259854a3458e7a3798abe3878436414846222e8bea20e902e025816a41a92565a8905a0024013454914e03f80120698d520a24013454801a03f91364538d1606d80ce02782aa47c91ee47d8e3a53b970e54b96525a695ba51080120118fd6385821e3d1902e0bc83320d68f0a3c7809643092565d98032157823246e88ba107821a134862a1a9833e) (ReplayFast.packedGroup 6 0x15940c7000825902fc00209240bb000854502cc00215640a300081d9027c0021d8409b00082bd025c00257b408b0008bd1020c0022fb407b0008bf501cc0022f5406f000876901ac0020b440670008755018c00215b405f0009551016c00215540530008749011c0021d7403f000876d00ec0021d04037000825500cc0020ae402f00082c9009c0020b5401300082d9003c3923348aed002c0021dc40073318e2d000c0520098006002803201181fa0008012035803e01b81a600389a204082223fe91f247b91f601882f25c395da5a696ae02a8b6a4db82361b886e60cb8662197927e11f8dd206a8de62af973602b8c220c3961a1158eaa00883c9003c03200180260028d1e01b800e06a803a0178abe254905201c400f00c80060098aca0028d1e14f8e5601a836a0038081009c03e01b800200480d60f495f64cf91ee57691f62468006002803201181fa069802626882222da8ffa179838a01882f25a082364b596a203282f630340270028006004803201b803e246805e03d800203583d247c94ee14f81a60098d7639591a6120836a0b781f2551889a2764027002800600c805e06a8abe5708012002800600c806e00f891a06a800203583d257d933e20e888227b88ba26691220018abe3088de600f806e000801203583d247b969a47c970e246800a00c804607e81a61ac813a124927e0858399004c06e00f800200181e607d803200288aa347805e093400b00f8012217800a001803614c800201b80a257d933e47b95da47d80d20698032268805e011859a27b90162f382223fe80620bc96824db82360a592d62a682ee0324013002800600d8532000806e00f80a257d933e47d96ae47b95da03481a600c89a2166805e40580462f3801223e805a0558cd20984013001803e01b800202895f64cf800a268859a47b95da00d853200c805e40580462f38b6a0698ffa034822201886e637c827637491f65ab95ba52e84ae0b780260ec883a099400b00f800a217800600d8532000806e02895f64cf803244f8dd2405801227b89860198e7a2af8e1e414802e2548073577881a578402f00f803200b4013001803614c803200f806e00080a2002913e37491f656e88fa0048e7a2af8e1e414802f11889e6577400b001803614c806e00f80320118aca1cf805e37486c209d89da00b8d0654e8e5a0198a72333800a20e895220a81ed00bc006011873e00f805e1b089da00d803209d8dd214c8e7a00b8abe389887e5399052193895223b84ae071831e109406700d800201b80a247d95ba0348e5a022405b210899a27b4037000806e00f80a257d933e47d977a47c970e03481a600181f624681e621789ee00d859226292de10c8f16044403700f800201b80a247d95ba034800607d81e6217861e24695f64cf89ee5de91ee5a6913e266898e4499122016803601c8cc60198365016c06e00f891a00080a257d933e00181f6079885e27b898603491f25c391f65de8e3a510807a016408b001853200c8cba54e83ba0ce8ccd020c9da0d491d6109842a4d14073354803e00095e647d977a035885e47b969a56e861e00d8cc6019862e00195c65a88df230383b20df82e20b140670008f163ca8ad60ed8b8100dc03e21780020358d5257991f656e861e5ab845a4798b560e681925714013001853200f885e00c953a33c81822cf400f2268c91001c05200380320178036347807201180820048dd215483da1eb821e01b81a600080d60aa95f64cf91f65ab91ee59491f25c3803e26980063d989ee136878a105833a20e88ca0fc84461a781261608622019960e1239411004c072011801202240933c58731004c21e01b81a600080d60aa91ee594803e26980063858011022c0462f3808201b8072069800203582aa57d933e47c94ee00c8036347805e00f89a627b883a046803e01b81a600080d60aa95f64cf89a627b883e0e291f65ab91ee59491f254b970e377816208482060504083011807200d806e00f891a23f80060f6407300c8036347805e22a804600bc02e577403700f806e00080a257d933e00d885e01c89a627b407b00f81a60008f361df86aa18b902e195818501cc03601b803e23f80460018046017806e00f8036217800202895f64cf91f25c3805b00c8bce0164037000806e00f80a257d933e47b965247c970e01781a601c8036011873e1b0815e2698e1608789ee136883a01e88ba232879e03b869d01ec03e269800201b80a247b96520878e161368f660ea83460cf834257d933e16691f65ab91f254b80d2069803207383be1e38dde5088a8e492841a1078c0e0d6839210e8f3e2bb403701c800201b803e02895f64cf91f65ab91ee59491f253b80d20698032011815e2698f66385821e27b859a0d0833e0d183aa0e784da33f80ba0e081520f181a203180361658fb62a38f3d01cc03e27a800201b803e02891f656e91ee59491f254b80d2069804605789a63d98e1608783420cf834613682961068a9a0e482c2))) (q (q (ReplayFast.packedGroup 5 0xe58596299401f004809e228811a045805644d80b625940130029142452913200f807a0188012007807e0098096008896a3748242581818a2af83223264023452801a0368f3a002914200f807e025886a05081b208080be008804e0149112382810619691c224192e24b9970e233977a4b7840a3e540533ce914a00680da21a804e46185de06c8ce6002936a2a2810647089064b892e64bb8f925c396ae37b814600383a5013d14a00680da3398f3a002912626b936a2a28105009d142452913201380d5007c012452914200f9132047801e00989d625a80c5004d14a018914200f91320138375002c0f601c801200d915244f80d20378052002813624681b221789a227b93364cc933a5c3965256e977a4b7809a036861e02880ba3848e062a6965e4dd8f2a02440bb036812204080ba3e540a30b880c9026c0c234580a20269429004c07203d9142452801201f407303d807200d915244f806e030403703d805644d803501cd14244c807103dd15604240bb3ca8f165af408b06c85ce24880870de837e0c1406b02094d63e78e8237091a6327834900ec06200e806a5d9895e47f406b01881d6031405301480c100dc0620228671009c07a03d80ba00d8052009806a050812e12280fe2af80860a891a9037c0ce01e830203741471618eb60d58d99044c0522c0410721a8f3a0368ffa4cb8ce606c8106377857e249860d041c1b20418ffa03681120518a9a0e4825d051c37e0a941134e993b254b95b61148111050c06a009848a0f740d701e80620358cee3898b51035c07a46991aa4e38e85028c0825258e4636b92f1016c0a2016896601980c637487fa035413f2fe893503cc07a03c413b37480ba41494ba2af842e09b413702e808a405412701c806e01e80b2374903e0388e7e43f9026341953a3588ef218d8a7221f895101cc06e01c95ad048c22648041070de83962a6410308b8e75023c35a02340f302e9015039c35a484822a04840c70189605025c01a01d8102122922e0f78069023c22a2e34013013809603483e203180b2022801a039803e067801203c848a02383c1034c0b20229349025c3e202e80c6022801a00f8b5201a80260f781661228afe5a2401300480260348095000c002041411f00081dd046c0020b340e700080e5045c00205e410f00081ad01dc00201d4103000845d03fc00206f40fb00086f503cc00214a40ef000935d038c00207440df000810d035c00231740d30008251033c002) (ReplayFast.packedGroup 4 0x5a695ba267893e1b8808e00a8b3e4fe82ee42f401b217891a06c89ee4cd93324ce970e594977a02892de02e4017001915201e913e0048d1600580ce04380ee3a08c9e4694017003800644f801245480f2002807a044823a000805e385813206c891a269885e27b93364cc970e59495da04881025448291003c00645493b5001c0120158022004801e018801a000800a00180160368f3640b9436511943a5c3952e56d96ae0d983864c7800e022896a374807604e82b6405844a27780323a787ce05b401700480220188d1602094d63a08dae4698ca20054007004801e000800a00880620068066259805a27c870603e88de38589c208e883a22391ba03988ba239978201a80da3cd80064cb918617685de009804a00e817e55e85ca010828e00b404b35d837a0e589de5578c0e41091ae5a8902e16287be50e403b039870e101955e120925a49892665a695ba5318b8e18783ea0ed40273cd801a036813e1ec86325de8129008c0120ab401f0ab8039000c012002801e454913e01e806e40f80f204486c240989a6385823a54990e63b58eee3bc800218d883a22a8126039891a06c89ee4cd93325c3952e59495da5a692de1ac808604084de1b98b920f3804a)) (q (ReplayFast.packedGroup 3 0x3fe80d2026801a037400703d800200180363fe801d001c0f60008fbe450803e01e903d000c00a0048002001915244f807a03c89a6385800e00580220338d1e04393ba3a08d7637491a624681b200a883a27b80264cd80a653b827e0f9402b3288d1e03395464e880e9009c00644f801245480f200280022698e16003801600880ce0438dd235d81b201e811208e891a1c384064698c6a04c80e627b93364cc933a5c395da5a6977a4b7951208d86e602a932249f85de3ca80ad008c07a04480f208e885e00680b237480e239f953a34b8d6235784e223e89ee4cc933a59495da) (ReplayFast.packedGroup 1 0xf60008fbe4479122001914a454913e01e80f240f8112011806e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z61:=zl 1 0 [3,5,9,17,33] (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z153:=zu 3 0 [1,7,19] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z517:=zu 10 0 [11,14,2] (by decide)
  have Z518:=zu 10 0 [11,14,26] (by decide)
  have Z519:=zu 10 0 [11,14,42] (by decide)
  have Z520:=zu 10 0 [11,2,26] (by decide)
  have Z529:=zu 10 0 [14,2,26] (by decide)
  have Z530:=zu 10 0 [14,2,42] (by decide)
  have Z531:=zu 10 0 [14,26,42] (by decide)
  have Z536:=zl 10 0 [11,8,2,26,42] (by decide)
  have Z538:=zl 10 0 [8,14,2,26,42] (by decide)
  have Z543:=zu 10 1 [11,14,2] (by decide)
  have Z544:=zu 10 1 [11,14,26] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z546:=zu 10 1 [11,2,26] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z555:=zu 10 1 [14,2,26] (by decide)
  have Z557:=zu 10 1 [14,26,42] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z560:=zl 10 1 [11,8,14,2,42] (by decide)
  have Z561:=zl 10 1 [11,8,14,26,42] (by decide)
  have Z562:=zl 10 1 [11,8,2,26,42] (by decide)
  have Z564:=zl 10 1 [8,14,2,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z569:=zu 11 0 [10,9,43] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z575:=zu 11 0 [10,27,43] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z595:=zu 11 1 [10,9,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z600:=zu 11 1 [10,3,43] (by decide)
  have Z601:=zu 11 1 [10,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z620:=zu 12 0 [13,14,4] (by decide)
  have Z621:=zu 12 0 [13,14,28] (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z626:=zu 12 0 [13,4,28] (by decide)
  have Z627:=zu 12 0 [13,4,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z632:=zu 12 0 [14,4,28] (by decide)
  have Z633:=zu 12 0 [14,4,44] (by decide)
  have Z643:=zl 12 0 [13,8,4,28,44] (by decide)
  have Z644:=zl 12 0 [14,8,4,28,44] (by decide)
  have Z646:=zu 12 1 [13,14,4] (by decide)
  have Z647:=zu 12 1 [13,14,28] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z652:=zu 12 1 [13,4,28] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z658:=zu 12 1 [14,4,28] (by decide)
  have Z659:=zu 12 1 [14,4,44] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z666:=zl 12 1 [13,14,8,4,44] (by decide)
  have Z669:=zl 12 1 [13,8,4,28,44] (by decide)
  have Z670:=zl 12 1 [14,8,4,28,44] (by decide)
  have Z671:=m.sepC 13 (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z678:=zu 13 0 [12,9,45] (by decide)
  have Z681:=zu 13 0 [12,29,45] (by decide)
  have Z690:=zu 13 0 [9,29,45] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z704:=zu 13 1 [12,9,45] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z707:=zu 13 1 [12,29,45] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z735:=zu 14 0 [12,10,6] (by decide)
  have Z737:=zu 14 0 [12,10,46] (by decide)
  have Z740:=zu 14 0 [12,30,46] (by decide)
  have Z745:=zl 14 0 [15,12,10,6,30] (by decide)
  intro h16 h24 h40 h63 h64 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u25 := (m.pinC 24 0 (by decide))
  have u89 := (m.pinC 24 1 (by decide))
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u127 := (R u63 (m.sepC 62 (by decide)) 63)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u9 := (m.forcedC 8 0 (by decide))
  have u73 := (m.forcedC 8 1 (by decide))
  have u17 := (m.forcedC 16 0 (by decide))
  have u81 := (m.forcedC 16 1 (by decide))
  have u33 := (m.forcedC 32 0 (by decide))
  have u97 := (m.forcedC 32 1 (by decide))
  have u57 := (m.forcedC 56 0 (by decide))
  have u121 := (m.forcedC 56 1 (by decide))
  have b1 := C4Bank4242222x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have b25 := C4Bank4242222x25 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u25 (@R f) m.upC
  have b41 := C4Bank4242222x41 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u41 (@R f) m.upC
  have b49 := C4Bank4242222x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have b65 := C4Bank4242222x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have b89 := C4Bank4242222x89 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u89 (@R f) m.upC
  have b105 := C4Bank4242222x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have b113 := C4Bank4242222x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s652023 := ⟨⟨⟨⟨⟨⟨b1.1.1.1.1.1,(zu 54 1 [55,52,22] (by decide)),b1.1.1.1.1.1,b1.1.1.1.1.1⟩,⟨Z621,(zb 48 2 (by decide)),Z621,Z621⟩,b25.2.1.1.2.1,b41.1.1.1.1.1⟩,⟨⟨Z181,(R u118 (zu 61 1 [57,53,45] (by decide)) 118),Z181,Z181⟩,(zu 14 1 [10,6,46] (by decide)),(zu 29 0 [28,31,13] (by decide)),(zu 43 1 [41,47,35] (by decide))⟩,⟨⟨Z300,(zb 7 5 (by decide)),Z300,Z300⟩,(zu 18 1 [19,22,2] (by decide)),(zu 31 1 [30,27,15] (by decide)),(zu 46 0 [44,38,14] (by decide))⟩,⟨⟨(R Z484 u9 9),(zb 24 3 (by decide)),(R Z484 u9 9),(R Z484 u9 9)⟩,(zu 22 1 [20,18,54] (by decide)),(zu 35 1 [39,43,3] (by decide)),(R (zl 50 1 [51,54,58,34,18] (by decide)) u116 116)⟩⟩,⟨⟨⟨b65.1.1.2.1.2,(m.sepC 57 (by decide)),b65.1.1.2.1.2,b65.1.1.2.1.2⟩,⟨Z660,(zb 55 4 (by decide)),Z660,Z660⟩,(zu 27 0 [26,31,11] (by decide)),b105.1.1.2.1.1⟩,⟨⟨b1.2.2.1.2.1,(R u64 (R u63 (zu 63 0 [62,59,55] (by decide)) 63) 64),b1.2.2.1.2.1,b1.2.2.1.2.1⟩,(zu 15 1 [14,7,31] (by decide)),(zu 29 1 [28,31,13] (by decide)),b41.2.2.2.1.2⟩,⟨⟨Z329,(zb 12 0 (by decide)),Z329,Z329⟩,(zu 19 1 [23,27,3] (by decide)),(zu 33 0 [35,49,1] (by decide)),(R (zl 46 1 [44,42,38,62,14] (by decide)) u127 127)⟩,⟨⟨Z518,(zb 31 5 (by decide)),Z518,Z518⟩,(zu 23 1 [22,31,7] (by decide)),(zu 36 1 [38,44,52] (by decide)),b49.2.2.1.2.2⟩⟩,⟨⟨⟨b65.1.2.2.1.2,(zu 58 0 [50,42,26] (by decide)),b65.1.2.2.1.2,b65.1.2.2.1.2⟩,⟨(R Z697 u16 16),(zb 62 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,(zu 27 1 [26,11,59] (by decide)),b41.2.1.2.1.2⟩,⟨⟨Z249,(R u64 (zl 63 0 [61,59,55,47,31] (by decide)) 64),Z249,Z249⟩,(zu 17 0 [19,21,1] (by decide)),(zl 29 1 [28,25,21,13,61] (by decide)),(zu 45 0 [44,37,13] (by decide))⟩,⟨⟨Z348,(zb 17 3 (by decide)),Z348,Z348⟩,(zu 20 1 [21,22,52] (by decide)),(R (zl 33 1 [32,37,41,49,1] (by decide)) u97 97),(R (zl 47 1 [46,43,39,63,15] (by decide)) u128 128)⟩,⟨⟨(R Z559 u73 73),(zb 36 3 (by decide)),(R Z559 u73 73),(R Z559 u73 73)⟩,b25.1.1.1.1.1,(R (zl 38 0 [39,36,34,46,54] (by decide)) u40 40),(R u118 (zu 53 1 [55,49,61] (by decide)) 118)⟩⟩,⟨⟨⟨Z154,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u116 116) u128 128),Z154,Z154⟩,⟨Z735,(m.filledC 47 (by decide)),Z735,Z735⟩,b25.2.2.1.1.2,(zu 43 0 [42,35,59] (by decide))⟩,⟨⟨Z277,(m.conC 8 (by decide)),Z277,Z277⟩,(R (zl 17 1 [16,19,21,25,49] (by decide)) u81 81),(R u63 (zu 30 0 [22,14,62] (by decide)) 63),(zu 45 1 [47,41,61] (by decide))⟩,⟨⟨Z397,(zb 20 5 (by decide)),Z397,Z397⟩,(R u118 (zu 21 1 [23,29,53] (by decide)) 118),(zu 34 1 [38,50,2] (by decide)),(R u118 b113.1.1.2.1 118)⟩,⟨⟨Z594,(zb 40 3 (by decide)),Z594,Z594⟩,b89.1.1.1.2.2,(zu 39 1 [38,35,47] (by decide)),(R u63 (zu 54 0 [55,52,62] (by decide)) 63)⟩⟩⟩,⟨⟨⟨⟨b65.1.1.1.1.1,(zu 54 1 [52,38,22] (by decide)),b65.1.1.1.1.1,b65.1.1.1.1.1⟩,⟨Z628,(zb 49 1 (by decide)),Z628,Z628⟩,b89.1.2.2.1.2,b105.1.1.1.1.1⟩,⟨⟨Z185,(R u64 (R u63 (zu 62 0 [63,60,46] (by decide)) 63) 64),Z185,Z185⟩,(zl 14 1 [15,12,10,6,46] (by decide)),(zu 29 0 [31,25,21] (by decide)),(zu 43 1 [41,59,11] (by decide))⟩,⟨⟨Z305,(zb 9 5 (by decide)),Z305,Z305⟩,(R (zl 18 1 [19,16,26,2,50] (by decide)) u81 81),(zu 31 1 [27,23,15] (by decide)),(R u63 (zu 46 0 [42,62,14] (by decide)) 63)⟩,⟨⟨Z499,(zb 26 0 (by decide)),Z499,Z499⟩,(zl 22 1 [23,20,18,30,6] (by decide)),(R (zl 35 1 [34,39,43,51,3] (by decide)) u116 116),(zu 51 0 [50,59,19] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.1.2,(zu 57 1 [59,61,41] (by decide)),b65.1.2.1.1.2,b65.1.2.1.1.2⟩,⟨(R Z669 u73 73),(zb 58 1 (by decide)),(R Z669 u73 73),(R Z669 u73 73)⟩,(zu 27 0 [25,31,11] (by decide)),b105.1.2.1.1.1⟩,⟨⟨b1.2.2.2.2.2.2,(R u64 (R u63 (zu 63 0 [62,55,31] (by decide)) 63) 64),b1.2.2.2.2.2.2,b1.2.2.2.2.2.2⟩,(zu 15 1 [13,11,47] (by decide)),(zu 29 1 [28,13,61] (by decide)),b105.2.2.1.1.1⟩,⟨⟨Z333,(zb 12 4 (by decide)),Z333,Z333⟩,(R (zl 19 1 [17,23,27,3,51] (by decide)) u116 116),(zu 33 1 [35,37,41] (by decide)),(zu 47 1 [46,45,43] (by decide))⟩,⟨⟨Z530,(zb 33 5 (by decide)),Z530,Z530⟩,(zu 23 1 [21,19,55] (by decide)),(m.sepC 37 (by decide)),(R (zl 52 0 [53,54,60,36,20] (by decide)) u54 54)⟩⟩,⟨⟨⟨b65.2.1.1.1.2,(zu 58 1 [59,42,26] (by decide)),b65.2.1.1.1.2,b65.2.1.1.1.2⟩,⟨Z703,(zb 63 1 (by decide)),Z703,Z703⟩,(zu 27 1 [25,19,11] (by decide)),b105.1.2.2.2.1⟩,⟨⟨Z258,(m.conC 1 (by decide)),Z258,Z258⟩,(zu 17 0 [19,1,49] (by decide)),(zu 30 0 [31,26,22] (by decide)),(zu 45 0 [41,37,61] (by decide))⟩,⟨⟨Z353,(zb 18 3 (by decide)),Z353,Z353⟩,(m.sepC 21 (by decide)),(zu 34 0 [35,38,2] (by decide)),b49.1.1.1.2.2⟩,⟨⟨(R Z564 u73 73),(zb 37 1 (by decide)),(R Z564 u73 73),(R Z564 u73 73)⟩,b89.1.1.1.1.1,(R (zl 38 0 [39,34,46,54,6] (by decide)) u40 40),(R u118 (zu 53 1 [55,61,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z159,(R (zl 60 0 [61,56,52,44,28] (by decide)) u57 57),Z159,Z159⟩,(R (zl 14 0 [15,12,10,6,46] (by decide)) u16 16),b89.2.1.2.2.2,(zu 43 0 [41,35,11] (by decide))⟩,⟨⟨Z285,(zb 2 0 (by decide)),Z285,Z285⟩,(m.sepC 18 (by decide)),(zu 30 1 [31,26,14] (by decide)),(zu 45 1 [47,61,13] (by decide))⟩,⟨⟨Z403,(zb 21 3 (by decide)),Z403,Z403⟩,(zl 21 1 [20,23,17,29,5] (by decide)),(m.sepC 35 (by decide)),b113.1.2.1.2.2⟩,⟨⟨Z601,(zb 42 0 (by decide)),Z601,Z601⟩,b89.1.1.2.2.2,(zu 39 1 [38,47,7] (by decide)),(zu 54 0 [55,50,38] (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(R (zl 54 1 [55,50,62,38,22] (by decide)) u127 127),Z35,Z35⟩,⟨(R Z644 u9 9),(zb 51 5 (by decide)),(R Z644 u9 9),(R Z644 u9 9)⟩,b89.2.1.1.2.1,(m.sepC 41 (by decide))⟩,⟨⟨Z189,(R u64 (R u63 (zu 62 0 [63,54,30] (by decide)) 63) 64),Z189,Z189⟩,(zl 14 1 [12,10,6,30,46] (by decide)),(zu 29 0 [31,13,61] (by decide)),(zu 43 1 [35,59,11] (by decide))⟩,⟨⟨Z310,(zb 10 3 (by decide)),Z310,Z310⟩,(zu 19 0 [17,27,51] (by decide)),(R (zl 31 1 [30,29,23,15,63] (by decide)) u128 128),(zu 46 1 [47,42,38] (by decide))⟩,⟨⟨Z504,(zb 28 3 (by decide)),Z504,Z504⟩,(zl 22 1 [23,18,30,6,54] (by decide)),(zu 36 0 [37,38,52] (by decide)),(zu 51 0 [49,59,35] (by decide))⟩⟩,⟨⟨⟨Z87,(zu 57 1 [61,41,25] (by decide)),Z87,Z87⟩,⟨Z677,(zb 59 2 (by decide)),Z677,Z677⟩,(zu 27 0 [31,19,59] (by decide)),b105.1.2.2.1.1⟩,⟨⟨b65.2.2.1.1.2,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),b65.2.2.1.1.2,b65.2.2.1.1.2⟩,(zu 15 1 [11,7,31] (by decide)),(zu 29 1 [31,21,13] (by decide)),b105.2.2.2.1.2⟩,⟨⟨Z340,(zb 13 2 (by decide)),Z340,Z340⟩,(zu 20 0 [21,22,52] (by decide)),(zu 33 1 [35,41,1] (by decide)),(zu 47 1 [46,39,15] (by decide))⟩,⟨⟨Z543,(zb 34 4 (by decide)),Z543,Z543⟩,(zu 23 1 [19,31,7] (by decide)),(R (R (zl 37 0 [36,39,33,53,5] (by decide)) u40 40) u54 54),(R u118 b113.2.2.1.1 118)⟩⟩,⟨⟨⟨Z139,(zl 59 0 [58,57,51,43,27] (by decide)),Z139,Z139⟩,⟨Z708,(m.filledC 14 (by decide)),Z708,Z708⟩,(zu 27 1 [31,19,59] (by decide)),b105.2.1.1.2.1⟩,⟨⟨Z262,(m.conC 3 (by decide)),Z262,Z262⟩,(R (zl 17 0 [16,21,25,1,49] (by decide)) u17 17),(R u63 (zu 30 0 [31,22,62] (by decide)) 63),(zl 45 0 [44,47,41,37,61] (by decide))⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(zb 19 1 (by decide)),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R (R (zl 21 0 [20,23,17,29,53] (by decide)) u24 24) u54 54),(zu 34 0 [42,50,2] (by decide)),b113.1.1.1.2.2⟩,⟨⟨Z569,(zb 38 0 (by decide)),Z569,Z569⟩,(m.sepC 25 (by decide)),(zl 38 1 [39,36,34,46,54] (by decide)),(R u118 (zu 53 1 [61,37,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z173,(R (R (zl 60 1 [62,56,52,44,28] (by decide)) u121 121) u127 127),Z173,Z173⟩,(zu 14 1 [15,12,6] (by decide)),b89.2.2.2.1.1,(zu 43 0 [47,59,11] (by decide))⟩,⟨⟨Z291,(zb 4 0 (by decide)),Z291,Z291⟩,(zu 18 0 [19,26,2] (by decide)),(R (zl 30 1 [28,26,22,14,62] (by decide)) u127 127),(zl 45 1 [44,41,37,61,13] (by decide))⟩,⟨⟨Z470,(zb 22 1 (by decide)),Z470,Z470⟩,(R (zl 22 0 [23,20,30,6,54] (by decide)) u24 24),(R (zl 35 0 [34,33,39,43,3] (by decide)) u40 40),b49.2.1.2.1⟩,⟨⟨Z612,(zb 45 3 (by decide)),Z612,Z612⟩,b89.1.2.1.2.2,(zu 39 1 [37,47,55] (by decide)),(R u63 (zu 54 0 [52,62,38] (by decide)) 63)⟩⟩⟩,⟨⟨⟨⟨b1.1.2.2.1.1,(R u118 (zu 55 1 [54,53,39] (by decide)) 118),b1.1.2.2.1.1,b1.1.2.2.1.1⟩,⟨Z652,(zb 55 0 (by decide)),Z652,Z652⟩,b89.2.1.2.2.1,b41.1.2.1.1.2⟩,⟨⟨Z193,(R u64 (R u63 (zu 63 0 [62,61,59] (by decide)) 63) 64),Z193,Z193⟩,(zu 15 1 [14,13,47] (by decide)),(zu 29 0 [21,13,61] (by decide)),b41.2.1.2.2.2⟩,⟨⟨Z318,(zb 11 1 (by decide)),Z318,Z318⟩,(R (zl 19 0 [17,23,27,3,51] (by decide)) u24 24),(zu 33 0 [35,37,41] (by decide)),(zu 46 1 [42,38,14] (by decide))⟩,⟨⟨(R Z509 u73 73),(zb 31 0 (by decide)),(R Z509 u73 73),(R Z509 u73 73)⟩,(zu 23 1 [22,21,55] (by decide)),(zu 36 0 [38,52,4] (by decide)),(zu 51 0 [55,59,19] (by decide))⟩⟩,⟨⟨⟨b1.2.1.2.1.1,(m.sepC 58 (by decide)),b1.2.1.2.1.1,b1.2.1.2.1.1⟩,⟨(R Z692 u16 16),(m.conC 1 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,(zu 27 1 [26,31,11] (by decide)),b41.1.2.2.2.1⟩,⟨⟨b65.2.2.2.1.2,(R u64 (zu 63 0 [59,55,47] (by decide)) 64),b65.2.2.2.1.2,b65.2.2.2.1.2⟩,(zl 15 1 [14,13,11,7,31] (by decide)),(zu 29 1 [25,13,61] (by decide)),(zl 44 1 [45,46,36,60,12] (by decide))⟩,⟨⟨Z344,(zb 14 3 (by decide)),Z344,Z344⟩,(R (zl 20 0 [21,16,28,4,52] (by decide)) u17 17),(R (zl 33 1 [32,35,37,41,49] (by decide)) u97 97),(R (zl 47 1 [46,45,43,39,63] (by decide)) u128 128)⟩,⟨⟨Z547,(zb 35 2 (by decide)),Z547,Z547⟩,(zl 23 1 [22,21,19,31,7] (by decide)),(R u118 (zu 37 1 [36,33,53] (by decide)) 118),(R u118 (zu 53 1 [52,55,37] (by decide)) 118)⟩⟩,⟨⟨⟨Z149,(R (R (zl 59 1 [58,57,63,51,43] (by decide)) u116 116) u128 128),Z149,Z149⟩,⟨Z721,(m.filledC 31 (by decide)),Z721,Z721⟩,(zl 27 1 [26,25,31,11,59] (by decide)),b105.2.1.2.2.1⟩,⟨⟨Z267,(m.conC 5 (by decide)),Z267,Z267⟩,(zu 17 1 [19,25,1] (by decide)),(R u63 (zu 30 0 [28,14,62] (by decide)) 63),(zu 45 1 [44,47,13] (by decide))⟩,⟨⟨Z389,(zb 19 5 (by decide)),Z389,Z389⟩,(R (R (zl 21 0 [23,17,29,5,53] (by decide)) u24 24) u54 54),(zu 34 1 [35,38,50] (by decide)),b49.1.1.2.2.2⟩,⟨⟨(R Z586 u16 16),(zb 38 5 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,b25.1.1.2.2.2,(zl 38 1 [39,34,46,54,6] (by decide)),(R u118 (zl 53 1 [52,55,61,37,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z177,(R (zl 61 0 [60,57,53,45,29] (by decide)) u54 54),Z177,Z177⟩,(zu 14 1 [12,10,46] (by decide)),b89.2.2.2.2.2.2,(zu 43 1 [42,47,59] (by decide))⟩,⟨⟨Z296,(zb 7 1 (by decide)),Z296,Z296⟩,(R (zl 18 0 [19,16,22,26,50] (by decide)) u17 17),(zu 31 1 [30,29,27] (by decide)),(R u63 (zu 46 0 [47,38,62] (by decide)) 63)⟩,⟨⟨Z476,(zb 22 5 (by decide)),Z476,Z476⟩,(zu 22 1 [23,18,6] (by decide)),(zu 35 1 [34,33,43] (by decide)),b113.1.2.2.2.2⟩,⟨⟨Z616,(m.conC 10 (by decide)),Z616,Z616⟩,b25.1.2.2.1.2,(zu 39 1 [35,55,7] (by decide)),(R u63 (zu 54 0 [50,62,22] (by decide)) 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨b1.1.1.1.1.2,(zu 54 1 [55,50,38] (by decide)),b1.1.1.1.1.2,b1.1.1.1.1.2⟩,⟨Z622,(zb 48 3 (by decide)),Z622,Z622⟩,b25.2.1.2.1.1,b41.1.1.1.1.2⟩,⟨⟨Z182,(R u118 (zu 61 1 [57,53,29] (by decide)) 118),Z182,Z182⟩,(zu 14 1 [10,30,46] (by decide)),(zu 29 0 [28,21,13] (by decide)),(zu 43 1 [41,47,59] (by decide))⟩,⟨⟨Z302,(zb 9 0 (by decide)),Z302,Z302⟩,(zu 18 1 [19,22,50] (by decide)),(zu 31 1 [30,23,15] (by decide)),(R u63 (zu 46 0 [44,62,14] (by decide)) 63)⟩,⟨⟨Z496,(zb 24 4 (by decide)),Z496,Z496⟩,(zu 22 1 [18,30,6] (by decide)),(R (zl 35 1 [34,33,39,43,51] (by decide)) u116 116),(zu 51 0 [50,55,35] (by decide))⟩⟩,⟨⟨⟨b65.1.1.2.2.1,(R (zl 57 0 [56,59,49,41,25] (by decide)) u57 57),b65.1.1.2.2.1,b65.1.1.2.2.1⟩,⟨Z664,(zb 55 5 (by decide)),Z664,Z664⟩,(zu 27 0 [26,19,11] (by decide)),b105.1.1.2.1.2⟩,⟨⟨b1.2.2.2.1.1,(R u64 (R u63 (zu 63 0 [62,59,47] (by decide)) 63) 64),b1.2.2.2.1.1,b1.2.2.2.1.1⟩,(zu 15 1 [14,7,47] (by decide)),(zu 29 1 [28,31,61] (by decide)),b41.2.2.2.2.2.1⟩,⟨⟨Z330,(zb 12 1 (by decide)),Z330,Z330⟩,(R (zl 19 1 [18,17,23,27,51] (by decide)) u116 116),(zu 33 0 [37,41,1] (by decide)),(m.sepC 47 (by decide))⟩,⟨⟨Z519,(m.conC 11 (by decide)),Z519,Z519⟩,(zu 23 1 [22,31,55] (by decide)),(zu 36 1 [38,44,4] (by decide)),b49.2.2.2.1.1⟩⟩,⟨⟨⟨b65.1.2.2.2.1,(R (zl 58 0 [59,56,50,42,26] (by decide)) u57 57),b65.1.2.2.2.1,b65.1.2.2.2.1⟩,⟨Z698,(m.conC 6 (by decide)),Z698,Z698⟩,(zu 27 1 [25,31,19] (by decide)),b41.2.1.2.2.1⟩,⟨⟨Z250,(zb 0 0 (by decide)),Z250,Z250⟩,(zu 17 0 [19,21,49] (by decide)),(m.sepC 30 (by decide)),(zu 45 0 [47,41,37] (by decide))⟩,⟨⟨Z349,(zb 17 4 (by decide)),Z349,Z349⟩,(zu 20 1 [22,28,4] (by decide)),(m.sepC 34 (by decide)),(R (zl 47 1 [45,43,39,63,15] (by decide)) u128 128)⟩,⟨⟨(R Z560 u73 73),(zb 36 4 (by decide)),(R Z560 u73 73),(R Z560 u73 73)⟩,b25.1.1.1.1.2,(R (zl 38 0 [39,36,34,46,6] (by decide)) u40 40),(R u118 (zu 53 1 [55,49,37] (by decide)) 118)⟩⟩,⟨⟨⟨Z156,(m.sepC 60 (by decide)),Z156,Z156⟩,⟨Z737,(m.filledC 55 (by decide)),Z737,Z737⟩,b25.2.2.2.1.1,(zu 43 0 [42,35,11] (by decide))⟩,⟨⟨Z281,(m.conC 9 (by decide)),Z281,Z281⟩,(R (zl 17 1 [16,19,21,1,49] (by decide)) u81 81),(zu 30 1 [31,28,22] (by decide)),(zu 45 1 [47,41,13] (by decide))⟩,⟨⟨Z398,(zb 21 0 (by decide)),Z398,Z398⟩,(R u118 (zu 21 1 [23,5,53] (by decide)) 118),(zu 34 1 [42,50,2] (by decide)),(R u118 b113.1.1.2.2.1 118)⟩,⟨⟨Z595,(zb 40 4 (by decide)),Z595,Z595⟩,b89.1.1.2.1.1,(zu 39 1 [38,35,55] (by decide)),(zu 54 0 [55,52,38] (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.1.1.2,(zu 54 1 [50,38,22] (by decide)),b65.1.1.1.1.2,b65.1.1.1.1.2⟩,⟨Z632,(zb 49 5 (by decide)),Z632,Z632⟩,b89.1.2.2.2.2,b105.1.1.1.1.2⟩,⟨⟨Z186,(R u64 (R u63 (zu 62 0 [63,58,54] (by decide)) 63) 64),Z186,Z186⟩,(zl 14 1 [15,12,10,30,46] (by decide)),(zu 29 0 [31,25,13] (by decide)),(zu 43 1 [47,35,59] (by decide))⟩,⟨⟨Z307,(zb 10 0 (by decide)),Z307,Z307⟩,(R (zl 18 1 [16,22,26,2,50] (by decide)) u81 81),(zl 31 1 [30,29,27,23,15] (by decide)),(R u63 (zu 46 0 [38,62,14] (by decide)) 63)⟩,⟨⟨Z500,(zb 26 2 (by decide)),Z500,Z500⟩,(zl 22 1 [23,20,18,30,54] (by decide)),(R (zl 35 1 [33,39,43,51,3] (by decide)) u116 116),(zu 51 0 [50,35,19] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.2.1,(zu 57 1 [59,61,25] (by decide)),b65.1.2.1.2.1,b65.1.2.1.2.1⟩,⟨(R Z670 u73 73),(m.conC 2 (by decide)),(R Z670 u73 73),(R Z670 u73 73)⟩,(zu 27 0 [25,19,11] (by decide)),b105.1.2.1.1.2⟩,⟨⟨Z218,(R u64 (R u63 (zu 63 0 [62,47,31] (by decide)) 63) 64),Z218,Z218⟩,(zu 15 1 [13,7,31] (by decide)),(zu 29 1 [31,25,21] (by decide)),b105.2.2.1.2.1⟩,⟨⟨Z334,(zb 12 5 (by decide)),Z334,Z334⟩,(m.sepC 20 (by decide)),(zu 33 1 [35,37,49] (by decide)),(zu 47 1 [46,45,39] (by decide))⟩,⟨⟨Z531,(zb 34 1 (by decide)),Z531,Z531⟩,(zu 23 1 [21,31,7] (by decide)),(zu 37 0 [36,33,45] (by decide)),(R u118 b113.2.1.2.1 118)⟩⟩,⟨⟨⟨b65.2.1.1.2.1,(R (R (zl 58 1 [56,62,50,42,26] (by decide)) u121 121) u127 127),b65.2.1.1.2.1,b65.2.1.1.2.1⟩,⟨Z704,(m.filledC 7 (by decide)),Z704,Z704⟩,(zu 27 1 [25,19,59] (by decide)),b105.1.2.2.2.2⟩,⟨⟨Z259,(zb 0 2 (by decide)),Z259,Z259⟩,(zu 17 0 [21,1,49] (by decide)),(zu 30 0 [31,26,14] (by decide)),(zu 45 0 [41,37,13] (by decide))⟩,⟨⟨(R (R Z374 u16 16) u24 24),(zb 18 4 (by decide)),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(zu 21 0 [20,17,29] (by decide)),(zu 34 0 [35,50,2] (by decide)),(R (R u49 (R (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z565,(zb 37 3 (by decide)),Z565,Z565⟩,b89.1.1.1.1.2,(zu 38 1 [34,46,54] (by decide)),(R u118 (zu 53 1 [55,37,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z160,(zu 60 1 [61,52,28] (by decide)),Z160,Z160⟩,(R (zl 14 0 [15,12,10,30,46] (by decide)) u16 16),b89.2.2.1.1.1,(zu 43 0 [41,59,11] (by decide))⟩,⟨⟨Z286,(m.conC 6 (by decide)),Z286,Z286⟩,(zu 18 0 [19,22,26] (by decide)),(zu 30 1 [31,22,14] (by decide)),(zu 45 1 [41,61,13] (by decide))⟩,⟨⟨Z404,(zb 21 4 (by decide)),Z404,Z404⟩,(m.sepC 22 (by decide)),(zu 35 0 [34,43,51] (by decide)),(m.sepC 50 (by decide))⟩,⟨⟨Z608,(zb 42 3 (by decide)),Z608,Z608⟩,b89.1.2.1.1.1,(zu 39 1 [38,55,7] (by decide)),(R u63 (zu 54 0 [55,62,38] (by decide)) 63)⟩⟩⟩,⟨⟨⟨⟨b1.1.1.1.2.2,(R (zl 54 1 [52,50,62,38,22] (by decide)) u127 127),b1.1.1.1.2.2,b1.1.1.1.2.2⟩,⟨Z646,(zb 52 0 (by decide)),Z646,Z646⟩,b89.2.1.1.2.2,b41.1.1.2.1.1⟩,⟨⟨Z190,(R u64 (R u63 (zu 62 0 [63,46,30] (by decide)) 63) 64),Z190,Z190⟩,(zu 15 1 [14,13,11] (by decide)),(zu 29 0 [25,21,13] (by decide)),(zl 43 1 [42,41,47,35,11] (by decide))⟩,⟨⟨Z314,(zb 10 4 (by decide)),Z314,Z314⟩,(R (zl 19 0 [18,17,23,27,3] (by decide)) u24 24),(R (zl 31 1 [30,27,23,15,63] (by decide)) u128 128),(zu 46 1 [47,42,14] (by decide))⟩,⟨⟨(R Z506 u73 73),(zb 29 0 (by decide)),(R Z506 u73 73),(R Z506 u73 73)⟩,(zl 22 1 [20,18,30,6,54] (by decide)),(zu 36 0 [37,38,4] (by decide)),(zu 51 0 [49,59,19] (by decide))⟩⟩,⟨⟨⟨Z88,(R (zl 57 1 [56,59,61,49,25] (by decide)) u121 121),Z88,Z88⟩,⟨Z678,(m.conC 8 (by decide)),Z678,Z678⟩,(zu 27 0 [31,11,59] (by decide)),(zl 41 1 [43,45,33,57,9] (by decide))⟩,⟨⟨b65.2.2.1.2.1,(R u64 (zu 63 0 [61,55,47] (by decide)) 64),b65.2.2.1.2.1,b65.2.2.1.2.1⟩,(zu 15 1 [11,7,47] (by decide)),(zu 29 1 [31,21,61] (by decide)),b105.2.2.2.2.1⟩,⟨⟨Z341,(zb 13 3 (by decide)),Z341,Z341⟩,(zu 20 0 [21,28,4] (by decide)),(zu 33 1 [35,49,1] (by decide)),(zu 47 1 [45,43,39] (by decide))⟩,⟨⟨Z544,(zb 34 5 (by decide)),Z544,Z544⟩,(zu 23 1 [19,31,55] (by decide)),(R (R (zl 37 0 [36,39,45,53,5] (by decide)) u40 40) u54 54),b113.2.2.1.2.2⟩⟩,⟨⟨⟨Z141,(zu 59 1 [58,57,43] (by decide)),Z141,Z141⟩,⟨Z718,(m.filledC 19 (by decide)),Z718,Z718⟩,(zu 27 1 [31,11,59] (by decide)),b105.2.1.1.2.2⟩,⟨⟨Z263,(zb 0 4 (by decide)),Z263,Z263⟩,(zu 17 1 [19,21,25] (by decide)),(R u63 (zu 30 0 [31,14,62] (by decide)) 63),(zl 45 0 [44,47,41,61,13] (by decide))⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(zb 19 2 (by decide)),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R (R (zl 21 0 [20,23,17,5,53] (by decide)) u24 24) u54 54),(R (zl 34 0 [35,32,42,50,2] (by decide)) u33 33),(R (R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z573,(zb 38 1 (by decide)),Z573,Z573⟩,b25.1.1.1.2.2,(zl 38 1 [39,36,34,46,6] (by decide)),(R u118 (zl 53 1 [52,55,49,61,37] (by decide)) 118)⟩⟩,⟨⟨⟨Z174,(m.sepC 61 (by decide)),Z174,Z174⟩,(zu 14 1 [15,6,30] (by decide)),b89.2.2.2.1.2,(zu 43 0 [35,59,11] (by decide))⟩,⟨⟨Z293,(zb 4 1 (by decide)),Z293,Z293⟩,(zu 18 0 [22,26,2] (by decide)),(m.sepC 31 (by decide)),(m.sepC 46 (by decide))⟩,⟨⟨Z471,(zb 22 2 (by decide)),Z471,Z471⟩,(R (zl 22 0 [23,18,30,6,54] (by decide)) u24 24),(R (zl 35 0 [34,33,39,51,3] (by decide)) u40 40),b49.2.2.1.1⟩,⟨⟨Z613,(m.conC 4 (by decide)),Z613,Z613⟩,b89.1.2.2.1.1,(zu 39 1 [37,47,7] (by decide)),(R u63 (zu 54 0 [52,62,22] (by decide)) 63)⟩⟩⟩,⟨⟨⟨⟨Z61,(R u118 (zu 55 1 [54,53,23] (by decide)) 118),Z61,Z61⟩,⟨Z654,(zb 55 1 (by decide)),Z654,Z654⟩,(zl 26 1 [27,30,18,10,58] (by decide)),b41.1.2.1.2.2⟩,⟨⟨Z194,(R u64 (R u63 (zu 63 0 [62,61,55] (by decide)) 63) 64),Z194,Z194⟩,(zu 15 1 [14,11,7] (by decide)),(zl 29 0 [28,31,25,21,61] (by decide)),b41.2.2.1.1.1⟩,⟨⟨Z319,(zb 11 2 (by decide)),Z319,Z319⟩,(zu 19 1 [18,27,3] (by decide)),(zu 33 0 [35,37,49] (by decide)),(R (zl 46 1 [47,44,42,38,62] (by decide)) u127 127)⟩,⟨⟨(R Z510 u73 73),(zb 31 1 (by decide)),(R Z510 u73 73),(R Z510 u73 73)⟩,(zu 23 1 [22,19,31] (by decide)),(R (zl 36 0 [38,32,44,52,4] (by decide)) u33 33),(zu 51 0 [55,35,19] (by decide))⟩⟩,⟨⟨⟨b1.2.1.2.1.2,(R u63 (zu 58 0 [59,62,42] (by decide)) 63),b1.2.1.2.1.2,b1.2.1.2.1.2⟩,⟨(R Z693 u16 16),(zb 61 1 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,(zu 27 1 [26,31,59] (by decide)),b41.2.1.1.1.1⟩,⟨⟨b65.2.2.2.2.1,(R u64 (zu 63 0 [59,55,31] (by decide)) 64),b65.2.2.2.2.1,b65.2.2.2.2.1⟩,(zl 15 1 [14,13,11,7,47] (by decide)),(zu 29 1 [21,13,61] (by decide)),(m.sepC 45 (by decide))⟩,⟨⟨Z345,(zb 14 5 (by decide)),Z345,Z345⟩,(R (zl 20 0 [22,16,28,4,52] (by decide)) u17 17),(R (zl 33 1 [32,35,37,41,1] (by decide)) u97 97),(zl 47 1 [46,45,43,39,15] (by decide))⟩,⟨⟨Z548,(zb 35 3 (by decide)),Z548,Z548⟩,(zl 23 1 [22,21,19,7,55] (by decide)),(R u118 (zu 37 1 [39,53,5] (by decide)) 118),(R u118 (zu 53 1 [52,55,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z151,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u116 116) u128 128),Z151,Z151⟩,⟨Z722,(m.filledC 35 (by decide)),Z722,Z722⟩,(zl 27 1 [26,25,19,11,59] (by decide)),(zl 42 1 [43,46,34,58,10] (by decide))⟩,⟨⟨Z272,(zb 1 1 (by decide)),Z272,Z272⟩,(zu 17 1 [19,25,49] (by decide)),(zu 30 0 [26,22,14] (by decide)),(zu 45 1 [44,37,13] (by decide))⟩,⟨⟨Z392,(zb 20 2 (by decide)),Z392,Z392⟩,(R u118 (zu 21 1 [20,23,53] (by decide)) 118),(zu 34 1 [35,38,2] (by decide)),b49.1.2.1.2.1⟩,⟨⟨(R Z587 u16 16),(zb 40 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,b25.1.2.1.1.1,(zl 38 1 [36,34,46,54,6] (by decide)),(R u118 (zl 53 1 [52,49,61,37,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z178,(R u118 (zu 61 1 [60,57,53] (by decide)) 118),Z178,Z178⟩,(zu 14 1 [12,6,46] (by decide)),(zl 28 1 [29,30,20,12,60] (by decide)),(zu 43 1 [42,47,11] (by decide))⟩,⟨⟨Z297,(zb 7 2 (by decide)),Z297,Z297⟩,(R (zl 18 0 [19,16,26,2,50] (by decide)) u17 17),(zu 31 1 [30,29,23] (by decide)),(zu 46 0 [47,38,14] (by decide))⟩,⟨⟨Z477,(zb 24 0 (by decide)),Z477,Z477⟩,(zu 22 1 [23,18,54] (by decide)),(zu 35 1 [34,33,3] (by decide)),b113.2.1.1.1⟩,⟨⟨Z617,(zb 47 5 (by decide)),Z617,Z617⟩,b25.1.2.2.2.1,(zu 39 1 [47,55,7] (by decide)),(zu 54 0 [50,38,22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨b1.1.1.1.2.1,(zu 54 1 [55,50,22] (by decide)),b1.1.1.1.2.1,b1.1.1.1.2.1⟩,⟨Z626,(zb 48 4 (by decide)),Z626,Z626⟩,b25.2.1.2.2.1,b41.1.1.1.2.1⟩,⟨⟨Z183,(R u118 (zu 61 1 [53,45,29] (by decide)) 118),Z183,Z183⟩,(zu 14 1 [6,30,46] (by decide)),(zu 29 0 [28,21,61] (by decide)),(zu 43 1 [41,47,11] (by decide))⟩,⟨⟨Z303,(zb 9 3 (by decide)),Z303,Z303⟩,(zu 18 1 [19,26,50] (by decide)),(zu 31 1 [29,27,15] (by decide)),(R u63 (zu 46 0 [42,38,62] (by decide)) 63)⟩,⟨⟨Z497,(zb 24 5 (by decide)),Z497,Z497⟩,(zu 22 1 [18,30,54] (by decide)),(R (zl 35 1 [34,33,39,51,3] (by decide)) u116 116),(zu 51 0 [50,55,19] (by decide))⟩⟩,⟨⟨⟨b65.1.1.2.2.2,(R (zl 57 0 [56,61,49,41,25] (by decide)) u57 57),b65.1.1.2.2.2,b65.1.1.2.2.2⟩,⟨(R Z665 u73 73),(zb 57 0 (by decide)),(R Z665 u73 73),(R Z665 u73 73)⟩,(zu 27 0 [26,19,59] (by decide)),b105.1.1.2.2.1⟩,⟨⟨b1.2.2.2.2.1,(R u64 (R u63 (zu 63 0 [62,59,31] (by decide)) 63) 64),b1.2.2.2.2.1,b1.2.2.2.2.1⟩,(zu 15 1 [14,31,47] (by decide)),(zu 29 1 [28,21,13] (by decide)),b41.2.2.2.2.2.2⟩,⟨⟨Z331,(zb 12 2 (by decide)),Z331,Z331⟩,(R (zl 19 1 [18,17,23,3,51] (by decide)) u116 116),(zu 33 0 [37,49,1] (by decide)),(R u64 (zu 47 0 [45,43,63] (by decide)) 64)⟩,⟨⟨Z520,(zb 33 0 (by decide)),Z520,Z520⟩,(zu 23 1 [22,7,55] (by decide)),(R (zl 36 1 [37,38,32,52,4] (by decide)) u97 97),b49.2.2.2.2.1⟩⟩,⟨⟨⟨b65.1.2.2.2.2,(zu 58 1 [59,50,42] (by decide)),b65.1.2.2.2.2,b65.1.2.2.2.2⟩,⟨Z699,(zb 62 3 (by decide)),Z699,Z699⟩,(zu 27 1 [25,31,11] (by decide)),(zl 42 0 [43,46,34,58,10] (by decide))⟩,⟨⟨Z251,(m.conC 0 (by decide)),Z251,Z251⟩,(zu 17 0 [19,25,1] (by decide)),(zu 30 0 [31,28,22] (by decide)),(zu 45 0 [47,37,61] (by decide))⟩,⟨⟨Z350,(zb 17 5 (by decide)),Z350,Z350⟩,(R (zl 20 1 [21,22,16,4,52] (by decide)) u81 81),(zu 34 0 [35,38,42] (by decide)),b49.1.1.1.1⟩,⟨⟨(R Z561 u73 73),(zb 36 5 (by decide)),(R Z561 u73 73),(R Z561 u73 73)⟩,b25.1.1.1.2.1,(R (zl 38 0 [39,36,34,54,6] (by decide)) u40 40),(R u118 (zu 53 1 [55,49,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z157,(R u63 (zu 60 0 [62,52,28] (by decide)) 63),Z157,Z157⟩,⟨Z740,(m.filledC 59 (by decide)),Z740,Z740⟩,b25.2.2.2.2.1,(zu 43 0 [42,59,11] (by decide))⟩,⟨⟨Z282,(m.conC 10 (by decide)),Z282,Z282⟩,(R (zl 17 1 [16,19,25,1,49] (by decide)) u81 81),(zu 30 1 [31,28,14] (by decide)),(zu 45 1 [47,37,61] (by decide))⟩,⟨⟨Z400,(zb 21 1 (by decide)),Z400,Z400⟩,(R u118 (zu 21 1 [17,29,53] (by decide)) 118),(R (zl 34 1 [35,32,42,50,2] (by decide)) u97 97),(R u118 b113.1.1.2.2.2 118)⟩,⟨⟨Z599,(zb 40 5 (by decide)),Z599,Z599⟩,b89.1.1.2.1.2,(zu 39 1 [38,35,7] (by decide)),(zu 54 0 [55,52,22] (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.1.2.1,(R (zl 54 1 [55,52,50,62,38] (by decide)) u127 127),b65.1.1.1.2.1,b65.1.1.1.2.1⟩,⟨Z633,(zb 51 1 (by decide)),Z633,Z633⟩,b89.2.1.1.1.1,b105.1.1.1.2.1⟩,⟨⟨Z187,(R u64 (R u63 (zu 62 0 [63,58,46] (by decide)) 63) 64),Z187,Z187⟩,(zl 14 1 [15,12,6,30,46] (by decide)),(zu 29 0 [31,21,13] (by decide)),(zu 43 1 [47,35,11] (by decide))⟩,⟨⟨Z308,(zb 10 1 (by decide)),Z308,Z308⟩,(m.sepC 19 (by decide)),(R (zl 31 1 [30,29,27,23,63] (by decide)) u128 128),(zu 46 1 [47,44,38] (by decide))⟩,⟨⟨Z501,(zb 26 3 (by decide)),Z501,Z501⟩,(zl 22 1 [23,20,18,6,54] (by decide)),(m.sepC 36 (by decide)),(zu 51 0 [49,55,35] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.2.2,(zu 57 1 [59,49,41] (by decide)),b65.1.2.1.2.2,b65.1.2.1.2.2⟩,⟨Z671,(zb 58 3 (by decide)),Z671,Z671⟩,(zu 27 0 [25,11,59] (by decide)),b105.1.2.1.2.1⟩,⟨⟨b65.2.1.2.2.2,(R u64 (zu 63 0 [61,59,55] (by decide)) 64),b65.2.1.2.2.2,b65.2.1.2.2.2⟩,(zu 15 1 [13,7,47] (by decide)),(zu 29 1 [31,25,13] (by decide)),b105.2.2.1.2.2⟩,⟨⟨Z335,(zb 13 0 (by decide)),Z335,Z335⟩,(zu 20 0 [21,22,28] (by decide)),(zu 33 1 [35,37,1] (by decide)),(zu 47 1 [46,43,39] (by decide))⟩,⟨⟨(R Z536 u9 9),(zb 34 2 (by decide)),(R Z536 u9 9),(R Z536 u9 9)⟩,(zu 23 1 [21,31,55] (by decide)),(R (R (zl 37 0 [36,39,33,45,53] (by decide)) u40 40) u54 54),(R u118 b113.2.1.2.2.1 118)⟩⟩,⟨⟨⟨b65.2.1.1.2.2,(m.sepC 59 (by decide)),b65.2.1.1.2.2,b65.2.1.1.2.2⟩,⟨Z705,(m.filledC 11 (by decide)),Z705,Z705⟩,(zu 27 1 [25,11,59] (by decide)),b105.2.1.1.1.1⟩,⟨⟨Z260,(m.conC 2 (by decide)),Z260,Z260⟩,(zu 17 0 [25,1,49] (by decide)),(R u63 (zu 30 0 [31,26,62] (by decide)) 63),(zu 45 0 [41,61,13] (by decide))⟩,⟨⟨(R (R Z375 u16 16) u40 40),(zb 18 5 (by decide)),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(zu 21 0 [20,29,5] (by decide)),(zu 34 0 [38,42,2] (by decide)),b113.1.1.1.1⟩,⟨⟨Z567,(zb 37 4 (by decide)),Z567,Z567⟩,b89.1.1.1.2.1,(zu 38 1 [34,54,6] (by decide)),(R u118 (zu 53 1 [49,61,37] (by decide)) 118)⟩⟩,⟨⟨⟨Z161,(zu 60 1 [61,44,28] (by decide)),Z161,Z161⟩,(R (zl 14 0 [15,12,6,30,46] (by decide)) u16 16),b89.2.2.1.1.2,(zu 43 0 [47,35,59] (by decide))⟩,⟨⟨Z287,(zb 2 2 (by decide)),Z287,Z287⟩,(zu 18 0 [19,22,2] (by decide)),(zu 30 1 [28,22,14] (by decide)),(zu 45 1 [37,61,13] (by decide))⟩,⟨⟨Z405,(zb 21 5 (by decide)),Z405,Z405⟩,(zu 22 0 [18,30,54] (by decide)),(zu 35 0 [33,43,51] (by decide)),b49.1.2.2.2.2⟩,⟨⟨Z609,(zb 43 4 (by decide)),Z609,Z609⟩,b89.1.2.1.1.2,(zu 39 1 [37,35,47] (by decide)),(R u63 (zu 54 0 [55,62,22] (by decide)) 63)⟩⟩⟩,⟨⟨⟨⟨b1.1.2.1.2.1,(m.sepC 55 (by decide)),b1.1.2.1.2.1,b1.1.2.1.2.1⟩,⟨Z647,(zb 52 1 (by decide)),Z647,Z647⟩,b89.2.1.2.1.1,b41.1.1.2.2.1⟩,⟨⟨Z191,(R u63 (zu 62 0 [58,54,46] (by decide)) 63),Z191,Z191⟩,(zu 15 1 [14,13,7] (by decide)),(zu 29 0 [25,21,61] (by decide)),(zl 43 1 [42,41,35,59,11] (by decide))⟩,⟨⟨Z315,(zb 10 5 (by decide)),Z315,Z315⟩,(R (zl 19 0 [18,17,23,3,51] (by decide)) u24 24),(R (zl 31 1 [29,27,23,15,63] (by decide)) u128 128),(zu 46 1 [47,38,14] (by decide))⟩,⟨⟨(R Z507 u73 73),(zb 29 2 (by decide)),(R Z507 u73 73),(R Z507 u73 73)⟩,(zu 23 1 [22,21,19] (by decide)),(zu 36 0 [37,44,4] (by decide)),(zu 51 0 [49,35,19] (by decide))⟩⟩,⟨⟨⟨b1.1.2.2.2.1,(R (zl 57 1 [56,59,49,41,25] (by decide)) u121 121),b1.1.2.2.2.1,b1.1.2.2.2.1⟩,⟨Z681,(m.conC 0 (by decide)),Z681,Z681⟩,(zu 27 0 [19,11,59] (by decide)),(m.sepC 42 (by decide))⟩,⟨⟨b65.2.2.1.2.2,(R u64 (zu 63 0 [61,55,31] (by decide)) 64),b65.2.2.1.2.2,b65.2.2.1.2.2⟩,(zu 15 1 [11,31,47] (by decide)),(zu 29 1 [31,13,61] (by decide)),b105.2.2.2.2.2.1⟩,⟨⟨Z342,(zb 14 0 (by decide)),Z342,Z342⟩,(zu 20 0 [22,28,4] (by decide)),(zu 33 1 [37,41,49] (by decide)),(zu 47 1 [45,39,15] (by decide))⟩,⟨⟨Z545,(zb 35 0 (by decide)),Z545,Z545⟩,(zu 23 1 [19,7,55] (by decide)),(R (zl 37 0 [36,33,45,53,5] (by decide)) u54 54),b113.2.2.2.2.2⟩⟩,⟨⟨⟨Z146,(zu 59 1 [58,57,27] (by decide)),Z146,Z146⟩,⟨Z719,(m.filledC 21 (by decide)),Z719,Z719⟩,(zu 27 1 [19,11,59] (by decide)),b105.2.1.2.1.1⟩,⟨⟨Z264,(m.conC 4 (by decide)),Z264,Z264⟩,(zu 17 1 [19,21,1] (by decide)),(zu 30 0 [28,22,14] (by decide)),(zu 45 1 [44,47,37] (by decide))⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(zb 19 3 (by decide)),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R (R (zl 21 0 [20,23,29,5,53] (by decide)) u24 24) u54 54),(R (zl 34 0 [32,38,42,50,2] (by decide)) u33 33),(m.sepC 49 (by decide))⟩,⟨⟨Z575,(zb 38 3 (by decide)),Z575,Z575⟩,b25.1.1.2.1.1,(zl 38 1 [39,36,34,54,6] (by decide)),(R u118 (zl 53 1 [52,55,49,61,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z175,(R u64 (zu 61 0 [63,45,29] (by decide)) 64),Z175,Z175⟩,(zu 14 1 [15,30,46] (by decide)),b89.2.2.2.2.1,(zl 43 0 [42,41,47,35,59] (by decide))⟩,⟨⟨Z294,(zb 5 0 (by decide)),Z294,Z294⟩,(zu 18 0 [22,2,50] (by decide)),(R u64 (zu 31 0 [29,27,63] (by decide)) 64),(R u63 (zu 46 0 [47,44,62] (by decide)) 63)⟩,⟨⟨Z472,(zb 22 3 (by decide)),Z472,Z472⟩,(zu 22 1 [23,20,18] (by decide)),(R (zl 35 0 [34,39,43,51,3] (by decide)) u40 40),b113.1.2.2.1⟩,⟨⟨Z614,(zb 47 1 (by decide)),Z614,Z614⟩,(zl 25 1 [27,29,17,9,57] (by decide)),(zu 39 1 [35,47,55] (by decide)),(zu 54 0 [52,38,22] (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.1.2.2,(R u118 (zu 55 1 [53,39,23] (by decide)) 118),b65.1.1.1.2.2,b65.1.1.1.2.2⟩,⟨Z658,(zb 55 2 (by decide)),Z658,Z658⟩,(m.sepC 27 (by decide)),(zl 41 0 [43,45,33,57,9] (by decide))⟩,⟨⟨b1.2.1.2.2.2,(R u64 (R u63 (zu 63 0 [62,61,47] (by decide)) 63) 64),b1.2.1.2.2.2,b1.2.1.2.2.2⟩,(zu 15 1 [14,11,31] (by decide)),(zl 29 0 [28,31,25,13,61] (by decide)),b41.2.2.1.2.1⟩,⟨⟨Z320,(zb 11 3 (by decide)),Z320,Z320⟩,(zu 19 1 [17,23,3] (by decide)),(zu 33 0 [35,37,1] (by decide)),(R (zl 46 1 [47,44,38,62,14] (by decide)) u127 127)⟩,⟨⟨Z512,(zb 31 2 (by decide)),Z512,Z512⟩,(zu 23 1 [22,19,7] (by decide)),(zu 36 1 [37,38,44] (by decide)),(zu 51 0 [59,35,19] (by decide))⟩⟩,⟨⟨⟨b1.2.1.2.2.1,(R u63 (zu 58 0 [59,62,26] (by decide)) 63),b1.2.1.2.2.1,b1.2.1.2.2.1⟩,⟨(R Z695 u16 16),(m.conC 7 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,(zu 27 1 [26,19,11] (by decide)),b41.2.1.1.1.2⟩,⟨⟨b65.2.2.2.2.2.1,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),b65.2.2.2.2.2.1,b65.2.2.2.2.2.1⟩,(m.sepC 17 (by decide)),(zl 29 1 [28,31,25,21,13] (by decide)),(zu 45 0 [44,47,37] (by decide))⟩,⟨⟨Z346,(zb 17 0 (by decide)),Z346,Z346⟩,(zu 20 1 [21,22,28] (by decide)),(R (zl 33 1 [32,35,37,49,1] (by decide)) u97 97),(R (zl 47 1 [46,45,43,63,15] (by decide)) u128 128)⟩,⟨⟨Z555,(zb 35 5 (by decide)),Z555,Z555⟩,(zl 23 1 [22,21,31,7,55] (by decide)),(zl 37 1 [36,39,33,45,5] (by decide)),(R u118 (zu 53 1 [52,61,37] (by decide)) 118)⟩⟩,⟨⟨⟨Z152,(R (zl 59 1 [58,57,51,43,27] (by decide)) u116 116),Z152,Z152⟩,⟨Z723,(m.filledC 37 (by decide)),Z723,Z723⟩,(m.sepC 28 (by decide)),(m.sepC 43 (by decide))⟩,⟨⟨Z275,(m.conC 7 (by decide)),Z275,Z275⟩,(zu 17 1 [19,1,49] (by decide)),(R u63 (zu 30 0 [26,22,62] (by decide)) 63),(zu 45 1 [44,61,13] (by decide))⟩,⟨⟨Z395,(zb 20 3 (by decide)),Z395,Z395⟩,(R u118 (zu 21 1 [20,17,53] (by decide)) 118),(zu 34 1 [35,42,50] (by decide)),b49.1.2.1.2.2⟩,⟨⟨(R Z590 u16 16),(zb 40 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,b25.1.2.1.2.1,(zu 39 1 [38,37,47] (by decide)),(R u118 (zl 53 1 [55,49,61,37,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z179,(R u118 (zu 61 1 [60,53,45] (by decide)) 118),Z179,Z179⟩,(zu 14 1 [12,30,46] (by decide)),(m.sepC 29 (by decide)),(zu 43 1 [42,35,59] (by decide))⟩,⟨⟨Z298,(zb 7 3 (by decide)),Z298,Z298⟩,(R (zl 18 0 [16,22,26,2,50] (by decide)) u17 17),(zu 31 1 [30,29,15] (by decide)),(R u63 (zu 46 0 [47,62,14] (by decide)) 63)⟩,⟨⟨Z479,(zb 24 1 (by decide)),Z479,Z479⟩,(zu 22 1 [23,30,6] (by decide)),(zu 35 1 [34,39,43] (by decide)),b113.2.1.1.2.1⟩,⟨⟨Z618,(zb 48 0 (by decide)),Z618,Z618⟩,b25.1.2.2.2.2,(zl 39 1 [38,37,35,47,7] (by decide)),(R u63 (zu 54 0 [62,38,22] (by decide)) 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(zu 54 1 [55,38,22] (by decide)),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z627,(zb 48 5 (by decide)),Z627,Z627⟩,(zl 26 0 [27,30,18,10,58] (by decide)),(R (R u41 (R (R (zl 40 0 [41,42,44,32,56,8] (by decide)) u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z184,(R (zl 61 1 [60,63,57,45,29] (by decide)) u128 128),Z184,Z184⟩,(zl 14 1 [15,12,10,6,30] (by decide)),(zu 29 0 [28,13,61] (by decide)),(zu 43 1 [41,35,59] (by decide))⟩,⟨⟨Z304,(zb 9 4 (by decide)),Z304,Z304⟩,(zu 18 1 [22,2,50] (by decide)),(zu 31 1 [29,23,15] (by decide)),(zu 46 0 [42,38,14] (by decide))⟩,⟨⟨Z498,(zb 25 2 (by decide)),Z498,Z498⟩,(zu 22 1 [18,6,54] (by decide)),(R (zl 35 1 [34,33,43,51,3] (by decide)) u116 116),(zu 51 0 [50,59,35] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.1.1,(zu 57 1 [59,61,49] (by decide)),b65.1.2.1.1.1,b65.1.2.1.1.1⟩,⟨(R Z666 u73 73),(zb 57 3 (by decide)),(R Z666 u73 73),(R Z666 u73 73)⟩,(zu 27 0 [25,31,19] (by decide)),b105.1.1.2.2.2⟩,⟨⟨b1.2.2.2.2.2.1,(R u64 (R u63 (zu 63 0 [62,55,47] (by decide)) 63) 64),b1.2.2.2.2.2.1,b1.2.2.2.2.2.1⟩,(zu 15 1 [13,11,31] (by decide)),(zu 29 1 [28,21,61] (by decide)),b105.2.1.2.2.2⟩,⟨⟨Z332,(zb 12 3 (by decide)),Z332,Z332⟩,(R (zl 19 1 [18,23,27,3,51] (by decide)) u116 116),(R (zl 33 0 [32,35,41,49,1] (by decide)) u33 33),(R (R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16) u40 40)⟩,⟨⟨Z529,(zb 33 4 (by decide)),Z529,Z529⟩,(zu 23 1 [21,19,31] (by decide)),(R (zl 36 1 [37,32,44,52,4] (by decide)) u97 97),b49.2.2.2.2.2⟩⟩,⟨⟨⟨b65.2.1.1.1.1,(zu 58 1 [59,50,26] (by decide)),b65.2.1.1.1.1,b65.2.1.1.1.1⟩,⟨Z702,(zb 62 4 (by decide)),Z702,Z702⟩,(zu 27 1 [25,31,59] (by decide)),b105.1.2.2.1.2⟩,⟨⟨Z255,(zb 0 1 (by decide)),Z255,Z255⟩,(zu 17 0 [19,25,49] (by decide)),(R u63 (zu 30 0 [31,28,62] (by decide)) 63),(zu 45 0 [47,37,13] (by decide))⟩,⟨⟨Z352,(zb 18 1 (by decide)),Z352,Z352⟩,(R (zl 20 1 [21,16,28,4,52] (by decide)) u81 81),(zu 34 0 [35,38,50] (by decide)),b49.1.1.1.2.1⟩,⟨⟨(R Z562 u73 73),(zb 37 0 (by decide)),(R Z562 u73 73),(R Z562 u73 73)⟩,(R (R u25 (R (R (zl 24 0 [25,26,28,16,8,56] (by decide)) u9 9) u17 17) 25) u57 57),(R (zl 38 0 [39,36,46,54,6] (by decide)) u40 40),(R u118 (zu 53 1 [55,61,37] (by decide)) 118)⟩⟩,⟨⟨⟨Z158,(R u63 (zu 60 0 [62,44,28] (by decide)) 63),Z158,Z158⟩,⟨(R Z745 u16 16),(m.filledC 61 (by decide)),(R Z745 u16 16),(R Z745 u16 16)⟩,(zl 28 0 [29,30,20,12,60] (by decide)),(zu 43 0 [41,47,11] (by decide))⟩,⟨⟨Z284,(m.conC 11 (by decide)),Z284,Z284⟩,(R (zl 17 1 [16,21,25,1,49] (by decide)) u81 81),(zu 30 1 [31,26,22] (by decide)),(zu 45 1 [47,37,13] (by decide))⟩,⟨⟨Z401,(zb 21 2 (by decide)),Z401,Z401⟩,(R u118 (zu 21 1 [17,5,53] (by decide)) 118),(R (zl 34 1 [32,38,42,50,2] (by decide)) u97 97),b113.1.2.1.2.1⟩,⟨⟨Z600,(zb 41 3 (by decide)),Z600,Z600⟩,b89.1.1.2.2.1,(zu 39 1 [38,47,55] (by decide)),(R u63 (zu 54 0 [55,50,62] (by decide)) 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (zl 54 1 [55,52,62,38,22] (by decide)) u127 127),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z643 u9 9),(zb 51 3 (by decide)),(R Z643 u9 9),(R Z643 u9 9)⟩,b89.2.1.1.1.2,(R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z188,(R u64 (R u63 (zu 62 0 [63,54,46] (by decide)) 63) 64),Z188,Z188⟩,(zl 14 1 [15,10,6,30,46] (by decide)),(zu 29 0 [31,21,61] (by decide)),(zu 43 1 [47,59,11] (by decide))⟩,⟨⟨Z309,(zb 10 2 (by decide)),Z309,Z309⟩,(zu 19 0 [18,17,51] (by decide)),(R (zl 31 1 [30,29,27,15,63] (by decide)) u128 128),(zu 46 1 [47,44,14] (by decide))⟩,⟨⟨Z503,(zb 28 1 (by decide)),Z503,Z503⟩,(zl 22 1 [23,20,30,6,54] (by decide)),(zu 36 0 [37,38,44] (by decide)),(zu 51 0 [49,55,19] (by decide))⟩⟩,⟨⟨⟨b65.1.2.2.1.1,(zu 57 1 [59,41,25] (by decide)),b65.1.2.2.1.1,b65.1.2.2.1.1⟩,⟨Z676,(zb 58 4 (by decide)),Z676,Z676⟩,(zu 27 0 [31,19,11] (by decide)),b105.1.2.1.2.2⟩,⟨⟨b65.2.2.1.1.1,(R u64 (zu 63 0 [61,59,47] (by decide)) 64),b65.2.2.1.1.1,b65.2.2.1.1.1⟩,(zu 15 1 [13,31,47] (by decide)),(zu 29 1 [31,25,61] (by decide)),b105.2.2.2.1.1⟩,⟨⟨Z336,(zb 13 1 (by decide)),Z336,Z336⟩,(zu 20 0 [21,22,4] (by decide)),(zu 33 1 [35,41,49] (by decide)),(zu 47 1 [46,43,15] (by decide))⟩,⟨⟨(R Z538 u9 9),(zb 34 3 (by decide)),(R Z538 u9 9),(R Z538 u9 9)⟩,(zu 23 1 [21,7,55] (by decide)),(R (zl 37 0 [36,39,33,45,5] (by decide)) u40 40),(R u118 b113.2.1.2.2.2 118)⟩⟩,⟨⟨⟨b65.2.1.2.1.1,(zu 59 0 [58,51,43] (by decide)),b65.2.1.2.1.1,b65.2.1.2.1.1⟩,⟨Z707,(m.filledC 13 (by decide)),Z707,Z707⟩,(zu 27 1 [31,19,11] (by decide)),b105.2.1.1.1.2⟩,⟨⟨Z261,(zb 0 3 (by decide)),Z261,Z261⟩,(R (zl 17 0 [16,19,25,1,49] (by decide)) u17 17),(zu 30 0 [31,22,14] (by decide)),(zu 45 0 [37,61,13] (by decide))⟩,⟨⟨(R (R Z376 u24 24) u40 40),(zb 19 0 (by decide)),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R (zl 21 0 [20,23,17,29,5] (by decide)) u24 24),(zu 34 0 [38,50,2] (by decide)),b113.1.1.1.2.1⟩,⟨⟨Z568,(zb 37 5 (by decide)),Z568,Z568⟩,(R (R u89 (R (R (zl 24 1 [25,26,28,16,8,56] (by decide)) u73 73) u81 81) 89) u121 121),(zu 38 1 [46,54,6] (by decide)),(R u118 (zu 53 1 [49,61,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z172,(R (R (zl 60 1 [61,62,56,52,44] (by decide)) u121 121) u127 127),Z172,Z172⟩,(R (zl 14 0 [15,10,6,30,46] (by decide)) u16 16),b89.2.2.1.2.2,(zu 43 0 [47,35,11] (by decide))⟩,⟨⟨Z288,(zb 2 3 (by decide)),Z288,Z288⟩,(zu 18 0 [19,22,50] (by decide)),(zu 30 1 [26,22,14] (by decide)),(zl 45 1 [44,47,41,37,13] (by decide))⟩,⟨⟨Z459,(zb 22 0 (by decide)),Z459,Z459⟩,(R (zl 22 0 [23,20,18,30,6] (by decide)) u24 24),(R (zl 35 0 [34,33,39,43,51] (by decide)) u40 40),b49.2.1.1.1⟩,⟨⟨Z611,(zb 45 2 (by decide)),Z611,Z611⟩,b89.1.2.1.2.1,(zu 39 1 [37,35,7] (by decide)),(zu 54 0 [55,38,22] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.2.1.2.2,(R (R (R (zl 55 0 [54,53,51,39,23] (by decide)) u24 24) u40 40) u54 54),b1.1.2.1.2.2,b1.1.2.1.2.2⟩,⟨Z648,(m.conC 3 (by decide)),Z648,Z648⟩,b89.2.1.2.1.2,b41.1.1.2.2.2⟩,⟨⟨Z192,(R u63 (zl 62 0 [60,58,54,46,30] (by decide)) 63),Z192,Z192⟩,(zu 15 1 [14,13,31] (by decide)),(zu 29 0 [25,13,61] (by decide)),(m.sepC 44 (by decide))⟩,⟨⟨Z317,(zb 11 0 (by decide)),Z317,Z317⟩,(R (zl 19 0 [18,23,27,3,51] (by decide)) u24 24),(m.sepC 33 (by decide)),(zu 46 1 [44,38,14] (by decide))⟩,⟨⟨(R Z508 u73 73),(m.conC 5 (by decide)),(R Z508 u73 73),(R Z508 u73 73)⟩,(zu 23 1 [22,21,31] (by decide)),(zu 36 0 [37,52,4] (by decide)),(zu 51 0 [55,59,35] (by decide))⟩⟩,⟨⟨⟨b1.2.1.1.1.1,(R (zl 57 1 [56,61,49,41,25] (by decide)) u121 121),b1.2.1.1.1.1,b1.2.1.1.1.1⟩,⟨Z690,(zb 60 1 (by decide)),Z690,Z690⟩,(zu 27 1 [26,31,19] (by decide)),b41.1.2.2.1.2⟩,⟨⟨b65.2.2.2.1.1,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),b65.2.2.2.1.1,b65.2.2.2.1.1⟩,(zu 15 1 [7,31,47] (by decide)),(zu 29 1 [25,21,13] (by decide)),b105.2.2.2.2.2.2⟩,⟨⟨Z343,(zb 14 2 (by decide)),Z343,Z343⟩,(zu 20 0 [22,4,52] (by decide)),(zu 33 1 [37,41,1] (by decide)),(zu 47 1 [43,39,15] (by decide))⟩,⟨⟨Z546,(zb 35 1 (by decide)),Z546,Z546⟩,(zu 23 1 [31,7,55] (by decide)),(R (R (zl 37 0 [39,33,45,53,5] (by decide)) u40 40) u54 54),(R u118 (zu 53 1 [52,55,61] (by decide)) 118)⟩⟩,⟨⟨⟨Z148,(zu 59 1 [57,43,27] (by decide)),Z148,Z148⟩,⟨Z720,(m.filledC 22 (by decide)),Z720,Z720⟩,(zl 27 1 [26,25,31,19,11] (by decide)),b105.2.1.2.1.2⟩,⟨⟨Z266,(zb 0 5 (by decide)),Z266,Z266⟩,(zu 17 1 [19,21,49] (by decide)),(R u63 (zu 30 0 [28,22,62] (by decide)) 63),(zu 45 1 [44,47,61] (by decide))⟩,⟨⟨Z387,(zb 19 4 (by decide)),Z387,Z387⟩,(R (zl 21 0 [20,17,29,5,53] (by decide)) u54 54),(zu 34 1 [35,38,42] (by decide)),b49.1.1.2.2.1⟩,⟨⟨Z581,(zb 38 4 (by decide)),Z581,Z581⟩,b25.1.1.2.1.2,(zl 38 1 [39,36,46,54,6] (by decide)),(R u118 (zl 53 1 [52,55,49,37,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z176,(zu 61 0 [57,45,29] (by decide)),Z176,Z176⟩,(zu 14 1 [12,10,6] (by decide)),b89.2.2.2.2.2.1,(zu 43 1 [42,47,35] (by decide))⟩,⟨⟨Z295,(zb 7 0 (by decide)),Z295,Z295⟩,(zu 18 0 [26,2,50] (by decide)),(R (R (zl 31 0 [30,29,27,23,15] (by decide)) u16 16) u24 24),(zu 46 0 [47,42,14] (by decide))⟩,⟨⟨Z474,(zb 22 4 (by decide)),Z474,Z474⟩,(zu 22 1 [23,20,6] (by decide)),(R (zl 35 0 [33,39,43,51,3] (by decide)) u40 40),b113.1.2.2.2.1⟩,⟨⟨Z615,(zb 47 3 (by decide)),Z615,Z615⟩,(m.sepC 26 (by decide)),(zu 39 1 [35,47,7] (by decide)),(R u63 (zu 54 0 [50,62,38] (by decide)) 63)⟩⟩⟩,⟨⟨⟨⟨b65.1.1.2.1.1,(R (R (zl 55 1 [54,51,63,39,23] (by decide)) u116 116) u128 128),b65.1.1.2.1.1,b65.1.1.2.1.1⟩,⟨Z659,(m.conC 9 (by decide)),Z659,Z659⟩,(zu 27 0 [26,31,19] (by decide)),b105.1.1.1.2.2⟩,⟨⟨b1.2.2.1.1.2,(R u64 (R u63 (zu 63 0 [62,61,31] (by decide)) 63) 64),b1.2.2.1.1.2,b1.2.2.1.1.2⟩,(zu 15 1 [14,11,47] (by decide)),(zu 29 1 [28,31,21] (by decide)),b41.2.2.1.2.2⟩,⟨⟨Z328,(zb 11 5 (by decide)),Z328,Z328⟩,(zu 19 1 [17,27,3] (by decide)),(zu 33 0 [35,41,1] (by decide)),(R (zl 46 1 [47,42,38,62,14] (by decide)) u127 127)⟩,⟨⟨Z517,(zb 31 3 (by decide)),Z517,Z517⟩,(zu 23 1 [22,19,55] (by decide)),(zu 36 1 [37,38,4] (by decide)),(zl 51 0 [50,49,55,59,19] (by decide))⟩⟩,⟨⟨⟨Z113,(R u63 (zu 58 0 [62,42,26] (by decide)) 63),Z113,Z113⟩,⟨Z696,(zb 61 3 (by decide)),Z696,Z696⟩,(zu 27 1 [26,19,59] (by decide)),b41.2.1.1.2.2⟩,⟨⟨Z247,(R u64 (zu 63 0 [55,47,31] (by decide)) 64),Z247,Z247⟩,(zu 17 0 [19,21,25] (by decide)),(zl 29 1 [28,31,25,13,61] (by decide)),(zu 45 0 [44,37,61] (by decide))⟩,⟨⟨Z347,(zb 17 2 (by decide)),Z347,Z347⟩,(zu 20 1 [21,22,4] (by decide)),(R (zl 33 1 [32,35,41,49,1] (by decide)) u97 97),(R (zl 47 1 [46,45,39,63,15] (by decide)) u128 128)⟩,⟨⟨Z557,(zb 36 2 (by decide)),Z557,Z557⟩,(zl 23 1 [21,19,31,7,55] (by decide)),(m.sepC 38 (by decide)),(R u118 (zu 53 1 [52,61,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z153,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u116 116) u128 128),Z153,Z153⟩,⟨Z724,(m.filledC 38 (by decide)),Z724,Z724⟩,b25.2.2.1.1.1,(zu 43 0 [42,47,11] (by decide))⟩,⟨⟨Z276,(zb 1 2 (by decide)),Z276,Z276⟩,(zu 17 1 [25,1,49] (by decide)),(R u63 (zu 30 0 [26,14,62] (by decide)) 63),(zu 45 1 [47,41,37] (by decide))⟩,⟨⟨Z396,(zb 20 4 (by decide)),Z396,Z396⟩,(R u118 (zu 21 1 [20,29,53] (by decide)) 118),(zu 34 1 [38,42,50] (by decide)),(R (zl 49 0 [51,53,57,33,17] (by decide)) u54 54)⟩,⟨⟨(R Z591 u16 16),(zb 40 2 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,(zl 25 0 [27,29,17,9,57] (by decide)),(zu 39 1 [38,37,7] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨⟨Z180,(R u118 (zu 61 1 [60,53,29] (by decide)) 118),Z180,Z180⟩,(zu 14 1 [10,6,30] (by decide)),(zu 29 0 [28,31,21] (by decide)),(zu 43 1 [42,59,11] (by decide))⟩,⟨⟨Z299,(zb 7 4 (by decide)),Z299,Z299⟩,(zu 18 1 [19,22,26] (by decide)),(zu 31 1 [30,27,23] (by decide)),(R u63 (zu 46 0 [44,38,62] (by decide)) 63)⟩,⟨⟨(R Z483 u9 9),(zb 24 2 (by decide)),(R Z483 u9 9),(R Z483 u9 9)⟩,(zu 22 1 [23,6,54] (by decide)),(zu 35 1 [34,43,3] (by decide)),b113.2.1.1.2.2⟩,⟨⟨Z620,(zb 48 1 (by decide)),Z620,Z620⟩,b25.2.1.1.1.2,(zl 39 1 [38,37,35,55,7] (by decide)),(zu 54 1 [55,52,38] (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
