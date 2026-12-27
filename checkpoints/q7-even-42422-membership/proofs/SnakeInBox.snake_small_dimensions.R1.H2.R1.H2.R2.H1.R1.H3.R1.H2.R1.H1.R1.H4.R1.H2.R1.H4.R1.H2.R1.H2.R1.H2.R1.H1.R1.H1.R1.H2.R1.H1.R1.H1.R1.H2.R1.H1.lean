import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s700452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 62129722712141) (lf 57349) (lf 57349)) (node (lf 50031738740763) (lf 3359007) (lf 50031738740763) (lf 50031738740763)) (lf 4094074917) (lf 121509793849485)) (node (node (lf 40134926082057) (lf 202317723697256) (lf 40134926082057) (lf 40134926082057)) (node (lf 55528894341157) (lf 3350935) (lf 55528894341157) (lf 55528894341157)) (lf 864792845361676440) (lf 6376054855)) (node (node (lf 7527046286980775231620) (lf 68727732084797) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716168319113) (lf 3490145) (lf 101716168319113) (lf 101716168319113)) (lf 106115691307167) (lf 121510330736797)) (node (node (lf 46730922074117) (lf 3219847) (lf 46730922074117) (lf 46730922074117)) (node (lf 11142328850567594852390) (lf 3506557) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 56630687899719) (lf 7852630117))) (node (node (node (lf 9463472261) (lf 110016824868412175078228012) (lf 9463472261) (lf 9463472261)) (node (lf 1279072875734867994) (lf 3408169) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 3825655847) (lf 12322920488879339946054)) (node (node (lf 110511187435657) (lf 139104664461493) (lf 110511187435657) (lf 110511187435657)) (node (lf 1026919682631073957) (lf 3260743) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 12550758555) (lf 5839069209)) (node (node (lf 43432789794823) (lf 140754468946140) (lf 43432789794823) (lf 43432789794823)) (node (lf 10994520702001000833034) (lf 3457383) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 35738356260921) (lf 53332689936415)) (node (node (lf 117110136348821) (lf 3547567) (lf 117110136348821) (lf 117110136348821)) (node (lf 131404458746027) (lf 1572928) (lf 131404458746027) (lf 131404458746027)) (lf 127008023109831) (lf 7449927751))) (node (node (node (lf 1543626759) (lf 61029808201775) (lf 1543626759) (lf 1543626759)) (node (lf 34636696870927) (lf 3408175) (lf 34636696870927) (lf 34636696870927)) (lf 12282290327) (lf 999912930287337614)) (node (node (lf 9814001136677396004875) (lf 140204310192311) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 10847144912193109417990) (lf 3457357) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 33538661785629) (lf 6376087627)) (node (node (lf 113811198697611) (lf 14093884496544365527102) (lf 113811198697611) (lf 113811198697611)) (node (lf 1417261) (lf 3482023) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 140202833862863)) (node (node (lf 100615985504407) (lf 3375377) (lf 100615985504407) (lf 100615985504407)) (lf 97318524493969) (lf 13490487432) (lf 7047274537))) (node (node (node (lf 13356032135) (lf 140203773452495) (lf 13356032135) (lf 13356032135)) (node (lf 105014031999119) (lf 3473719) (lf 105014031999119) (lf 105014031999119)) (lf 3825639449) (lf 7852499029)) (node (node (lf 112710479093899) (lf 68727732002907) (lf 112710479093899) (lf 112710479093899)) (node (lf 57728185999399) (lf 3277145) (lf 57728185999399) (lf 57728185999399)) (lf 34638576082975) (lf 53332555767837)) (node (node (lf 149534722342920) (lf 141304359002305) (lf 149534722342920) (lf 149534722342920)) (node (lf 792728653582860428) (lf 3449251) (lf 792728653582860428) (lf 792728653582860428)) (lf 112713432342661) (lf 15101313244)) (node (node (lf 84122774184073) (lf 3375385) (lf 84122774184073) (lf 84122774184073)) (lf 8855301943827497320616) (lf 129206509461643) (lf 7315742763)))) (node (node (node (node (lf 1106053) (lf 59930564993069) (lf 1106053) (lf 1106053)) (node (lf 10404369013426501148682) (lf 3522847) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 7852171301) (lf 112713499443340)) (node (node (lf 92918464454791) (lf 140753663541424) (lf 92918464454791) (lf 92918464454791)) (node (lf 10773348927599102173188) (lf 3473729) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 4094124059) (lf 5839052823)) (node (node (lf 25839664226315) (lf 68727329366109) (lf 25839664226315) (lf 25839664226315)) (node (lf 792726454291169416) (lf 3195235) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200551866543) (lf 1008927826794610844)) (node (node (lf 46732801187861) (lf 3293443) (lf 46732801187861) (lf 46732801187861)) (node (lf 91277957943849737030778894) (lf 3408255) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 56630151012359) (lf 7852564517))) (node (node (node (lf 10000375941) (lf 62129856929839) (lf 10000375941) (lf 10000375941)) (node (lf 121506572230805) (lf 3522857) (lf 121506572230805) (lf 121506572230805)) (lf 7986470967) (lf 12322920488879339913230)) (node (node (lf 7379382255801213173892) (lf 138554908508340) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368103) (lf 3424585) (lf 1368103) (lf 1368103)) (lf 35738222026797) (lf 696393)) (node (node (lf 81605370723245044522893318) (lf 69827243729007) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 102816082665643) (lf 3391851) (lf 102816082665643) (lf 102816082665643)) (lf 175926223028284) (lf 69825364451359)) (node (node (lf 954862087519248516) (lf 3457287) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 131403384938639) (lf 1835104) (lf 131403384938639) (lf 131403384938639)) (lf 1035945575865442438) (lf 6912794663))) (node (node (node (lf 4764917767) (lf 140203907735787) (lf 4764917767) (lf 4764917767)) (node (lf 52231030431759) (lf 3522863) (lf 52231030431759) (lf 52231030431759)) (lf 1515577) (lf 712789)) (node (node (lf 13624254603) (lf 7986913337) (lf 13624254603) (lf 13624254603)) (node (lf 127005875314855) (lf 3408207) (lf 127005875314855) (lf 127005875314855)) (lf 95509714830349899919687708) (lf 6107521051)) (node (node (lf 113811198828687) (lf 141304358887615) (lf 113811198828687) (lf 113811198828687)) (node (lf 59927477723173) (lf 3228021) (lf 59927477723173) (lf 59927477723173)) (lf 55531042054213) (lf 122609976598687)) (node (node (lf 100615985488007) (lf 3490065) (lf 100615985488007) (lf 100615985488007)) (lf 132503030849681) (lf 43435877294091) (lf 62129454227497))) (node (node (node (lf 22541129293831) (lf 9372026984762366017742) (lf 22541129293831) (lf 22541129293831)) (node (lf 999886538786652302) (lf 3473723) (lf 999886538786652302) (lf 999886538786652302)) (lf 3825541145) (lf 14832804037)) (node (node (lf 112709673787525) (lf 13946306040904549089338) (lf 112709673787525) (lf 112709673787525)) (node (lf 57727112224777) (lf 3473755) (lf 57727112224777) (lf 57727112224777)) (lf 69823216672815) (lf 68725718556749)) (node (node (lf 97316511015049) (lf 141304224686305) (lf 97316511015049) (lf 97316511015049)) (node (lf 1433647) (lf 3187075) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 843877)) (node (node (lf 828746454143238280) (lf 3490073) (lf 828746454143238280) (lf 828746454143238280)) (lf 450613) (lf 1679437) (lf 8255266891)))) (node (node (node (node (lf 1089541) (lf 68727060930637) (lf 1089541) (lf 1089541)) (node (lf 102815008776331) (lf 3309861) (lf 102815008776331) (lf 102815008776331)) (lf 12416622741) (lf 52232104534087)) (node (node (lf 110512261111943) (lf 8389566549) (lf 110512261111943) (lf 110512261111943)) (node (lf 125905692598437) (lf 3178821) (lf 125905692598437) (lf 125905692598437)) (lf 8254906427) (lf 14967038103)) (node (node (lf 43431850270727) (lf 14020088513050675347548) (lf 43431850270727) (lf 43431850270727)) (node (lf 1400875) (lf 3342691) (lf 1400875) (lf 1400875)) (lf 140200551833759) (lf 1826911)) (node (node (lf 10182981059645553156100) (lf 3391749) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 97318524477583) (lf 3539327) (lf 97318524477583) (lf 97318524477583)) (lf 12027736550504451858438) (lf 16443547813))) (node (node (node (lf 13221666949) (lf 69826572574799) (lf 13221666949) (lf 13221666949)) (node (lf 990878240020267148) (lf 3326251) (lf 990878240020267148) (lf 990878240020267148)) (lf 93696104730989123407757334) (lf 113813078204559)) (node (node (lf 7379454317793767399556) (lf 8523800663) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 30239321546759) (lf 3195211) (lf 30239321546759) (lf 30239321546759)) (lf 68723570860077) (lf 6510157849)) (node (node (lf 87420906365063) (lf 69827243663423) (lf 87420906365063) (lf 87420906365063)) (node (lf 129205167038635) (lf 3211631) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 69825364353055)) (node (node (lf 47830836387863) (lf 3260681) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651726) (lf 4899528713) (lf 16040911015))) (node (node (node (lf 10134560903) (lf 132507192058063) (lf 10134560903) (lf 10134560903)) (node (lf 10551960982613777399822) (lf 3277107) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 31339772715033) (lf 1761493)) (node (node (lf 11476885643) (lf 958569) (lf 11476885643) (lf 11476885643)) (node (lf 819750800968704134) (lf 3162451) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738356244511) (lf 53332555817037)) (node (node (lf 7600842271574581174410) (lf 9445881521099734106334) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11068532865973856059428) (lf 3211639) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 55530505150469) (lf 1008928926440472734)) (node (node (lf 963870386419851398) (lf 3277077) (lf 963870386419851398) (lf 963870386419851398)) (lf 106114751766673) (lf 50033081278475) (lf 7584161865))) (node (node (node (lf 13745036271621) (lf 9372022478413690945710) (lf 13745036271621) (lf 13745036271621)) (node (lf 8191210140077751713934) (lf 3244349) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115288703145) (lf 14295802005)) (node (node (lf 95118293049477) (lf 140204578791611) (lf 95118293049477) (lf 95118293049477)) (node (lf 10920940896786378440712) (lf 3244383) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 96114251527134608856891422) (lf 105181121517887267174711324)) (node (node (lf 792713258540826760) (lf 1157564759124345056) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 34637770743823) (lf 3277179) (lf 34637770743823) (lf 34637770743823)) (lf 954875284611965060) (lf 1892581)) (node (node (lf 101165338624136) (lf 3293467) (lf 101165338624136) (lf 101165338624136)) (lf 1499317) (lf 12249124504285601153092) (lf 16846282987)))) (node (node (node (node (lf 2483200005) (lf 68726792429613) (lf 2483200005) (lf 2483200005)) (node (lf 1286173) (lf 3260711) (lf 1286173) (lf 1286173)) (lf 16443154581) (lf 52232104534031)) (node (node (lf 92919001325701) (lf 68727329300533) (lf 92919001325701) (lf 92919001325701)) (node (lf 99517413499013) (lf 3293509) (lf 99517413499013) (lf 99517413499013)) (lf 94905178124558541550600218) (lf 1108007568553853078)) (node (node (lf 25840603750411) (lf 14020088509751603462204) (lf 25840603750411) (lf 25840603750411)) (node (lf 58827831877675) (lf 3506533) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751548574) (lf 53332690001999)) (node (node (lf 99516071190661) (lf 3482023) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015105904807) (lf 1294366) (lf 105015105904807) (lf 105015105904807)) (lf 113812943986823) (lf 7449944167))) (node (node (node (lf 1006706695) (lf 69826438324271) (lf 1006706695) (lf 1006706695)) (node (lf 1302559) (lf 3457325) (lf 1302559) (lf 1302559)) (lf 16577405111) (lf 131406606491847)) (node (node (lf 5033287691) (lf 69826975162423) (lf 5033287691) (lf 5033287691)) (node (lf 56628540203047) (lf 3342667) (lf 56628540203047) (lf 56628540203047)) (lf 68723839311925) (lf 6376104027)) (node (node (lf 113810124972175) (lf 69826438225983) (lf 113810124972175) (lf 113810124972175)) (node (lf 129204361715851) (lf 3375473) (lf 129204361715851) (lf 129204361715851)) (lf 1153027620231119024) (lf 105785658223678075989245982)) (node (node (lf 47832447049751) (lf 3457291) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783085) (lf 13490503876) (lf 7584161895))) (node (node (node (lf 11208351879) (lf 132507191861423) (lf 11208351879) (lf 11208351879)) (node (lf 105014032031895) (lf 3424565) (lf 105014032031895) (lf 105014032031895)) (lf 35737953542169) (lf 696389)) (node (node (lf 86321394720907) (lf 2056315) (lf 86321394720907) (lf 86321394720907)) (node (lf 1384489) (lf 3293523) (lf 1384489) (lf 1384489)) (lf 69823350956087) (lf 51133398229021)) (node (node (lf 149534722342920) (lf 9445881518900173848766) (lf 149534722342920) (lf 149534722342920)) (node (lf 95119232770189) (lf 3342711) (lf 95119232770189) (lf 95119232770189)) (lf 11953940565910847266820) (lf 6510338141)) (node (node (lf 1677910025) (lf 3227927) (lf 1677910025) (lf 1677910025)) (lf 132504104607913) (lf 12175328519692063694858) (lf 1925227))) (node (node (node (lf 40134925950981) (lf 1657386792662171752) (lf 40134925950981) (lf 40134925950981)) (node (lf 55528357437477) (lf 3244351) (lf 55528357437477) (lf 55528357437477)) (lf 864792845495992488) (lf 778327)) (node (node (lf 6346382602072256233604) (lf 139654822969530) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 92919941079177) (lf 3375457) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117051) (lf 139103322218701)) (node (node (lf 1220629) (lf 1157563658807279808) (lf 1220629) (lf 1220629)) (node (lf 61027123585063) (lf 3391869) (lf 61027123585063) (lf 61027123585063)) (lf 1630279) (lf 1876069)) (node (node (lf 50029859676187) (lf 3440925) (lf 50029859676187) (lf 50029859676187)) (lf 1482805) (lf 12249124504285601153092) (lf 16846250155))))) (node (node (node (node (node (lf 90117) (lf 62129722712109) (lf 90117) (lf 90117)) (node (lf 10404368998033204142090) (lf 3408159) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 4094074901) (lf 121509793800333)) (node (node (lf 79791760533807327459983364) (lf 141303419363505) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528357404677) (lf 3375425) (lf 55528357404677) (lf 55528357404677)) (lf 1531963) (lf 7986733143)) (node (node (lf 7527046286980976582788) (lf 68727732019293) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716705222793) (lf 3514795) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117039) (lf 139103053717661)) (node (node (lf 46732801155093) (lf 3227907) (lf 46732801155093) (lf 46732801155093)) (node (lf 11142328842320922066958) (lf 3539325) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 47833655336967) (lf 7315693637))) (node (node (node (lf 10000343173) (lf 1957999) (lf 10000343173) (lf 10000343173)) (node (lf 10478164998020038606868) (lf 3424553) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 3825655831) (lf 12322848423038629232654)) (node (node (lf 110512261177481) (lf 139104664330421) (lf 110512261177481) (lf 110512261177481)) (node (lf 1026915284316102788) (lf 3293511) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 16845856939) (lf 712729)) (node (node (lf 43433863536647) (lf 139105000128732) (lf 43433863536647) (lf 43433863536647)) (node (lf 10994736881380318609451) (lf 3506535) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1441187619047702584) (lf 69825498701855)) (node (node (lf 117110136283269) (lf 3358983) (lf 117110136283269) (lf 117110136283269)) (node (lf 131403384971407) (lf 1638472) (lf 131403384971407) (lf 131403384971407)) (lf 118211393151111) (lf 7449927719))) (node (node (node (lf 2617368583) (lf 69826438094895) (lf 2617368583) (lf 2617368583)) (node (lf 52228882915343) (lf 3440943) (lf 52228882915343) (lf 52228882915343)) (lf 16577388711) (lf 1071970524325265550)) (node (node (lf 9597722763) (lf 139654554501302) (lf 9597722763) (lf 9597722763)) (node (lf 100617059377319) (lf 3490125) (lf 100617059377319) (lf 100617059377319)) (lf 68723570810925) (lf 8255168603)) (node (node (lf 96217938911367) (lf 14093884494345342271550) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538124898341) (lf 3506545) (lf 33538124898341) (lf 33538124898341)) (lf 46734412161093) (lf 123710025097375)) (node (node (lf 118208171548823) (lf 3408145) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849705) (lf 1663051) (lf 57731273269289))) (node (node (node (lf 7305658333200028598407) (lf 140203773452463) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 122606218043535) (lf 3506487) (lf 122606218043535) (lf 122606218043535)) (lf 35737953443865) (lf 7852433477)) (node (node (lf 112711552835723) (lf 69827243630683) (lf 112711552835723) (lf 112711552835723)) (node (lf 57727112241161) (lf 3342681) (lf 57727112241161) (lf 57727112241161)) (lf 69823216705583) (lf 68725987057741)) (node (node (lf 18253750280) (lf 141304358904033) (lf 18253750280) (lf 18253750280)) (node (lf 96768634470540) (lf 3473785) (lf 96768634470540) (lf 96768634470540)) (lf 125908377215173) (lf 140752589668572)) (node (node (lf 101715094462613) (lf 3408153) (lf 101715094462613) (lf 101715094462613)) (lf 8855234388183685070992) (lf 128656686547147) (lf 8255299691)))) (node (node (node (node (lf 1138821) (lf 68727060930661) (lf 1138821) (lf 1138821)) (node (lf 87421711769739) (lf 3178789) (lf 87421711769739) (lf 87421711769739)) (lf 7852171285) (lf 120960038027404)) (node (node (lf 110510650499207) (lf 17181843632) (lf 110510650499207) (lf 110510650499207)) (node (lf 10773348927599370608644) (lf 3506497) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 8254890043) (lf 7986667543)) (node (node (lf 43431850270731) (lf 68727329366077) (lf 43431850270731) (lf 43431850270731)) (node (lf 828755251310133384) (lf 3228003) (lf 828755251310133384) (lf 828755251310133384)) (lf 140200551866527) (lf 1135030266232471708)) (node (node (lf 46732801122309) (lf 3318163) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015240155307) (lf 3441023) (lf 105015240155307) (lf 105015240155307)) (lf 12027736550504854519879) (lf 6778560549))) (node (node (node (lf 11074117765) (lf 69826572574823) (lf 11074117765) (lf 11074117765)) (node (lf 121506572230797) (lf 3244331) (lf 121506572230797) (lf 121506572230797)) (lf 3691307031) (lf 100949364644899552838074382)) (node (node (lf 7379454313395251101828) (lf 134705476960436) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 30239724216359) (lf 3457353) (lf 30239724216359) (lf 30239724216359)) (lf 35738222026781) (lf 5704851481)) (node (node (lf 87420906365067) (lf 69827243728991) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218878664843) (lf 3457387) (lf 96218878664843) (lf 96218878664843)) (lf 175926223028280) (lf 69825364418639)) (node (node (lf 1237015) (lf 3490055) (lf 1237015) (lf 1237015)) (node (lf 7010555477762724118670) (lf 1966192) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1646665) (lf 108203214782563847118569510))) (node (node (node (lf 4765048839) (lf 132507192090831) (lf 4765048839) (lf 4765048839)) (node (lf 10551816850382935736334) (lf 3162419) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 35737953558569) (lf 745557)) (node (node (lf 10403045515) (lf 974953) (lf 10403045515) (lf 10403045515)) (node (lf 100617059360903) (lf 3457359) (lf 100617059360903) (lf 100617059360903)) (lf 95509714816837451367415836) (lf 8255135771)) (node (node (lf 6420178585566483398790) (lf 141304358756543) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1351112876580225060) (lf 3277173) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 55530236715013) (lf 140202699579551)) (node (node (lf 118208171532423) (lf 3522833) (lf 118208171532423) (lf 118208171532423)) (lf 106114751766697) (lf 58829979623499) (lf 7047258185))) (node (node (node (lf 40133315338247) (lf 9372026984762366017710) (lf 40133315338247) (lf 40133315338247)) (node (lf 999903581552459926) (lf 3506491) (lf 999903581552459926) (lf 999903581552459926)) (lf 106115288719529) (lf 16443482325)) (node (node (lf 95118293082253) (lf 140204713140459) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920724715757726105608) (lf 3539291) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823216672799) (lf 51132995575837)) (node (node (lf 97316510998665) (lf 141304224686273) (lf 97316510998665) (lf 97316510998665)) (node (lf 34637770743847) (lf 3195259) (lf 34637770743847) (lf 34637770743847)) (lf 117111747289221) (lf 876645)) (node (node (lf 84122707067016) (lf 3162395) (lf 84122707067016) (lf 84122707067016)) (lf 483381) (lf 51132458688581) (lf 8255266859)))) (node (node (node (node (lf 1409359877) (lf 68727060930605) (lf 1409359877) (lf 1409359877)) (node (lf 86871888846986) (lf 3326245) (lf 86871888846986) (lf 86871888846986)) (lf 16443187381) (lf 61028197556295)) (node (node (lf 84122371432581) (lf 8389566517) (lf 84122371432581) (lf 84122371432581)) (node (lf 99517145063557) (lf 3195205) (lf 99517145063557) (lf 99517145063557)) (lf 3959775259) (lf 16577650887)) (node (node (lf 25840603766799) (lf 14020088513050675347516) (lf 25840603766799) (lf 25840603766799)) (node (lf 32438747504683) (lf 3391845) (lf 32438747504683) (lf 32438747504683)) (lf 140200551768223) (lf 53332690034767)) (node (node (lf 86321931657349) (lf 3416479) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403519221927) (lf 1179664) (lf 131403519221927) (lf 131403519221927)) (lf 12027736550504854511622) (lf 15369543845))) (node (node (node (lf 13221798021) (lf 69826572574767) (lf 13221798021) (lf 13221798021)) (node (lf 120956816408724) (lf 3375405) (lf 120956816408724) (lf 120956816408724)) (lf 12819308727) (lf 131406606491851)) (node (node (lf 1138699) (lf 8523800631) (lf 1138699) (lf 1138699)) (node (lf 56628540153895) (lf 3244363) (lf 56628540153895) (lf 56628540153895)) (lf 68723570860061) (lf 794649)) (node (node (lf 96216999387271) (lf 69827243532351) (lf 96216999387271) (lf 96216999387271)) (node (lf 129204227498123) (lf 3244399) (lf 129204227498123) (lf 129204227498123)) (lf 141300197744817) (lf 105785658228184424664186958)) (node (node (lf 30238247673863) (lf 3293449) (lf 30238247673863) (lf 30238247673863)) (lf 8781505959783715618958) (lf 4899512329) (lf 16577781959))) (node (node (node (lf 11208302727) (lf 132507192058031) (lf 11208302727) (lf 11208302727)) (node (lf 10551960982613777367054) (lf 3309875) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 3825655849) (lf 1753300)) (node (node (lf 13624369291) (lf 958521) (lf 13624369291) (lf 13624369291)) (node (lf 1035927981531660455) (lf 3195219) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823350956091) (lf 68725987057755)) (node (node (lf 7600842271574581174406) (lf 9445881521099734106302) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1351139265865949220) (lf 3228023) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 55531042021381) (lf 1144037465621381278)) (node (node (lf 1253401) (lf 3293461) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 58829174300683) (lf 7584161833))) (node (node (node (lf 22541129293829) (lf 1974385) (lf 22541129293829) (lf 22541129293829)) (node (lf 1351717) (lf 3309885) (lf 1351717) (lf 1351717)) (lf 106115288703129) (lf 16443416725)) (node (node (lf 112710479093893) (lf 139654890217706) (lf 112710479093893) (lf 112710479093893)) (node (lf 10920940896786378424328) (lf 3293535) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 96114251522628260181950494) (lf 123709890928845)) (node (node (lf 96766755192972) (lf 1157564759124345024) (lf 96766755192972) (lf 96766755192972)) (node (lf 61027123585067) (lf 3309947) (lf 61027123585067) (lf 61027123585067)) (lf 1026932878649892996) (lf 1925349)) (node (node (lf 1269787) (lf 3326235) (lf 1269787) (lf 1269787)) (lf 1532085) (lf 1495245658989871172) (lf 16040943819)))) (node (node (node (node (lf 4630683653) (lf 59930162339885) (lf 4630683653) (lf 4630683653)) (node (lf 1279055281468424212) (lf 3309863) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 1098979476296204436) (lf 61028197556239)) (node (node (lf 110511187370117) (lf 68727329169461) (lf 110511187370117) (lf 110511187370117)) (node (lf 125906229502117) (lf 3342661) (lf 125906229502117) (lf 125906229502117)) (lf 12819325099) (lf 6510272585)) (node (node (lf 43432789794827) (lf 141304224768245) (lf 43432789794827) (lf 43432789794827)) (node (lf 58826892337163) (lf 3539301) (lf 58826892337163) (lf 58826892337163)) (lf 9371810785588483047582) (lf 69825498701911)) (node (node (lf 117108257235077) (lf 3490053) (lf 117108257235077) (lf 117108257235077)) (node (lf 96218744414351) (lf 1376296) (lf 96218744414351) (lf 96218744414351)) (lf 127008023060679) (lf 7047274567))) (node (node (node (lf 1543577607) (lf 61030076637231) (lf 1543577607) (lf 1543577607)) (node (lf 17044242358287) (lf 3506477) (lf 17044242358287) (lf 17044242358287)) (lf 12819292327) (lf 122609439662223)) (node (node (lf 2885902347) (lf 13798732086115580952630) (lf 2885902347) (lf 2885902347)) (node (lf 56628003266567) (lf 3375437) (lf 56628003266567) (lf 56628003266567)) (lf 35738221912093) (lf 6241869899)) (node (node (lf 113811198713999) (lf 14093884496544902529118) (lf 113811198713999) (lf 113811198713999)) (node (lf 1053937981860438154) (lf 3408241) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 140750441922744) (lf 123710025162959)) (node (node (lf 10256777044238889312262) (lf 3522827) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 97318524526737) (lf 110514207752328) (lf 62129454243913))) (node (node (node (lf 13355835527) (lf 140203773485263) (lf 13355835527) (lf 13355835527)) (node (lf 122606218076311) (lf 3522869) (lf 122606218076311) (lf 122606218076311)) (lf 4362543157) (lf 958549)) (node (node (lf 95117487743115) (lf 69827377979499) (lf 95117487743115) (lf 95117487743115)) (node (lf 22542605918217) (lf 3342675) (lf 22542605918217) (lf 22542605918217)) (lf 35738356146207) (lf 68725718605853)) (node (node (lf 149534722342920) (lf 9408965512754617893054) (lf 149534722342920) (lf 149534722342920)) (node (lf 97318390243469) (lf 3375481) (lf 97318390243469) (lf 97318390243469)) (lf 11953940565911115702276) (lf 193520556818524)) (node (node (lf 3825410071) (lf 3277079) (lf 3825410071) (lf 3825410071)) (lf 132503030800529) (lf 129206509478091) (lf 7449976939))) (node (node (node (lf 22541666230281) (lf 1657386792662171752) (lf 22541666230281) (lf 22541666230281)) (node (lf 29139809902597) (lf 3277119) (lf 29139809902597) (lf 29139809902597)) (lf 864792845495992472) (lf 712775)) (node (node (lf 7526974222789667537028) (lf 2072701) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716705222823) (lf 3408225) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372719) (lf 123709890863261)) (node (node (lf 15944596496389) (lf 3162371) (lf 15944596496389) (lf 15944596496389)) (node (lf 61026049777679) (lf 3416479) (lf 61026049777679) (lf 61026049777679)) (lf 47834058006599) (lf 7315726437)) (node (node (lf 50029725442059) (lf 3473693) (lf 50029725442059) (lf 50029725442059)) (lf 4094107701) (lf 1495254456089550916) (lf 15772246187))))) (node (node (node (node (node (lf 90119) (lf 68726792478797) (lf 90119) (lf 90119)) (node (lf 10404369013426501156891) (lf 3473695) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 7852236853) (lf 120960038027460)) (node (node (lf 79791760605869319544422404) (lf 17181843694) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10773132750418941878276) (lf 3408193) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 4228358203) (lf 6376054807)) (node (node (lf 1171471) (lf 68727732019261) (lf 1171471) (lf 1171471)) (node (lf 6789194545579406164104) (lf 3539297) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117023) (lf 139103053652125)) (node (node (lf 29139004465157) (lf 3260675) (lf 29139004465157) (lf 29139004465157)) (node (lf 11142328850567594852366) (lf 3359103) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 56629748359175) (lf 7315693605))) (node (node (node (lf 11074084997) (lf 69826572574827) (lf 11074084997) (lf 11074084997)) (node (lf 1279072875734867988) (lf 3457321) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 7986421815) (lf 12322920480632667160590)) (node (node (lf 110512261243017) (lf 134705544077493) (lf 110512261243017) (lf 110512261243017)) (node (lf 1026919682362613892) (lf 3342663) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16845856923) (lf 6510256201)) (node (node (lf 43433863667727) (lf 140754468896988) (lf 43433863667727) (lf 43433863667727)) (node (lf 10994736881380184383498) (lf 3539303) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1441187619047702584) (lf 69825364451407)) (node (node (lf 954848893111279748) (lf 3383707) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015105872015) (lf 1671244) (lf 105015105872015) (lf 105015105872015)) (lf 127007486173319) (lf 7986798663))) (node (node (node (lf 4764852231) (lf 110620845065368920025317422) (lf 4764852231) (lf 4764852231)) (node (lf 52231030431771) (lf 3457327) (lf 52231030431771) (lf 52231030431771)) (lf 16577388695) (lf 1071978770998050958)) (node (node (lf 10403029131) (lf 135805122822326) (lf 10403029131) (lf 10403029131)) (node (lf 96218610196615) (lf 3539277) (lf 96218610196615) (lf 96218610196615)) (lf 68723570810909) (lf 6376087579)) (node (node (lf 113810124955783) (lf 141304358985951) (lf 113810124955783) (lf 113810124955783)) (node (lf 59926403964965) (lf 3539313) (lf 59926403964965) (lf 59926403964965)) (lf 55530505183301) (lf 140202833862815)) (node (node (lf 118207768879239) (lf 3440913) (lf 118207768879239) (lf 118207768879239)) (lf 106114751783057) (lf 50033081294923) (lf 7584161893))) (node (node (node (lf 1122313) (lf 131407143362735) (lf 1122313) (lf 1122313)) (node (lf 122608365592727) (lf 3522871) (lf 122608365592727) (lf 122608365592727)) (lf 4362543145) (lf 5704818709)) (node (node (lf 86321394720901) (lf 13946306041455445753914) (lf 86321394720901) (lf 86321394720901)) (node (lf 31338833158153) (lf 3359067) (lf 31338833158153) (lf 31338833158153)) (lf 69823216705567) (lf 53332555702301)) (node (node (lf 79724190736521) (lf 141304358904001) (lf 79724190736521) (lf 79724190736521)) (node (lf 95119165653132) (lf 3539321) (lf 95119165653132) (lf 95119165653132)) (lf 117111478853765) (lf 17181712606)) (node (node (lf 101715094462601) (lf 3424537) (lf 101715094462601) (lf 101715094462601)) (lf 8855301943827497320592) (lf 128656552321162) (lf 7449960523)))) (node (node (node (node (lf 1138823) (lf 62129722662989) (lf 1138823) (lf 1138823)) (node (lf 102815008792731) (lf 3227941) (lf 102815008792731) (lf 102815008792731)) (lf 93091568025198314593222676) (lf 120960037978252)) (node (node (lf 92919001325703) (lf 2007157) (lf 92919001325703) (lf 92919001325703)) (node (lf 99517413531813) (lf 3522881) (lf 99517413531813) (lf 99517413531813)) (lf 4228341803) (lf 14967038151)) (node (node (lf 17043571204103) (lf 68727329235005) (lf 17043571204103) (lf 17043571204103)) (node (lf 828759099802173576) (lf 3260771) (lf 828759099802173576) (lf 828759099802173576)) (lf 105015642808479) (lf 1135030266232406172)) (node (node (lf 10182981059645553180693) (lf 3326211) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 97318524510351) (lf 3473791) (lf 97318524510351) (lf 97318524510351)) (lf 12027664488512367419398) (lf 107598678076773038304034852))) (node (node (node (lf 13221601413) (lf 62129856897103) (lf 13221601413) (lf 13221601413)) (node (lf 121506572181645) (lf 3260715) (lf 121506572181645) (lf 121506572181645)) (lf 7986405415) (lf 122609439695047)) (node (node (lf 7379454317793297612932) (lf 2023543) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 25841275035655) (lf 3539273) (lf 25841275035655) (lf 25841275035655)) (lf 68723839311931) (lf 696345)) (node (node (lf 96216999387275) (lf 69827243728959) (lf 96216999387275) (lf 96216999387275)) (node (lf 129204361732267) (lf 3506539) (lf 129204361732267) (lf 129204361732267)) (lf 175926223011896) (lf 52232641437727)) (node (node (lf 17044108140551) (lf 3178761) (lf 17044108140551) (lf 17044108140551)) (node (lf 8781505959783715651750) (lf 2064508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57729259987013) (lf 16577847527))) (node (node (node (lf 79187223900077411688054791) (lf 132507192090799) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10551960965571011592206) (lf 3195187) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 35737953558553) (lf 745559)) (node (node (lf 11476787339) (lf 7986815033) (lf 11476787339) (lf 11476787339)) (node (lf 127005875364007) (lf 3490127) (lf 127005875364007) (lf 127005875364007)) (lf 1564735) (lf 104576584825608357357895706)) (node (node (lf 7600770206283894702214) (lf 140204578824415) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1351139264859291684) (lf 3309941) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 55531042086981) (lf 140202699514015)) (node (node (lf 118209782210711) (lf 3178773) (lf 118209782210711) (lf 118209782210711)) (lf 97318390276241) (lf 50032947060747) (lf 7047258153))) (node (node (node (lf 22541666164743) (lf 9372026984762365821102) (lf 22541666164743) (lf 22541666164743)) (node (lf 999903581552459918) (lf 3522875) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115288719513) (lf 14832803989)) (node (node (lf 112710479126669) (lf 140204713140411) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920940896786378440740) (lf 3244381) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 69823216607263) (lf 68725718556701)) (node (node (lf 792713258540826760) (lf 141304224555201) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 25841409253391) (lf 3219847) (lf 25841409253391) (lf 25841409253391)) (lf 125907840311429) (lf 876647)) (node (node (lf 101165338640532) (lf 3244315) (lf 101165338640532) (lf 101165338640532)) (lf 483383) (lf 59928551710789) (lf 7181262891)))) (node (node (node (node (lf 2483101701) (lf 62129722466349) (lf 2483101701) (lf 2483101701)) (node (lf 102265051635850) (lf 3211559) (lf 102265051635850) (lf 102265051635850)) (lf 12148056213) (lf 43435743043599)) (node (node (lf 92918464454789) (lf 7852564565) (lf 92918464454789) (lf 92918464454789)) (node (lf 125906229469349) (lf 3227973) (lf 125906229469349) (lf 125906229469349)) (lf 8254873643) (lf 14430036119)) (node (node (lf 43432789811215) (lf 14020088513050675216444) (lf 43432789811215) (lf 43432789811215)) (node (lf 25841543503883) (lf 3424613) (lf 25841543503883) (lf 25841543503883)) (lf 7084410014100092207262) (lf 69825498701915)) (node (node (lf 99516339658901) (lf 3424517) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015240155279) (lf 1245208) (lf 105015240155279) (lf 105015240155279)) (lf 118211393167559) (lf 134155788124324))) (node (node (node (lf 7231862348606289805445) (lf 62129856700463) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 120956816408716) (lf 3391789) (lf 120956816408716) (lf 120956816408716)) (lf 12416639143) (lf 122609439694991)) (node (node (lf 1812062219) (lf 7986798647) (lf 1812062219) (lf 1812062219)) (node (lf 56627600613383) (lf 3260747) (lf 56627600613383) (lf 56627600613383)) (lf 35738221977645) (lf 598041)) (node (node (lf 113809185431687) (lf 69826975227967) (lf 113809185431687) (lf 113809185431687)) (node (lf 102816082649227) (lf 3285391) (lf 102816082649227) (lf 102816082649227)) (lf 141300197695665) (lf 105784551419033653416149022)) (node (node (lf 30238650327047) (lf 3358987) (lf 30238650327047) (lf 30238650327047)) (lf 8781505959233624260750) (lf 12101532526851584983048) (lf 15503777959))) (node (node (node (lf 13355786375) (lf 140203907735759) (lf 13355786375) (lf 13355786375)) (node (lf 86441664369572064459407374) (lf 3326259) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 3825655833) (lf 1744981)) (node (node (lf 13624500363) (lf 860217) (lf 13624500363) (lf 13624500363)) (node (lf 1035927981128999046) (lf 3227987) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 35738356211759) (lf 53332555816989)) (node (node (lf 7600842271574514024582) (lf 9445881521099733975230) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318390292645) (lf 3252619) (lf 97318390292645) (lf 97318390292645)) (lf 11953940565911115726917) (lf 1144036915261587614)) (node (node (lf 13745439023113) (lf 3326229) (lf 13745439023113) (lf 13745439023113)) (lf 132503030833297) (lf 12175328513094859710474) (lf 62129453998121))) (node (node (node (lf 40133315338245) (lf 62129856946281) (lf 40133315338245) (lf 40133315338245)) (node (lf 29140078370853) (lf 3326269) (lf 29140078370853) (lf 29140078370853)) (lf 101716973658265) (lf 1098999269653250196)) (node (node (lf 112711552835717) (lf 139654890217658) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318121824421) (lf 3318163) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405487) (lf 139103322218709)) (node (node (lf 96766755192968) (lf 1157564759124213952) (lf 96766755192968) (lf 96766755192968)) (node (lf 61026049810447) (lf 3342715) (lf 61026049810447) (lf 61026049810447)) (lf 1026937276696404100) (lf 1925351)) (node (node (lf 17044376608779) (lf 3375389) (lf 17044376608779) (lf 17044376608779)) (lf 1532087) (lf 1495254455082893380) (lf 16040943787)))) (node (node (node (node (lf 4630814725) (lf 68726792233005) (lf 4630814725) (lf 4630814725)) (node (lf 1279072873654468628) (lf 3326247) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 1499191) (lf 61028197523471)) (node (node (lf 110512261111941) (lf 13724936101521842143284) (lf 110512261111941) (lf 110512261111941)) (node (lf 125905692565637) (lf 3211591) (lf 125905692565637) (lf 125905692565637)) (lf 12819325083) (lf 794711)) (node (node (lf 43433863536651) (lf 140754468946164) (lf 43433863536651) (lf 43433863536651)) (node (lf 32438747488267) (lf 3359079) (lf 32438747488267) (lf 32438747488267)) (lf 9371806279240076607646) (lf 53332690001951)) (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403384971431) (lf 1409068) (lf 131403384971431) (lf 131403384971431)) (lf 118210990497927) (lf 7047274535))) (node (node (node (lf 2617319431) (lf 69826438291535) (lf 2617319431) (lf 2617319431)) (node (lf 34636696870935) (lf 3522861) (lf 34636696870935) (lf 34636696870935)) (lf 12819292311) (lf 131405532684431)) (node (node (lf 5033385995) (lf 140204310323415) (lf 5033385995) (lf 5033385995)) (node (lf 10846928735012546469894) (lf 3391821) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 68723839311917) (lf 8255152219)) (node (node (lf 96217938911371) (lf 14093884496544902529086) (lf 96217938911371) (lf 96217938911371)) (node (lf 1053944578930204810) (lf 3441009) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 140750441922736) (lf 140202833862871)) (node (node (lf 10256777044239291965446) (lf 3211535) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 132503030849709) (lf 110514207752328) (lf 62129454243881))) (node (node (node (lf 11208417415) (lf 140203773485231) (lf 11208417415) (lf 11208417415)) (node (lf 122606218076303) (lf 3359031) (lf 122606218076303) (lf 122606218076303)) (lf 31339638497305) (lf 696341)) (node (node (lf 112709673787531) (lf 69827377979483) (lf 112709673787531) (lf 112709673787531)) (node (lf 57727112241189) (lf 3178841) (lf 57727112241189) (lf 57727112241189)) (lf 69823350956079) (lf 53332555767885)) (node (node (lf 149534722342920) (lf 141304359002353) (lf 149534722342920) (lf 149534722342920)) (node (lf 792728653582860428) (lf 3408249) (lf 792728653582860428) (lf 792728653582860428)) (lf 117111747322053) (lf 141302345490653)) (node (node (lf 1677893641) (lf 3293463) (lf 1677893641) (lf 1677893641)) (lf 132504104607889) (lf 113813212455051) (lf 8255283307))) (node (node (node (lf 40133852274697) (lf 202317723713644) (lf 40133852274697) (lf 40133852274697)) (node (lf 55528894308389) (lf 3309887) (lf 55528894308389) (lf 55528894308389)) (lf 833265998702641304) (lf 974935)) (node (node (lf 7527046280383705464964) (lf 68727732084845) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318121824393) (lf 3440993) (lf 97318121824393) (lf 97318121824393)) (lf 106115691372703) (lf 139103322218653)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 61027123585039) (lf 3441021) (lf 61027123585039) (lf 61027123585039)) (lf 56630151028807) (lf 7047258181)) (node (node (lf 50031738724379) (lf 3490077) (lf 50031738724379) (lf 50031738724379)) (lf 3825639461) (lf 121509793849541) (lf 1126030764498567338))))) (node (node (node (node (node (lf 141837671120900) (lf 68726792478765) (lf 141837671120900) (lf 141837671120900)) (node (lf 10404369013426366930954) (lf 3490079) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 3557072917) (lf 990904631520952460)) (node (node (lf 84122371432583) (lf 16175186096) (lf 84122371432583) (lf 84122371432583)) (node (lf 10773348923201055662084) (lf 3440961) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 4094124075) (lf 7986667591)) (node (node (lf 17043571204107) (lf 68727731888189) (lf 17043571204107) (lf 17043571204107)) (node (lf 828759099802173604) (lf 3162467) (lf 828759099802173604) (lf 828759099802173604)) (lf 105015911243935) (lf 1135030266232471756)) (node (node (lf 46731190509573) (lf 3285391) (lf 46731190509573) (lf 46731190509573)) (node (lf 11142328850567594819598) (lf 3383707) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 56630687948871) (lf 7852564549))) (node (node (node (lf 13221568645) (lf 62129856929871) (lf 13221568645) (lf 13221568645)) (node (lf 86322065875085) (lf 3506473) (lf 86322065875085) (lf 86322065875085)) (lf 4228309031) (lf 12322920488879339945998)) (node (node (lf 6198790635083801870468) (lf 138554908639444) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1026919682631049348) (lf 3375433) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1126004372998013082) (lf 794709)) (node (node (lf 81605370651179753903570950) (lf 2089087) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 10994736881380318601226) (lf 3359083) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 1441187619047702584) (lf 52232909873183)) (node (node (lf 954862087250813060) (lf 3424519) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 131404458746023) (lf 1687630) (lf 131404458746023) (lf 131404458746023)) (lf 1035945575462789254) (lf 7986798631))) (node (node (node (lf 2617434119) (lf 110621361574202983892762670) (lf 2617434119) (lf 2617434119)) (node (lf 52228882882575) (lf 3506479) (lf 52228882882575) (lf 52228882882575)) (lf 9076653869361651826838) (lf 1071978770998018190)) (node (node (lf 11476770955) (lf 974965) (lf 11476770955) (lf 11476770955)) (node (lf 127005338443943) (lf 3359055) (lf 127005338443943) (lf 127005338443943)) (lf 68723570745373) (lf 8255135819)) (node (node (lf 113811198697607) (lf 141304358887647) (lf 113811198697607) (lf 113811198697607)) (node (lf 59927477723179) (lf 3178869) (lf 59927477723179) (lf 59927477723179)) (lf 42336097181701) (lf 140202699579599)) (node (node (lf 118209782161559) (lf 3457297) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607919) (lf 58829174317131) (lf 62129454227529))) (node (node (node (lf 13745036271623) (lf 140203773255855) (lf 13745036271623) (lf 13745036271623)) (node (lf 855771350710796430) (lf 3391803) (lf 855771350710796430) (lf 855771350710796430)) (lf 4362543129) (lf 7852433429)) (node (node (lf 95117487743109) (lf 13946297033705294348346) (lf 95117487743109) (lf 95117487743109)) (node (lf 57728185999397) (lf 3391835) (lf 57728185999397) (lf 57728185999397)) (lf 34638307647519) (lf 68725987057693)) (node (node (lf 97316511015053) (lf 141304358772929) (lf 97316511015053) (lf 97316511015053)) (node (lf 96768634421388) (lf 3162491) (lf 96768634421388) (lf 96768634421388)) (lf 125907571875973) (lf 17181712604)) (node (node (lf 101715094446217) (lf 3473689) (lf 101715094446217) (lf 101715094446217)) (lf 8855301943827497287824) (lf 128656686538890) (lf 7449960491)))) (node (node (node (node (lf 9262121092) (lf 62129722662957) (lf 9262121092) (lf 9262121092)) (node (lf 102814874558603) (lf 3260709) (lf 102814874558603) (lf 102814874558603)) (lf 12416622757) (lf 1695823)) (node (node (lf 110511187370119) (lf 8389566565) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119098552453) (lf 3547567) (lf 95119098552453) (lf 95119098552453)) (lf 4228341787) (lf 16577716439)) (node (node (lf 25839664226311) (lf 68726792364093) (lf 25839664226311) (lf 25839664226311)) (node (lf 828759099802157192) (lf 3309923) (lf 828759099802157192) (lf 828759099802157192)) (lf 140200551833775) (lf 1135028616360984732)) (node (node (lf 10182981059645284720644) (lf 3350935) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015240155303) (lf 3506559) (lf 105015240155303) (lf 105015240155303)) (lf 12027736546106405347334) (lf 16443547845))) (node (node (node (lf 11074183301) (lf 62129856897071) (lf 11074183301) (lf 11074183301)) (node (lf 86321998758028) (lf 3309867) (lf 86321998758028) (lf 86321998758028)) (lf 7986405399) (lf 131405532717255)) (node (node (lf 7379454317793767399558) (lf 8523800679) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 56628003282983) (lf 3162443) (lf 56628003282983) (lf 56628003282983)) (lf 33539064438813) (lf 794697)) (node (node (lf 113809185431691) (lf 69827243663455) (lf 113809185431691) (lf 113809185431691)) (node (lf 102815948431499) (lf 3244397) (lf 102815948431499) (lf 102815948431499)) (lf 106115691389105) (lf 69825364418591)) (node (node (lf 30238650343447) (lf 3211529) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781442908838841073806) (lf 2080894) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 40136939708425) (lf 16040911047))) (node (node (node (lf 9597689991) (lf 140203907735783) (lf 9597689991) (lf 9597689991)) (node (lf 10551960982613777399830) (lf 3227955) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4362543159) (lf 185823505596500)) (node (node (lf 13624270987) (lf 974905) (lf 13624270987) (lf 13624270987)) (node (lf 127005338427527) (lf 3539279) (lf 127005338427527) (lf 127005338427527)) (lf 35738356244527) (lf 1810525)) (node (node (lf 7600842263877932630150) (lf 140204578693311) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1351139265865949226) (lf 3342709) (lf 1351139265865949226) (lf 1351139265865949226)) (lf 46734412128261) (lf 1144037465621446862)) (node (node (lf 963870386017198214) (lf 3195157) (lf 963870386017198214) (lf 963870386017198214)) (lf 132503030833321) (lf 58829040082955) (lf 57731139051561))) (node (node (node (lf 40134925950983) (lf 9372026984762097385646) (lf 40134925950983) (lf 40134925950983)) (node (lf 999903581552427150) (lf 3178813) (lf 999903581552427150) (lf 999903581552427150)) (lf 101717107875993) (lf 16443416773)) (node (node (lf 112711552868493) (lf 139105067163835) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920940888539839889416) (lf 3211615) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 96111964126363120197550110) (lf 68725718491165)) (node (node (lf 79724123619464) (lf 141303419248833) (lf 79724123619464) (lf 79724123619464)) (node (lf 61026049810471) (lf 3244411) (lf 61026049810471) (lf 61026049810471)) (lf 125908377182341) (lf 194620672491620)) (node (node (lf 101165338640520) (lf 3277083) (lf 101165338640520) (lf 101165338640520)) (lf 168229171806260) (lf 59929625468997) (lf 109412288176133265261412394)))) (node (node (node (node (lf 4630585349) (lf 68726792429645) (lf 4630585349) (lf 4630585349)) (node (lf 102265185853578) (lf 3227943) (lf 102265185853578) (lf 102265185853578)) (lf 16443154597) (lf 61029271330891)) (node (node (lf 110510650499205) (lf 68727329300565) (lf 110510650499205) (lf 110510650499205)) (node (lf 125905424130181) (lf 3260741) (lf 125905424130181) (lf 125905424130181)) (lf 8254873627) (lf 16577650839)) (node (node (lf 43433863553039) (lf 14020088513050138345532) (lf 43433863553039) (lf 43433863553039)) (node (lf 58827026571307) (lf 3457381) (lf 58827026571307) (lf 58827026571307)) (lf 9371810785588751548590) (lf 53332690034719)) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (node (lf 131403519221903) (lf 1277980) (lf 131403519221903) (lf 131403519221903)) (lf 127007486189767) (lf 1892455))) (node (node (node (lf 1105927) (lf 69826438324303) (lf 1105927) (lf 1105927)) (node (lf 120956816359564) (lf 3440941) (lf 120956816359564) (lf 120956816359564)) (lf 12416639127) (lf 131405532717199)) (node (node (lf 2885804043) (lf 7986667575) (lf 2885804043) (lf 2885804043)) (node (lf 30239724199943) (lf 3293515) (lf 30239724199943) (lf 30239724199943)) (lf 35738221977629) (lf 12691792315561036808216)) (node (node (lf 96217938927759) (lf 69826975096895) (lf 96217938927759) (lf 96217938927759)) (node (lf 129205167055019) (lf 3309935) (lf 129205167055019) (lf 129205167055019)) (lf 106115624272048) (lf 105785658228184424664186910)) (node (node (lf 47830836371463) (lf 3391755) (lf 47830836371463) (lf 47830836371463)) (lf 97318524526761) (lf 110514274869385) (lf 1108016365720617126))) (node (node (node (lf 10134610055) (lf 140203907735727) (lf 10134610055) (lf 10134610055)) (node (lf 87421577519247) (lf 3391797) (lf 87421577519247) (lf 87421577519247)) (lf 35737953542185) (lf 761941)) (node (node (lf 7453250302387237781643) (lf 1693418338862825528) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1035927981531652230) (lf 3277139) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 35738356211743) (lf 68725718605901)) (node (node (lf 1187857) (lf 9445881521099197104318) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 3277175) (lf 97318390292621) (lf 97318390292621)) (lf 11953868503918762827780) (lf 1843297)) (node (node (lf 1677910037) (lf 3211543) (lf 1677910037) (lf 1677910037)) (lf 106114751733905) (lf 12175328519691929477130) (lf 7047028777))) (node (node (node (lf 22541666164741) (lf 1657386792662171752) (lf 22541666164741) (lf 22541666164741)) (node (lf 24741763391493) (lf 3211583) (lf 24741763391493) (lf 24741763391493)) (lf 106115288604825) (lf 1761367)) (node (node (lf 112711552966797) (lf 138555311341754) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716168335525) (lf 3342687) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405471) (lf 123709890928797)) (node (node (lf 96766755176584) (lf 1157564758318907584) (lf 96766755176584) (lf 96766755176584)) (node (lf 34637770711055) (lf 3375485) (lf 34637770711055) (lf 34637770711055)) (lf 1026937276964839556) (lf 15705358564)) (node (node (lf 32437673631771) (lf 3391773) (lf 32437673631771) (lf 32437673631771)) (lf 12483739828) (lf 1495254456089550922) (lf 16846250187)))) (node (node (node (node (lf 9592613182896179576837) (lf 110016382146554406048989228) (lf 9592613182896179576837) (lf 9592613182896179576837)) (node (lf 10478164998020038606868) (lf 3375401) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 4228325431) (lf 61029271330831)) (node (node (lf 92919001391241) (lf 139104664461525) (lf 92919001391241) (lf 92919001391241)) (node (lf 810742502202318980) (lf 3227975) (lf 810742502202318980) (lf 810742502202318980)) (lf 16845889723) (lf 712777)) (node (node (lf 25840603750407) (lf 1153060609606975708) (lf 25840603750407) (lf 25840603750407)) (node (lf 58827026554891) (lf 3424615) (lf 58827026554891) (lf 58827026554891)) (lf 1581121) (lf 69825498701903)) (node (node (lf 117108525670533) (lf 3522821) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015105904783) (lf 1425454) (lf 105015105904783) (lf 105015105904783)) (lf 127007083520135) (lf 7986864231))) (node (node (node (lf 4764803079) (lf 69826438291503) (lf 4764803079) (lf 4764803079)) (node (lf 52228882915351) (lf 3359023) (lf 52228882915351) (lf 52228882915351)) (lf 16577454263) (lf 1071978770998051014)) (node (node (lf 5033517067) (lf 140204310323383) (lf 5033517067) (lf 5033517067)) (node (lf 10847144912192706764806) (lf 3440973) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 68723839311901) (lf 6241869851)) (node (node (lf 113810124955787) (lf 14093884496544902398014) (lf 113810124955787) (lf 113810124955787)) (node (lf 1053944579064422538) (lf 3457393) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 140750441873584) (lf 123710025162911)) (node (node (lf 87421443301511) (lf 3326223) (lf 87421443301511) (lf 87421443301511)) (lf 106114751783081) (lf 13490503816) (lf 7047274569))) (node (node (node (lf 13355901063) (lf 131407411798191) (lf 13355901063) (lf 13355901063)) (node (lf 122608365592731) (lf 3424567) (lf 122608365592731) (lf 122608365592731)) (lf 3825639465) (lf 6241820741)) (node (node (lf 95118293049483) (lf 69827377979451) (lf 95118293049483) (lf 95118293049483)) (node (lf 31338833174537) (lf 3211609) (lf 31338833174537) (lf 31338833174537)) (lf 69823350956063) (lf 68725987057749)) (node (node (lf 18253750286) (lf 141304359002337) (lf 18253750286) (lf 18253750286)) (node (lf 96768634470564) (lf 3424633) (lf 96768634470564) (lf 96768634470564)) (lf 125907840344261) (lf 140752589668572)) (node (node (lf 10330428896601853558792) (lf 3326231) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 7084346957107568115856) (lf 129206375243915) (lf 7315742795))) (node (node (node (lf 40134926016521) (lf 202317723713640) (lf 40134926016521) (lf 40134926016521)) (node (lf 55528088969221) (lf 3326271) (lf 55528088969221) (lf 55528088969221)) (lf 864792845495894168) (lf 712727)) (node (node (lf 7527046286980976582794) (lf 68727732084829) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318121808009) (lf 3473761) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117047) (lf 139103053717709)) (node (node (lf 46731190542357) (lf 3195139) (lf 46731190542357) (lf 46731190542357)) (node (lf 11142112669538808283150) (lf 3473789) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 43435608825863) (lf 7047258149)) (node (node (lf 50029859659787) (lf 3522845) (lf 50029859659787) (lf 50029859659787)) (lf 3825639445) (lf 112713566560397) (lf 68727060930667))))))
set_option maxRecDepth 524288 in
private def p700452 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e726b3c81d09860d4a6b2c2ab09d20e1a6b1c31309c60e126b0c3150709357e60d88eb117a1dda6aecb9b0a7e14f427b84709ab72c343b74d5996161dba6abc743174d35562bd86289aa711cc1fb4d5189ee08341354d4f8b8a17246074d4d85521eda6a5c4f70a7535260b981770256317a6a3c6ff0ca5351639184df04a1350e2338ba09a83023c04d800e9a7f262c4e94d3d82f234ee0f88b949a7319543294d358226045469a4d3780fe058269acba7173e21641de888894ab2954327898f15b534ce4c38a5194a20fba697cd2f152d34c61e18ca299f72e6c5ca80a519f534661e7832b109a214c68c4d2f930e27425dfc60d0c16009c5df4d2d92b22eba695cbdb07dd2fbe1e08bee9a5308442534cd582563352693c85f173d28264d08a08931b001c4c7898c90c321845d74d2593022a72691c50d07ed34861f7876f14a2338659a8b0c97c70f046708c2494972f8c5254ce399c628fa555c9991555347e19583b09a3b144c3a6826e97b7001c5ed8a509a370ec45cf4d198eee0a441b04445888a073a68bc20b0461345641a887e9a27027c587c3c102d9254e4a98bae9313262457a8b0e97932f245d24bff97fe2e6a4bec00712f625f44e6865d031d2f3e26f84db179d34465028d0f96822b2a686c13902dd342e390825082db04dc0b64aa996c22aa2684c237172d33e65d0846719f1341e1db83b307620b0c19483f69a0b001c6728a909a070a443bb4cf9975211240bc8b9519f233ec05281f09a0304440b04cff899e134c5e7cbcf173d33f638f894299f71abc5d14cf9974211945cd4cf798822a0a67ac16119e731e43ad4c95992a063a678c5db0c1133be50089c099db0fbc675c98f14a933a632e869d15a32b440c74ce7970e2b1a672cb6912f5338e5c38a8299c3136c5cf4bd18e46137c5e8875a99bf30ec43e4cdd906221fa667cccf010e05da66dc32d173d33663208ba697a32f441274c35810e30d266bc83310f93356098800e98bf022462f495592aa255c3d68bc499a70e1c43e8cd1947e2e1c59c4ccf82e605dc0958c34999b0f141ee83d7173e2eac5cd883319971f4c43c4bc997922e9a664c161070a331e63089c0998b222c5d54cc3910a2eaa4f4cb0313d1330657a89f0997f04540b04cbd950628065c38a0099770414092817307922e7a65cc9a5138132861038ca10c9d32de5cd82c3173d32d641188550c4e2e9a659c2ad06fd32c64c18006995f05846228522995b13e427f83f6995725ac4454ca98fba23a2653c007040e327e64f898295db212c428877693e7263c4f94a6f94de132a378caed0de132965aa8ad498cb213c6324ca390ae2222650cad5193f2d544f64b6796d22d9a64ec75b189614aa64dcb031515326652583ee992f313c2964c9593a2281e5ed8006933b26745034c938e8e215431f4c9189ae06d41294ad18c9e27345b48ad0991f07ac21b81f0991b214c4268776991702945cd4c8996da2bba643cc450a5132162968c83988e2202640c9270e9d31fe2948c7d988a058263dc6970d1e09aa63ccaff18ef2d044e34c7582c231ce2968c45988a271a638cb050a522a364d08a8c944b2d045124c6f92fa2b443274c6d91260fba635c81518d321f4633cc3b0eb53196424877698c726945c2894098c32e1c51f4c5f812a003a62eca8d0eb626845824c5b87de31664f68b55149d315e328870698ab1d6c61d8880967f2d0459f4c53974e21545d54c5188162462627cc33123131360f681f100a20742625ca8b16032c0c5804c498a52311e59f8c4596822a224f2cb6113c9310e5a282f1145326845144c41970e2e1261fcb7b16f130f604b8ba298772cfc5a08afe987325545d74c378e221c7c1368139174d30d6049800e98672de45bd8a8498632a142924c2f813e2e6a616c57f0c4527ae4f58b69139930ae3ea88809853133426f8b99026e09ba613c5610b81309625f85289847194c60d86f7175a12fc5cb4c218e82219c09d8646983f0d745ce4c0d904620c460683b08a1f14242874c1d976a179c06a83b498371bd43294c198e82219c4ab4c178976302c1458a4b16d2282a60ac50911da2552609c1ab02f207540f4c1e91729143e28783f6982305ec0bf8bdc981f151c2a18bdd800e2f743274c0d82762e9a605c4b709560fba604c133025a003a603c31d02320e12602c07b18072e6c600c3cf11152ffe1ed888a90c72174431877697fb000c00a83530696200c1934bfb869e2fe64fd8a39968228e25fbc5c10b7e157c2b087770b3e003a5fac5c10b7e1d7c2ae868d0ca52fce01a800e8a07140c5cf4bf18bf62bec55ecb7b15792fbe09d817097db27f45818b8097d722245d54be986220d3a5f3cb0f0edd2f96189838497c72da45a34be18f021e241a94bdf800e262c4c44bdd95ae2f6e59a898497b322b45ebc951175d11c6235847107ed2f564268b9e97a72dec4fb4bd194022e1c57c4bcf90ae2eba5e6c5bf0b8215742af86530b3615842ce8777001e177c06b46618cc222725e5c0db06560d825e4c5db0c152f1e128804103752f1622281c311892f0e339841911552ef62338bbd014a2e52163cb9b058e2e7a5e0c5610c7e2efe2ee800e977b1124232830b86162e6a5ddc5950ac6194a5dccb9b173a0a441b34bb78abe18325dac0cf0bcd2ece31f8647019e17925d8c8151101) (ReplayFast.packedGroup 6 0x265c5118a83134a2e1432a83b110462bb43bc8da50e22190406480d506c209cc3c982f30fae347e2dc8ba28763191c3218743019205cc5cc8b93075f044c0ac435d801a002c1de885902820cac1d883af08760b543b887750f6a2ecc3218743019214641f982a506b9027e0528b970ece25a45d6896f174212fc4b18baf00ca0f3c04f8ba71be62e4c6d88b951afa347c6fecc8702c537ee4c581629bf31b6c6fbc1f9044137d66c08bbe9b97221c4118aed0ef236f268fc4cd09be13745cc8b9f027e216468f4d799af22e7a6d8c767013e2e9c0328df3172636c45cf88591b9537ce1e78c5f01b637ae0978172813f027c5ca8deb1b5537c62938a8513262de448b8919111e36f43958d029bdf10fc3db4deb9bd6183c1e78651012237b62dc85a90f5e221a6f5c767013e2e546a183cf014a2e5c4b48bad12de2e8425f80651b56028c2b18b931bb62e7c64688869bd3245c6f3cac116822dfa681c8db11ba338262cc3ef18b2082204fc3cf110e35f4032876712de2e844b18baf014a2e5c4b48bad097e027c5c98dc3173e0cac1e78d029bcb13744a04de38c9e36fc50a4de1844a27dc4c989c302c53226327873719122b4a6efc8170a8a17ea6e8c4671b3526163278ad7166a06b44c280069b8b07e40fa8c0e9b3f189c6cf86289b6703bc3064d998a7e11cc656853c923f247c5d64d97804a0d9a6c6c82318ca1de46d04d8794aa302a691c4bf197311942964c6d8c1a2e92565c7af0b710ece1d98b9e92f725ec0034ac799c60e124c3c00b001a02b24c0c0e30bba182a426c00b001a02aa30ac065099a366a2b9cb9f0a0e348a196c53d174102963b38963175e25a45d6896f174202946c68021001e015401b80f7174a37446e68b931b0e1954032832d032e023c6be82331afe19d45d18b9b03e615042b987710ee61de43c985e5109a2e9c34f8615130236cc6cb864e93031de46e68b93046607cc4b18baf0caa2b5c4c38b0d1b8a260250ec15d131726844e5498192c62ebc4b48bad110e36ec1de8b9f022e260230ac963175e2e9c34f896f174225a45d68823110621c41af8dbb06d20c446cb864f0c2a26065638cb902b918563eb8ad715b2261c4c58b0d14a626046d28b8517122e344d2899313322a9c5948acb0c2a16d24c0c4d909a631b44c0484d8c86220c42c8a1c865b258c5d7896f174202946c68021001e0154029805101ee37446e68b931b0e01945ca8d431b5221345d38dd30e862e6426f852b151226644e3815902262e7c1de8859075e190c19685e4909b37345c9896f1742350c4b18baf1ad636c46cd8b99173e133413383bd0766089c42688530cea158c3bb46158c2a36626eec3cf075e340e42688531a060d7a286c50d173d376e08b8c749bb30274048800e9baf0fc41fa84331a0e0cfa6d6c3af173d36366c680a51b5a08da6eaca890a5936b60cb819f172a36b40074d4392de350a6e9c6410c8e1fcc2f24d8d9ba237340528237032e067c33880af0162003a1dac3b5173d2b1e5638ae50c5215f42bd8d8c9b9b03ac6e64dd1814a013c0078023004208da052c0df014a08d2653c25304a206b46534c9f993e001a4c1cb551305373e44789189b970f3c44341a18fe6221a052c0df041e02941fb81a1046d029606f80cb1b9a0344006800b07e2373c6e88dcb014a029c1e7830106b93746006800b015211bc0554dcf81be034c30583f101be032c6e680d1001a002c6e78dcb014a029c1e78362814b034c06580d101be002c6c38197014a1d9c33a85630b6e0a94321888306c1373e006800b1b0e02a4055819703da0f3c33a84410ae60a441834dcd87aa05ca6e5c20b0ca21d9c4b18dc98eaa1d826e3c7b70eed371641b883d0edd356e4c38d5a9b87045c26e8c7e99df33bc12840b180aa16e2057c0b1001202ba6c3cd870ce608da6e0c64f13ae36fe5b68ad29b1b35d43138d8d106e33824c4c76f1312001a6dec52719ee36926ddc7110ec136e608b8db789ba32ba6dac6d711ba24526d9c7250e56193a6d8c96f12c62e845d784671b5f13746cd4dad812236ae35a8ba29b2b105c1524d879b0e008406f800f00aa03ac3378d95012236a65d186b5172928763b9835f09420cfa4c7c98f1439369e5268b6d13ad36964a0894311b623746d1c8b1115e33826d0c15b1382269456386290c4e15f46cfc57b1ae9367619483aa9b37326c0b14d958b7202c26c3c02101be003c0758b930ce60194046808f1746360c20984491736003c01b888d0ece25bc4b18ba108f22ebc3eb841d1b0d287e26d825093031f5c34f8d970c9e2b4c56b8981130e28545868a1f134a2b1c5938d991aea22bc2be88d71b2a16d26ccc6210afa1dbc46d88050fdd287e50f8b5b05e2235c3d382c09b2f171436b8d8d0be62b945c38aba9b2b2aac5b14d938d3e303a6c8c6271b1f057465c8ac69b1b237436b86cc9b170fbc1928a4f16aa28aa6c4c3bd1755361e0b189c5138e265c4cc8a2316be2a2417882f311ae14ac29687a709ba134c20082c11b0b0fbc50a8b6d1499360e0f681f100a23606010800e9aff1124232846717362e540f88d7d811a02640074d7b83da2e526bcc859110d35de3a187609aeb17142e38ce18c9e1dbc6708ad69ae71d144ab4d71906a21ea6b7c957175d35b625f852c9ad732fc26f8c9b9392326c2954d6986ce)) (q (ReplayFast.packedGroup 6 0x264c5a28d651343268452445bb8c0603a406e800f011616742dd4e0389be380608a873104a537fe2ed86409be716543204df182b2089403d81791bdb07ac5ca4deb90fe373e0af8dcb9686372658189c896f336c446b84610d5a29524c9c8791676264c5bc8db7922e24646d9c8df11ba36c6448889314a936060618d809b571bcc3294da982ee03a466a81749b3b088410e84c502fe295652a83ee84cf099c1368691039d365e08984ed19913636371875a9af333441c24d53865213d41d64ccf809e327e066800e99170d3c1a98313062e09d413c8d2098e718142db8642980311942954ad788ca366a4fbccf302c526662368d52932f133426d898584ce2e624c0c363094208ba445c163138e26645448cb89113008407d4885899a37f242ac13d0422141c1364743851a106a2dcc4cd09b614f66ce8b9e890314fc23884f90a7911fe24083f108fd0ef60fb81f51a550d9e0d88984813f2b5c3274097813e2e5404b8daa8163340c48b409f813e2e4c0588c3501b605cc066836286ab103c152426984d22e620f6c26b1731027e1aa809f12c61d9204fc35500ca027c04b86f7172e058c4e389991512055c058865118362eb43368baf06ce2e9c1de8b99014a2e844b781ed180202ba1dec06502c6271c4cc8a891386264c4fb86cf06b62e8425f8d6d184a08846e184cd03e62e7c1ad8ba104da04f46bf436786ce0d6c5d043678162027c37b8b970ca2306c5d68c2509ba35e21adc96f0ec90d5604f80b10eba222a058c0971746027c37b8b970de62e943288c1b175a195403283d307aa0ef45d08b93173e12fc0b189c713322a241aa876501622e9c1ad8dc3175d0d6e08b871106aa3634442435592c637f426e8bae81631d0c3a08b99175e029626f8c24812f027c33480b1013e1bdc5cb80971726194460d8bad0cd219ac367865500ca02945d3835512de258c3ae888917422ebc25f83670b72221c4118aed10b21de43ca8b9f04e6009414884dd001e2e6c6b68dbd01662a145438a891326265c4cc89f71446271c112822105d605640f986c5055a0aac0898b9904da09a421e851709060d6a2dcc065020a31f46b64367812e2e4c04f86f7172e1b3c33586690ca2306c5d686f3174a02945d3835512de2e8425f8963175e22243ae865500ca0f3c1de888306ce35b45cd8b9f020a043c0848113150a2a1c26e86451732264c4cb89f716f2288c112822106ba07cc134826d087a073c28b809b0906126c00780c906ca09cc17582ab06f636f4362835b98b208240c28c9e86ab222c44283d3174212fc1de8b9f10aa2bb45d785b90f2a137431e862f06aa0d6c0128c25001e2a1406b8361932607cc4fb8220814b027c37b8b97012e2e4c3288c1b175a19a430780a513022e841e9836083db19443b287550a7a13dc13284fd07ee11cc0f6498180ca12fc0b189c713322a24296846508ce0592052c0971726027c37b8b970ca2306c5d6866900ca25bc4b18ba1175e12fc6e18b9f077a0292444c96f1742350c232816599162e52052c60f0ca237b204bc09f0116025c050800f172a26045d3816512de350c052416587aa036c0b289810ca219a444487550ec902960528ba09303036c1ea8dea814b1bdc5cb865118362eb425f83d50de62e9433486550c1e22240528bae9113258c1b0c889159616a42dc40a587aa036c0b28b990d9e029439884df1b7a1da440b8df082cb04ac0b940a581b60f544218b9f025a05ca04fc165013e0f54052817286bb205c6e740a5813e008406d800f186a022c6d4409f8ece25bc5d0809f173611940528b9712d22eb425f80650c1a2e4a0b2c76712de2e8404f8b9b08ca02945cb8969175a12fc032810506ba059463a8b9282cb013c0b28db30c16009c067800e86bb04141ae876712de2e8404f8b9b08ca02945cb8969175a12fc4b18baf00ca0d841b3860d13022e4a4d2cccf173126063288dc919aa333c04b8da88c1b31cc0b143618042030c0b280fa86bb01940528b970ece25bc5d08963175e25a45d684bf013e2e6c2328361020a0d74027800f0042365c1b3c3d5077a2e4c6db8b9e86c30d9c5cf885906c2221a1b3c36106ba1d9c4b78ba1013e2e6c23280a5172e25a45d684bf12c62ebc26e8525151226644e383670c1a05cc5c9806502b2044c5cc87431ba601546cb800e8c1b0d9c3b3896f1742027c5cd8465014a2e5c4b48bad097e258c5d784dd06c20d7432a8021001e01546e987111b950ec6446867486cf1d9c4b78ba1013e2e6c23280a5172e25a45d684bf12c62ebc26e8525150e265c511836100ca0d9c077896f17422e6c2328969175a12fc4b18baf09ba14945448999138e01946d843678c1a15745d187d705e609cc1b3436186ba1d9c4b78ba1013e2e6c23280a5172e25a45d684bf12c62ebc03283d5077a220c5c98b9f09ba149c5448999138e0d845d28df500aa191c3a189a486c301942f4815902262e643a18dd30c8a01542f2800f0ff60094010836486bb1d9c4b78ba1013e2e6c23280a5172e25a45d684bf12c62ebc032898106ba2e7c26e8525151226644e383b106c20f546d8cb931aee26960ac811317310ec6082812f02b22e4a1b0c76712de258c04f898106ba2e7c5cd80a5172e01941b088870c721d821b0c96f174211944b18baf09ba25a45d684bf0a4a2a244cc89c7150e) (ReplayFast.packedGroup 6 0xce619c8b9e865f0cbc5ce433b86d20d0419d433f86d20cfa491c9231759247648e8bac87530ea45cf43a7874e2e7a1cdc39b173d0e761ce8b9e87330e645cf42f785ee2e6a17cc2f917350b165cf82c517350b5616c82d485eb0bd45cd439187222e7a167c2cf173d0e4e1c98b9e871f0e3c5cf42d786d20b5a166c2cd173d0b261648b9a85970b2c5cf42fd85fa2e6a17dc2fb173514761b48239124e1472169c2d906d20b4a168c36905b20b420e8c23903a1073e0e981ce8a1f2ebc2878b9e915323ec454447b83a6147c23d447d85b2074c23e447985b2147c23c4329973e0ca45ce4c15975e2eb460a8b9e89ff2e8427f8bae84bf097c5cc452f8a5e2e82284cbaf0a122e7a28cc51f124e08e428c439f873e2e7a27ccba109f22eba1d2c3a5173d0e561ca8b9e89eb2e7c27a8ba089f72e8427d8b9e84cb09945cc494992922eba130c261173114ce2998ba08a6314c45d0451b86d208e4493851f0a35145e1b4851f124e145a28ac3690a3e08e428a4513975e2e642898b9e8a1b14345cc450b975e142c5cc45079732141c5cf450597422e642828bae8a072e842818bae8a032e845cc8501173d13f65d084fd173113de5d084f7173118fe31f8ba68c8f191c5d34c2197522ebc5c98b9f18422e9a2b6c56d1749157e5d2855f17452f065d28ba717822e8a2b4c569174915765d2855d174515ae2b58ba48acb15945d14561974a15845d145638ac62e8a2b3c567174515c62f485ab0ae125c647d8757124e21cc4b8497790e61d5c493851f12ed30365c98c0d173d0c3e1878b9a83df07bc5ca45378a6e2e822dec5bd174517062e08ba28b7f16fc5d14bbd97462ef45cd435f86be2e721b2c365173924964928bac924324845d6436386c62e7229fc53f174114ee29d8ba08a7314e45d040ad83a616ac16c80ac8b6f16dc5d14091974602445cd40a397462e4c0518b9a86030c045cd409b9746026c5ca41e783ce2e52050cba3172602845ca4c3d987a2e4a049cb9301262e5204ecba3013a2e6a04ccb9b01322e520b5c16b17250bfe17f8b9a82cb05945d14095973602545c94089972602245cd40a785b2074c0ab80a6815f0b640e981570b5602ba054c15703a616ac05443e386d221cc0ab82d906820f8a1f0c2d90a3e0da41a0887307c10a9616c82a485470b641a082a288ff0b6428f81d308fd17f62fe8ba48bff17fc5d245e18bc22e9a2efc5df174917962f485e4983b183c60e8b9e8bcf183c2f345e38c1e17a42f145dd974a17745d340ab82ae16ac16c80aa82030d0410c85e9020103e610c834102ae03e207ec3410bd2055c07e414d8c1e055c11c814c82970da411c81570295053e1b4860f02ae053a0a8c3690472055c307815084db09b45cc427184e22e62137c26f173105be0b78b9282eb05d45c946458c8a2e9a2bbc5e90aed06a610c81a8834f074c0d341a58432074c0d245758b5615d20e5c1cb173107360e68b9883872e640e18b9486af0d5c5ce40f1973a03c45cb40eb81d62e5a077cba5172603bc5ce43cd973a2e6c1e68b92876f2e7c5ce83b717350f4e5ce8ba107a62eaa1e8cba117260f445ce43b9973a2e841dc8b9e81eb2e7407a8ba481cf2e4c0738b9c87772e745c983bb173d1d56307892704721d520aac3690c1e08e40aa415386d208e4307815702a50f961b488730a3e055c1a083e487bf0da428f82d902ae0d041ef43e786d20b640ab88730a3e0f9a0b9c173172505c60b88b9282ef05dc5c940f3974a03cc5cb40e3974a038c5ce40dd974a03745c940e9974a03a45c947058e0a2e5a300c6011749180e3018ba48deb2ea437a8bac8e072eb43818b968dfb2e5c5d686fd1751306e5d68c1b17511c065d28701172d1bfe5d286ff17591bce5d286f317511d763ae8ba88df32e945d486f917591c2610c85e90eae1c22385c75711f6086438546fb974a2e5c37d8ba88e0f23ec3ab85e90e0d1c3647d82190eae17a43864747975e1d1c5d3473b974e1cec5d4473d975e1cf45d4474b975e1d2c5cc47518eae08e430787508ea7183c3ab892704721d4a5e5c7570c1e32023a4cb990e922e9a3a6cba7175e1d345cc494b92962eba131c26317311d165d48baf0e8a2e624bacba91aae2e6239fcb990e7e2ea23b3c76717511d863b08ba88ebf1d7c5d447658eca2ea24b9cb9f17262f2c5ce4887910e2eaa387c8fb043217a4387495791f6147c493887312e5217e47d89270a3e1d5c4ba43c7973e2e841e38baa877f0efc5d043c597422e4c1e28b9e87b32e845d583d917350f765d58b9307ba2e823a7c85f10ca1dda11bc74f04dd03ae5c980eb173907ae0ca83f30e06228c11982370cea03142b28d41001e085c0df81ea92a32d845af443f92ae10fc4a84e2190262054382cbad0e0a2e9270fc16302be01ec08983be84d709ac0f7826f0196350270ec16302be01ec08b83bf97360efc5cf4e1b91da266429d4e1980fa058a70bc8eb10b6255a70ac7650ece1cec60d495992b21d1c32949598c8e256434986529c27101c0c74e118df21d9a707c11502bd383608b8d629b1f363c3144dbf916222bc2c8864f1b7e2a72161c1c1058611bc22341f188ea06540f84e0b9122223c6d1476392d2306c3b14e07820e381a704c4c71ad1381e0fa8159018227045c389b49c0b0abc15689888c8317743204a4990f2))) (q (q (ReplayFast.packedGroup 6 0x35265cc8ba51b522e4a4cccb9513322e826a3cb951afa2e6a69acba1175e36645ca4d3197522e646bb8ba68b7316e45ce4d27974a37fc5d34acb95962e8a68ecba51b562ea24c3cbad1752357c5d745ab85b216ac0e98986909b0b642d58157109906860d08baa9a332e745cf8bab1a322e6a683cb9d173e341c5cd4d17973a34d45d54bcf979e2eaa689cba7175e2e7c68e8b98977f2e9c5df8ba498bf2e4c62f8b9a986b2e4c61a8b949a1b2e6468b8b9699ff2e4c5cd8d4917312f8e5c98be3173533e667f8baa8a3f1d5c28f8cf892ab2ebc5ca8955173133c65d38cf1174926965ca89a5172511160e9844497df2e9c5cd8b9317de2e7a66dcb95173e2e6c5c98d13173133565d58b9f175e34c45cd4b0f97362e7c5c98b0f173105b65c98b9f02da2e62666cba7172634345cc4cbb974233345c94cb5974a351c5d64c4d972633545cc4c2398462ea211ccb9504723132649cbab175e324c5d34cad975632ec5c94c27974a309c5d14cab974232b45d74c7b98f62e62651cbaf196a2eaa647cbaf173e328c5d54c57991e2e52629cbab175a32ac5d04c29973e30a45c94c37972630dc5cc48fb8eae17a447d8c56980b2eac6028b9c90c321845d34865974e21945cf484f9756213c5d748539756214c5cf4c2f9a4e2e9a42dcba710b62eba42ecb9f10ba2eba5eacbd51755212e5d3884b175521265d78849175523c64788bae91df23bc5d6494d929a2eba475cbad11d62eba114c229172d067e0cf8b96917b22f45d748bf917e2eba106cb97041a2e6244fc89f175922864508bac9237246c5d6425784ae2e6212dc25b1731096612c8b9887570eac5cf48c191822eba0e4c1c91731228e4518bac91eb23ec49388f4842f08e410b419b83362e520c9cb9503262e5a0cbcb95032e2e5a0cacb97032a2e520cec19d172906660cc8b94838f071c5ca4bc5972a2f145cc41bf972a06fc5cc41e183c22e520e0cb9503822e62237cb9b08de2e5231ec63d174d18e631c8ba68b37166c5d145979746165c5d345a18b422e9a433cba7173e219c5d7494f929e2eba476cbaf11da2eb2288cbaf0a222e62236cba108da2e5223bcb95174211dc5cd4473972a11cc5d04475972a11d45cd41e583ca2e520f1c1e317292f365d18bcd17490a7614e8b9c85232e741488b9a852f0a5c5cd429b85362e7214ac29517350a6614c8b9c860f0c1c5cd430986122e6a182c30517350a365cd828d17390a3e5ce828f17350c361868b9a85270a4c5cd446b974211ac5cd4471973611c45d04c09972a30bc5c94bff97562ffc5c946098c122e922cec59d174507160e28b948b3f167c5d145a58b4a2e9a045cba301162e4a047cba3011e2e52046cb95011a2e6a043cb95010e2e4a107c20f172d08461088b9884172e5c1058b98872f0e5c5cf46318c622e9a12ec25d173118ee31d8ba6825b2e7c0968b9282672e7c0998b92826b2e9c09a8b92825f2e9c0978b92828f2e9c0a38b9e82832e7c0a08ba682572e4c0958b98827b2e7c09e8b9882872e7c0a18b9882632e4c0988b98828b2e9c0a28b98827f2e6409f8ba6826f2e645cf813717251bde5d486f7172d1d065d48baf0e822e9a2cacba70b2a2e8a2edcba70bb62e92317c62f174d18b63168ba68c6718cc5d346358c6a2e9a31bc637174d2eee5d38bbb174516665d18599174d168e2d18ba682772e9c5cf813b172521465d3885117552fd66298bae90b32e9c5d58859173d05265d38b9f02922e6209ccba7172604e45cc4857975e2e7c42b8baa86070c0c5cd416982d22e4a1e0cb9f17360f045c943d5973a2e4c1ea8baa87972e745d083cb17352ede5ce8d89173d0f0e5cf8bab07862e6a1edcbab17360f6c5c9488391062eaa1e4cb9f17560f245c943d797422e4c1eb8b9a879f2e745d583cf173514d629a8ba08c17182c5d246058c0a2e92303c607174925e65d18bb7174925be5d28ba917ea2e8a07bcb97174a03dc5ce40ed972e2e940768b9286b30d645ce40df973a037c5cb40db973a036c5c9422d845a2e5a115c22b172d089e1138b9681cb2e5c0728b9282cf059c5c940d9972e03645c940e1974a03845cb4945928a2eba4a3c947175d257e5d78ba912be2eb24b0cba1175e25845d6495d97562ebc4ae8bac92d72eac5d6896b174125965d58baf12ca2e824b1cbab175e258c5d4496997562ea44b48bac92db2e845d6896d1751259e5d08ba912de2eaa453cba11752259c5d7487391f6229a1a0c8fb10e6147c3ab8978853f0b641a0829e854f0d041534103868208640ab85e9020503ee10c85e902ae03ea461cb9f18122e4a07fc219068217a40ab80fe90d3183c439892710d1169e2d585a68b53183c2d4486f924e230a1b4c3690c1e249c439886e90d70da4439892710d5218e5d78863173d0a8616c83410541190e3218ba6875b0eb45cf4bf797462fdc5d24bb38bd22ecc5d348f791f623da479c8fb124e23ca5dac60f176921c61b4860f124e21c2436c3690c1e249c439886c91f3249c47c495b92b62eba60ccbaf173e2e9c60c8ba8842b086410a421384720864109423384662e5a117c22f172d08c61188b96846b08d45cb4337866e2e7a19ec34106790cc61988b9c9903336c5ce43a387462e7a1d0c3a1173d0e2e1c58b9e871b0e345cf433386662e72195cb9d06562e7a19ac335173d) (ReplayFast.packedGroup 6 0x3b3c2cc4e9b9d9a1b8c3678e9b1dbf31b44438ee904313a6e76f8ecd0dce1b8c4e386cf1dc61dcc3fd86071ad200cc74d4ee39d9a1b8c4e386cf1dce3b8c3038ee98f2635a2773cedf1d9a1b9c37189c70d9e3b9c76885e70c0d3b9e6b48ed100660cfc2ba84a10ce208c2772c60b0ff63b8e06a85e69dc31e4c2ba4edf9d9a1b8c74a86cf18da3314443855f10be319276eccc512ba1374188888710461fd410c855f18da181407a80c70c6e18bc319800f067e16f424d84a1012201441388c0102262b1a522cb4114893b6e31385c30c1539561488e549daf09cc60f4ed58bb61ff24e3ce950d9e0d7c1b1802b1d9a3b5416c89251246257476784dd1dae271a76cc10506f61914732c7111281271e232852b15122d044e38a83170e2e1446c8887104608644a08e6505361c441fb815f093e1294082826c9daf00ac1fa83f1054a1dcc47c4ed586c60d7c74a8ecd0522385c7678ed49c2f257470b4ed5852208644434ecf89ba045c4218ece9da713744118219022e3b3e38f815f138e2d045c68a891286233c2954e959da63a54767835f0d9e25ac492836300560b64238896b0a7d3b4e7668e9506c53b4606a860a9d9f3a5436783631d9a25ac490849f06593b3637186e701ed3a5644386cf0fea314c37186e701ee182c06a8e95067d3b2e10b82309d9303dc1b14ec7882e1e441534ec589ea13ec1fb4ec39b060c22760cdad0766126c19e4ebf819608d275ec0df1d7703341b14eb98ff2128c19f4eb799020d8a75aceb5051e3abc0074eb59ad23ace06f80f1001d3ac6194835908e20c12757c0df1d453a7e0788e9e9d5b08544c24eab875a0eac6468291183e0c246c0c04f1b0129fe5408a7e9d5311c427d85389abf0b1464687771abe013c02d830d1bdf10e43db4d5f9b5a357c6f78359060d3a9e64087769d4b038c751c32b06c53a8607a8e9f851e35a216cc79105b137066e081ba9bdf35a41b1828d051e0a441948c8106560fdc0078777196e0c3466780551bdd3a765dc8c8c9d3715d474cc6711a113a5e06882349d2b128411a4ccf875a333c1d94e938f5a0c34748c051088d3a3e08a86269d1b065c0f44e8b902221f2744c513076925f6009897c9d0f1ec416a4e8580f63a0e3e98e8182c633ae6e5887e981733ac6054e7f95ea2842606c8331819292e1f78a4b113939f640b8787123139ee42c88869cf316643214e778bfe16f273acbf50c8d39ce46e89169ce31d343224e6f89ba14a2736ca2316c22cf22d2c5a50eed39ae5bd8a349cd30c5470241a58ce20692733c6950b51399639184df128233dc6004e638d5e1702730c1c303d9397e0e1826a9cbb23644914e5b98fa300272cc2a9070d395e45082951cab157c3ca4e5381e6003a727ccc512d2393c35984751ca30c3c20a8d3a9c9f331472389689c9b01946e881649c97045c4e5ca8f1396057a724c9a1172127264e48353160628ea723c6af1c8b1acc0b24e439a1203141194e41841608ca71fc05d05ad38f601385709c77045c0af4e3998ee057a712c28d1c4938de02982d69c6b1c0c3294e3391422eb25edc16307de0444085807517b538c62098417060d38be3888731189a09ba716c4bb0a5938ae35785be9c531c4438f86469c4f0364072800e9c4b32041af4de590863792711c28d06bd388626d85289c3f11d470ec19503d1386e4d083869c2f31945f54e15841609b2708c28d1ad1312e625852c9bff0c24207830c9beb039c4614df392d233126eec28d061d37666c1830e9baf32344434dd381ce036c4618b2f001d37362cc8646965f022c0ba4b0b8ede2cbc5aa8b0a9b7722bc4a14b2196822c843d54ce592ba323a5a3c89d000e33945a34b978bf6150c5cb4dab8af2018a6d4c80110ee1f942fb4da78fde2cec5bd8b289b3327ec560cb4115812d7e5af8b611715365616382c50eee003c01687949b13039c62f8d33801e0b141844baf915e24ea5d6c8f912392e9e059800e974705e420d4a4d96da29341f74b9f8376369c1f74b99852a0c3a586c81b0ede368c58681fd1a652e5e2fd85f70a8a35d25cac95d19a9249e10c8cc28eaf106433981a68e9f0cb429f84f508e1183e5d3874f173d08de493860f0eae08dc5cc41eb97462e5c5ca81eb175910fe21f8bae975738845cb4ba19c3e2e82135cba3172a09ac5cc4ba99c3a2e825d2cba1175e2eb470d8b94973b2e9c5d68e17175d2e6e5d38bad1c2a2ea24accbaf12b22e9a5c9cba5175a38445d442c3972a2e6c5cf82c3173107c65cb8b9503e22e6a3b1cbab17521d8c5d64641974a19045d345bb97262e942dd8ba285b30b646ca435585b20d5204bcbab173a025c5d44d439756350c5d44c8d975632345cf435b97562e841ad8ba89b072e8c6ec8b9a9afb36ec5d44d51972e2e846a88b9898e72e5c5ce8b931b9a2eaa576cba71be62e8a444cba51bea2e9a2f4cba3174a31cc5d34219974e2bb45d541578432055c2f488889aef2e9c2f48dd298cb2ebc6328baa9303360c5ca4267973a26045cb41d383a6099c5cc45738ae62e623a1cb9b0e862e72694cd291731354e5cf8ba11aa62e7229ec53d173935ce5d58b9f173637745ce448197422ebc2408b9a98072eac6018b9c9abf2e746eb8b9a9abb2e645d48d73175d21565cf88551731355e5d08d5d173135065d18d411729352e5d08d4b1731)) (q (ReplayFast.packedGroup 6 0x2bae59387ee8f572c8c3d54ae9964a1eaa573cb1f0f552b9658e87aa8f1b2c4c3c64adb96321e3256acb170f192b4e58d878c94db2c543c6476f96221dba535cb090edd29a6583876e8d9b2b9c3664a6795d21b32532caeb0d99298e57286cc8c9f2b6c3274a6195aa193a52fcad30c9d1266536849894bb299c24c4a5b94d6126252cca69093110c6532843094af298c2184a4f94c210c24ddca5f086126e652e8430881b296c20649b794ae10324daca5908190fbe52783ee818326ec06049ab937203024d4c9b70181269e4da80c0809b26ac02649a3935201324cfc9a70099266e4d1804c803f267c00f49919322007a4cac99b003d25fe4ca801e800f25fc003500d879e393a7dbc2d70609054e4d280db186a3d720a8c153001a05427cecfb70a093b661bb8ed89abf00346af4f83902e3e727bcc7211f053aae40c8f789d270f0c75542c985923a4a706c8431c1936261e08d889e1b02e47864f619ec23d7261bc723186d38961db8e24977b11945de500b8d5e1d9a656c11519593aa61fa8ea8a0132edc7574c2989ba30a250fc113143d401e38f8d7c99d31acc67450058d661d92603c4e1180d305e2008c16a007258469a500192c212023a7c3bf0e9d3d7e1e68f5e9e9b0f347a64fff87723ce24bec1dd12f93ff64ae8cc49ff70f2c240450d92da2e6a161c50d05853fe61e58d569fef03b46664d138292344a6a9c3b91aa53fd61e18cc497ff25745ff4ff381b234327f8c3d318a525ce1dd89729c27006470941a580620692222c69708893fbe2808d1a9fdb269406e8c349fc711b427e8fe29cc31d2c7304feb9a0624ea7f4cd4117ed3f9e0a1800e9ca703847294fe5832e194a7f1c1c1088d3f8638086529fbf342411a81931fbb082c0074fdb832a34227ecc13f001d3f5e47f893e9fab1774321419f8ca6067c6844fd38a82398a7dbc4cd195609440ca8fb69fa3234c1794fcf85560bc27e6c7671f97347439d87649e0b1cf445e8f049f932acc2eb4fc78aba194a7e2c27706993c4e2578f129f870c4c5294fc18766033419e4fbf84ea0bca7dec8b112853eee15383089f7306ac1294fb783e608ca7dac06502b53ece23b853e9f63170c2fb4faf8ab223a45b38a909307001c4c18b6e9f5b1abc5cd4fab8d5e1d92733c5bd1cce37b27d4c59503a13e9e2de8ded032e15da7d2c6b30ecd3e8e7358b5c9f4301dc13b8a349f3f08841288a0113e93e762a2835d1bce17ea5c2cb8717093e6e0bd82249f331d9437b8f978e7a194a6a7c5f71a9e17ea7cac89119292e165c289429f273e3c07480dd11863e4661a81749f1f05dc0b9812d18693e3645685790d313e2e3918f0a9f1304543908f7c9f0f1d94787868d1a3d3e162eb81bb156627665aa89d89f071b9c679ccf31c1d2abe5b48aae9f0305040074f7f811a0b141864f7d8dc63dee3ad8c7998f2057a7bcc88f04f21f341a9878d146e2d8458a4f77862e236c41c89411c920e127bac5dd1a813dce2b085bc9a4b1dbc2c88d2516113dc62c882bf1edf2a8c57a8a1a9edb0abc1558d2089f713ec16a4f6b8af216f254bcb35152d3da66b28c8a9a0b34142ac4f0d822a043478685d89ecf002400680fd1a113d9603d81629a9b22b46a64f6391b2245a7aec1751eba05da7b0c08b187a313400780db02e53d7e67f8f4d1ebb039c6264f4f9eb230d40ba8f4f02ed3d6e073800e9eb3036c09781729eaf2bd43548ad995b2193a7aac89312313d4e3a086469ea3036c7a7c0e7026a003a4c4c5f70b92171c4c44f4d82ea05cc06d8c5e9e9714fc4cc84f706593d2677785369e8f0ca41b14f45832608ba79cc53f1e7226627a1c8910ab13d0623b830c9cff25d40a2864693a739fc4e94f3f8bee17ec2e385c90a8a151c4c44ee38f163b8a79ec5d911b6244279dc3291a353ce627a832c9e6f2f4c4e149f184120c9c4f88af5145d3cd642c8bea9e6701ec0ac4f31958a28f65478a3c9e5f0d3c796ce6b13853cae13c87cf14693ca630382311e4f00c42ba4f25855e0bc2791c17702ea030c080800902a93c860278154946b28d41a94a3f970e28fc734ce6907093c7e3b387650dee3c7639f86529e371d9c3b286f71e331cec3294f178b8a17246504f1589623c4e189834e9e2309d46b34a5394a60fba787cd1f0b8201542d44f0d931a2ae2785ccf31df53c260ca8d7a9e0f165468f4f0597ae34b424f88f69e0700840804a3585e628d45bd8a209e0311441784c9996d23262609c065182525ee5b4897a9dff157468f4ca58bb2193c6528ab29dfb2d9c4e64efb8226057a77cc3170bb139a61c383171cd13bde6bd81a91deb07bc0118d7a9de704fc3224ef1835207a2777c4f709fa0fda76ecd1f1dba16fa776c5f70bf635d413c8ee38efa0bca76ec0270aed3b4e39184ed0226094274dc235046600a43ab48f98d5e23e274ac4490619288e5b08a22938f27040af48f99d36271c74a86cf11f2031c75c89211246257426e8ecf1dba221c3728ed31dc61e3c2de806515ae360a47cce9b138e1b3c47c86e50c1631b42af87fb01aa157475c833f07e63a5e455892291f33a6c4e386cf11f2248474b8eb891f33a5474d895d09ba35a44e383110d9e221c41187f51dda0194664811711f20862776c8870fea3bae7738d6891f31e4449184a311f13b9e2df85c10f5e1e4c3bb4ee39d66) (ReplayFast.packedGroup 6 0x210c092873109da019460487d708ca43648338a83055a0aac5008c4104a2094c6f286cb1b812b5640c8ad496db2db460f51098d6a4424074907520c6442a739c6db1ce5442e0438174a21305dc0b9809320c5441e18a834ea20b22443768918a2072a645a6510183ea304287fc98d1b4a20fc3b750fd8fba0d3a87dc5e70c112cae5958176a1f32a3486c50f78ee61dc44388886a1eb00240058154a1e700c463650f1907e356a877c85f198943b661a8176a1d72fd43a68dcca1d309dc1a950c989b64324873c31710760e127ddcdff1f7543961478c1ea1c718242f390e181aa0d8a86fc4db04a2094c0fc81f503ee027c516832521bb32cc1bf82ab1b81436e26884d716b333b45ac88baa1b3136c60050d7827239c285fd0bf198a258c44390d598ca157c86750d3951a14b2868c4bd09761c12867c6b30142398a866c6b3219702840bb50c9897a32e45418c6114022a1461f84db04a207e40fb809f14c22dbc4748917122a20646d88d5b055621041c350c797ea221a862c7e3122d42fe85f8cc4a187215c44350c182ee05cc0968c5ea17f1abc4b150bd8976388285dc27705e542e66f68473035142de68e90b58e7a1d92859ca9714a142c6409887ca15f229c24050ad914e1d9a855c07f1d0142a632890a78eaa1d82852c11501ee383c4e08a0118c2339c12883851d1e02f40fc81f70fda0c942eb90a3956e28ba850c4f50a792ebe5ef909f17ce23745d7509f931a2ae42eb509d962a1624589509b8a06218c1d950998aba425e329873d0ebd42563e98cdc888f016402b84469d23014c74850938b7e4246007859d0ca5423e03e85bea097013c825508d8756346c3d88868a1171fec2f350898fa201f474050878b2a16f2842c82f10522f9a841c8ed1241420637086d50c9d41fe2af86048bd3350406485e8a0fb051c047907b8b322dea83cc009001a03e283bc009001a03e409a808902e941d607480dd001d41ce0a382c5076541c6645906f947a2d1242dc86110b61dda836cd1f0b7e17fc6c085e8a0d7094412981f503ee06bc695506980ca05da833c38705e241965118a42a067203c13c9032a0c704d4097800ea0c31d6c61d887ea0bf2f7c4c68be711c6193a82ecea90ebd2cce4238b151665416e391875a96ab182c2ee90291d52360c5aa8f0496c318fc32385dd1b062d8282cc65320af1bfc6af5055813e193c50389df020e07d40af89c11402094412684eb0375414e3e387bb1ab54146401904f905221f2107cd09046a065410783f6a09b04d409786092097009c007504982e605dc09a812f208f30f4007504582e605dc0978c5ea087044c820c87f207f372c0b0503d8c5e165480c503b83f21ca446e821d207327fc53250378e7618cc80c50359016223c819c87914da2cf2818c62f1ced40be0bd81591e6e0892814c60b205240aa816c4c706c540ae3058bc90bba2fda814c6330c5e1fcc6368bbf0abe157402887770ca61eb434c502784e600bc17984491a75406e80d902516aa18fc2ca8d1d0c161814061802d001d2d56812863116a9409602d85bea0371cec31a901aa04715743024a5b89ca296a810c7d11101407e5bd85990b2a406c064901d984e003a80dcd1d20333f1c30250179a820324322875d0bd1296e0fb84b311be296a80acad9013e2f9c13f8a06847708ec0ef50138c161914808c73b1a39403e68e86530ad631b2782cea90c8e19142cc85950bba003c68e8ee18ac231b2754c73b1a3a36263298d5f8aba31b26acc5610c1218c42de4cb18bfe17025c3c0e301ea003a5bdce770c852db60198ee096d7003c0c98d3a96d301641864b618c6218d45a48b55978216f25a9cb2d0c6216fa5a4c5990b7d2d062af85bc966b15742de42cd8766346c16782cd1ad12cb6304860b0aba1c2a595c0251ad12ca662f800f0faa30f2593c19d0ca52c963738813098e058c4e18dc9187e2d0c48c88d111012c8e1948b1f88e214da58ec60b0c8a190c3468fe084cf35a44cc83550326099a166c3291d4a32043bb829d0536003c1fb814705960eca14cc2cf059a003c14c83f696370f3c6af4b198eea3c1258bc0db1b112bd64b68b9295030efc7544a75950229d24dfca81137d275654089d494272a045094a31950228c24efca8113bd2b6657a8ad895e72bd45794ab795ea2ada551caf515452a6657a8a9893672bd44d949dd95ea277255acb3515692a8659a8aa0941f2cd450749b1966a26c2516cb351459286659a8a18962b2d546ac4a6196aa29821f7cb5507dd2c4e5aa8cb096232d545a94b0396aa2d2254fcb55153d2a565aa8a94941b2d545064a1796aa285a535cb6d14d5297e5b68a5e800f2db40034ab196da2daa549cb6d15612a3e5b68a92939f2db44e74a6996d229a224cca8f093110c65478430881b2a3c20640c1951e030200fca8f003d27fe54789fe809b2c0c026499596062652561cb0315852b365818acc93fb2c0c4fe4b0796822c1a56acb4115a926ae5a089aa93472d044d14ae796c22b9a536cb6114d926ee5b089ba936b2d844da499f96c2267a4bfcb6112fd1fbe5bd87ee8f1b2dec3c646cd96f61b3252ecb7b14b926de5bd89b693532dec4d4499196f62642575cb8715d52b965c38ae494c72e1c53149b9970e26e24d3cb87134d266e5c3899a8fdf2ca43f74b09965a1fba583cb2b0fdd)))) (q (q (q (ReplayFast.packedGroup 6 0x48440ac89c313822f4c61f8c6118820884112920f0e4613b490bc6a71b49483e41192150d4e347c6d2863d0c721334359920ea42b35946b184c70dce1c5438d8db1122a24cc7348003030a3162908c6b30212043c0898105104648448d1920f242718e468f51a3899a3bbc1fc92130d3a468a909c4c70dce192c46e8da517122e445e98c3f1452089448a8c9511a2234c85d51a38dce1a9c6d28b89172228a48d152118212043c08981050dce1c4438a871b241e133477783f90aab1a9c3278163131a27044e28c410aa9483e29b826f241b07942e045559446131c13b8555030e08944fd8a3922ea0d2c2298313062e0db47e1cced0ede1f04177455584ee288c2638a6118de27b4548855512fe3f0c51d8a3913fa2dfc110820907da237c6db893d122a201c70551a3898e2f4c7358c3f044208947e18a0715a227bc44891a304113f0e2638277030e45d41a58ad908a63f0a905c6cf18d9482635992078432157c8ff8e53219a18246a091f2a2eb0bcc17587c1055645d2901c7c11a0547fe047911ca3eb331442f88871d7e47d403291ff022e1c7c90192058dce3dea901c0650d66480623b830f061a14dc3d8843b10e20b5c3b9800900ba387c15351ff8d5e221c8fec21923f7157c2e051f98b2a194a8fac6af198a217c4438ebf23ea1acc0b28477061a1ec443887f3022e1c7c67a86cf0dce38ac30580611ca547de3a48aeca3eb1abc44382190abe1acc0b28e62a3e718bc2de50318abe41fc636903123e317746c151ef899e14a28f6c105022a15cc68d51eb8ae6341a8f4c44b23cf136429551e586c6478e1888384a3c3394c7ef51df8a5a14a422b844b23bb134c52951db897618328ecc5290a5a1364269845719d9475e88685d6a3ab370456c8fc31965474e4f98ab8a38b13548e251d18ae604f468d51cf84da26140e18bcaa387134c8e151cd832a08ba8e5cd4716d5472610580d6a38f135426791c5844a1d6c32e83ff0cf21c4c52a51c388b2294a8e0c3150695304e6098224a37f0d641844c138a4e094c2248c12a37b14f41fb51bb8ae60eaa8dcc9dd037546de1b18d691d423204194828d05222c6a750cea11d4a003a8dac44f09aa14aa8d9c50b0a220fda8d8c28d060946be7578d691d3e0d8c148800f19020ca458dcb1b07ed46b64218942a26b44d40dd51aba2a60b028d4c2f3234f288c4e251a594262a6a8d1c8df122946860078d47051e0c3a8cfc96517d54676528919b889e466626b852aa32f14b4294845b089e46562688a50a3271dc470b51918a6e08bc1068998a31f064c684518d88ee14da445c07f111545ee28081bf22f5462e18b8d5aa3133f8411a51879d3231b28c2c1c30e9209ba8c1c56d001d46060df800ea2ff1d24329517d838609ba8bdc14322f326141069177933214da8bac36d06960d3425888071a4145ce4b58f4aa2e325947a5516f912645b646f88db1a4129b65ef8c9517ce224c203881914d945ae7358352a2d31dcc3b888708dbf1b7c369864ea2cf25ac6ab448192ca12028b2c2c502860eca8b1c5290a5a134c26c845b14a1458610683f6974f14a429684d309b2112422d8a511efe0c3c5038297174d457e137849d04d145763fb915b9786248a8acca51141e0a22797c109062a3cbc0af51578a5214b420f84cf22ab116c5295153800e28528a8c329094d453e0ca83f6a29b3a744434f95922a224c7ca514b8af633828a4c5df001d451e443830f228b0a4410c514396de239a8a0c5dd0c8944de51c8a889d7f3afc89b913ca27f177442885970c8543f64a090fd128544f66a4808b187a41d46268172a23b166488e513b8e7e1d9289cc501065944de75f86b51fd944d650c89daa267208c1c2512d89420cf27f6cfed1a9143362ee821920cf157c3044ebfa19a44248338ebf165e44b2898cbe7225f20f46dd512da0ce3afc891512b82e242fe61388c29d7f42fc26f90671d7e03b40779075097642f401b8a83150e28046308ce7188244ac39881251086094c12889431b760e1c1c28d630d1607e40fa83170c5216446df8d25153a2a9444a800713be0a0c896842b037544b623381af02fe26d4526512ba0ea022c07490cba0c605d275fd0672196419c8668ebf1be612fc85f84df08ce05dc29380650116028c61e8a83150e003c5008c41144602cc351888710464124398812504a609446f289431b7606b40fc88db0d5a232c894d01505e53afe37d904902ee05cc0458ebf02a9447e46f8940a19b419c88f90cd165f03a483a88c3165d449e1548daca24b221c5ea8bf6a1fb368c3f590fca24705dc0b99121987a230a88fd067219a03b407480dd20ea022c88f86b31f22016c02b8b35217342e40f7511fa0ce433407680ef217e1acc88f90ef2231447e83a808b01d2418c2cc8b7b223b2d0410c511b8d6602826accd5920c5433683390cca233210c09284ed0e4642f45418a0118c231046a28253070a0e1c6b18de512861b2c3458047062e10ac47381bb222f277c5ba5113840e164455089eea0cf419c88980e920ea230c88ac6b52215444e83391118d6a3e3a887c11b221b07d412850678d5e419c884c9671989419e85f91091086049439884ed0d6a1a7c354906702ee05d407680ef20ea015c25d90bd006e37b45428a8302f22f4c5008c611882086c12983871bca1b2c2158dc0a0cf) (ReplayFast.packedGroup 6 0x70a960c6cf0df6347411281c302f235ea95ecf49257a37ca95fc6070c7e15ac78c52bd95aa3afc951807f08ca12f430652bb900e4ae646d8916a56f09a43208214a52f259c94b835aa56b49ac2ae81970b824ace0478d411ca63432958c6cf0df6347411281791bda06ac70181c2a55f22c435b52ad82ca0c32955c5790c494a965898c9107dd49ae78e876095ab4a9475f92a31e92221c662896312d212f456a92ab191a157c935852d151231dc90792ad02b149ae6a1926aa55b041408a85c102ca360c233852d150a2f4c80f8c6d01921812955c82309ba39bc08b916915062a246308c77070e0aa40ac80651bfe0c2461382a6a2a7454c15f4ad5a5463d246628969097a258c4438823254a3afc65c8a8515122f4c63b8ad5191a2f542af920f02b2041408a901f255331b430292a78192179a80fc6cf0df634743ae82211a3e07cc34a826895ab12f465c8a8918ee2a0c63084dd022e38341c383851aca0ab418a923302b2019403982e30b8239a42a0888f15a9406e80d901f1e093c1e7838d1ca54b221c10c855f1cf6483c7a48cc5254625a425e896309ba37f475f52a39e924422950c6fb0ecd4a7e032807b0ece1bec68e86f30eca4a76348929b8d1a3dcc85c4b9f89da1cc408b8159138227145008c611882288c7008e0d070e35941c289430d16011c18a923305e6117c2348b9ea5331d9494bc73f1a3a1d9a94accb915122a2c63b8b0125274a3c948c6df0e32430e35390c2a51f438c0b1806900e62632871c10b02bd430e36f87130c9d3d267a490e321853ea62de8ded18ae3ea2946c1491ce14a2e08281131ce1438e8718886a5131ce4578ca6115e1438e3598ebf0d5e3d24662896512ba2fd44248c650abe4a2487180e31fd14a2635984bd24d6170423280651bb54a1e83e8b86a50b10ec16a52838d9e4344940cc4b0eb549fe25d80f90a5a18340088a89151601a463b8b0102be1d6c08586e10daa47d634e8bdc9e931acc35791f51e92221c646855f198a3afc4b585c100ca35040b284651d4a49fc63690d10c1949fe8ed80e0a4fb1b3c67a527b9a3601641d652798016003405352778abe398a93ac5611f03051c7c0527388c601ec306527188e6065420d5263899a14c412981ab03dd3d2644392630e3e1abc8fa8c8d0abe3d243ad86b30d9e398c3028c6d24d303246a04f498d5e47d4662885f24c649a4646855f1d7e1c7c411926f0d663d22937caff1a1e2c144c5811524dd3d267a485c0a4d3498c75f86af23ea221c38f8c8d0abe49a2937c15b0c5201947b5526d91ba24ea935c1650b8149a6373875b160a262c9078162a4cf08844d589faa4cb368c46b5263a3ea39ea930c8cf1285497e134826f093a085292ec11724a31c7c7bd51f5a4a23afc38f91f511f21d6c582898b1c763afa92dc0651c55496638f811719e9495e3ef85d6a4ab138c52ec8df14b93d060b28f4099e3176c6788b870b32190c929cd810b79494635791f5110e08642af92510432157c3048b870b32347a928c62f1a3d2ebe4218c6119ce310431486271a4a2ebc1578315070548f6917923d11b2340c3fe82af06220e0a927c4ed128549366ad924b03722942925cd5b1a062944924c8b3127d39267348e491b49491e17982f104f23812921c93114a2224c48a4fa3933a2e3a463c9c118821a743538d03118e24fa536c8931a4123f627484e3098e1b9c92181591e6601cc0348a6d0d3a1a9c6db8fa313ea27e4620895111f93e8e353869d0dce131c9178065044a08840bc8d3b0892491c6d18db124723e8c46b524791ba07ec48a889312f9491664c89cd031d29b626386e717062ddc53689ff147a310445782251276237491c5243938627044e28c3f1882254434e86a71b6e23f691e892d11ba23f432788d708be33b291ec93b118f231c48a523b898e1b9c3ec9217107e29b49178d5b17ce274491d807300d201ec5ef8315247a0d2c51d89fd044207ec920c69d247f1a9c04f523d85b60dfc5208bd3044a1a9c709523b82b2270c4e28bd31cd6288c11286b30d4e384c1a5836f05dd29b626386e717062df44ff8a3d1316089411081591e6601cc03486a7247207ec4c68a6d1536155a91cc6a70d3a33a432782752382263290bd239245e487c0ac80731cd229145c69216a43f270490f8c4111ba250291ccb8316ee2684620838512820c4446c87fca46f1c6c38a8723098e1b9c4e189c117a630fc6308225044248bc90a883f125e356c91ac9151122027a919c27704ea34aa918c4c7245e042408792311b4a2e3c580875aa46320fc1ba8be7069609dc5ef522f911e206448c522d94422e244a18da5119e3b8c7554d4d870e35344a1522b820a044c8bf8646a45305842bc922780ca16fa8facebf0d5e331444391f512d63b3c912c2190abe347c911c5950c5e32d483f5221948a281290fc9c3138239ac62086a721f948762af921304da051409f863d0c6e003c2de80210c11484e2af9212a3eb1abc44388231d7e48748fa4f499a820384105822f032a079c7a4521d8e3e045c90dd20524334844032921902bd1b7e3ad869d0dbd48664e08ce70c5215e4715521182c21acc67a89c10d9e339c31486270af2170c715860b011e394a8fac6af110e08642af91f5241f01942e051f58d5e221c10c855f0ef247d4662885f10463afc90486e7098e)) (q (ReplayFast.packedGroup 6 0x28845c48ed9127e233c46582f09dbf1b9c7358c3f2461146e3bb855f241e146a47ec39f11063bfc8bf8bc124a6191a28dc4c70dce1de42af851b09c613a45b68159138627147358c3f14463b7c3ca888d123224544038933126223f434e86a724053b7e139802b053e0d2c1fc831706d63f0a75fc2ef0f82356a5b6c4e909c6043c084837706e248cc1a5881f946e288c40f451b8ef2131c373851b02b2270c4e08bd3187e31841128221118e48dc41c9214918f270c61f921f107e231a28dc1050a3618042ee85e917ed146e082855f098e41fc322870b0e221954335879504e6146c510922d06f6207e17788d505d5146e26386e71cd630fc1a9880724610e7e662851b1e92449440f86fb18da0e7c5b64e5b80fe396a5b6c8871dd232321cfcf4912c63b7c4218ebf12ce449440f86fb0c16170c1cf873109be2db4233852b1506339c7474ee59ede16425b6cebf0a363d244b3839f12c6137c8928edf103e1bec636860b1086221c8db81a110e21ebc85491e51dca2db28f2c1650b7d46de08a8c01150631848f2481f9d7e146c7a4896712c625a41cf8edf2052449444391b71d7e146c7a4896712c625a41cf8edf205232343bc8823097e1cc426f8465180236f45428a8311221bb461f8c41122a246489788db1616207a814c4bf022a1cc426f8843184a2a0c5008c611882380c1288385070e37944a18047085607dc0fc81f511b622c41928a2b13b22c4c53081bb00e21bb48174edf9e9240a437d91251dbd4bc63b0873b25d7194c0cb8d08a05339ec75f8f4912ce0e7c089896309be25a4612851b224a40a44438a8714462a0c630882304320e141888c1f04e60a44232807f25e140a689292eb2051449675f8f4912ce25a428d80f701c62e1c89292fb260a221a983c6f31bda07bc20881a8a60b12fc4458c8d0d6a4c0e6a382c505220c22980c73b25ff025c32952fd9a3a1d742d18646a5f73d244b389690a3603dc25f8ebf073e258c26f92f382262b5296fd2df00ae37b296fc64325b7017c6f65125a5b6221c646855f22494b6e7a4896712d2146c07b84bf170e3afc1cf896309be044c2948a8515062a245e98a0118c2339c6208c771bf2056403292db10861cc40a88e03070e0e141288de503560aa40fb81f511b6018c1928579145e18ac55b85d6a5b73d2488e901a873f4b6c96f839f0a3603dc6368e7b0c16221c0d08c8d0f26307c19585e6873f4b7c96d839f25e631b435a855f1bad4bce7a4896712d212fc1cf84671d7e4bcc97cc07d0c194bde0858d2a9c6338c445452f5886611ea892c51b170e038c89280551a3d4bce96f851b01c64b6c7a487610e7e194c04b91249dbf146c76f52f18fae0bca814d029110d4bbe2cc92e91cfd4b8e2ae85c0a5bb001c18e8a4ca5b70e7c35a851b1e921bec68e875d25b64b8c96e92ef06c60cac64083290bce08543048bf7209609a2977d2db1e92347434a8887259e3232971cb8703964b8a96ed2db1e921d7468e86fb0a36052442c92dd2026191c2ee869506c609a4973c32904294b6e7a4896712d21bec25f875d1a3a0e7c75f89630a3613742948a8515062a245e98c6118ee4b9c96d811710864792976c8db0fc2245a96dc8870a363d244b389690df63afc1cf8d1d0eba12fc4b184dd0a522a145e98a8918ee4b9c975821925b62ee2975cf491a3a165444392e9a59e0862973c6cf170e180c96e82210396045c0f9826902b2013c02d807d0b794b960cb8ded04b608c21cfcf4925be146c1cf92e518da49ac2b48dd6a5cb3d2496f851b073e34c40718b87037e49ac04b8ded033a19c42b986050bce32045ea927a873f1bec68e875d03864b8c1b1832b06520854134839f03d94b8e0718b87028609bc134850704294b7e7a4851b25be1bec07b8d311dca0d8a970c55d24d54b7e7a4896712c6137475f8969184a2a2463b92df1c7634c296fc8871e92259c4b184dd1d7e25a46128a8918ee38ec7a48d1d0eba146c10c92d925b60a446b492dd970e18040a285a319b14b6e7a4896712c6137475f8969184a2a1c51184bf0a36119403f87d705e609cc6b48f490eba146c5c3814525854b662ca92cf8abe347a954c56925514af67358a40a5472a34292451b9e92146c4b18cc48a37146c6624dc3832e08c20d9c98d036633b228dc51b110d321e0188dec974f045426f8ad5990e057a28dcad51d7e146c9518f4912d212f495e8dc300ca01f4035807525ae2f546468ba7150a2a0c5448bd3140231dc0af811525624b3c95452d7822e4b5673792d19c722a226e1c51b25463d244b484bd257a3d2475f8dc30c1a058c6fe8c8d0892350c4e18bcf1efe2f4c96092d125a7003c6a38297061d4b4696880c9259e31b2968c605259f15a4935451b8a36221a964c6cf0df634743ae82250c7e05e434a8deca3c7041408989750c89146e56a8ebf259201f403292a31e9225a425e88591cde2a2463b884b10464af428d815f022634c228dc4bd1cde2a0c6308a8517a6137436786fb1a3a089411088f302f207cc69d8ded18ae11d40e1851b07ee044c8f184a6a59b0c5c40388db0fdd4b2e22d844f119a45b449e52c9a5463d244b484bd10b239bc5448c771d7e2b540ac810502264b1e4ba92c30ec14ade134826f093a4ada962c309061e10d416b52c3950a2f4c36786fb1a3a08840f982690d6a) (ReplayFast.packedGroup 6 0x59c2ff839f11060f0c1e488891dbe394c2d180550d6a194c96481970c5a4b7a76fc39f07861f5c1e4807f078e2edc4b484bd08ca35b45428a8715122f4c5118c7705e60bc40ac827700860414354869f258e3b566fc810717b9222680d8d810042405c053859925fa41b22ffc39f02ce2edc4418ed50d5e40642ff870520d917fe1cf8167176e3b541e486af2032220c83c85ff0c8605046c08f7301f117fe1cf8167176e3b5435790190c0217fc2ee88890b793b561cf8167078e2edc25e83c90786220c65c8a8918ee222c76a8f3302b241f40328e531dbe05047744edf873e059c1e383c307922edc25e888b110632e45448c771daa05640328fb89dab3b7c357839f02ce2edc1e49079020a0f1c25e83c319722a1c511846510be220c87f8065004203e405385dd018e44fc2f486450c061c2c335894b128a0ed476a82a90eee0bac1398794a1ff04141cf88831f732dec2ca8fc71cc5059e1cf816701de0f4c07b8fb9022e43fc4b1930512d143fe7dc839f02ce0f4c07790ff1d9e257287fc16701de0e7c1e980f71f72045c0af8c771512348c1e74fb982ce03bc1cf83d301ee2e1c1e788831f72258c4b4846509ba12fc2928a8918ee43fc0ac806500fe406a87fc10502264bf46984fb982ce03bc1cf83d3170e0f3c7dc895d09ba1abc6008599151231dc87f9237a44e056287fc599073e220c77f922a9f73059c077839f07a603dc5c383cf097e217c3578cb90b322a2463b89b524b605624dac105022643aa0eac07f1bf9059e1cf81d512ce258c4b484dd097a3ee4421907f02ce0f6c0b580ed01d241d423280370a4a2a145418a871cd631848db90ff1aca0e1c1c28d63055e0c549198f69103239a46ad8a51112606144da50ff897a13742328525150a39ac8db8a8714462a0c01b8843023a43fc3eb923704ee09e45ef8e0517ce15f496a50ff823a049425e84dd08ca14945428e6b236e2a0c6208bd3006e210c966901f1afa44bc6f289431166322c40c890321fe089296ac8af15c9407e301901ea59b06fc9839291a5c2170290dc57b116218a44a18b8f959a2e3a7a4cf4914a541fe08b84bd25a93ee60ea896712d212f44b184dd073e220c7dc816707b605ac076907520fe119401b92fd0a4a2a145418bd31402486c35a923d252234c439d8df904a6194c0d5865503de37b40ce869f08f210746e05291897a13742328525150a39ac8db8a8318822f4c91e8d310e7637e408c86530caa1a7c04f8ad9140e4b6c2a58eaaa4371c4491e4fb983aa259c4b484bd12c613741cf888307be4a4490d9305259a394c04692c912ea1cec71086531506065c5008fb91bd94c1626e92fba5a2309287fc17f02f643fa96dcda5107e2f9a948c1d512ce25a425e8963073e220c388921b252241e496452cd8a522a2463b815900ca01f480d52c98df61d82948c71109ba394c6128a8515122f4c63b815900ca406c03e923d0186052c007802d0fba4b24302523d8c8a48b63008760a43707541cf88830226478c3eec6011a6107561cf81d524360f741ed816b01da41d425d923112ba137438f88431cde11945428a83150e2f4c7358c611882288c4a08943225e22cc4588c8b0fba48b46b1923b0dc21b5456c8b7311cd48ee25d8e6f150a2f4c11281790d66446490f522d8e3e210c4a089431166322c3ee88b1006e047491686e10daa43f480a87cd246f0d2c1b682eca4631b9c25d8cb9150a2f4c11281790d664b6c715522d844a05e409286b3243f06fc6f6521b83aa486c4ae8ecf12d5486e35781d5022e486c25e815f18ee2a2457f8529236a14b4267845b19da4a4290dc1d5022e259438f8843243547c63e682790f19075635781d485c701d450341d583aa0b8c1cf888320fe0f7c80c91f1224b36042df50198b2a449465a9018a3e32dec8f88642a42f282c14441d58d5e075290ac05f04dd480e70f91b2a383133413741d585c6217c25e839f110641fc1ef921503aa2d843a687471c42194c544855d18ee3ed42de41d585c6217c1cf888320fe0f7c90a9203097a16648928e530dce470426d90bd150a2a0c5448bd3140231dc112825302b205e40d5806503aa37b28e0ce530e9a39c477991c0a42b0e7c441907f02264a2c3a6912516c1480e171839f110641fc1ef871116c2166472991250c8a030c8e0cd811dd1273e04289af139e001c70991c0a36f0c5c403834ea24b1664729839f110641fc30085dd01f22224613507f82ce05ac83d907485c71abc1714fc390724b327b7c7790eed0b8e1718edf9ca623f6359851b8b32023c2df437984f20d4a171c39f07ba0f644b2896b06f21abc1714379898e1b9c391811309da3ddc7cf88c703f207d40ac806900e6281c92042e38d660e7c1ee907907b214d44b2896b110623f42bc85970a36176c76f82e306f201947318c270aba03e48bf8ef29e930c545ef437989d2138c3ec84c70dce05644e189c1246e2f4c7358c3f18c2310411281790d3a1a9c91e8d7b13020dcc1bc81ab01660d2c4cd923285c73b7c2ed87d9098e1b9c463815900d201cc7a49217247620fc3e682e905c62f9c5ef831506964af41bf4f499dbe1f64463815900ca176c3888ef31dd3309c07c48c7898e1b9c4e19237187e48bc4634edf8bb61f6426381050c8a1c448bf86550aba17040328d4116da031c76a88d91dbe))) (q (q (ReplayFast.packedGroup 6 0x38346b289b71b1e15f47b488191ab629447c3c27508be0bca4dbc1670e223eaa170c15102ce4a6439882e08d17471c7298b87104605440b3839f0eca1c44170868b10a632342af8f868d17131c08b84dd07be39bc7bb8a8515062a245e98c3f18c2310463b83871282250c6dd921902b2237445988b1103200f415f91051bc50b86263815102ce0e7c1ec83c725324a7c08b84ed173e05647bb87c10f9a270c4e0876f17a639ac5008c61188237e47008e0d1aca0e141c38f691cd236944a1868b1b6233b41a282e1030e26da90ccda51282250c6dd86ed11be22cc3b78225031233b2909c10f23ff042450351c782a2059c7e650ff8e762bb283dc1cb00c5054687f839f02a241d406e816b02ce471c3578cc318ca2fd42af85bd0b3a32d483d51c78d5e0e7c0a883c907ba43fc0b380ed07aa12ec1ed84650a5a2a0c620907502d647fc38f8de5247623643678920a1ff05441cf816b20ea0f7407683db24620f525b6cbe9076905465b681511ca6059c6618c8d0d5e1acc2af808f0b812db65b6839f02a22edc1e383c302ce43fc38f911d90ae330a5b6c15110b22db2835c91511ae22bc68148c7822e057c63b8aff1512270c5e986e715aa471c29641518d5e05440b3839f118e03dc72983df0122330c411911d022e057c4e08c7719ce3104544906b18ca157c2de85790b3a18947f085c30c0941ae26e871f1cde250425e90d11d9b236449048c78d66231c08b839f02a2057c63b8a8902ce3b341ef84bb02ca39bc9024ecd918e054476780e31a82059c661884917ed345e12981ad20d5231e68b86b3118d345e5fa8b6d82ce330a463c167118e059466192770431231e0a884dd02ce0e7c1ef80e3170e35045b688c71a2e015c8ff8ecd097e30945428a8917a631dc6f852078e9634b2902ccc323f631920a8c6b302a147fe66182190abe488c2de41518d5e05427e7c4531f9d36ae2828dab0a0a1d2c65a8f85a40a14ea6d5c26f04da25540628871894a08520d2c449099a14ea0a8c1a502ce3e143828e5301c2023c490815111d62fda0a8c1a51f0a1c140b389251ca6023c8ff811710861c7c43881511df613b44e08a0118c2339c70083870c5206ac1548daa90e3023c0df8cc310e245a42ae8bc3115611cc0f44f85a3fe045c1cf83d907a6059c0af89c11402318467392070e423e14661882318ca18a42af85791a3d3e163908117108613b47698e8f1aca18a4700838503f207d43448049062e3e12903d1ff073e0f4c83c85ff02ce481c427c50519863194427855f241209bc3a58f0ea413483429d5207a3fe0e7c08b815f18ee2bfc4e08ce718c2270c73583d907a6210c38f8e0d0c4e35942e1875b0d3a1a9c36786d515b2027c3028a53156a158413a84c101f20d4c0599256a40b420c4cc51ff834a1abc0b39225198547f63a4917f196a408a8d1cbf51985429e7ce853aa0f7330c30288490bcd069635781a49ef31d2c329499580e609dc4ca8a2705e521c62de86050f5e1fcc4384b6d828a231a2aac71f240906960d281130aaa1c847bc8b6c9d5721041578627070602fc2eb4b6d82ce330c41192188aab1acc2aa8167240e330a0e8cded18ae07422aac39f07a6069408983d902ce330c5fa84ed0aaa057a0d2c6b316da045c0d28eaaa03f261480cc2271bd93aae7298167227e330c7f0882324321c7c63288492552194a5b6c1a502ce482466148c7811e47fc83d41a5873e0f4c26390790dce069408b920502be1c4438f89c30a0a2f4c11081f304da17fe061814e834b0e7c1e9907907b20694439816723fa330a0d2c1a5073e0f641e9816719862fd410c855f2426057c68f85c10aaa18f46a084cd018a09b22aac4c71386231c73591b6834b042408786e7073e0f4c26383d902ce330c4118bf504321de42af85c100ca35045b680c5243a3bbc8d183f90e2a1c6c2aa4167873e059c1e383c3176e0f2480c8969097a222c0d2447f94320b020d2c39f02ce0f1c5db901912d212f41e189630bfe0f244418cb9151231dc0d286fb1ca611fc08a8f33227e429a23fc39f1106059c1e383c3176e0f242ff901912c625a40d28e530df649ac328855d1dfe167c78741a5897a32e45418c411402069408a873109be380c7dc8251225e00ec032807303ea17045ef85411d562f9c46d88371281069625e8cb9151231dc5418a01150a2f4c0d281051b023ccc9589268834b41e425e8cb9150a2f4c80f926910e616fc83c84bd19722a145e9901f24d221cc23f81a490e7008405341a5a0f2309c2e080f90aba157c0d280c7018a3c7443982a3083615cc1da82710f6a110416a5269a5c217049348604a0331abc1cf816707920f1c2ff8bb7078640644ae871f21fe394c359913f24b64a5608a84df24ff057c6228c00a4b7023c924c143037e405a89fc08f0b3a16fa87fc465097649fc296860d01662a2c0348073160226343ad906d8d3a420280cc39f02ce0f241e385ff176e22241e150179bda08dc774c1950ae5222625e92948bff0e7c0b383c9176e0f0c1e388830bfe25a4444807f1dd23ee625e8c7d19713ba60b385ff073e220c1e183c911123b7c7298147006e1f5c03f83c7176e25a425e846512c63ba473f864709be041c388873b1972194c5418a870caa310451182f305e209dc13c80071b7a285459887a3108a1f8c92482c09dd3) (ReplayFast.packedGroup 6 0x213c3a392b11fc1213e0a882d117ea2cb41cf884f1cea16640078c3d184d213e0b48d588f6f0b445fa8cc312ba0b445fa8151109e182c6368bc90bba15742b0855f0ad2194c00787770e8e22f43db80591ce9213e1688151109e1d1c9548652992718243168d1e909f0b445fa8151109e324c6c18b610b324072649c15105a22fd44278557073e0f7c6788fe10b2a4a846494cf185a22fd467892c6909f17747ea92d51de5155e1cf83dd0aae045c1cf83dd0aae0f64168896502a2330c4118c651092157c30485c30bce2ed4005800d240a029c032884f0e4236422d2cd6f0d1e254a2abc2d112ca468a168c6af02a20e7c2ab85a50e3e0f1c5db83c305a211949418c6d0abe3234661530d90b2330a8a1c123055a0e1a88cc1692619206613c82ec8aaf1abc1cf932507b60f541ee85a505a205442ab84dd0e3e30045418c411bca2364490871f09ba30045418c411bca31845428bd30aae210c3678705196a434435980a12232070c0b78ded020a31340bc8d63070e0e14008821f055a1fac18a8b130d96450a2abc46509ba210c38f84bd0a4a2a145418a871882288c6f2894311ba236c70588cb128622c4353809f1b4a2a5c40c82790f1a0bcc00b8556a65312a452953258b4a045c421871f02a24c9430585c30c4e4c9e4e58acea64b1b3c7bd4edb8d9e339c76d5323841a08d2990d28f0dbd4c7e69483f6a63b15e43144f299fee30d42ee820b1a1a065c794531b80d6043c0b053199c8e38aa98bc27905e54c560e18c352627082c13450cd9046330a823c08b208d169635782d10b4a330a2efcab717cd16960a88219219a157c304862f1d2d15a62ef86530ad615a42d2800ea4eb45fc3224b1d8c1249d458e5311828e003a849c00f0116424a987c16f261b37b40c98c4c98bb167462e530b835637b2984c1931bd91b3646e81f90d9949a6391811319e92cb609785dd163b2cb458e4cf18b2e1664007856119e21ddc14e870b230719ac3ca4fd58bba18242aac6690ca50b461cf888302a2155442f82d107862edc1e486af08ca415c7ea871f0d664a0c636860b0ac2157c8c18d412125460e38f9283019e034c32991490b7e01948ed8d6b1a1a3ba677491ce9fab41642ca8dc71d2f1acc6a08e2a9c531c8c0a48e289b8f05047ea42d18d5e0b42558c4bb15a9265639181451c51177e2d085a305a7460c3bb42d18aaa137442f839f1106054482b89950c16170c934871f10863b3c1ea83db0ca619dc16890d9024a2a0c5008c6119ce31041288253070a0e1c6b1862b1bca44bc36580470fd616444738ab115390b4682b860b18da15842af92690ca631348a488430e3e13746008a83188237944a188d9115a3a5c16885e7001e1dd404581cb05a6018a168c00d0bbe0b446e34e9787e23a5a8a4c59b0b3a45243bb5305989a06fc134526998da158430590590bba49a4007526f8b2a317604585be932b155426e839f0d9e265438f926f079e3174600526f932a1c7c2aa86cf21a2437e62e8e6e9a9b309c62649958aaa217c65a86770e0a0e7c0a8905709ba220c2ca8995079e0f546008baf150628046308c4124de1c8c35986a725b2437c3ec88391a9949be2ca917f258d26562ca90d11cde2a2463b89951fd71acc0508e2a932b16545d792368aab1abc1cf8151132a182c63683c707ba25ac441855d0ac2157c7f593050aaa08d4069926ea60b05444ca860b18da15742b085dd24df003c32992698d6644fa915c1cb04dd3fae08b8baf0bb6165c3bb49958d5e26525d7c117245529762718313096229724cac6cf073e14cc1e383dd07b214d44b583d3110605449348fe10cee3fac5d785951a3e16fc2a085fd00ca2c7482580b3019649e411781791329484646f88dd14a935366a68776932b044c39184ed1eee05644e089c5140231846208a2304a61a9c90889950f821f344658d03127d26564ca9246a423117c22988cf23aa237449f4baf82261c8c2768f77108648443ad806900e62bec57c926f175e15048f8c88f103247c296ac5950c8e18fc067814b0bfa013c2de4feb9fc219dc96a87110e921a342df80650d6635040598feaa23f138c88f52df88a62e4435388cf25be138c4a14feb822e210c0ae86a7138227146308c41144638346b292df25fa1f043e688cb1fd54bf617982f1055a48ca96fc45f119e33b449d88dd0c9d4b567f086b31cbd4b1e31f92a18bfa347a934c39f078e0f744b581510d664a8459685db24d14ac60a8870b2553157477f862d0c114a8608b8554a4d32cb42ee8fe8a4af07dc2708250a477131c8db8df919c148c62ce85bca44b15f46c75223915e22cc160521d91b6244a170c07517bd0546170815082cf119c306415182a2059c8e3d0b70ecd2e4e447891285c3059c0a88b9302ce0b8466149b780ca3ee2170c15102ce0e7c41182e107ba0f541e483db01da1d94345c4bb09ba11942928a851cd646dc5418c4117a61c444a18dbb1166322c40c921885c31a2c8e382e1136e487425e84bf01ed26de1cf815102ce26dc1e942e1a38e1a2c411815102ce0e7c3b282e124462edc07b90291e3a025c379896ea44705440b389b7a0f24a82170c15102ce0e7c1e982e125411a2e4118b871ca6131c8e3868b136e48761cf888b25ae0f0a4dbc39f07b20f1c03f87d7022e05744e189c1138a39ac6308a23236e)) (q (ReplayFast.packedGroup 6 0x170c636896912c6201c5cf8c7d07860f3c08b84dd108612f49708e210e622a0c5008c6119ce310470183870c5644bc4a1804708560afc3438ee49fb3015c0074c7d98fa08040a88303073e31b430585c312d2258c4038b9f1fb22edc9708731022a137c25e922919713f6608b84dd10864b8486c8731150628046308ce71882287c8a183850c56250c6f2911f225e02ec34388dd222531f6100896912c6201c5cf839f1f6a08044b48b9f02a20c0c1cf8c6d0abe15842ae860b12c6201c63e8bb725c204547dc80650b7e45243294edf97be13648ee4c7da0524b82403c303100e08043b34807860631f41cf83cf07862e7c100815112c631b426e880702262ac482e4c7d98fa21646618c7d10b20c0c10081510c1631b45e485dd1fb23b7c82ec7610e763a643294c7d973e0c0c40384db258230040a8820120ba01fc0898c7ca5d331dc0ac51318d521a7c89852c1900e044c5cf820102a20c0c1cf860b0bba2f24636888321b22a2463b8d371fb144c6366809e9fb315a47548f0517ee013c5e04807840234c4181cb9f04020e7c37d92c11fb2045418183c3079e136c5584303a5823f6408a82011a3a19dc5cf86fb0df212fc367839f19722a145418a8917a630fc6208c7706062edc9178f331f7237e4110822500d201cc0fa92a919522f7c48c84df0e62201c8984303840234741cf8b9f0df21bec9608fd920521cf41814ca9987e2f4c6fc8221044a07dc0fa92a917be246448a8b7319510e5610083951a394b5635a81baa5871a5c138430386061d92960c303040244ec68e4fd984020c0c7e649b7828a3f621cac59525d2330a181cb9f04021bec37c84bf0d9e0e7c4b18303014a2a145418a8917a6280463b83952582380c08a81ab20522edc4db8df0a0530f7c8144395873e080437d86f912c62e7c18184df0eba220c68e92c302260e5455883ce872b02945448c7707294b0e100839f1106347437d81511dbe1654782901b1b8e412c68f4395a5aa044c69b4303973e080437d86f9097e0e7c18192c108ca0e546edc07f1bb6476c5db52c18402258c37c8b9f073e3ed61e1907f079d0e5618182010eba0e7c5cf86fb0df212fc68e86cf19722a145e98fb5044207cc1ca81cb03861a5486485bf0ac2029a1cac1ed072a09a27dac6fb0df212fc65c8a8918ee045c7998d1d03863ed4643c6fb184e4c1a181c2010eba258c5cf86fb0df212fc68e839f25de3b7c26e8c870a522a145448bd318ee0c0c03e8159020a4b0a181c6fb0d9e08940bc8d1d03864b041818dec9dbf080476f4c87840234743ae92ef173e1bec37c84bf19722a2463b86b5040234743ae92ef00fe0e7c44186fb02a2070c99585fd20263bcc0a2904b190e003a995c1510c12177492f930f820a0562977c39f1106080497785951782347a975c7410ebd2e7e5cf8201252f259c3b346cd8db61ca43664b9f8402259c85b839f07a608041e383d912ce4c3c42192eb0fae01fc5cf8201252d4bae08b88430df2347433b86fb0d9e4a6494f873109da4bac5cf81591eee1f343e089c117ce280463089dd04a63594992d14303754c3e10089671f994bae03d84c709da044c8178f33138627045e98e6b187e3184112922f02fe39a441f923aa40f144c90352c782de064c83152b185e20bcc157827917cd4aa6333840b15a14a8600d8c94a4df05ec503499789aa0aac1c34849896a2942385c74b0e162122427c74b25d5212698a816e8f6f070c13442d1837e07b2100c6af05a2080442b87b712ba330a3dbc2d1073e08041e383c9176e0f0c42b888902a22c742abc5db0bba1acc7f4420185a208044ae839f109e0f6c1ea87b70aae0544661882318ca21243bc89790abe1b3c3828cb521a218242f385c1176a034c05084672192265c2918a8515062f4c6308f9b1cd204943a58268a1931a5468f470b83864462100c557073e213c1ed87b702a21c2c100860b18da1584864812509b61c8486c9229950628048eac25121ab07cc11a50c9989a05bc045800f01a608d2100c557073e213c1ed90c90e160f5425e87b702a21b3c7f0867721aa049426d872121b22a1454190cf1fd61acc3538c3f140231846738c5d0bfa15842af85790b361a542db922f04a2094c007877703de37b40b787d9032a033423c87fd083a236448a889323aa08043648a510c5621046ad50d58e163f8442781510d6602840e1930ea193213c16890d48e17155c1cf884f07aa0f6c3db82d102a24324390870b18da15843598fdca19312f465c8a8318c21b9c867869d0d661a9c2b08fdd024a43227eecc4d1fb91c2e385855d219d3f76050816e918f1a9c327484f85a2231c4ae87b7022e213c66148c78aae1edc08b82d102a20e7c937860b18da170c2ae85610abe231c95492a1079e1acc7ee90d915062a246738c772452188a7eecf791fb94aae233852ca553155c3db82d1118e054438887210d663f76329913f1fba4072950c3df0ca6452498c526f8f6e045c3678f7b0aae1edc16881510e221c844638fe10d66070c80e8229240b082c8e6cd411bd940760e181ed1ab347348d94cf1845237b2596c1f1236607b2463c4bf118d213e1688151073e208c4418c650abe18242e1920500ca05844e08d1f19ce4aaa3dbc2d117ea1edc661895d05a22fd40a88b2d109e31b42ae85610ca649bc007484f85a2) (q (ReplayFast.packedGroup 6 0x30c2ff800901f944c638f86cf022e210c3538f8b0e1a23ec89892291c921de47f291310e3e34ec75f80650136473c6c782a31dde15e4938866b1db948a638688fb099a473c7f28ebf845e030c4c04e499b4a39245c8807314390c0e36786b31f163afc18191dd87a6221a8c8c5371dde065411780df130145d603982772352057276cc2ab116613a41768b6b944a293a1bdc37b14a5207e29882651af50c0e40f815112d620743868ebf0d9e221c29a83d90a660c0c5b5917f0cd219b489885c11a3e08bc0328d410b2e18b4063815d01661ddc4e189c50ffa39ac61f8a2311b23c5448888d311a22dde7e792fc96d71c34898826d05a204fc6a08b6a872b224456c437b95321562181c81d0e1a1b3c0828109021e44c44c2826d03561c448bf86550cd219b42e08d1f045e01946a085970c5a031c3bb87fd0fb2236447a84830606223c3e6827912222e0c5bb8a2918823b641774303903a0c0c41f837b06ea2f9c5ef8277072a0d3422f8a3714460baa181c81d0d3a45d427492330606130c1ca51759b4a2e245c58e6b1f963c449198394a26308a41058a579a8234ea40fc15112d620743868ebf0ef2221c29a83d90a66207c52b871122fe19542b1866b0b821e54032809b04e60a7c0ae83f9138627044e2898b1cd631045118f15069a0c5c34e9131107e0dcc9255131a5be36941b582ea94af1dcc1359131037e04fc0078d410ace170240fc7730ef21c3436781050212043c898871122fe19542b1866b0cda17043ca8d7b013609cc14f81ab07f201941cac81d072a0dec1ba881f06990e5640e869d072a0ddc1b8834d146e28f451192df05d50e5640e869d1b4a0e545c48b9111ba39ac61f8a2914ad44c6136864504161792218c2ab08613afe0a8896b0e1a1b3c4118883109608643bc8ebf0e46044c276875b160a2be44d08a09131631041288253128236944a1911f11b6237432488af11662c5453589ed13ae28541038005017606ec0ad838900f60afa75fc6b31d7d42de2cc80910b7d424e40e81630bf60194835c5410b813afe3868ee51d7e41ac0a2813f1d6635a414e800ea0d71a2c13682691dde06fc0ca8fb59d6608ba75fcfb51d7e3b9438687790d9e1a2c814815d00ca17042df8ee70f1e18f49388eef04d940a640e8823138627047358abd18c23c4478a85fb1aca33b42a08d1f0c7a09b42668387070a0abc18b876e9f97114c15588b313753afe77288231d7e3ed623b81651dce0c3a772d17f0c72158c68f4ebf820a1c34345826d0a623bbc0ca822f1a7626040648cd90b6e1a74032810504da3bbc1fc84cd04d206ac0878109103a1de4367839f072a192c46e87071b4a19ac5c48b910f2a39ac61f8a2904e6295e48888d322e90e561ca86a708a60aac4598da513762e2a345c22b045208348c8899904b235ea1cfc71b0e2a043c084810504d209b40d584cd1dde0fe41ca8453055622cc0b18dc914ad0e5640e83030962294c528923317be2b642a785fb158a28f4514834d062e0db475f43039b6e2e0c51e83531e2a48ca100c46305e5054610081510ece05441cf830307b60e541ee83c907aa080436786f91a3a434434590b508ca13744218525150a30fc91786a91b7a376e38887648d1708047e58151873e0c0c1ed839507ba11941e483d5040205444b1896909ba12f42928a850d521a2c636854123e2376c4218d7d1b79376e181868b072a1ad410081510c16177462ecc350ec218d40b7468b873e0c0c1ed83950fae08044b483dd08ca0f5425e83c912c613742928a8712a21aa434f8a85187e2a34367922f20d61a2c4218dbd0e4a027c95d88430fae382c6ad857d055e2ba2345c20112d20e7c18183dd07aa12f41ed84650792258c26e8525150a30fc367922f0eba347437d83950d3e2a0c6308e6b17a6220c0a8868b0c12191431f810502d204e48318695002200c47348ded107e376a345c3950d6a0e7c18183c9040225a44b183dd07aa12f41ed846509ba149454285c31f86177461f86cf245e1bec5418c61072a054461a8ccd02de44c408290631ab6004441f8e68872b080462e876718ba0e7c18183dd07b60f241ea82010d160e5274cc1f50441376e356923a8d171be437d90b70eca210c3454cad9e3a1d9262ec39f06060f741ed846507920f5410081511106258c4b484dd097a14945428a8318c2339c6208c5d0df6182c63685c325c215042b08fc323e2376c4218cad0e62450c4a1912f0c5622c46924c5d873e0c0c1e4820112c605444418c5d18da15846ed884312d20f741ed83d50d161d826edd0631e0931761008303073e3b9468e8c5d0cee0f741ea8969097a0f244b184dd07b611942928a85187e1b3c917875d0de62a0c6308bd3110605446ed8561001e02cc74c884322863e6c4c686ad1b7a1c943274ee59a3a028464386950b7d3a662ca8bc09bb718242e090c91a3e028461e81690b2a3e6c849884301a639a4092826898fb119c26d811710861cc42958a83140231846208e0304a2358c1c383851bca44bc0d681af062a1b2c403c2bf040e330450d43038402201c1818766973f42646364807900e2e7c100839f12c625a47da8ddb100e31f41008151060631b44b18b9f1d32045426f8e5a9d333a649354ddb98fa08044b48963100e2e7c1cf84bf1f6a11946ed4c7d84020544181839f0c16) (ReplayFast.packedGroup 6 0x4d3c82c535d90fe2cec5e9821d20c2088438a935ca6a721fc59d8abd17a62054372935320c208842fb86c126bb1304674535ba69607040df81c304b607cc3e9931f104617a435793591a7a4d4a9acc8230c8a191c2ed8597225a4d5e16a9338a6ab2d0c9a05353902a1b94440821d26a327fc5a2534f818a00a400745e98fa601940b18dc91686220440a86af196a17a482c534b83e61f4c35781ef1af601946a0817902c63a0406889c3138a372499c8bd314462d0c154821b11020d24177468f80ca07ba0d1d1fd0a6a1d0c1e286b30a02068c381865303861a3c1148d7a8d1f070c4c28143027a3bd400741a38a021a3c9a581a3046600a40cb80fd027a09b44c2934d8d22194a0d1c20d0416089c07e8021005607a40e181c10ca6068c1fb534b8d1e14040708e5302864d260df8985044e2602347c501046a08347ef8d091fb6050c0df819707ee09bc32982cb0d1e3f8a9a3c14904dd4d16154911ca68720ac3de8e80a683203c99fc7c911014cf6412880310f94cee4ba826ca673208c418814907694b0e34792c2a66f1a3c34b826e982b3de460a53358e221d6a999c3f507e6003409e833523a23a1c1d553318b32003a997c0651d014cb633588aa8347228c0d1841aa657019c0388bdea5830eac7438feea3fb47f499592c10a0214dc91d85010d66266423684a107563fbc74386af00a601842df51fd8a0248ec8fe86b322ed47f6280932b04da26143488537086e11ac960832d12c248ec1f9847d037e07940f18bcb22fe47f43818232a3fb45fc3e9850123fa208c7f783b3066a0b5400787b50d5e15942de51fda2fe1c4483090ab0dca2cd431691fca657140419692c10fa62584235931f820a492c0a4530d80fe16f2960c5010a6e48ec591c6b308ed11ae280923b026e14dc591847108d626141088c5f02e911ae235847708e204dc28092c1094208441d58c5f058a05c40e7800f005a1a5435885bca58304dc0e9805102e92c8e2808537026e1d0c9608b2307661fd48968985086e4c3419e9177001a074a986c437026e0fcc19a847d1f212c8e96085010e8614dc09b923b086a2c8c16a87750f6a44b40e989851332079419a8171001e00b435785bca25b03448964b23886a003402e8053130a05c4250833d07ee08543fc8b22a583140429b813707563fbc21a87b105aa014c0ba4b2388262c8a3a1d2c107724c347f788230a021d0c1d587d310fe2d1451482a90a6e1124176827306bd4476234807b223a0bc2986c3290772140498653138892266403d82f2a61b14dc1968999260f1acc4b64b238456248a3a1d2c1077214045918743077214041d58fef196e0b1c162800f1d621ddc3f88e25263d3ac6148835e8e870ee4147835f0a020a3c96f80211d6232dc9838029065232041ce83f70eee22843a14eb187723ac41d552df877235a2960c143027a003c96092dea60f0b1c1dc8308a5df019418452df851e0ee46b4835f00420e6c7584dd98fa23762960c137029204141dc8501065a258495dc7d32497373c66e523b92da0cb23a1d1eb08e21d0a51fc07b08ce28fc91d82f31eca31dc6e48b431baa0d24440523b80f644765138dc902c528fe51f8a27144637245438f33022644748bcc4df180128fe03d846705e645e413c82770226136c1ef815917d627044118a3ea2f301ec233911d1ad64c320c8c6ad0321207e8bf86690cda170468f881f0c7614dc0f29178a3ff1abc1335191a63612ac0b1815f00ea47fc5284e3783da0b440f18fb49c531c5438d8ad8977b38dc18342678d662ef442f82670d9e38a45db91910e0640243298d41110e170489f8c8d0ace003a91ccbb71cf546465db916310b2323438f875b160a2a344c5919102ca4806148835f239f0e74184519188ca3004296815f02c6136426984b7021604440398d2aa2c72edc4434ee9805603ea714c6cf1c521c7c3ad89f715f62c140328bd3151a262c0af90e3020a045408891630e06194c0e18ded04523ba28b1c4bb22c608940098a06a2d3070c9844e2990b21b3c44383c31fce1c0c32985951c5216fc898c06513ed3f9e23284bb23b614b47d3c07300d22a145448a8b17a631dc580822102be1d6c05a8f8b8e2a1c6c767c6a717b92ef61338151078e25ac47d8e7b078e221c42985551e1d0c0e09e8fe684cf0544367826710be13743598303177a1c7c08b88430eb633d4582806513422a341c38c010a560aa41e78e94977b054436784dd0d660c0c3458a8515122a2c5e98c7716021d6c38887150e361a9c327870d0e461c0c329859503863a5c4e7c13f26251c364f9815f02c60424087898d0026089410e84ab02260822345cc010a560f3c0b28449228d0c0e76786cf1f16137418187030ca645fc2ca81c30d32347c76e85bf0ee21e4c032886f08862ef46cd430389ba12ec55890df0a5237f40878715150a2f4c7358225002648e435389ce84cf0544367896b0e1a0c0c3458fa707a6221c8b486b304cd3e9e35991308d17210c08b871f09da1d6c5828aff15f228246878c411c0209447478629223e250c34480490b8a1724457911284cf1c3434591910a6211dc13391cf1d6603c46c081bf00b63e9a898c15112d61c3418186cf1f1648ec89883d902ca4804443523b82a225ac38685350a62221c34591cf22d248a41178193032e079c2bb85c0a453)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35d404f81f914c624146fc44af895e08829a6c221269a08929cfc4e514a54e761e9939b92ca34d29cccc9914a2273450385c90be6150c2d7818f0c4602d41115397827205d29c7d38f11854e569c283f6a727203c5f341c78d5e071a9c8d063271f066469d538d97be42129c5c43d03dd4e26224853aa57b205495e4e1d9c4e06fc70e53878b86035a9c2c1951a754e067358b3b11014d361ff83bca0d30e1c668ccd110fd071e22481c720d14a5e1ee853ea0d302043474d2b878a3ce216fc6e917b9071e0408065089234ec0e3819b05be4d343b242df810201fc2328065089234ec0e3802903360b7c172806f00f2259c4b688a708a6117c9bf929720d1071e0408065089234ec0378079038e070c593845308be34aa0e3c45308be071a95ecd7120de0d4a0e3c08108ca01942248d3b05be0b940e38195033a194c0e28691001e1d9403c806f00fe229c4b68967252e019495e80c320d14af64b39385114d4a5e1e283d11e9220cc2768813257a0d320e3c08100fe119403284491a760b7c172806f00f24a5c0cb81c70ca54a5e2248d3b03521944336938327024a5c3b0875520c64e160ba83c507a23d2441984ed098e0d2c95ed2bd07014e064539380a70725b43b35381995614ea695c1c1037e34aa109c00f042606fa9bfc1c30ca54df689b8352a6a34d44440537b8dde204444085f726f32b0c5a15377a4d6070c68e537589be137409b5373849632f46125371877605b27adc0db1eb54dbe0df8257001e039c0b8536d97a62af411285f30a86063a9b5c13702da261406d80e7230131c638f8c710eb54c1671380e526093d261898f48a6d303ac11a536789b6049412853659e620d329b1c91726b328e45bf41c7838a071c9ac536193ba2b640dd8717049d4d7e10f935d8a5227f4545535b8e461c845fa5359832a064c695c3f7001e120c0598d2aa6af257c3b3522b8e9648aa9aac7ed0bb2428c19353538e461a743ad86d10c9d420e4ae9082a69f39044c0534b8fa22ec298fc98b151a058c0af919700d601d4903c107140d417e40a887c9b57137c6fe4ba9a5a214b24a9cb3b1cd60d3a3a1c9530b4a2312277cdcf11011116419883102910e5e18880c701aa0d3c40a860683471404222839703460c0c13741a3888a47f41e28743034614044b6853b08920efc3e987110e8a1cfc78e89751062425460d8b451672262c5148c4117522664241804300ca37b433989248087057417982f10086042c91984271166250a1cbc44523fa0f143a181a30a0225b429d8449077e1f4c00883970e8a3c744ba8831212a19545a28b39131628a46208ba91332066c2418ded00ca026c0ae82f305e21a7c021810b04f248cc15984271166417c49e4397801611148fe83c51b56068c280896d077e1f4c13781ed072e4c7c27748718cc6235a277c8711ab911168fe83c51b56068c280896d0a760efc3e9843709de00240059313268a11f40e7844507e608541368397263e481a9a2c1c32687306c3af531392da1cfc907cc1b0ecd3a6e44688d689df47f41e28743034614044b6853b08920efc3e98e9b0e221d144ba825b106233745a28b39131628a46208ba9133206fc241800f066a129c46c893b128222cc2778a7714f2293450b827505e60bb403492229d37068c280896d0a7636ac8fe83bf0fa60f143a18e9b027a2154136899901a201ec3af86f9102a058c9a28dc9076a2d0c904c82310f53a6e21b800f028606fc136847d07e608526d5c1a30a0225b429d91fd077e1bf46d58e9b086e11f420989249d37068c37e850123fa0efc1e2896d0a7636ac74d820b041a01ec22487d30e86483c0078037028609bc3a28f1d12ea425432a8b45167a262c514895102ba4c4c178810b04ea09dc904520f83461bf428091fd077e0f144b6853b1b563a6c106807b08921f4c3a180110ebe1d1478e8975212a19545a28b3d131628a44a8815d26260bc4021810b04ea482613c8bdf14362d34911889d11ad3a6e37e8e9b124936ae2808999182b08341198b7b8326078c18189848bd304f400741a3a3fa0efc1e286b30a02068c29d89990fa617a41068b7b04663e140f1931f13092dee10687030ca6070c63d8985263e30522f4d1fd077e0f143598501034614ec4cc87d30bd21b3c3728f85263e4d3c8c28921094a261432986af0aba48222f4c74323fa0efc1e286b30a02068c29d89990fa617a49a788ed16f61c44830875b105a209c5828aff13162cfc94793410edd2dee6b78955072e09ba2f4c74323fa0efc1e286b30a02068c29d846d08e626643e98149230a17a4388826f04da21540df81e503c607cc25284a1001e2554329801126ba1abc99c856526b20b5407f8771054200d22f4c1490e8647f41df83c50d6614048c281a30a7611b44cc87d30d5e41843ad8823160a2bfc4c58b3f02c62204032881520b236ac65a907d16f624842cb84a326ad068e3a191fd078a0efc35987d30a02258429a81a3263e4d3c8c2934b04da1c448bf920f20c21d6c411882510562bec5828aff0bd22f4c4c58b3f1a76058c0af934102f201a40398be7043a02d45ef520f8d5e1f4c36a86e50d3a195456c920f02c63a049a18dc9104a4d545f3520f8aba483a9a7c7d3212a20c438f8b4520c2262c947906ca6974d2c0df81c303e61f4c9ad8e812156019403993531a76) (ReplayFast.packedGroup 6 0x148c5428a83151239ac6208c77069e0d4c79980b704f204345ef8b37147e36943e087e71089506e4b38cc2a3a7474c2ec4c339866245aa0cc559152a27b2a0bd40f0b2a30f4a09d4130b8150564b48cc2a827159432954119ada25a2a07c5bf004e347aa06c95d2345502e34e809ea81312ec294540788ae12dc29354058012389c0c98230a8071b4404f5401a4fe13fa9ffc98d16024d4c9fec6dd0eb54fee0c9800b186a34ea9fcce2702dd4fde25f93f581d60d8a9f7c6210c4e01142c853ed8ee6320475b835f01ce0a929d4c32907ed3f4e8cf84ff1fa6257426f8c01150a2a0c5e98e6b1402318462093a907920f549f693ef0d664fce3578feb258f02842cc859503a2389c96353f1a0c605ba9f7c72309fe137c9b38de5024a210c353869d0d9632841c253a989fe3f4c4ae84df18022a2c5808723233e05443ad86e527514fb639184ff09be054437284bb095e1acc353869d044a08840fc81f515b2193c04f8a2f13aa384c1a9834b1036202487e8d5b107e0c9a7e9d19f09fe3f4c25e83d5097e4ea27e9c1510dc613fc232852d15162c043ad919f02a213fc232852d150a30fc3718fd3122e20741ea935b110d4fae1e488869fa74fbc9ad87210e3a1c5c38881510dc613fc232852d150a30fc5438a231506280455e885f233e1acc35386af01422b645b993eb12323f4c9f888d111d20fb49f68dc0a7e313fc0a88fd311d2134424b824b020a3ec43224fd382a21fa47e985f0a7df054437184ff08ca4a029f6c03b008e0bc29f5c151103a4f529f3c1f727cb2b645b988e8a7c348cc1a953d587aa3d3a9e2ceaf1869467e0a884ff08ca467c4ae84df0e4614ac5448a8b18ee2c04733875b0dba1b4434e8f7d013d467e27f8465233e1c5c38e93c5049214ac5448c771cce481c91f53c589fe1a9c56c92d1180232e426b84d1277f12e4529519f82a21b8c27f875b160a262c5468c011972135c26884b922672944841ce671efb481c0af4e6780e6058a27fce6727c213fa78bc3c7191d13fe27f8e6702a23c5c8418f7d12d5420e27f83c70d663ce278bc3c7233d3c2e03d83ae9d7f0cb429f843327a9365e11a822f0e0f065c38344ff8d3a1a9c27f4b2387b214e227fce670d662c8c77d8c7715fe270450084ff1d7e13346cb4ebf92ca05449df875b0d9e1b8c7c24d9784a21d649e24ca385e20bac3bf82751a4113fe6cb81f3164625949de8e6702a21acc3578efb138228046308ce71a6a13fc4cc852f09063afc89988ed2106091471a85a517ea3c5c6514ebf92ca399c0a88f89234513fe9de89650a76133427f8cab04a6065438887211d7e08e42ca8e749b2f4ef4733823f047a365c7855133a00625944cc852f11da420c2538e35062244cc2d24d9782a21b440af864f194227044ef8c6106fe10ac02386b303752c8e733872309da1a9c591815f1386270463b8e6b14022bfc769825303564f94359869d0eb61a3c6cb4ca18176124c6504d97a77a399c0a886d1013e193c4f993e71b2e124c05d82069b2f365c41c883f1ab64fa613c881b06994f9e1e988f8a7cb399c0af89c114023b4c27686a70e46399c0a8815f138228041298c7715fe31049de86b30d3a26643ad93531efa120c36786d113e625ac490820711b2001449f88b31b812c8e276872327ca2704500825316461abc0d586b327c54f9677d8e66a7c705940f753d7940e26344ed8ab927ae06ea9ded3bd1cce4f86089811527bf0f1c73d53bda77a1c8c733815127bb1b947bd53db831e34fc9cf89d1240e094c12881f503ee32540db93daa73f13ac9cf5207821a481a9edc18f15a227344e881f9193213ac1278251036a481a9ecc221043a100c64a53d79aca210c2ec53d5893614729e9c6e513ed4f46195835ea79f10540d443318662129a9ddce4727754f360018005278d4d5605f9354a797277c0dd8ced279307dc12553bd92ca331473381510dca4ef463b8aff27894f1e4ea898d03ea088410e84c1031d4f164b291a327871c843ad53c18e2e1d6a257c1f7095d4efe39091a2a77b3bec1e353bb97d60c3c1488c64a75b01d4035897b1626273455985d926d940061ec9000a75708740fc8ad889030f64240539b9902346a996c91d124219ac38451ad923a248420b87912659399e733896b275d399e9cd91ad1ccd4e9640e84c722dd4e861ee86b30d5e02840bb81751fb334ec0f780c300523f628d6cc412755399e9cd8e67275a4eec0a886e507ba1acc34e86af0d4e02849d5817702ea28049d2875b15f62f4c55e8c3f274217dc8d68d74a74b04149d2906304a600a498551ad82a2205c447835d1222131c26292111e9e039c45984eb235a230a9ddc3dd27512c1e46d8805160d4ee69d1876f11b62c1e2e38837160d327e0bb8173009e009464f53b782ea05cc0458e26a76b4124713808b026a05d29d9c8391b494ec60b980d91f214ea635993a8a2df0d7448b916f12314ea635780a102ee4ea40ba516d916645b29d7c3dd19894eb61ee896519894e6e1ee919f8e464d6c8cf4e678d660f7473388af2735399e35983dd27361acc3cb83dd0d5e02840ba8177275631049d3813b118604cc014802d1ccd4eae1ee8c5315f236340a853a98d5e389c02d8feaa74f20fc92753a587ba1334276813b10b23e3c68d80c71f214e8e40b88050edd4e8640b88051ab6)) (q (ReplayFast.packedGroup 6 0x3a5a12fd0291cf60f1c0a88bb710b2503c7e985990b2a003c12f8065014e058c63b8a89071e3bcc06980c90ca61c34a178d5902a11c360cb822e871f1c448bf89f70d9e1b94386425fa81e1664007859710b23f4c4db825f067203543bb864523ba45fa12fd40f0b32003c2cb90291cf60f1c0a88bb710b23f4c4db825f071e0b5422088f50e9a26141058d598dca3f9a47acef301a609c212fd40f0b32003c2cb859510b23f4c12f8ef30bc2356212fcfd3281e26dc42c83b50a0e15cc7448599001e165c81481511cf62edc8bf862d04be035c08191dd0eee1ff447a86b303d540a642c93ea914b0d3c89b852c873f0544345839f110e19141ef871111491c360cb8e40873f3f4c8fb8995001a2fd410c888328620e7c8b984dd08ca366c03291dd0ca50e7e0a886e30d160e7c63b8ac121250e7e0a886e31fa60864772877911062fd43458aff1b1a217ca1f806502c61c341cf9028a8630544345940f014e3d944e18c77157a2a242e08541286250d6371881d0bf550c65fa896b09ba30028eec5630b8126567e9940f001e16644ca821923ba3b9466c51dd82a2265442585e4932b3f4ca07800f21d616643458151110e26542df9047218f0f7c452c8a512d53e5605093969dd7389c0b94ed78b6e19d2452c6e31b1a2bec5828abd1316424a345cd0d218e3434662868b12ce1acc6868cc50d16259c7e991dd04323fc4a0781511e9e3b94a00943f027e0194386826904da070c0f081e51dde194c452829b08351c3637181f304160344062902d02c63cdc110468b9a1a33140a8888710963b5c34580651f2a3f4c0a9870d28623baa7cacd0d110e1a2c0328f9504311a2e76b8d0d281e50043458f4ea803003c87fcd4116911a2e6869401110e137476b868b151231dc10c90ff0192030c0ac811312ea510c66c50ff8432510c68f87930ac6307c32980d5019a43faa00cd0d198a137476b84651fa6366c0a94ed79a1a221c26e940f280230045418ed7150d5006032807b20c605c406d94329daf31846868cc51446500476b8fd31ec13b5ea07906304321de46868cc51046119426e815112d231cc25f8c250dde2a145e98c3f286602cc06d8ed70d460aac6db88051f363812a19d063208e05d2a00d40f02a250f435989752802003c2cc81451aed5006359821924f23e528cfc6a30c9d3e56a2185be9daf0e0417583111dad39d625f8dfc9a1b0f4c7ca83d517ea50cc68689b518ee2a24a178cc2936b2fd4a07815f02c6041408989b5251601943a6800f0bc239d42ca85971ab3170432985630eed34365fa83d51a1a35648cf8cc2a1d705148754e15827e38526acc74d17ea3434a079431280204fc1058d5904d95006a00800ea863037c75994018b323a5a7cac3d308ca50cc1ea940f02a213747ca8c01151231dca00870d09ba50c42cc800f1d6650d410594410b8208bc33885768e1b13746008a8b16022a2463b8a8517a61b943ad87150e361a9c386864ea86b037ca209434a803044ca00544180ca0ebc1058235045e0784336917f139d50c62df80651b354c060f0822e9f2b510498083d328625054a198d0d097e0f540a886ef08ca330ca088a8517a608945448c77187e503c3bb8edd0b32003c05983330bc2478c3fe815911b201cc0348f949a1b503c9808edd0b3216540078eb30ca6065c04b86f703a2343276ecedd02a14c060a88773288616fc9808bb2a887165497f9434a8830f54a1988832872044c10c83d309ba1a2c5448c7702b20194a1fd4350b7d50e64ba8764a8670f4c1ea940f02a201ec23186b328662fd410c884b09ba50e4295943d151225d463b8159020a33642df92790bc950f626e943b88c614ac5448c771e1550e62cc80a7286950de4588685128550d65dd85c0a8671acc1e9846307aa01eca078cc312c613742958a8918ee50c4a1985990b2a003c05386530b82158c3bb85e123c60562a19c3d50d6616fc68f9279012e412c329873b0c8d50c60a887710b2e3b762df80971db950be691895ca85318e431e9428a85b118c296419f80123acc71a819ea65312d4994542b88ce14aaa14c269087a09b2a13c26904da10f40e7542587b2459aa11c009187a389c666542184ae08baa0fc859166d4bce26d92f2809b06b403682ad023e0132a0ecad916e5504e8838f130411503e005941d1a82503c2ca9412a83b1acc1d84b378786221a51fc4db02262ac23b1c79112490ec61d882190ace503c31e863910b22fd42ca800902a22cdc61e876302de05d471380e700560f7437784c7103a39bc51f8794966f002c1d882190ace313ca0786390b2a2cdca0bc8450ca5313e6a085c0966f503c2ca865302a20ec410c85670ef2503c31c885917ea208c2ca8011001619542e0835b1b06025c23184bb09ba148c5428a831cd62af461f8c611cd2043c084897b16262a4455985590ec612ec377881d236e17e473985d88763503c2ca801100160544a0a94170ca619542b285c100ca026c6c18023012e20741d8897506b6118c25e88450dde330c4b194111f722a145e98e6b187e1a8c110834f1ce6193c24980b513e6082251fc88d189d211637b8760876305442e0809700ca1954a0d8463097a21144b1852d1f722a14903810d17a630fc3518ed5013e1bdc1d88db4908b506c25e846302a2207432a8beb07be1d94388874109be) (ReplayFast.packedGroup 6 0x21fc3bd8a3f09da044c0af89c313822f4c5008c6129b60e141c3879d17ce4f246778c0701761cbc12594970856367211cc3f1033a08e2a73c6510ea9539681f887ca9c721f49bc85faa9c31ca41034d859b0a0afaa6ec76129ba3c62a6fcf190ec1537632a8d7d1b49536e0fc872904a1523e458948ea9af108421581de947f20cc27681131df627046e48a0118c22d0c1c28387147e092c43e87e129ad53660c386eb0439535e215800110fe1e743bd8a6b142a1f4c15f4a3fa9ae1ca4419811309da3bec4e08c61070e0e146e48b430006534c249887f10fa1e743bd87e1162a27b45158207064a205451f881315e9428e3f6832521461762a6bc833022613b477d89c118c20e1c1c28dc916863104500800304a25356249894110fe21f4a6386cb0fd61dec6ad8b1516e228ac47388130649534e41984ed0e463bec4e08dc918822d0c4a188cb10fd53460898cef299f0e14a66ca47299737240af4cef817633bc0af54c98cfe06eaa46c42d08565232a63c79d0f4e21fca62c9432987310459c544f8e46137ca2754c19102203484254b7894252daa5fcacd0c5152f60ef83678d5a0d9aa5dc9a1159d1e463c88bc2a2bb1dcc8ae54b980c6003aa5bc0d1042d46ae2bf857d2355529641894a4a96b3094a59cc4710f952c63ef94af8bbe175aa56c97b135a0212750c3b71d4152ae47887fca9530a443bb4bcd8b82182c2b0800f01a603540678bcca94f134426b8a50a94b1cc474754a3801e0a3ca4e54a18e82527e4af875ea93b0edc7088f4707ee32dc2378304888f143c4318d07076e49ec64083290eee0fdc45f846f088d526e43f888110164212a4cc7d11e81525e36d86ed15b1115622a846114a552560d68252a9271f1443b5491870a0e1c1928a2b162a0aec589548f8e5e06c4a46c9431f46094aa45cb8d167e21f2a44c6cf0ecd02c688280b0a90f19dc6db53c990fa1ffc58a876f145626340898067035a058466489c1064a28049e454858ffe21f2a41c7d11a293b46154830480671be44b68ed1006552060d6817d03bd01363b78be7131a2a8c2c5804ca8e71584303546f914e471a833c93b127a1cbca3945d59626263455985d50c9d3c16a378d410bba3c14833860ea057165468e902aa8df16fc2ca8d1d28dd51fe3ff882510f151f6351809ea8f7288c4a882f12446235aa3cc76f28ef20ac43f54758ac2026c2de45d58baa1b32a39cad9273d51c61458a130edd3c160a08f04a8df3aa43b0546d8d5a51ae3518ad89edf16d432c855a99d733ac65f45a182a2208c41588250c8a191c5f385db0b423dbaa29c3b90652307aa23ca691c0a282ca2344178fa636c446b4033a8a6105c019546982c2519e6e58880a08701ac821546589360d8aa31c8af15d151867628536a8bf20d443e545d86fe0e1c3f38324a8b70ee41b1545991ae1e24145545782a220cc41a8eb9914e3f3220bc6f912da249449084a307ee105c6b48eb907713b4649080331d733b4475c403392da1be4492836306ca00cc1e5545589661314529545387721be44b68d69124a2a04019c2d9006631b2a28c4ab096e294aa27cd45049e481ca26c67f013d512e7628ccea8931f1444052b98ffe4ae27e4d09d1f9143161db82c51d412c763ed90c487370e6c60f4443876e3842166c3b902a25114281944900ca01fc3e988810fb61dbc3cb882d16a62c7468d83b3059a17742ed832905aa003c47b84430ac2256c31685bca893140c1dc8161020a0ecc15487d3288f0bc417783fd051551163e4880b1101510e3ad869b21014c463218dc72621510608a811310cd50fe2af86090bba18bca1ec6b31a8216f2a18c161138a37245118b4305de0bc444083fd0f0a0a2a8c1c3ff0a59155e39087110aae3f525e0c6470b7a051c5e045698b3216542cb8569001e194c3bb8c6d053a460a7eac63f0b321654304860b0ac23f540074fe98bba176c7f4542f879638429f5c1bb04954f2e2828503106a1c843e9850319560fe428284cd10fe41848348b450d3a1b3c15582ad14123e749e59080a6c7140c1dc832ca55b089411081f903ea07dc04f8189030e294470284e7070d489e41887310c51477641a838710fe0aa43e892aca2970f3c7fe50c790ae424e5db8beaa053199400d8ad09fcf0884125821b0dd637040008ad09f17200c413887a86f3203c1bc4ee18e8a1d7a74bc57d229539ee0748ee09ab31c8c3908866961b158c2de49b5a6fe09ba4cac2591c6a08ca47ac8df09624d8c78a42a180160a8407f80348bc3191432385e126611c36962805d06110e7e8bf8265033a35ea1c7c70d0ca5097ea078fd3136e097c4ca838f073e170c3458151016623d4371881d0bee2b1455e898b15f6399c0b1875b00d23e2c4da48f58d1625ac4ae83df08ca13744438d9b0c5e489a1c7c38f281e3f4c4db825f132a1acc4db8fdd01424e5c06488830c890e3e7e9838f11ea0f743598f9491eb0e3c88d838f1fa645fc3a68711281e26dc12f89950d1605442df86390c5a1acc2df859709ba30045418c41150a39ac5e98a870caa00344db8fdd27f2031c37284bb0b8208845dd86710eee315c69d8ded0fb21ff423c81ab11b20fe47e58941127e20fc5868c8a871f3f4c388825f0d16503c4db8151073e18cc863888684bf503c7e989b702a22164814825f0c8e16fc03286b3071e))) (q (q (ReplayFast.packedGroup 6 0x57c4e08a0129b631dc5448c6113862af46028183217a153a6b5c2af1c0a1dbc0398f8719d9153e4b387310e5e05442768a432836433410c8385070e1de418a8317055e38145f38ab715b21764375854f0be531f608984ed0762057c4e08a0129b6310463089c31cd627140c18c0502a20944129925703ea31f44b38fb91ad6290c8668385062e48da1b7c2ab06de48cc1a552379aca0e1c4a18047055e48cc7b4881b1c0a368c03981870a9e25fa6b5c1830762301463e8d6a9f73060c1d88c0518fa259c6538c7d0762044c0af89c1140213b492b94db188231846028183098e13044b384ed148643346b28385128233b418b8b7511cd35ae4b38ca787a6331263ec1130762057c4e08a0124ae13b412994db18ee2a246208c61180a060c0528ad50a5625a425b8423219a33b41c2894116ea1fac4734c0583060544089872327b90ec61d88755830613fc0a8872309da044c0af8ad5138231dc5008a8915fe3b4c129919b0a561d6c244867f08b61a9c3688a548763060c3aa8a430762210c398815109da044c7dc8e8f0c5217242e2857923ca50ac63e8a83151228046208c77194e30140b04ca790861cc40c184ed022625a46a18d6b00e2447c6534fb982264c9a521c96707b233123aac3b110861cc40c1815109da3ee40328a4312ce1d943aa91138d1a16fa7dcc113075e33244e08cef14023184673825104a6450c1c38e8f0c52124c15785c50d12444a521c8430e62060c0a884ed02263004232943b150635ac5008c6119ce3104034807304a2094c1c28e8f1b3a02ec3f685c527ad0ec60c184ed214a3c6c4b48a4318022a2463b90a502260ec43458fb91e660194a0091458b7e003496e4a43830642942768113291a50ac5448c77246e13b40c190a51e3652341d88969022616642ca800f0166290c0328c7f25fd290e276942b150628045428e6b030605440899145103a31fc78a807100ce2c4c4f681d9148545162cc8597079e221c8a292c4a91b05948f293a78b324b762ca831e98ff12f463f50a592ce3c6a821c1ef1a76065c0c98653038a003a6cec8b10e5e250a0c1c4ed022620cc0c194ce947f25b478d4a1d8f8a203c43c431f9fca07420c1cd9d0226060c50e87d10fa605948f285c10af2157418f83af1382339c91391f8863f28743e88d9d03061f4c0b285c10aba479418f8a3f106613b408994ad007a00ec1c38a47133a38048fc4ec982f2019469d4a1d9066044c6f5477b832e34ea2c5c6fb16a90ae615682ab1c0a2f7c5038a51145e117c50e832483070c7c51f88330ef60c4c18b858b03060ae403d84691c0a2876923880f14462cf443c4183822613b4419948f147e1ee43e294eb17ce1dbc5ef8067056e33b450e8b9103064ba44f3418388c2077c0c188cb15b21ca44a14a438496538412942b982260ae4033903f0b160ae415b88332086019c01b877b0626044c276948f063e367451f94d31a2a21e440986f902b22d544e089c51ca628044f294db29791e9e81f88788573162c08984ed10660c7c51f8bdf0f4e290c35a82b894871cc4a6347a7931a523c8a9948d0e524b7215ccb730b161dec18b83131b3a534c41981130ed21e9c15c8a4300ca3b2450e8b909d9313b476442b990260ae443c8b3f16c5290e5b9883309da290c6208ec9a74e24f439488e694871be4541942b12da406c81b875e8b171dec18b831f106613b4089838718c22ce443f8833022613b41c38a47133a290ca478a3f0fa21ee43e28a6b17ce2a745ef8067035a38042c5899e938f3b342df477b8226532c85294cd00f60f2c6ce89c706222d0c3bd8ec8a99b20cc276811329aa291ca668386a9ab37240ac54cda99a27041d754cd822613b4419948f063e367451f94d3140205644e289e5299a07cc24994d50df603dc11a54d589da536ca6a82b7297b5244a5e94ef08a953565ef8c1108aa52f2a66d48f049609440d68729131a4b76356864ea14b271c08984ed10663674a69942b15062a245008c6118822cfc1c3908f063e20cc276873129aa4d9a847c9571f99271e08984ed138e40ae968942a938f20cc6ce908929a61be418f896d006624845c380f711b200dc4e38065211e3b34815508f906613b485249c7822613b4419948f147e05644e089c51402318462089e529b60e1c49e8c110f4e10b4a5e846922a50c7e41984ed02260c7ca668386863f044c18f89c6a057019484742b988aa2f9c15c87a714a6224c46b4ecd8b322e1c815431f863a02ec18f80bf000a02cc6ce8a3f29a620cc27681131402339c620824b04a25294a1b842b0e523b3496e8a5f29e229ac3e286ad0376276c4ee8a19057e09f4a7990350a82152462754f38a1a4b44a7654f1822620cc3ce8dea9d9b10ac419943713ae28540dd8ecd03b20562766c833138a31dc6e48a2312a22a245a1942b1d9a0afc03d84690fa60bcc43c878517ce53be3568ad89d9b1e743d38b79127a1be44b68ecc9b3b28fc41984ed0226057c4e08dc9140231845a18385070e21fc43e87b90fa61f14400881514d61dbc50a8c07000a02ec6ce82bea9db14a4295919b090e0fec52954eb8f3a06b40d78bdf22a61f245f354e98ab217ca852c731214952460bf817d14a94f262ed8604a663181468f80c926613676215824a980f0e1c1c2898d2922011c249824a8ef720cc43e88130ffe) (ReplayFast.packedGroup 6 0x9424bfd4db12fe52f456c81f50dd6197410e497f8e5e19fc12941ff836206b403f854703fe2f9c13f81d712fd20e635a83b083030ec40da807f0306054408981611382339c6308a01138a13b439888431c02450c747862904a23324a688d650b8a171c2bd8493181e0c9451589d914c20fbc58981bb030209ec4bf4585908601fc0ae8d911b1e270c4e089c5131617242e285c70afe15ec2be8e6b157a31846738c0f1c1a359491985850f9e206c7b48b9715a61d56367888d121a24922c2ce691b3e1dbc4bf818b19d906d63aa8585076206d403e8183022620e46c58c7f0e5e1ca43988f1b12d212b425c815f18ee2a248da8f5714a531fe0c183b1036a01f441c8d8b0b0a01ac03a84ed022631fc78d8969097a12b425c8d6704a6338c67794d102be20fc4e08c7718c22a241bf91b51b09338e5ef8a2f14a610ac8da8ce328b931fe276811318fd359e71c8a04907316140da84ed022620e478d873118ff210c0af89c1140231841288c7f01760e1263fc3b100d601d450389ef13b6210c398807d0306054427681131c02094463f82070c9a17140dd8e8f0856386c5674c7f87da124c0dd83850af652fc5234839830613b40898ad512cd16161d881b500d601f403a818309da044c602815f1386270463b8bd3157a28046308ce71512536c41c825104a607d45ef8a1b1ace161463f4d67908618a41c3857d08560afa63fc1830226057c63b8a89180a13b4a648183180a0ec40da806b00ea044c0a8815f13822804276807d13862f4c55e8c771512536c41c825103ea281c4e882531cd6089463f864903724f6c709934d24d2148c6018d670a1931fe0c181510762044c0af89c317a608944e08a0109da09440fa94db157a01ac03e807520aa37140c485fb0be61f7c9d6483982a21cbc39894c90b0a08840fa8dc5131a17ec2f98ab927d516166c580a509760a164b48c02836b060c0a883b109da044c1428c0502c2270c4e08bd31402536c0da83ed07d607dc92b872f0d6a3f9c2558d8a847f1bac0bf821c836b044c2768285030605441d8816113822804a6d89c518c2270c55e8c0523723ecc0da90a30e5e08fc12581af18fe294a11fc72f0e22054427681f5047e52f4529913525aa15146e282b7133e0e1c2c2883917cd4b560a894c70bf544d60a886cf0dde25a43af50a384a2094c0fa81af036252f452941b583060a146028fb32372044c2768151076205844e08a0129b631dc5448c6113862af45e992d52146094412981f5037206d421594bd181e0e1c1bf8a2f107220fc1928be7226a206ca4485faa147054496a84ed29b61cbca6494cb047e10ac110821d06fe40a42fd85f3068e02fc85154cb82a24b5427694db049607d4a6585f70bf6150c6e2809f056e2ad41c388390bb1532e0a881f5297a28bca638dc520520adc112837f068e5172a63c1510be61f7ca6354c982a21bbc4b4850d2812300aa63c5d915661aa453054bd956e2b6437585430bf617cc9f5c7df0bb14b5627694db14a633b45288ab713ba28b496a872f15b21bac2a185fb0be61f7c2ec800503ea4faa96ac4ed29b6094412981f525aa0e1ca2e8839107e17643b793dd8a8a206c2fa52d5808e53227d9c11309da0ec40b089c1140231844218e01070e1ad42158fb2a37313b40c18285180a044c0b08c77151249a48dc8c02a4d3259c22d852aa373060c1428c050226058463b8a8909da44d4662940907b144d655889669f670ec408981611382339c6308a0109da1cc44218e010c520e1c024857d057e15ec89a4ed3850210249324d8b92ce0f647d941ff83fe31fe3558ad883ff07fc35f86c917be151c2f94807830605441d8811302c231dc54489c1140213b427f872324d23b4c295852904a61a9434d86d109120fec2118a54850b0ec43578d8b00024f7441f8839100e060c1d8811309da3c6c0a8816118ee2a244c5896912ce14ac294919b18fe116c2568ced14a21dbc9d18a0f0a8a1f2c447828515a5362e0c1811302c231dc54489c118c2280427692d506fe52f46c58cef062a02ec391872f1806092c8dc89669b174b54a5e811309da060c0b089c118c20dfc9ee8839100e31dc54494c70e463c6c4b38d8b090e14a2a63d4bd022613b40c183b102c22704630837f27ba20e44038c771512280412886af09263c6c6c5c96912ce14ac63f845b1b1552f640381830762044c0b08c7715121abc78d91b512cd4b569ee883f0762044c0b089c1140213b4a63869f297a0afc3948a1b04a6277496a54c78306044c0b089c1140213b4215842104a61c8c6cd8a42a7bb060c0a883b10226058463b8a89138a2aa44e08c4118c228042768cc9070e4f740028cef062a02ec391872f1806092c4b3842b237353b4a1591b8a7bb4f743978729298e092c3548ca0a98f011c60793d7085652f615f8a150d52297a9eec25104a6124c9ee89ed040e50ee3658940a7bb011c2158a1716260afc2a393d78f3a1ea42da51d389261b243f691d3040d201e0c181510762044c0b089c119ce318450084ed0e62210c7008e8f0c52094466483870b9217142bf857d092610ac40353a597be28ba97fcc1125bb004ca5652378dde207448b4fb98dde4e9263ec0711a2d153e260835287630ec4089815f18ee2a240c18c0518fa1cc42a7868b1806290c05289688a9f31f408984ed0762)) (q (ReplayFast.packedGroup 6 0x22045a28b4313162c040af905b0d3a481c3539402aa132054359872329ee54245828b4520b61a745d8933d10fa1a9c36887990f8a3382a84c4df0302262c51e8a8d02be466c2948039020e12a425a94ad14a20054516834d064e1f9c3f5933d29862502a83cb610c8a166472994f4aa0b045441895039b9e42c270dc4ff1c35540635d86c9043953fe49d88af11621642a7ec10d00ce056aa7dc3bf24f6003c0618362a9a70a341488ec529a553e60af816300e2481aa7bc6b3036953d60a0863128e6003aa79c7d100fa4b52a78c34d069e100414454ed898e2c9440986e7289e394434e86a7013e53640af920704860054a75c22129c32fe41a954d99026270c6e48c3f16864eb444054d59df631dc6e48aff1686513c34e86a715b2518440587ff210a52fc5f345df9e1a17642a885dea9a7183c68354d18dc21b54828487590ea1ee44a194cf8ede53364598ceca9970c9c518876ea9931d6c35386d5013d4f6e6e48b43267a220440793daa14f002400680fa9ca31b9c3ad4e2383ea175a0dace23036a394424049d393a6063a728ce23036a394477d8dc91686429ca6490b110fa205457a54c9914e20d4a63c7410ec9429e7118113036a394423b84ff1df6270463b8dc914022bfc5a1869d0d4e414438b944f0eb6258436786d5214d4146828809f15b2518440790851ab652fe3dc887ea8c32204a30887ca97b204c858888128c31f14842544f8da64f029d6c4c70dce234448c4e519ff6229c1e584770a6e32ac1468e47061d388e7118477077e14dc23b83bf1ca23b12711c477275a38046a3832b077e388c76245938fa22a8c5ef85470b6a1a7c2c953ff89fe259a9d6d3ad09fe362a9f5cbd304494eb61df84770a6e0efc23b8ec5275a204c79c896d1c8e39429edcc771b922bfc5a1905b10fe1b54370869d105633829d6cec5077e11dc72892f180ca05943e892d5a8ce058a934c3bf0a6d489637d92f0a3a7045481f8cdca37320945f35135877244d28a2c3b90df603dc89ac2351fb63b1429b899909420d8a851c8131101421e4538f999f321d9a82ac007153a19ec2c84fe780e605727d9c3bf08ee07c4a304f67a28a396c87f831e9eaf0c7c72dc5950b7d386e4b3897e9c030ee429b4ddb9b922d0c84a4dc592ce20c443e4cef9fca390a664c6f70ca531fe6e5887c88af2bb432943eb83aa0fac40a8cc902be399c0b18f65020e04345ef898d19de2cec5a18bd3157a2c0422b8c7f1acf01fc0328d670bf615042de90870b32074418f8179098e08926b3c6cf0dde1d8439d8f19063e065c7b344578a1a115c82d4cef91024cf49a087bd17cd33266e48b4319071f4c4404c7f8e463632403c5f50bee197c2ac43eb902a137c0ffc7d3190630020eac18103aa3f4c4b4896708ca12f440e84df0a46366c56a8a85150601cc03481071cd630fc6208b13069e0d4c51581ff24660c9c45987e711b624f20ffc81d11be0c6448b89130d9e1b5c70587610e2224fa0eac18110b207fc26f81d50e460fac2548ad50a5236ac083810d151601cc9ff44578dba4d4a1f5c4df100e075663f8e6b07d6075413c881b08ae0d4a1f5cc7f17a6137c1f584a918022a2463b815f1cce3d949038f1b13a212bc0fb86eb031e086a0eace6b03a931fe26f8a8518011d563e7854504f2206c56985fb0eaa0d4a56bc07f244926460c0929512ff0f1c66248398562266a0eac18110b207fc26f81d5100f30043918a8315122a2c5008c771602057c733875b020e481c36e86e50da227bc103944e83ab060442c81ff09be2b5c0ea818110b207fc26f8f1b156201a4039818110b2041c4bd8a91282a12ec61f8abd0dde20742fd89190b0b198c2ac43b19b0a148c2258a5283ab0ec403f84ff0e4627dc26f81d51b361a9434d86d1096a112c52a43b1830221640ff84df00fe060442c81ff02c631dc54483b1020e043478d84bb1b0a148c22583ef24664f84515834b10120c9a1d8c07f030221640ff8163138228041d88caf08af12ec78d43b1957a2f4c22b844b14a625fc78d41ff878e2faa0c0c11309da060c1d881b500fe058440389c118c220e40c08cef132207fc2c28d64932316146b141ff83060ec40da807f100e33bc08984ed107206040ff83150b0a33220ffc1ff0e22060c1d881b500fe201c08984ed10721d920ffc183076206d403f880719de07fc2c2c823283507fe2768113076206d403f818302a205844e08a0104a609442c28807107206044e28c6113862af45e98cc9070e0c5c15682af246626449ee8e6917ce07fc4bf8c7e93232af45e986c923a617644bf8ab314a62f9c5898545030a26422c2c18302a2044c27683b1036a01fc403883903021cc42c24cef822613b41d88e5b036931fe08984ed03060ec40da807f100e20e40c0815102c227046738c6114023c6c39888431c02450c74786291c1a0944a688d650b8a15ec10381bb13b227b241cce5b12cd06060c083b1036a01fc0c181510226058463b8a891382318450089c3157a2f4c40384ed10723c6ca6d897f145e33bc63f800519660ab4671945d07d6121c2498fe699df3c6c276872f04a6495c0dc8d6698ff13b40a88f1b12fe28bca6d8c7f19c633bc0fb8d6794a6359c6538d8588ae148a6b3c4b728aa1432677c24b037637044eb94d9000d338e1f682ab28b931fe27681f51bb6) (ReplayFast.packedGroup 6 0xb762fd85f70cca006c16e85290a5a13441ff8ced248a118c4fa83531cd62cec43e88810fca1df43cc876e85bb2a145438a8917a639ac5118b3f095e0d4c1a7888113ea1fb416e82e90f7a0b9c6514a0387d2135c2948a8515062a245e98e6b157a280459f822106a617ec2fb887d03ea006433286170c36345c6488c9493eb006c203878b22b11a2615a8eec87631b941d8436f824a1c84372836f09ce136c27093bd102a20d4a9b8ce70c4e1714a9c83b18cba08944fd8ac10cb217ea1b7ca030dca1c840928f9f03f207dc1b783b121ce1b941b7953b0e4204947cf81f503ee36141569233055e1a240fc944d10360d4c7358a852a690dbe6c282ad055e54ec3728721024a3e7c0fa81f70c92197411289f513f6339c51c953119160dbc40d86290d4a34926c2d53b0d1213fc3728721024a3e7c0fc81f72976471432e822513ea27ec5e98c6114722a141c38d8510822944645881b1ab554ee34484ff0dca1c840928f9f03f207dc155952529762a145418bd314020894129865d23891a263728721024a3e7c0fa81f903ee205441a868905560e1c5208a4717a62af44ce82250bf6094c33283b08d1320d440a81252a6e28046308ce704a6450c1c395310c5248cc1578689257a1f543e48d24aa73049439084e709b64ef440a88352a6e339c31386290cf6193c6768275257a1f243de8d74aa6f28cc59c8c8b0f7a35c2501c1250e42094c5018a05140239ac59f8a45150654d440a88351ae20d4c16e8386aa6b436427f51c5824a1b9411e83b1070e210441a84ff289a09e440d91c506a551366ad944c87631b945208c6117a639ac54182250cfe075c3278ad913aa0ec470993bd102a0d4aa99c6d10b8a17daa5dc3172a6252ec1bf55318b8e20ec313552f86e60dc4313552b855a0e0aa92c44b2a37135429151e3844a08841048c5913da062453051c5947639ac4fe8b01150a14a48e2852c9f83414c5284ed38656038c60f4ba99f820eb22b7c07d00fe01948f1856f08ee21ba456c3fd1da515be8f1807d00ca15bc437d5212a2e194c69d81ef03360704109821107ed169e336870e8adf478c437897500fa01fc23783f7041a15bc0a885a70ec250e4336870f12d115be03e91e300fe11bc1fb820d094a1274224856f03e621bc4ba80650fa2546ca958ba91aba256c6f6895f115a05e425f852d150a2a1c5448bd312a22cfc10f88d712122202a8dc07d00fe478c23783f7094a1274224856f10de25d40358075020a04241378bdf2a3620cc1be90851aba14ac4af8a8910162cfca3051e38ade25d403e807f23c6549422484770fa254bc5d4810504da13348d9852b106654725d4c07d00fe2ea423b552580fa0194a928d3aaa5f07b413491b3020a54ae4198deaa3c725d403e806523c654ac0e182692a5b4c244db552ba3c625d4a0b5529958a2b045468b7f0a4a113c8b751e390de54a42d34b2392ce11dc7778b228b4f05442b7897500fa01ac03a80651bda34ec1ad87612872070c0df84490d9e25a4a088ba9150a041408491e3157a191c4c685c30b4e17dc3cb93a2aa5325d403e807f2a4a11dc0f181ed04d250e4266810525f625a2a93cc1b0ec15496032807d2a2e5494329486f80fa019443795170ca634eca92c66d1a613cde79b815eaa471ebc2d35521aa2e1dee3bd8652a32312dc8c8551d988e21faa8bc1c303dd21be4ba807f00fa0194224846f08ee0fdca8b81050c7a26dc5d48ded02f2064c69894390d9e547425f8c1b12be1a643d6886eaa3b14b49f58a84975311244ba81c31a62505c60d84bf1751545e4ba807d22be078c2b7807d00fe11dc411897500ca37b40e1951b04da142ca8f951d2a2d547e6648232aa3b11dc0e18449097e35b45428e6b1a6250e468e895704322144441870d04e60a4440e8352aa3711244ba81f3041a545c25f852d150a2f4c69895198d9e0882a8bc449268a257c4b484dd0fa2545643f9513988e14aa2b7c97500fa01fc03281492a2615cc8b0918504de09b40e081bf07ee2154250800f0ca6066c69d844908ee545441188590c1e1f442b7887f168a2a346b68c1b113e19d2a8acd1b05f60ed2a89c07d00fe019423a81ef00fa070c03f847500ca54465938d3aaa1b34ec0f78199230145862b9826f04da07048b0550b889e479a171c15f02c600e41715509832a065c2b994f7a2fe26d243acb0515fe262c59f933d28f2543c43a8be6a8f320aca5f53939412262c08681610076094a43ac6b310ea057c0b181b50072041c9b0c07317bd21d6391818109be54249b08afb160a2bfc57c8e6b13162a3459f8c4102be466c294933d020e12a425a8a5119da28b49038327002a0d34407887528f14d86a8484df0d661c8c82d869d0d4e542ca7b815f167e00e499e950d0a562a0c5008c4126c22b649c9894310562f9ca87c80f28914e4e99e88cb1b46203c4405361a67a1a9c39186bd0d7e250449f882b119622cc440936127255436a7b8b3f267a137c22788d5119e220443f880f10562f9c4ee8ad903761af435f893f1f46093aa7bc4df171a53daa85c4df138231dc62094f79512466c294852b095212d446794f714a5542626f872302c6366c6fe89c118ee113c22d84a918822bfc529905b0d3a1a9c46794f795b21af449f5403902a500c96a87d329ee137c46a8d9aa8072054a8487d300e6)))) (q (q (q (ReplayFast.packedGroup 6 0x418c0438063221606ac0e286531a3a3f3432a87610e2218cc3028671130214d485e8a83151228046208b3f049e493c43c8a1d03f2200c6d1469b827225d479487dd19b118de1eb90448adb264c7a789931fee03bc01388650f5e21843cb8823079a1a6c794918b02de4fc40828637002215b407786fb20ba181a8c5c0270f5e264c07783cd0d3605a461a86411e321bcc6244f29827225d4666864118691a6e013886510c2264c7fb84dd01de1ebc411815110fe2d1459c8a8d1882436409c8ccd186a1904388894102a2009c43288611fee436409c87af01de333461a86410e2213743b888230c7a4a0434d86cf23b23ca27fbc3d11e9d349e0a88bab18d9312630586330ec1301e40984bd189221e231cc4c703ee0c4c92a4045809601141c3456d8ada1be4305456d89da05441c984bf150a2a0c5448bd31402318459f887928fe202c3b78c070c1607d4a8c439389ba3092093c3d102e5009e013856d1fee349c8c5863d02a204e44118d4902de41d406e80ef024e06fc25d87d108ce54742964127897600dc09c882324be1c4431c874d00c60aa41c98e6f09ba2a0c5458c6116020e041c39443062a26fc093518b804e15b47fb813912ea05bc06e925f004e15b409c816f20ea25d40e590e59a3a1d82693c56d0272009c0a88d4902de0f1483a86b112ea3ae47e6886b0a664854693456d8c7a1abc2b64575870e0e14157918a8adb009c2ba955d21ca18f40a887d1104651c40bb93f102de0f441e281050c6e182c3678d1d0df219dc2638813149215b2a38c0270aea5574872863d02a21f4441180e920ea03bc831803702ea51c41e2887916762ce47358c3f18823ae443584ed1b3a1f647e6896d098e0d4c88291070bab09dc2ea50e587ae05dc83a907701dd15d6358802721ca1be4aad955d2aaa208c31e815101de15d49e4c4bb09be14a45448b3f21cd15d6aae80ef0976555426f81510a522a2459f8a8318822a147358bd301d2439437c88230c7a555c4358773279215d432a8a1d0ec21c444a090fd2abf07e435e8220aaaf41d407490630c7a0f0488a50e5aaba5554411815121ca03bc40992ada9660292872d55509be009c411863d02a212fcaab90e50faa02945418a8918c22cfc43c947f101654d45428bd302a2009c411886b17921b3c68e8677277a0e1c1578d5b25594396013815117de0f3443581710fea43948315557aaaa208c31e8151102602945448b3f0fa221e2aaac63d02a21f44aae955502a2219c01388232aae554caac555d804e03b437d955b82de18dc305555989b63092aabc151102603bc9f8856d02dd55564af8b9aaaa30b044c7876ea8e3054440991c192da3f32013c0271326021a826c2f105e60abc203801928e12bc657887329cdb0f140b94027804e177461a89938d6a18f2013d07500ca208c31e81510c161b3c8268027181230d405986b11a3a1be437d81730cee3f344c984bf0cee1f54411895708ca219c4a4918521b22a145438a8917a6288c59f82f305e21aa443c82ad055e1ffc6fc9014932718f40a887d507a20f144538813098e264c65d8e6d1f9d1ac6357863c804f009c358863c804f413483a860b0d9e0194411863d02a21bcc68e86f90df63c6433b8cd90d2a05cc3b29551004e0f4445383d7078a204c26389930556310a013d07502e6054401380ad07823d3440991c12aa7311c43c55518fa20542826d0752099009e0138608aa8f013c02a8cd8a38312ec29490bd2381324e1e083088c7b324caa895470b3218f431c90750c16115c3044c438fa611a46218878aa9f1fac4745547aa9e418c77f9546aa9f30f47b94f258f7a3c92aa3d55119b23fac78c4e7987a20cbc60f4c93aaa2324caa786430b3241d43054c93aa9e39e4aa995471925554eaa786452aa3176c2ee904717ed553e8318c3d01d215842de863b0c623f5273cc0e920ea18048318e78aa9b20a44178d20a0df0de48378a1ca4cf0c540fa9266aa9709dca708f9aa7cf07e49f3554983f21b5411055478aba17f432985950c8547ce8f9860888af15742fe8456912f4aa49af81f711d22dbc5308897162955162638bd3187e24648828917245e224c5f38d5b1a7e2dc40c788e9092e087aaa1c7d310f22cec5a28c3f134255069178e68aa7f3fa43215535877604ec0b8456d90b618dc2b68608a78b20541dd80eb278a05c2212c7bb17cd0fee39184df106221f45a28b3916862a346208b010a5214ac67e894120b60fec212867d0d7a122ca9a553d878254ee6048170aa730f340b855358cae2952a03c3cd02ed47668ec852b280e12aca9a55378d960882a5dc87d10fe51143ff94baaa6b112c67654bb8f7a1dba34dd2810cae1af434d864ea89b047c156906899bf337c6c653bd820a05ba940c7d520c147163f683150bad4566409881101de0d8a61dc87d18763942873c7d510fd3cc609286269b0b0d4c79885fa96b3065c0ca91b31369280e15582af16b11dfe44e8ad916991df625e86e325010b7616e822513f62f4c5608a39167e2a142fd85f706a60d3c43e88810a5214b43c587ed07fa12343cc84d71a410b7616e83ed09ae280c2948a8515122f4c7358abd167e08841a9834f0bf617dc43e81f903ea1f9c3c5935505cf176455b908485bb0b745628abd13fe28f459d84af06a60d3c43e8881080e1f9c3bf87991a41) (ReplayFast.packedGroup 6 0x20d48735237898e48daa4cc115244d08e632882389a1b34345db53f7897a4fdaa45c7d329313f2e2748fcaa8e31be49ab446b878a11aa977c07b25dd3fae3578feaa71710cc9c54dd98fa6376299cc83326714a2e08b928aa3db045c8f650db89be436aa2bc4bd1971433e35790ce9cf3036c73c544782925422a0dc4ff28353f666c08fd8a667141c9994d35914e34d2946c867251942861dc90a0a1830f04860544389fe290a9e7c02f279d4fc6252821698a312e462853c984164c044c25373988e499a95fc823106a4a061958d1aa4df0c4460f5267910221fc4088835004d49563889061106620d43a6523d8382082c4c24899855220cc44c521584de346c1d581c11d0d482e411883124153e360928731244e3e34358520b8a1e346a8ecc6e5241547068c2874d04da034c738952319b1462e1dd8f8ea30f31344c251419d0e346a88ac35f05b22472879c4dd193941de1dd8f8f1beb37d40ba505d89be414e4189514a08b544c44050138ca207140d48dec986f2364252849f186e2502808c801209d403e26d852a9f0323a4794cd5b16e12c763ff8b1d10f93ae63de882d10fd377626d812504a5338e1ea817697f320c43ea8b93902221da595c19903d1268e9bf81ee932752cc294489b8a6e377477746878f4a1a1c6704899904620c47c08dac8f8f1c8c358c8332916493a355cf1317f212ba16ec8150dca12ec16e463d80da047c0d682ad133518ceaa583790ab118c6260845182fa0892218c4e708a206bc218454f84ea153a02fcced14a2193ca8085cd24dd009e358805f0df6009c83180ed21e63422013c05f0df603b4013816f0c6218cc3238d0900aa008c007463180be03b415bc6fb230e3c6202fc02700be0adc4c9816f0c6230d22eac3bb1ad10ade44d8b2b097e054402f863d056e1f54082813920c604ec3e3955900222a145418a8917a639ac61f8a0118c22cfc62e8eb9106620bc355864d134622642ea9372913307dc0fa898d17be1dbc40583791131268e03782ad036e160c4d1489996e628bc4748ce31226226452946ab82a204ec15b863d0faa017c44d8b2b097e041409c90630f8e55645428bd3150631845448b3f1d7220bc4198c5d140230fc35586db0dda525c5788b7317ce495c474889790162e4a355c15102760adc31e87d500be226c59584bf020a04e483187c72ab22a145e98a8318c22a2459f8eb9105e20cc62e8a87144630fc0088f2903ea1aac409880b210a511c0378bde8d5707e425f8919122e4f9c35588969e532cac09c889b027655645428bd3097e088275cc15118ba004443c838710160abc702900f17ce07d433b94970441317641487ff10f12cae44d805f0c7a054415b8eb9020a04e4831812f0276004459584c710261ad47e69457114e13b4aa186cf18b92cae83183d116553ae631e805f004e05bc80985dd0d6a30d262ecc5d0c15226e37c805f0c7a182c2ee86b518b918e644e828b14262d3a2eac68504a1017e2ea802720ea03a483180dd00be03bc25d82b702a200dc31e87d508ca14b45428a83150e2f4c7358a011882288c35483790c72219426f869f279220cc415882517ce1dbc4ee8ad9131e1ca40fc955f049e24fc21781bb2446020417848658e82168a31cc5d5004e03a483186390e8248f231cd08f02a1175601380e920c6037483a8eb900be18e48e083c509da054441982b701de41d401b84c7102632ec59d8b391cd630fc6209107236e0d4c8828d9d0ba918e683a80e920c6445431e42b7856e0f5c31c889b0c6e41dc83a4639856e03b431b42b78d620adc3a092c9056e1d043198c5f0fba226c31c8864913703bc1e6904490cb009c09c805f20ea05ba3eec13b078205d231cc2b70e8218cc62f85a302a21f746128a8314022a1431c8813097618f4414882f10ca041483180110d6a226a624c88f245e2f8e48986bd11d1226e61f91050d3e1d8436789172a8a4f9c361825090cb1d04013923d02dd1f7615b87410c66317c01387c702de05d483a83c109b6017a3e3c13909b604ea31cc1510e82168c40984bb0c7a1f440138879180e2cec5a284cd187e2a34296844908ce1d842d186cf1a3a245c0f788d90d2e256a2d1c95f0df21d7a15bc02702a20adc074907501ba03bc076906320ee12ec1e0883309ba017c85e8a8515062a245e98e6b18822cfc2d186470e223c644a086550f8d168e15b80ed01de054483a90770782009c06e80e920c6017c85e8a89167e2a0c6208a851cd62f4c26e88330976168c32986550c721c444a087c7aabe1ec650e90fc8c730adc83a85a321c9017e73f897500be497a15bc63902de0adc09c4639a08a009c0b48c5f0c63177480942b7a08a009c0b793f100220adc31887b0856f041431e85c30c6a1d841e084dd02a220cc1e686cf1a3a1be437d90d10cee2f8c4098a851506301c9338c3f0c723f0c63087c70f76246448b9053084a0e1c6818bdf11360adc52847b1a57e404431f463182de41141e083cd0c7a18c4305815109ba20cc37c87d1180d10963e384248d371ed41844633804e04bc8a040278c7a05443e880268adb03bca9c4027804e21843cb882302a215b435886330d9e347437c86fb0cee204c2638879167630fc91780b08c6718cc3588c488c67009c43288610f5e264c358869b09da15b43d8882302a203a483a80dd01da)) (q (ReplayFast.packedGroup 6 0xf2c1e9840309ee129c1ab832f123e14d476c932d045e064c00781bf130a013c821532d880613dc1f9932d26a207b40e186af26614d4692a87d51dee4cc6abd8a56a65b100c27b87d324aa09b41688105001e4cb40af8dc9168621fc440883310222582996cc6d209600c469d4ed988060fcc36782350dce1b943578ef720b1247e20184f7094e0d5c48f86cf2b2e08d248fc4f708060f4c1e587d307724954682826d103b21fc339c1051b9d100e27b848307e607cc10684a5042212843578d41266253ac22484770a6a207433983d30772565c92a891f161a100a682c823106635ba201c40313f631dc59f816302be21fca22806900e604249c644039a8207cc10e822102f2100c6f681ab038606fc10989550ca62e1c00885650caa491401a82731db12c3640892d5110201a40398b3b168a1a9cace491fa65a24848d68cb506ca404c5c3467387e6083410886af29d611dc99886730dce1b94ac681508ce708340f984a504221abc99883f329d611dc40e86732b1a131c4099351044119ce10683f304221abca7593310a6a11dc6a084a503e613dc1e386730ca6070c6f68179043a27ec63b815f1c7604148c2467382a235040f98655161a084c0078ded006e05e43368673043a247c4fd89fd098e204c63b8ac117020d747978e671a0a17ea586c65102a200240cd856505421dc458685a9281d20763e9815107a61b9440e54eb9a82295c77b81ef0ca6066c109481d903a5634a5ec15112d64cb240ec4c7044227ec63b816305d253ac409c81d10260542998c2110d5e083425081f309ee14dc196847726621f4c0a8896512d63ba412f86e5103a131c38f94eb05d227da998c4f7041a1284196853708ee07cc998959b2b3e131c11089fb17a631dc59f8afb02c6057c3ad806900e60414353869d0e2209bc0df92150212484c5ef809f297a1c544b2559fa00625ac8fe88331d02418443f80730e2a1c6c59d8bd3043a088432e84c115a1566e37386e10daa400c4b591fd10663a0443f8073168a262c0af921328154cc627b853708ee1284252820d26621b3c37386e506c60d7c49180f505b14cc6106821109424cc4774c15106c63ba41af533189ee14dc34e86a7065a11dc998897123fa20cc740906110fe01cc38a959b16894cc627b820d065a14dc23b81f312c24cc440892d5110201a40398b3b168a56765e98abd13164f642fb80b902bd4cc627b83f3041a128435782111a8214dc23b836306be03d45c38213054a42e46f6855f161a19b4998805b241609bc3889060ab37262caccc09f2426057aacbc6cf0dce2482acac6af1a81564e6a38d4104265646055804f04dd562e010958aab1f2c94ac6c3e30345562e01283649def194477b55899a3a1bcc77bc1c31ded561e41987d310fe2cf44a88b451342262c59d8abd1332120c224811702ba3594034807300fe4a7c40885f70bf617244c68bdf15c6294c32c86b7112622c446b55858dea1d7aabbc9252aee14eaac1d58312da068c1f1853eab0720c4409958190fa55fe6fd8b448d13259cabf89672276054403281ed130a3c743a281050caa025c3b38f1f0d9e306c336881d098e35ec224847702ba270c4e089c51cd62af461f8c6114460d3c2fb8e73017e1a246a0813d108655ac7b446898bf61f5c34f8c0f0d120bc2abfc1e50a754e969d28326aafb0f2c29b557987ee08446a3886ea83306fc8f05387803a2c8e2ec8289141a2aca16bc47703de06fc0e08d3b2a2e2c8c4ba8d31282e19b49e791e506160c3c2cb82d7077d2c8eabe929108ee07bc0e0957d2afe34ec44d81bf2a2e55e41cb875f12ce229c41890b116762f4c7358abd187e194c40e81790caa06740cb819b07ee131c377800f10aa088c73985fb06ba5064a094397903a06fc78e874504b6098c0ce81970ce2066c59184c701fe1bbc007883110fa2cec7358abd072e4e1c2fb557f92da1d7c132853aaaf355f43b3889b103a259c453883121622cec5a28e6b157a262cabc8015003a05742fd81170dde3ecaabec4771a76545cabdc66d0ca5226e23b83cb113555e623b951710260d4c263877aa1771f4c85d4add8d6e31bc56e557791463bbaabac1a3102a20cc6345573918230e29e3c1ed04de032c10a45df895e08942ef89c31cd60d4c2a782772489177e74c8225095e058c0af8e6700fe01a492293c72466153c54d8d851476156456187690ed6177c2fb5491895e088411281f9292155c61198e4327e155be1a285faaadb070c0df8e351c4e3f7aab5c2af0f820bc2ab4c6cf1f09559e40485c70bed55962bf806f1335367e6cf95638e5a55863938ad8aabb0f547b0555b8e261d6a686cd0d079d555e62b83f6aaab484c04f554599923c743af5543908633f2a9cc20d032e37b411781bf1d65546665b83f690db2edc74983090656360a081c39d058a307c2288eb281ff03fc005810286d30da43ba886ca43312fc90c4a498fa62922755c76d1d551d565628754a59b002496651c1827e47022efc1150bbd486e395921aa04f00948134e339c660fda9c2c47327093e164b08f848e171c2c4d24b69809e2da281dc6db2075451e1e79146a027002480954f580b653d26e2cdc5114d4fb61dd93eca82350444b3501d8e964072a89c357237d4c0e0069302a06b1f1481a5021a042259a854c6692151482e41a920aaa13) (ReplayFast.packedGroup 6 0x45ce40987970eea23cc2538311069a4fa413b8559152231bc2e58a68929b053c20184f7033e083c6cb86871fca08cc3298669129a03f40108e62a2e30f1c8b8494d89ee100c0cf814f07ea083c3438d971796003406180c7130a129c4a2894d0a761d3c74481e505aa1ed471548fb818e129a343cd9703861d2447d8985046648a45bd8fd8841f053c0cf840309ee120c8fe871124aa50948b9896b078e14ec8bd92a9032e064c0f3917f24a208d43678e350cee39843468843041e270c4e08abd19ce3104ab386290c4e171435786a715b22dcc2de88e70aee24ec3bc8686841f05747f3806900fe16f42a085770ef21e3c48e88d926422aec10785f2a643210c6738c412a6218a449d88af1a494aa695491fca4ab13dc201819f029e47f40d19255255308bc1198e3503861d249148984a4ab45ec40a91fd0e22065c8bf883510fa2cec5a28b39157a262c673815d0c52189c01f9251046a1b3c71a85fb0cee005c1075251a4524dfc4c251fd84da07b40e18e35046608d40c980c301f945ee082811704da46148bf8e3505b3065c119414f833e100c27b86e5029e205416c81a322a238ec0af810504da1c44aba874ca2a3270c63b8dc9157a2bfc5a185f70eb65184360913f8d3a1a9c56c4fb191b248da16cc19f029e100c27b82d929b2057c082826d0e222fc471d874d1066337a5f8c4770dbf13dc934414f8dca13dc5f886df029d3ba60a488591fdd053e201917309ee0f1c00580090d5e503c71d814f18ee09b457f933497e31b940cf840309ee120c774917312d60f641e3853b08923ec45f8881b101244fc0829251136d44fe372826d130a1c440d581bf0eb627dc0078b0515fa01a403980b314523f2c4c68e0524661dbc3e082ec9f633ba447694bc97e313dc774917307b2067c07f86e50806120c7d8815f020a2fc425194bc9f631b944e18c7717a639ac55e8aff0a9e17ec2fb875b0e221b0434e86a704da298481489b713da08742e482089dd313dc36fc6df08ee0f6429b4bf184da261438881bf0eb6003c57d80d7157a3ec25a9c813098e270c4e28bd31cd630fc4a88225069e0d4c9d692ed220a39cc456801919d11b7e0cf840309ee0b6637282d90762057c1978105147609b4580871126421d321d8c813098e270c63b8bd31cd630fc57f822504420d4c48c875b0d8a09dc34e92a885b3204c26386e505b23c441a98277065e270c5e98c3f044a39cc674432f898e204c1a9827904ee0d3c372816302be01a403f8105016e09b44c6871115361b7c1d8855917e10b663728a3b147237244fe8b7f1cce08947398919081633a20cfc40309ee0b6429b832d08ee067c0a8896b273a1b8c5a98ee9065e0d8c19486af24ba097a197d0a7065d3ba60058ee906521abc92e940e865f0fcc007832f094e0d7c1528e378ee623ca5a9c403033e054427b82d9065a25ac29b8e371b2e3acc0df898500b604148bd80370e221b8c9ce8477227e1f5c3e687c104be023c42191511fce2d4a8a8c9c119ce18a4a98869d1a4944fe27b82d90a6e100c71b8711065a067c4b58151273a11dc22484831d6600dc0df917b130a04146c0805b028a210c89f89c1138a318467389511aca18a4313869d0b8a1abc3538db11b7e235a89fc84302a21b8c7f3815d00fe2d4e0a8869d0d4e16f42a087070be6189c40ecce715751c1e2e285c917b9083e2e285c91d9d067e27b82d9065a14dc23b84030fa6067c4b88e61041e38dc4a2874d094e194c19481171a2a2d144c5815d00ca54e2107c4f705b214dc196819f12e211dc3e984030dce1c1c13684f705b214dc201832d08ee1f4c0cf89710dce1c1c0f681e505a2041448f8b870d5e083c40e491f902213ba383c94524aa4542107c82309ee14dc23b83f505a22d4c41a813d06520eb400782d50f6a3dca0cfc4f705b214dc23b87d3065a100c80191fd106621fc5a2898b033e083c998826c841f1f4cacd9254833f100c27b83f50e0e26140e181bf1c6a067c107800e8e0f13dc16c8537080638dc38884770fa647f4801883310fe2ce46208ce7168a26844c58483020a1c1c2538311065e0e0c156891f046a08bc71a8193001e1abc89f491f820a3acc07b815d028a3f9c03f86290c4e54c42e285c91626001c5b78a9d11ce53fa383c10509ee0b6429b84770fa647f4801883310fe2d144c584a306c63acc6c0815d00b601fc2df42d9880613dc1e983cb0772247c16c826d0e0e23b441987d310394cc6082815e9db334dc6e590e68e0f100c48f84f705b207b4168870704da04141e984a307720f2c76c8835136e4cc4a0c87d528ce34daa0cc1c30ca626dc04d93518aca1702998c811170e0d9401286af16a53b6620184f705b209b408283d31db20f2a991c7d310fd1c1e67a8eb3045e1c1c9914cf583863f84a0c42d987960f4c3e982d899bf204466f42d987a60ee492a8cf500164cc448f84a307960fd41f986cf041e1abc37386e501c60d949a882d90a6a2492107ceb3041d4d4677b86e501c6416267ac3b907960f4c67a86cf0fa6495267ad33119ea3acc9914cf587960f4c3e9933109ee100c67a81c307720f4c35792550dce1b948eccb8720b133d6007871107722614082814f22fe066c6f68065209600848ec8cf4a6630ee41e583d3080613dc0df8985020a0514996c8351db31f4c6f5491f8772))) (q (q (ReplayFast.packedGroup 6 0x2ce46208ce7168a28a459d8c3f1cd62f4c00886e7062245640a780e7183e09cc17982ed055a0aac277945513661abc04144ef9232245c449888f0fd63db20a7c835098e053a1c7c83507a242c42638b3b16722f4c7358c3f19ce31040a7419f88d603841c783d707a21f4c263881324ce2cec7358be90dce13dc070838f07a2204c263846b07ae1f4c9338b3b187e245c46c8919112644149178b45145239ac5e98b3d07e6129c694819f0d5e53aa0cfc0e109ee34a461a84a707a211ac1eb87d30906112429a834f220e2ddc0f983171eda0bb413b819f044600ec0bc92451f9637b412d8954871f1b9c23584f701c2120c29b832d089211dc4b887d324ce2cec5a28bd31cd62af461f8a29071e45642c484c7245e441c2778919122e44145bb8317112623640328f6d094e05c417681f30446067c709803700de273483a8f9516ce54cc47445898b120d8c37380ef1eb617ec2fb8037037e48ac137874d0ca61a74a99865515b21c1ca2a80171f9d16263738919122e224c46c84a71a5207cc61a936f02e209bc077874d044654cc2fd869d205113be263834e871f0c442508985071e06fc0b88f5b098e204c1a7446b89ee038409b83c508d614dc196847712e21f4c27783110652131c4099381069d13be27b83f51fde0eac4a38e87080706fc137414f90261b9c48c8893029e1c4c6748224829f204c3738919112648bc48b91070c4e18a43f486c71f9233a4107814e871f024c0f29186841f204c1a791051ce6210c87e84e906e236c47dc85870c51067e1a9854f044609dc64a414f91d22dcc6608209044503860cf80e1071e083c0a781510806068c08b932c8807204c3e994d911024a3c5a1869d1602430a070c38f041e053c0a8819f080613dc07082d912e233d44c281510a763d2c1f1814316f6394c11742d99cc23f8416c865281c313dc67a8985020a07b438881510906068cac68705106a14dc8018233046a1f4c224909501c2394c8ba8b3b168a2ce401b8e6b131626846738c4102ba3594314862700fe13bc25388d9127653fc4578a9d149a001c13a83150ba60d344078a6a89df128c2c4438f829e100c27b8477071e33d44c284ef0e0a3f6411a458986761dcc8ad44ef871e100c23b814f19ea13dc4c281ed03de11dc29d8d47019a129c4a68944871f11dc107814f02a2067c1f984ef164a3b241c744ef833e11dc107814f02a2068c6a58e3b12c231dc6e4871f0d3a2bfc5a194d10eb50e3e26388130dce08944fd8c7714722cfc71d815f069e21f41df81050622482a107c19f029e054420184f707e6083c1c784770dbe13bc6a589611066162443f87d102ca172e69d85c1184e15740d44589968a262c0af8163020a0194136917f0d5e4b8a277c4c70dce2c9403284ef16762f4c69e822489df204c43e88330e9a09b408294d902bd0e3e27b8403029e083c0cf815109de09b4388874d22fe0e3c0d18b2500ca01fc971438f829e05440cf84f707c60e3c5a18b010eb60cb43e9959a89df067c27b8403029e083c0a881050292057c1f18dc916860e3ca6c9002871f053c0a882d190664c8a107ccf503da26143a4917f0c6a05144db8fe10ad6394c303414f833e100c27b8483029e083c2e5826d03da0b440d5838f029238544db8011032608bc1198d81005a13bc2c484490d0e3d2c47d881f12ca23c42ff48fb820a204c3e98881168a262c0ae88f180fe1702343c20f09ee067c0a784030b9609b41c78149136e064c11982d103da38542778589089214d40a483e3136e06ac3438bf512aa34b44788bc50f662eca343c3e3103e004424186870bfd207e3eb940e8d0f0f8c95445ff96d64c847e145898a6e14ec1f191ff12c913be23b91ca871f100c27b85cb03da070c136814f033e13bc23b8537077e48a41c744ef880613dc2e582d103da09b40a7819f09de064c0f1800f0a6e14ec7ec813d07c625948ff823489df053c201822f033e13dc2e5826d018603f4016801105a217fc6c081ed038606ac082820f0dc6204c7ec844909de45c469c868702ba270c4e089c5157a288c2fd85f70d3a3b8c6ba8707056a16244cd46878e3e1b8c40980691dd913be3e984ee8b97083c0a7819f080613dc24187111b2e1a1c7f282330ca6195433485cb103e2f2c47d8bf108ed23ee29d8981128a23ea5f8c1170dc6204c5f8806500d201cc776c07f0b7a15e4776869d0e0d3bb62fb881d903a188a5f8c1170dc6204c0ae89c3138a39ac55e8a231e2254cc34e864f19da114cab58eec903f067c27b8403029e083c3438fe504662fc4357881f1e952fc627b819f029e083c37187110806365c3438fe50b961d344a68bf10a6a0f8c8bd80fd255227da7e1c2f11f0e4bf4179810904f205747b689c30b9e3f0a990ca21144e39ac6e48f1102ba484c5284b6b855622cc2748b6b1f9d4aa603f940ea4ab4d6448c5251952e3db46ad8559115e20fc2fd8ac30f5545ee06384a711e61fc46615173957a30fc2fd8911111e1562898cf6d05e12fc68988d3a929b11dc29b853b12e20f622e5c19f0e222534107874d27be13dc2018149130a06fc0a783f50d0e194c32a86e31026120c5f887d311022cec59c869d0d5e39ac55e8c411e2217ec2fb917305aa172c18884a7076a30bc47945cb869a4fa413b85591522326463788b30b961b1c49d882b14d1) (ReplayFast.packedGroup 6 0x128443782130ca6485408b815d00fe1594906419ba12a2ce46738b4513162cec55e88310e223c743ae819b02ba162403f854125c21bbc40885fa8337195484a8b3d16762af43e981170222042c999800f0022066c5038bdf1a762b8450d84490f5a223433a85650ad61a7c37788111a9d1eb64a8947b11ae01fc9574749846e00c44b3820f033e053c27b83f304de26143888f1d12ea1d740f98211094221bc6f6847702f2066c3389095001e2cec5a28b3917a6262c6738749098e086a3a4c83106c6429c2c4811723da42343f986048b1318a40ae8579261908de0188967041e067c27b8065046e09bc4c28975042212846a08d470a6e1f5c84a8449168a262c51482f105520eac277c11702b908de27b81e50a6d083e0cf814f006213dc24182370e8a25d42c4820f12ce1d247c881751fda054c0598211014230243778811098e26143eb9021266613bc0d592bd167a048c7e592328e9300c411b89750e8a083c4b388310b123c7432a819f029e120c1eb83d10a6a0f143e984c7102621e459d8b45167a2f4c7358c3f145239cc343806501423f3c7c38ced0dbf1a7c3274687898e204c88381ef1a7605bc0d581bf02f241d47e5854f0dde3164111420f89ee0cb411b858900621cfc4ba87450e22053c24183d11026131c1e28cbb16762ce47358c3f19ce31043b386cf1a3a2464917820e8b1300c4989823780621d9427b819f04da0fcc1088c3510de14d47c8419f829e00c4082819f0422128412e82570b1204dc6268139186a08dc77a8ded0ca64f3c23b80290cee0d6c41a85ff0eca25b429a8c1f098e204c2d38a488bff229c3b245a78d9e1d822c4c031033e095c12e821103e604140a784f70b12259c453896d088a17fc3438477098e204c3e985a710f22cec5e98e6b187e153c1a98e73220a09dc3b086cf1a3a088c33b8ad08d0f162427b814f033e084412e8257006217fc29a8967114e11144b684a1020a169c3438ded01ea42e4379876081eb03d40178c1e8d0f09746c09593004a307a2ffcef52b2607ba2d3c81110fa2d144c5815d00ca37b42d387608b13067c018825d0ec9067e082803109ee067c78e874512ea098c11b85890a7611dc2ff8ded00ca05746ed86888bff00c40cf8f1d0b1219b43b345898062067c4ba8f1d04c608dc3a28711029e13dc4b3896d0eba11142c4819b0ce217fc00780c3019e033430384a70dde204474588d911e62cec59c87d9157a30fc62085f7122224ec2e28e0a8bff0414027805b028607bc2de847700fe40fca414589820a37b46bd806508ee11ae81f9094846f04ac6268c35033637b20cfc0310ec2067c27b81ed038600c42358589046e1d922e9c7d3123d08de68e8c1b020a259c45382371022111403294e48b1300c427b81ed038634740cf846b18361b3c0828537065a11dc4b388a70fa62044222887f16762d1455e898b0bf605742a0807f241911ae01881c31a3a306c3678105029e13dc2418137025604e461a846b0a6e0cb423b88a702a6259c277c4c7102220d443e8b3b167239ac61f8ce71882292483789190e56083a235c765046f14d469d419f89ee07b40e1957b00621d820a7c03109ee08340708d5104da070c664951f046a078c7ec40e19e3a1cfc0cb951e806313dc0708031041a04748c381bf2ada389c6cb8cf4823b03947a2403181c213dc01883dd0a6e1abc0508175134a3134014802d241a37b2018c46b09ee03840a7811d07ae0f443e9819f10fe2cec59c86af157a339c050823709de174c2c4826f1bda0414626813900621c7c98e85bc8b1302840df8589184e1b9440a85fb0a8248322e9c6af014234ec0f781bf0b1200c48674589989a003c108826c89df08dc08e80e107ae1f4c235814f033e21fc59c8c4116762af434e86a707a2120c1f9871109de112422f8453119e3bdc5298ced12762b6484086c71796009c40a85f689df0384235814f033e04741eb87d310fe2cec55e83d109de009c37288150bf6150486744ef846e0384235814f033e1abc050811d07ae1f4c43f8b4514522cec55e8e6b0d3a1a9c1e8848309de2f2c32881c3253508de070846b029e067c357811d07ae1f4c27b887f168a28a459d8abd1cd61a7435383d109060fd44b088ed0a76112411b874b0e9a13bc278ccb51f0913be3e986e5102a17dca99854f0bf6172456c8c6f16ee294c5488017055620642ac4237814235bc61c87ad118a1a4c2df419f89ee20cc41a896111da1d34682411d829e11ac27b80e109060fcc80185371066112423b87d310fe2cec5a28b391cd628a44d08ce7023a20cc3e9887f1672310467386a70d5e3e5489e871f033e0ab41b6836b0c52189c67e85c51b7d067e3578f950fa621fc59c8ce7168a268451482f105da00540cf914320d2020c05b84ee833f0dc4a978629007e067a08ec23707060bc41768039002a1abc7ca8083023a13be4bd89ac846f0ab415782ab046e294c55186a70d3a1abc7148ad90b223e5489e85c50c4108de27786af01423e540b882371eb609d4260834a846f06fc809823689df0414626813900221c7c313819f8d4e1a7435787072279053e23584f701c2120c0cf8105189a04e40088835071e14dc196844908ee25c43e99267168a2cf44d08951029e0e141c18427055e13c453b8a79149a2c4444988d70d3a22ea0a7c7d324ce)) (q (ReplayFast.packedGroup 6 0x9bc0698f1d0de635ec338860691e3067c1c78fed07ae1f4c0218027078a20d41e8881310f22d14514886f00ca3f3c7c380a11672310459d8c3f038633d468e84c7220a43948568e730e221a7c88f8a5490df0e3c0f280311332545c68e9521073e05bc0f782630ec10e3e0f2803113320e3c67a81ef0b13024c2c48c34871f0794018839f03360e3a1cfc0dd20ea06fc0988eac871f0e3c0f2839e871f010c3738027033e0f5c1e883c50fa6204c263883510ee2cec5a28c3f1342245c917816f020a3134008838f092239a2343d4371f95079601889991dde0794343886f02e91a1e478803113323bbc0f283f90a02067c2828833099a010c1eb83d121622ce46208687004e1c7c67e8941116222cc35392108d0f20cc8588b3d1672310459d8abd1cd62f4c40986e3033605bc47a85f7103e1a1c70e48f18062266477788f12a2e5442478c501033e1414419804300ca0284604839721ce2cec5a28b3d187e28a47e7886f0a660f4489d8767199234742c0c4c710261bbc2c08fb890df067c1cb8c0900ca14042828833008602848738b4514523f3c59d8c3f167a00c44cc8eef03ca3fb40a993b110223ee437784c70b0336dc45782af0b022b9a0f2c12b186a07920cfc19f006226644b392968e9330240f7419f806226649d0404380622664021819f03361d240f7481f8e2a1b1c4a048198fd2239a3a4c19f008600c40e083f70386066c4cc95108b970704a8683f68b13082c8c3456b8d3a193a27bc1c3038254441fb439f806245da11bcc271fb9067e0188237038607041fb8b270062067c4b581a312c220cc4cc8d3b00ca3a041cbc7d30fa2059211bc19f12d6068c4b08833008600c44cc823703de0b5e032816284c335ec0f78ef5032e0654007865307ee4cdc74842379b922d0c43f86af0fa64f8a0cfc0311332067c29d42139af607bc0bc80651bc1083e372883310fa2cec5a28b43157a262c58085fb02c6057c3ad80170cb21c6caaa419f9dde00c44cc819f032a35ec0e189948043008407e419f9e96067c2808eef0a0a00c44cc820f0ca606744518d3b0836019401282ff04260f4c4198e82842713f428282a30ee638ca107c0431e96067c10785011dde141401889990ca2070c6bd81ef1dea106420a8065124a1b3c384815124b226dc92f8269018a03441b2958f19f5083e7a585011dde067c0218031133209943888d7b03de0e7c20c8065022e49f4492419f8062266429d83d107ae00c44cc85051dde067c0ce88a3083634ec04982a30ee62eb20cfc0311332067c02141e584c22cac626419f9346066e35780a0808725b4018899900863c7437a9576829f059416b404392da5614656403189ee00c40cf804312da4c4c9a2826e808715ac107814f0062120c0cd804312ce14d40f28237077220cc1098117212a2cec5a28b39157a30fc4c589a119ce35940ae806500d201fc0399517072e347497087610e2216221cbc6ef102217dc2e48a0717be2944a2a8f54842700c4021819b046e14d40cf814f09ee0fcc4ba933b04de0844250886f2b16084a11bc1e50336010c29a803112ce15ac107819f029e13dc24183f3098e204c1f1823712ea4cec8c2885529d6408459d8e6b157a30fc1a78e7326aa0a8437785f6854334746984237846e0794107819b0ad600c402189670a6a0fcc43780652b0508de0a784c70336083c409856b0062010c4b381e5212a2cec735834f062230fc29a84f707e6129cac188d900ca01fc91b85ca83cb066c02185350062259c2b5820f033e053c27b83f507e655f41df9579098e204c419933b04da261408b87110eba371459d8b45167239ac61f898b19ce441c1a991b71ce60574314862700ca005401f8d3b072e427a021c56b0336083c0cf814f006213dc241853b089211dc3a4871112ea07944c281f3046e3ffc1e384c70fa620c484a8b3b168a2ce45e9898b1452310402180651bda4a640bc86ef044508de27b819f03ca26140f9820f00621d244ba8f1d0caa1c4429d84770892066c2b5814f0906045c421823702a20f4c37784c705422e0c4c589ff147a26847f382231e22359492242a19026131c3778843022e48dc917891911b6392444984e914a248447dc87c115ae161c8ba9250846f00c43a489750ad6083c27b853b0542053a0f2c20f00621d244ba84f70a7611dc0cd856b033e053c0d581bf03ca078c12d8819046e0f4c150d29908ee1bbcac342379086045c27b8483098e204c94c82a10dde17dcab385c9046e0c441a78a33146e28e46308a231f962dfc1c18fb906ba1e746b5423787e6129c71b8236903300c43a4897509ee14ec23b856b0336053c7ff83c7098e204c84a8b3b1cd630fc1a78311094e3ec494c474980621d922b5c19f006213dc3a288a704de09b42528954833700c469a84f703360cb211bc8130dde08da150cac5157e262c51e8fcb02ba0d4c8838069246508de07f85f70bf6170c2a080d70542003a0cdc4f7231a1d240df81c3035608dc0188967041e067c0a784f709060fcc3e9819b12ea4cec10884a110de084c329921508920044419887f16762d1459e8e6b14523f2c2b584c710260d3c883854f16ee01a47a4456b90661f4c43f8b45145215ac03f93508ad7409c1af419b8e9208dc0188967041e067c0a784f7212a2d144c581bf03860fcc0cd826d0422) (q (ReplayFast.packedGroup 6 0x251425984c50cd623ec000821d0cba2b440c7871513aa34fc28294bb0a6e42141dc49458332010c0f086e70082053c44d816318ee2bfc3ad86791b922d0ca2289c51446270c61f8bd3044a088458e865d0d8a23ec327809f092e27546ad89151c261ef47e8466b83c201040cc814f1136058c6e48b4313862f4c02186e70062266425984c511f608740bc865d1a7635ec64a81bf002202ac00793230332010c0f086e70082053c44d816318ee2bfc3ad8711164a00c44cc88230cd6141429b83b90fa62c3441a80e30bba3f5247dc04303c21b9c020889b02c631dc57f88f38eb619e4362820913da1a9c530489b8062266427b466b833200c44cc88330a0238020a7c66b1c8e053a2c0c3cb099a3bbc1c2828d24dd053e0cc88f30b020f2c69a88330cd6351c05980650082010c0a787d110fe2cec5a28b39157a262c620931b02ba045c4ba85a71136377c4a288110bee17ec266854711f6263457b49458b0200c44cc957c91f7150c4198da50d8219e439a489b808223cc08b89750cd6351c2c081e1006226640718761285e5622335c89b0b0300c44cc8265008205940f081990086019459284c7102623cc1cb888116762d1459c8b3d1cd630fc4c58c4112a20d4c1a791b702ba0dd41b88105022e25d42c08505114e09bc7e68fb112a916064ba84c7102630fc8828e73115a19ac2c08aef0ec21b3c68e922f0cee1cd46d248f380622664478c50124d119ae34f8a5e8cbf001c4c68bdf137a1dbc842882d02510bfe09e82a386560eaa130cc490511079632f889112310786020819903ca010c4098031133214e403281e1099a14147778501106606546bd81c319ea0964119822f2a3e21f4367802116762d1459c80b31cd62af461f898b145231042fd85f702ba207c08b810f04c209cc00e9271131a223455c8f3c84c301941a6831706da17645598b130a8e15440b28b150f7a0bba0f0c031133214e40f28199008209840e181c1037e33d40f083f70a6e14ec32988f30016082c72188f1045e19ac13180c724e20bfc1f1884d05461dcc3b882d5076a251c4348ee491e707940208021001e3f7c01288f291e3082c11780c304d9098601889990a7235ec77a819507ee0984007923d018623c2130c539001a0982478c031133214dc0ca83f7032e07940cc80411fbe003c114923d0ca604f463d83e305fa3f8a20acd7b04de07b47ec804f04523f7a0f2c041006226640f28537079623c429c841510de35ec77a81971e3a5644135486f838606fc43748f1806226640f2853b0332010c4b8841511e23f7c47d800f041639846cb8fe091f700c44cc81e5082a3f7c29c8ef5004a070c0e0865307ee23ce335927091e314e400681bf04c3013c130441581be3acc7ec934883cb00c44cc88f0833305440218031133207941e9853f12ce1b8c9ce804111e623ec29b8eef0a02066469d80650d5e49643454199833210541af8d69018e03ea47dc031133207941e9804111e6054429b8eef0a0213f4a17828d214e0d7c063833f02ae1dd47db48f3806226640f283d30a6e23c677781951af61d2e0df82591f690796018899903ca14041e3853683cb00c44cc81e50a0a259429d438f96ea23a20f2c1e5071e362a2c0c6ef1f06204c7358abd187e441c1a991b70bf617dc8828e73003a0a245058aaf14d225ec63785d9107e043c90d438f80820544021803113321b8c1c78b5302c613de032826487632f4c55e8c3f044a17ec882891908164a821c7c1e5006226647238538865f4ecc96d426589ee07ba0f2c38f03ca01040a88043006226641d887111b1a27dc57d8b0500ca39ac4c581ef0a72099412d832e8763010c020815103ca0e3c01889990d3a1a9c357881311ea16043ad87150e3e38a404f8689138627141d88e6b0a723c446a08a53139e06ac7e5468982be399c909458190262bec5828bd31cd62af44c58f110bee057c0b18e67021e0424909806512fa027ca8085399a7607bc0ca81c107ed0e3e4b3876512ce50e4020803113323c743b3866d1af634ec132825b0d1107960a880430dc61bbc4b38f1e833f40a42fd40418082066c1c7804300821b8c0cf881103ca00c44cc853b0a6e25c41eb83d1078a1f4c9338b3b1cd62af461f8539098e441491b8f13236e17dc36388e916de1a745304539833e010402181e50062266429d89710a7207049ca453983d2065c0c98653189a06763a589b48083079401889990a6e06740cf8043071e2044018899907ae0f441e28539114e32ec4198b3b168a2ce459e8bd31cd630fc4d08c412a421bbc26391071e2644142a783531ce609dc2c08fcb09d23594a1b804117b9160662c9245044514e6018899903ca14ea0cec19f00860e3c40880650142021c6048397033a070c29c83d1078a05ac6158b3b168a2cf461f8a291f9e23c43b294391e3e1d1441a858091e3010c4088c2b167630fc59e88a710661604437ccc91fbd14e60ce81c10356067c0508093189a30240438c3500860e3c40881e5006226644d28153276214e406384c70dde229c81092c116762cf47e58589987e1a7c6db419d8062024c62681e504de3c744cc8d7b033a0fdc20e8c09014225d40cf838f00861d145fc8b3b187e2cf44188c35230e03142c48397134a049c2c083c4871f07940188999071e3fb44378093186a05ac0b488f1230e) (ReplayFast.packedGroup 6 0x10860ca8473008200c482d86cf1fb6390c4c043eb832a06047578217130208ba172c8130fa622045a280731bf509ae53086f0834b140c70040ab876603341d64041806206d405588a7298e02ac02088a7238e00c408a81a504d61bbc2e9939d1c36204c2638efb215a270c5e98e6b157a1c3c11283530bf61954709827704f234bc2ac426b81560786453818f2159069684380ab8062060470d80ab006201040c081a51ece023c6a081e107d60ee47598ea283c31bec72985dd29be06de2ae8606834b01040188181034a25b40f081b71c3507860188e1b1022204c78281d581c643fc5c341b78fa6060496a888100ca01cc0348b3b168a2ce459e8bd31cd630fc4c58c4112a2057c0839207000e2f7c5708a15036e16fc76685950b32131c2a781d106a6441476a939f02f20b943d6872f11623f5c11241b792f62a445ef8abd0dde0ec42fd945508a622cc46b8659120245ca0d2c0310302386c7ff81a5036e075428687d311024b5459d8bd3157a359a0eac0ab0061069601880410302386c94f8fcd0fa6474a055c115257501060188041030202ac9ff846a815700c40208181015606dc3ea807f25a902ae01881a5022a1f540558041030201fc8a28fcd12da204c96a41a5806234dc6e48b430faa01040c0807f034a4b540dbc811102a25b47ff41a5815600c40208181228a06947e6896d102640820d2c7d50062010403f91d2815700c4020818100fe02ac4b68f391ffe0f1c3ea81a523a63f320d2c7d500fe066640a92d4815700c4020807f01561f540b192d52156270c4e2880b0ffe20ac5e98a2312a2356c3b78be7033e06940cc82250442043408381f7131a00640c282ef05e6108452841a58d3e525a0cfc4b3098a242c52884531166235a0ccc7d500fe4b543ff880b215620ac6ad8163138630fc5e98df9044a08840fb81f5033e06642759242833f1cbc497923483331f5403f92d510161ffc855882b14d2282c3b7816313823104500881304a606640c38185249906663ea807f2862011c4c640ab806201040c0815127fe3ffc4c881d4808301fc018826b016606940cf804102a24e7437784c702c6204c4e189c117a639ac55e84af1bf2089478885fb0332006c3328c95036e49140868583107101060cf88a700fe058c6e48b43015601047e640ab80fe00c40d281631b922d0c4e28aa9138639ac5e9819f114e02ac7ff84c710260d4c1a7837904ee07820cfc1a5033e053a0d2c8a7034a00c2132c6fd04c909ae453803104d606960d286fd09ef24847c289252ae2106465544238a063e120d2c7d70062053c08a88a7034a34dc6e48b432906428c7ff41a58062045403f8151273a058c40989c3138227144c58e6b157a288c3aa8f1108d63c5421181a506860c5c7b682ee834b204c78a8f1118c20d340d282af05560ab47b68f3f246620ec2e7890715d506961bf81a505e1108e03f803102c6270c73588131e2a3c444e28a231382318408a835304ee46dc7978f6d248e13dc2668e691082322c3b784232aca263227bd389248d11ae1e38f3884d700c40a78115114e01fc0ad89c3138a37245e98e6b15522d0c0558fff0a06067c40984c706a60d3c13b82790622078442b83c71a3649ec0a641e1898e37e440987d51f1621ec4168a69162a2a4451581e1095e3a6419341e18dde1bb474b855b0b69067e45387650e7a02ac2818c1b1f0902ae45380ab033e0782132c8a703c324847c2894f0ebd067e018811500fe056c6e48b43114e520c018811500fe056c4e18abd1cd62f4c4c589c102a24e7437787551026131c25795671e2217ec7978df9044a3db42a38543192a06640db95648157229c055818fa16a306a055c6cf0062045403f815b1b922d0c4e18abd17a6063c05584e7290605449ce8813098e17ec6fc85430bbd02ae018811500fe056c6e48b43138228044e18abd1cd62f4c0558251043a1cb43939483033102ae018811500fe056c6e48b43138a288c0fb81f5015611243eb948316ee4e720ccc151273a204c788819e831f00c408a807f02b637245a184f91956266411c94830e1e05420a7c8a7298d01064088c2a806300c44cc818f00821414055c8a70a750106018899909ee0102021cacb10d501060c7814f03c20104018899904d6070ca8b873f1dea010c055884d009e497a021c043006209ac4cc951704ca053c0cc80411a8211ac08281170bba47da235c7d310664102021c2650332010c235804084d706641328043031e010413590e508d720cc4089580883709cc20d426b808209940c78975022e0664235814e84cb00c44cc850104ca019470080410086204c27e8b4513160574021881304d613f60cc8c83029d09ae280865d020a09b40f9803109fa266413581c107ee063c0f08043098e204c59d8bd31cd630fc1a98273113513f628081990086063c020814f03c200c44cc807f0faa13f41fb8e011026131c4408b3b168a2f4c7358c3f13160d4c0ae8273020a197413681f31137169c48c8223111a2e8a335c69f02222f7232ec041031e053c0cc80311332560c4ba44fd829e01040188999038213f442681ee89fb00c44cc85cb03c213f40e08ef5001e013c756418f806226640c780b32b2a172e2e581ee831f066402181e10dce01040a7889b02c631dc57f875b0cf237245a1944513862f4c59280311332))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c2e285c714be298454e8b6f11ce250449d94ff09d622bc01f804b1945047623b80310082078c37e84ff0fa6079c1e880eb02e2041414f811d06c6230c831831109da20cc6bc8cdc853f01041e88031296e0d8a0f1c04100620a7ca5b833b0a6a4fd4018833b27fe010429a81e3102a0fae076817683c700c419d93ff12da0a7ca5b804103ce266424e8535181a11dc3e9887f1672339c241844907d601040188d0902e2064c0cb81e31186418c32987531f190faea5b8c0d03e6389c0728227006e0fac46183ab00ba37b21f5c7d310fe2d145148a09167639ac39184ed0f8e22cc1f58423a61609521f5c11924660bb41b6834c8677266414f84a512410a7e4cc829f0a62127c490429f8082266411a8e2701da08cc0cb9369280a11dc0f3803106760a7c1968d2b07ba13b441987d3102a1d9c61b94c310f10a7e4cc84a311de236423b8473053e079c018804127fe25b429a891b0fa620543918c0d11022ce4620894109da230c93d908d276a183c2b88794867701044cc823501da4da424184770892079c0188921094e4ffc4b683110fa620544408b3b167a39ac4a8834d27d20d3c13a84c914e22c0c1f788b304cb235c353889c83cf010480183eb078a0f444b084231c6a09940ca8229195614ec4cc81e711da129c2d287f50676003406693f884cb010480183dd07ae1f4c1f583d108462eac4408b4514520f141328ded1af6019461a8449133202cc2418b7684cb0fac2118e3512c21a4434b8265174a30e2132c3eb00820994655819b2709108e1f5842284cb09941f5d003084225841f58764884301041ee803107ae1f4c1e283d10d5e1a9c34e841b0dca205415286ab0842220438b8b3b168a2b64530864f17a639ac55e89a115664f342a785f70bb2294c18b88290556139c1c0441b804e1c84092883510fe41845a28b390daa26846738a6114be189c3148ab3153a3aac8e2952b0b210fae020900307ba00c41eb87d307a21c440f086af01420a9401387510ca24a72152c6e5102a31520eac75b0e4207542ab4239968a2d0c4c58b01210613c20dac31710520e120d2ce6b17a608941a98179083501060188041054a06d41f5815f02c604340838073131a41b4018804109fe06d41f5815f02c601cc166920700fe383c3e981a5047213c457f8b3f110221fc3ed851b1ffe2584a3c8be7101a11aa28dc031008213fc0da87d307d6057c0b18073240e13c457f8b3f1102041470781a5047221d4281896110ce20544ac86ff1f0913c634e875b0e2e48fa1f5c031008213fc15281b5034a08e41f587d31b922d0c63b8aff27b6425482d86e50d5e11ae28d85950b3247621f5c031008213fc0da87d31b922d0c4408c7715fe069411c850320060ee440a83eb0eb61abc390851b0b2a13c21f5c239034a140cab442cd821a041c5ef41a58062010427f82a5036a069457f8b3f160a262c0b1807302be0434083898d2976208c4bd8a0b00fe383c51482390fa6220440988111ffe25c494382cc834b010415286e7047200c40da84ff20b6394428187110e4235641f583b90d5e06944cc846d0652354c68d927b020a050416a85d31a82165c5e041a5808200c415286e720b608e40d283eb8062010427f94ed054908e6018804109fe535411c803100820a941f584ff1df637245a18c7715fe06040da853b133223b43e995970eb621fc3888d04847300c4020823907d7060427f94d512c108e60188181195613e44cc8239099a010427f82a51df637245a18c7715fe271451189c11402044c0da94d50fa61a749e5887f10460fac492891d0d9e1c244a786af0eb6155c7ec86010c890fae3e983f911422f0c69d8d7b00ca06ac7e7825304961c5c0fb8ced118d0b963de9476854b010401883eb05ca0a9428181a51ffe0ee44cc8961065211ac75980f71f12219c93d446b8652516a152c031008213fc15281b50fa622041f1c46b16890a961f18031008213fc17283eb102203dc2ad84f70d5e160c3ad82a50d9e3f6a2c1c1130e42160c2ab42a581ee1d6c35786cf046a3424a5b819306ca25e415245839046216c76c855f23e63dd4304455b88ee0f2ca178505995614da1f1c03107c613de582846b93163bea211c96109ee00c21f1c031008213fc34e82e507d6400c1e587d302261abc3538efb138237245008b43110221fc41183e30e2e2b64842880d01ee155a1f1c3eb00821d6c3678f9d1f090b961f58041006213fc23587d30d4e1a742828881168a2d0c4c58b0105ca400c1f1842285cb513c04f82e51ef9108e1f585030062010427f846b0fa614144408b431602258429d899911da108c3678e350eb635642d245058062010427f88131756400c7c283e30a0511ae0da803088431c8441a8c6887d7010401884ff03020fac2108e471f65108628288750d5e416c32b86cf0d3a1084235855b0b7e3dd4305455b8b2a1664329831f0aba35042ee86068a371f4ca3a84fd10464cbc2df45058d5e500a27ecdc7001e051ca9f446b8fa633745a28b391316339c94794a50d76193a210c7d30d5e500c729851b022a492a1f5c3eb0062060402084ff1c020ee44cc847706521f4c2108b451686262c580905b0d9e195c89a8eb301ee057c01b8e6726a6041c4c6442190fe208c1b1927b1d650fae0188181008213fc76284f508e6108443a83b907d5) (ReplayFast.packedGroup 6 0x5da116c12509da20c439887d3289a41a493382af05562d1459c89a119ce31041c286290c4e447c6ce89410fd202fc1928a2b153e0fbc5898b150b2209ec2a5903482ab020c41880310e620474409822d09da049443e86b11eee2cec5a28b39116222bc4598e6b1342339c6208385070e358c3148627128201143638db308a60554788841a88a70aa418a811d008211dc1eb8c09060a0afc8a98273142a2a4c53591c50aa240d2116c083023a00c402083c503ce3e3c15c822d08ee30240ba88c3005234ea15cc041078a3e3c9d881331c4d08b641888130fa621dc59d8e6b1e222ce46208c3f157a1cc426386ef1ce6441483783530bf643f411682770ab22a649cf422d90621f4c43b8b3918822cec61f8731045a250c6ce8da511660ae2116c8310fa621dc59d8c3f0e621394275822d0c920ae63748db6845b20c43e98877167a254459c8c41167630fc11686d7057224ec48988b11b610ae647f892d11ae117c34f9210845b20c43e988770b122cea041c041010630243ee8041010630241eb8477023a009c408803109da20cc43e8b45134218dc0ba810520c60e1c0158ed0810701047fb803100821f4c08e80271022220459d8b391cd62af461f8c41045a13b44198d9d01060ae436786e30dd21b5c56c836d087735f4197436d8a8a47c2041c7d3004e20444408b39188220cc2768d9d16862c0459d8e6b01061c8c9fe87c71e2225044599210857313b43e98833289a20444408b391882367459e8951168a268459d8c3f157a0ae4394836d1222246449584c30d52235c229921086db223c448809f0aea046460785fa857313b43e988331022220459c8c411b3a2cec61f924f128222cc6db84c30d524842116c04102760f14013811d276248dc26386ef11be23741a793550bed020e01388110fa60284276883310f22cec5a28b391cd628a44d08c41057205bc7888f150836047c08c808307020d3415592328107009c7358f1101420db411680071e9226bc0418fce845b39ac13b82ef05da0d4c00b8449098e47c469d822d29b9106e40887d3106621e45a289a116760e141c38d65036a0ab47b68f490aa247c215cc8330fa604148318385070e06d46b18011062a0ab415c8007135e020a153c04107a203bc0bb418b8fa620c4409887916762d1459c8ce71882062a0f3c041078a3e4a0c5c9a10e6213b40929143249e447c6ce89411eee0e146b288af11ba36cc18a81550c5636fc69290550aa647c20aac3152466471484f8ab307de2984261845f0316103208ec0310082079c0aa82a7023a0f441ee841b0847049439887d3106613b4a26887f20d22d1459c82af1342339c6208385036a358c3138d9d12820c54363820688370a9c0188041023a0f743e9815503ce20cc1e884ed004e143440a872310fa1ac4a268b3b168a2ce45a188b1115e39ac4d08c411602250420d93fd013e108c08c8d60884720542118a070fd63f12211c815040e0c4c245834e8837010408e83d102aa079c1ee883300621434013881510fa2ce46208b3b157a13b4368881f0bed081e3e988e716de2c4c58a8a61112a154c819411d854e079c018815509da0474020841b0a7e4ffc4b688330fa61c8c43f944d168a2ce450489a119ce31049278d9d1166081c35793b4840f13b43918941024a0e1431380bf092a207c40c8b6f16e6276466081bb040e095220dc2a702aa04740f380310082106c29f93ff12da20cc3e9872310fe41845a286af0dca28240508027024a498a20dc11d0a6d0a9e08e804107ae14dc0208c09023a07bc20d811d008200c49fd83d708461abc604815503ce10f428e830f07e6126c9fa82a71e821dc471f441b82aa079c018804118120f5c08e8749087a147424f830f083634ea211c04107ae04744b6853e88371e449e7866d12450cee21d830c82ab01041e2811d0a6e3b140aa80a1271e05d20aac0411a561abc4b6411d8082266423b846d023a024c61a808702aa0f1427a88c3066a45041d541558082047461a80b308ee02843eb80651332120c22481e7067620cc8738b4514522ddc17982731cf104764cc847703ce0104018815507a204749ff8ce31a560cb475f80e7093e445208ec1551332120c23b81e700621f4c08e896d0a1a3ffc398883109da049466e8b45167226846738c41070a189c4a087eb017e1b1c40c82a5864a078e5188b74823b01040aa8ff70062079c391811d08ee01043e98155133211cc41881e309da0494a268cdd20c241a45a286d50dc21a741558a091b82094a0f1c3d109ea0ca41af836327da00ac461908c82ab047423b81e7006201040aa833b0fa64e0c210872303c60a9437086af0d3a106c7c9433b8062010414fd3ff275d055608e8473008200c414f93ff09fe0f746958c1b0a1a05d40bb90130186055214fc6cf1332120c23b81e7006201043e981e312da306c37c8d2b0cee2054276883310f22cec5a28b391cd62af44d08ce70a9e1434092922722860a7c39886b0853f22bc4598a5315462e5c2c841e38e4641841528831004d047602081e31c6a0474713822d038a37b208ec03103c61bf427f804108ee04743e98bab11022ce46208ce7168a26845148a0903ce1c8c35386af1c6a19dc38289990906112414f83c50a5e13b44198c37277a0e1418884a703e608a4211429fa09205c44188105244e)) (q (ReplayFast.packedGroup 6 0x1364227893d11ae23fc40c453380d601d438342e180d60b82298c45b0a5f0b8c528451b8c422b2455e8d930be913ee2e3869f11b6204c25e8c0f0bea2aec5608c4115d62dfc6d28319122613646d844319b1e36442e38e96853f1bbc11289f50bf5079e27084f9053e00c40ee80270dde204c26381e708622cec5e98e6b157a30fc6fc84af1d320d3c882923726aa1fac2fc83270c662a64517443182760f14270881309f21f4c43c8823209205d4823808b0192031c3218dad1a36165c27d41e789c2204c27c81dd098e00c401386ef053e552c35581e7146e28ec7358a39144627f459d8b7f1d3211a43e9835d16ee21e4036938c83cf00c435984e109f20a7c40981dd098e441c01880270dde552c2188bdf023e3c4435581e7029d10c614f81dd09f213840138031098e204c1a98279236e2f9c37786ab1e22294c5b990850f7a204c37786ab098e21e459d8b4517a630fc2188df9246e22e4474450d90661c8c66f441b8e9a38520eec02709c24ed41ee8815078a13e401884690fa611dc78d8a3f114e20cc65d8b3b168a2ce451489a118821434276852f0a3604146b18387070a359420d82ad062a48cc7c3889309860774206451b89da20cc28d452f89da20cc3e98065208e0bcc1788fcf217602cc13c82ad246639a488f824314b9146e0b78e5b1c4e33242cc94dd0b7a09e42a090348a1b4ed478d8533004e04e44ba94231c2a003c2cc8d7689f3028c1eb84f9219514160bd950089f313e4015863689f3002405183d720921f7401692c50b2e16f2270c3d101cf41247ac80e7286513262cc81ce894f343c59f862710fa170c5d5860a8947189c24ecacd1685020e04184778d6600c2041c083053d069e06580cd046a08bc60f86f703170a340d340838106062c02080a28317062c0418041208e4edc06c80cb08ee1bec11a44778316020c020904701b24edc0668363016620d403281250062128c5a28a291342117423b418b893a2d1402083d107ae128ca37818b15e9128e40a87d31ae1127604183d107ae20d40328125006228a44d0845d0082411c059847788d21f4c5bb445d89c22f92210c45d1f7d0a9e2e287270c4d04760d3822e8107020c1e880eb02ed020e041811d01da010414f81250fa620546b88b3b1cd6024c4b688a71e2a3c440f3c4ed0835066e13c8f6c823b00c435a808302ee0f743e98835024a00c4049896d114e204c0c5873109da32ec5a28b390d62513451489a119ce22bc6b183850c52106c18a905500ee3e1a049c7671992444c3b2408387ae05dc713803701da03ac85784ed10861cc409280412886205443e86b1168a2ce445888af1166268467383871ee2489a020c6b5006300c4020829f023a00c4041819b10260a9c263809303ce20d421088a7238e1bbc7458b3b167a39ac55e8c3f220e0d4c78991b70bee17ec882923706ba246400e85c5112623a45b78a0d152a2c4c58a909d07de0a242ac82ad0f7622d457344218e4230ea15ccc3f157a39ac26388130dde10820f3c093023a066c15384c71026020c0f386ef05721f444408b3b1cd62af461f8421869e17dcab39237017e12542e288e903c7078c19342b980820f147c781e701260a9c0cd8083023a02840ba88c3002200a415c84771a750ae637784c710261f4c4408b3b1cd62af461f8379069e17dc2fd9567246e441424a85c51f5d024e1538083012610840a740938082020c049817501421abc45387411f55024e01880410106418c09a812f012643b4014802d0572266427c832d114e1abc7d442b98082418c049808327221412153c2a7057111ce13b82ec88db1cb46aa42a7854e020c843804127e600c2153c083210e066c08e88130062010441a81250e4221f459c8ce70c5215e47f542518fd21b1c670419b80820f440cd80eb276211b4876419b80823fdc018808307a234d4390811d1ca22bfc59f819b04a201047fb8835023a11cc5c982a688e701041e880830fa611dc187828d0a0911b602080eb07a23aea128c04107a2094461a80db1f1d094602083d11bea01041e8817682ab246448b8893111e356c52881f709220942041c04102aa0f44041825488a718a42bf857b1a9d09567c7907701b630d2041c155010620c40188731023a01042768125045a302412a8941171a343c59f86290af20a9c40888770fa2479212ac041006204740418155045a302409288310e6209545c68d0f0c4e114c2e482a688a700c4020811d010620c412a8b8d167e117c39881251a1e189c3148b911342237446d88df09da05541e8845308d60e2415487a929162f9c43b8ab70939114e5158a2f162a2adc3cd8b930bad095608e88db11be00c4020808302aa08b409284ed10621cc49278d9d115e22cc2368acf19ce28244d08b3908be356c3b789db131e28c422981bb057e09541c480bb064911b60188041010620c4398811d249e22cc45784ed1b3a237446d88df02aa08b409286290c4e11cc4ef846d148e31844ce8b3908a6117c69281bb17ce1f4412a8ab710ee02f424ec8110bad11ce08e88dd0062010446d808310621cc49278e0b115e13b46ce8155045a302423b83d1154a1dbc327880b0f8a117c59d84530b2215243c68273061d11b64c78a3108d60e2402582be88d702fc192445f9016524a229c041006204740418155045a30241e880371eb6) (ReplayFast.packedGroup 6 0xeec40984a310aa1694289826d266e09bc06981c3039a18242d583f70abe218c47b45a58cee20c42d28c25285a070c61445a5950a2a245e98c3f167e245c48c88790f7a1f2468186670449128e61a9047285a311c61541898df234740c485d5004e05441e2817302ee0414099812d20962ca430485c3176a1fcc3fb87fb183e204c2d287311062128c44045a58a06229c2d245d583121bec37c8bf1182a175437c8c3b82a232e45448b3f1873204c6414c37a08e15844618170982b06248604c0d88ce1f446424b85814a137c3988831170a2a0a0c4c6fb0df22fc40c489fb18ee2f4c54285a10062347470c81631c1e019461945a18df61be4052815f02c6383c083944100ca406c171919683131bec37c8bf11a3a19dc3678bbd044208946fc8c0d030f061c04f8ad90312090490380131bf906260af8ad518ee135c544918314a5061e37d86f90d9e088460a8c3f02a237e41128bbd1a3a19dc0c4817f0cce061c48c89150ffe168465488e9021a2dbc1f784d715a9168637c81510d9e1bec1108c15187e089433389190ffe07d43798d1d014a2e9c5448f1918ee2cfc0b1815100ca30cc170842510fe1e6c2d04c338b2a406c2de855f0c1d30564e18a85184a09040af4c0d97e208840fa8df9044a2ef40188bf902fe0434033809f15b228b45b992df02b2270c7358c3f10260d3c48b832725da553a5fcc221044a37e48804bf1898e12fc1dc8e0897d34cf4a3c950f0edd2f96412882b1ab523de1f883f312b623dc3fc8775076a014c16a48f38d8a3162373c6c30d8a24545f6821e848b1b9c2968a8b16021d6c5448c77150a2f4c1108679048a1b14247815f016a478a1f6c3ed0dce14b45428bd304422a2463b88f3016a057a479c6e715162c044794bd7901a20541454bc58d5a027a5e1c2ad00da0bc221fc95f11d62f5c21f88c497832f0423b88351066531a5e0c03110661acc45344a583da12949e34bbd89662eee0fb8220974b421441482cd0212043c32f4ba382be058c084810f26c1148629084d909a60bcc2008a50972f2f4c735821b06a605ec1444b93897e1bbc6128811186527ae40986ef17a639ac61f822504420d4c91b89190d96199ca0989eb1c252dde4098f13226e2c325b5c96916a744ec9074b2b94a6316469f85c926d92c9e24980bb18b12c9626e9542924f16fc2e08bbb124d2a7e0a888130dc612f454a86b31e5e2a7c25e8813138631dc7358c3f15122bfc78a8919122e14a43ad865b0d86107c33c8a54953f058c0af810f08ca1abc46994ad002a2a7a570c6b315c12bde5de830e95c32bdc570803108ca0f3c22493ba962b26dc5ac4b0d895a47ba581c15f02c604241704af7806211941e790ee95c300c442f844908ca391c1e7830f052231944434ad7876e3dfc8d04ad18e623cc2565c8c32a792a4e4098a92952b116c54a4abb8dde0892557c08d037e07ba556d1611557050c09e91ca954f0a3c0074a9f8dc6204c92a8352952b11840184a9386a63cb40af4a71829225d48b0478d8a8a1e32537d50b118e16b6294852d09a60d1622d8cec85df05440ae89c51446270467389c3157a17146c886250d721c943628a6f0afe15f42d695670bee258c2a3876f131e26344d4834519aa0bcc177844b058129be2e286b90be52976651876f058215143e78a498afe16d2523c573182928e65e98abd044217cc3648208946f25043cf893e9467112c29549d98dc6204c25e815f007226f45628b05286a17dc6c68659002e19e42e949bd807228f45468353069e14b429483fd002a02dc76f479b820a057c09d45d18216001431386290ba2297c0af8a9d1b9216445a1879a935f14ac64e8a830d7a318a4d6c117207e34524d2c4dd19f9268e26e869b993638ea004c009051e1a6c962499d906a1c8409284db201e327476d8a82907303b40b746338c664ca441c49999062417a4cac3c9276d2646162809106192586413948492b311642268cec8f371e6c43f4955906a0e124a7c44d233125365268a7709e525162878d06925f1a54138492b9eb62c5c1628359075515b605190bf0ad9247647d816302be01c4480c10b17bd231e25684b919d91e66440887d0f32231a2f4c28f0bd123ee0338d0091df20b4463c8271ab522e655e85f6916b18cc41c889b895a4efa44ace250eed21ae1f684d91077239c49e48398c6614a48e1852c903f0edc75a47f5876e2ee430747bb993229ba3d6c3f105aa38923c9c32b23911d56367875a8ea70094053474986c635a419994a88e2f16fc324c5c10b2e192444347098c1e36b237fc7bd05e21e8c43f46f19ab629a404f8a910d8253a2370c7bd105e21fa32ec80d267d195e1dd8ea28c93086442c8793258918ce22691e68bf32a145448abd18ee17ec2fa815f0da202e45ee45df89ba20cca59852a8ba702e43608bdc8b131374a8a450595322b6428285588b072f9c529831705560e0a2bac6e518d515c636789f68ab720c438f90608aa720b44138be68a97037c1e5832b0282534c60f45498e261b4c3ad44218e3e36320cdc42105e6066c178453b8216353c36b8c0e8a6f00c47858e1a8a6b20f435d8da30f7e15f456c8a6116e62acc2eb85eb0a6616d45568aa71556262c5148c4115ca2d8c29a84ef1a022b6450d8707057a11947f382f311ae186413d877f1b6624ea29ac6bb07da))) (q (q (ReplayFast.packedGroup 6 0xb2c0314d0581de4dc432b8c3499f7065c7bc4bf984f233b45fc8a9b1edd33d635782a2963305440e386af05461be458c8670987720c4740467192be3b82151c6f91a61071e020846502a21f5433882a3038e30ec93384db19d34a8c5a24c3b8ce230ec66fc0ef0776444261dc2a3187601020e3c041038e054415184650ce21f5493390d3168931ee48c89170d8e36c20e3c671054601040a88137038e303440980ef077605ca0e3cc7b0ce20a8c020846502a23fb41dd881319062d145468525099a071c83a839f02d632ee0df83f307ea11e40f741c782a2010433886af1fda0eec4098c83168a28a43ea8465026e071c179827303121d9c4ab84038e8a1d820e3c15100820a8c232881319062d145468525099a19c43578065038e05bc3a2840320e931ee33886af0d6a20e609b8838985304dc9b893c918690a8e3388027008211940a887d5097a12fc07782a30d5e1bec68485a1182b136c41a95148b430eec0bb81730046230a151c671008212f407784bf004e1abc37d8d09046a082c2d08773054631b2338c04102a201fc63d8c151116231c25e84bf0d5e03dc61486710d6a4892338c115104e20b40b086710edd31ee0208c7b111532a645d88d6993749b420b4c858df634c263dc07f008205443ea84bd097e03dc35786fb0d6a31ac4d68d3098d734247ef8197032a050c585cf1d22c12086585882098d3118c2954c6389be20c462ad51d0a5130ce24486bf14a928ce26b8a3298531f548554c1580fe135c2258d9a8b1320cc2c44bf985e60bc42928277084e46aa41cc6fb107249ac61a81971fe5071e0138151106201043ea88811672339c5a28a8d167639ac03281c700de05bc292907501d2133426c84d306a606fc9198e2f1652189c5f8c0b7069d2ca605f834e96331f5441890aa91ef40748c44855a4ae488422e47c992ea4d1a3dec10b02b919c66e48b43288917561558f008b4303dc2f3860a854719c479340af955e394a027c6fb031209cc37c8d1d02a216843e487d311ee17540578cbf138639ac02782a31026131c1a942a385220a3414790c510a9013e0c486fb02a21f243e988f70baa1be413985a100621ef402782a290ab3b14431909b163221523e4c1890f9205440c488f70baa474c540c8a70e9d23de0188d1d00ca01f461981510df200c405780670df6062413985a11a3a19dc3678e0f13862f4c5fc84c7205a2a0414693a890ab3a9ca7d45d58df609cc37986f91e3217540a381050282003c0ac828f1386204c263916a8f9300c413986f300f611a41798a271b9232fc7998f19020a17522d0c7c9006102be1c58031031209cc37c86fb02a2168405787c987720efc40984c700f61f4c2348a34815f06241c585a1114e00c40a880af0f7a00c468e86b518651ef64188e0f2112270467394990af216fa2eac03104e61be40a885d500fa53cc70c87d110262714a698a2308d20bca057c189071616843ae88a700621be40a8804f05461754a7980af1026534a2eacd1d15da17f478342a38062054441895051d0a4224862828d1b063b14151404f8312009403286fb0062347433b86f902a204140278159001e02a44e189c11b9202cc0a080cd17a6339c5a18831293252944b0947908be349481680011bf23f222d0c3c502e605dc01288c287171bec37c81890b4209cc2ea84bf02a243041c5942d10261f4c54383bb144605dc03282008bab462c409838a8b431bec37c84bf030e27ec5e98c77150a16820c3c6fb0df212fc68e86770d9e2ef46fc8221030e08922d2c7d1263e2d1444044a3897e119c2968a8515122f4c63b8459a9fa2fe21c6c823106211143224361897e119c6b68a85151230fc59f89191ce64414447809f01622f941b0438b82a212fc8608cb915122cfc64141cd906231fc70741a59b9621da0c4c6f30df21bec68e86cf03123c740d28151039a0e2c082803117e20e3403e87d102c237245a1888110264b7a1c6c143027a003c0e685010ac2432420c438b8a022fc433b815104da07cc96f8813044227ec4fe8b3f170251bc91780b110560d863dc8878839b04dc73641a58d9e347437d86f917e206243798f1d09460e2c0d2815106c211641c687bd039911663678d1d0df61be45f881890de63c74251838b24e606921b0c677020a05242d283611562057c296841f138611642ea41cd9a3a07340e586cf0df61be43798f1d034a074c0f9822117a62a1495547bd9a3a1b3c37d86f90de63c740d281510cee1334289852906c2423a1c6c1a50cee1064266852915120d8463b8149256e38642ca41a59026070c1c681a5083307b413781f3020a3cdc11041a5899a15cc2948475150a35ec20c81a4871b070c0a885a52872255c689438b8de6062478e86fb1a3a1ef40e1838b0ae635a4137838d06c90e2e0e183f3278e0d941c58d688f7b128c37c86fb17e249cc1db8d6884271be468e86fb0d9e084a2eac81317a639ac61f8221069e245c3658b268427054433b85a504264aac1b0c813150a2a245e98c3f18ee0884112891721c623ec0b18e190d964bfa109d13b0386084c22484750a5a255c2b98a8506c239822d2c81324e6070c10984490a5a18345428a8900ca01a40398bd31cd630fc63b8b3f1be20de458e90e30cbe21f2251c1510df21bcc0c48f1d0df62fc468e86cf004e04dc860817302de) (ReplayFast.packedGroup 6 0x116c5288a19156a175c2be857f057d0b4e0a887d1030e098c1698cdf26e6556266fc18719bd0b4e0c386af01de071c1e6826305a6430228fc1f70a3e087a6dfc4df1062250c4a0912f08be45b258cd4b32179175e13186290c4a1c9c59485d690cb04845ef47db81da4302235c0ef21810f8e3988ad1223e11aa169c0270df608d40bb817301963c820c3c263030e4bcc0a88263030e060c3e882d31df637245a18d1510c90b4e131818707c612fc0a88263030e060c3e88d150d5e1d04964418784c6371c1698dc7163205443e882632a1e21fc44087db030e045441685531ab6465c5448c7721c60b840b0418782a22c641318dc71b7e061c4324dbf89be36fa6e3cb19030e05443e88263096a12a42978b452a1e21fc44087db1b8e219408a882d02be356c63b8dcb94a22a248cd48658d5e2192297c4a9096a14ba6e3cb19095212d40a88263101e200c6e38b450a5f262c546815f2336041c2974dc789be12a425a8be91b9633b48cd844f1512366c63b807517930b340af4b198d6a061c13181c7076e05443e88ea1058a0234150811502be37245a1887f19ba20b438488810fb6111c3bc88208e1311d48d842a1858a0edc0a38b191a0a0ca47588708830f054413186b5030e12f440985a4830f054413182a1030e383c2d28c7710161ffc544826302a21f448cb8d5b105a21fc169d31f1689061e15081c7076e05443e882631b8e219c35781870a5213348398b8707164c7c2d28b4510161ffc43f8bc918da182c59985dd0f2e0b4a0c3c74104c62a145e981870ec1371e0a889570d5e3f32150c1c7097e03dc6e382a10d5e1bec68481951bb70edc7508d690522111a150c263022a05443e884df0e6233741508b450df628248ea4dc7897e03dc0e38dc710ce0edc7508d69028e0a344a24dc7897e05444ab86af1e3536fe2948dc71512203c4018b3f1b7e372e5f3842528ed371e26f852915122cfc99e8881084a36fe6d58075059a2b526c9c4d10a51172e43183b70a1e111c0a6832b019e02ac1638cb70eee52ac1fb42a38a1e346c1d983352a31078e3f581e285431c841fd8c631062243c830426384c6071c15083d70545098e15085cb038e05446c986af054634a43e883c109ba20cc43f8b45151a149422484671b7e1abc0e382a10546172c0a88d93078234a426e88330fa221fc5a28a8d0a4a11242338c092a2e05bc0f7826321c936fe55790749b271ad42e58151038e0a8435782a307821f449338b45151a352494c89570e8a364a6d9c8131e29364e0e382a118120a8c0a887d10782499c59c8ce7167630fc01388351ebe204c2e5869f21ca1d840e195170d9e341448c89170906457c6d88c7b020a1b0c3134a77885229445268d5b14ee22bc2794d49889e546a151cd4919fe022483a42a180821abc2e581510fa20a8462a82a31a5135464c58a8d1606455a151c7d11b262a2458691b50a5a455c22d8b0319da37245a18db285431abc15086f902a2172c151867117f31f446df42a18d6a05443e886af0b96371c1508d511026220459d8b451cd6262c546834f17f214a4296848d14f6113c27942a18a2605248c282a09b8f05443578dc592ae4a626dfccdd168a262c54685290a5a542c269845b17f229426d9c87f1102202c41c4d9398ee2cfc581949b084a1ffc8274d91883e21f4440834f06a61f9c24683fd1f81362e6c5887c9b1b02ec4f84d8b9ae22d126bcc0b50cbd17a61db91eb0bd235a2352c6a51c5135c64c589bd02bd14463a2846f0382144420a95209ad70edc1864d678e8a2d626b1d1e1011a06fc70f8ce91ac308346accd050a712cb63a290191659355655781ef1ca63f7c0e18fe09a7b1ad467ac2350416351c69e4c5589ba20cc62a4c8593be06f22e5c1c7190a172c01883d71aae4c1c67a81c7190a131c7af4cf5990a172c0e383d701da33fa2e5cc85038e3d7c25d90d10d6a03b411a820b18be083468285ca91e323c486284712142050c09e8b87001e0a3ca294c85990a01024b8c5010346052499d826d12e21d32642c151190a1f4467a86b51a9612ec6a8c1c71d4234de0a182c5076e34dc7bf4cf5990a12fc67a4c858d6a1abc37d8151038e32148f0808d037e387c3e88d391a97345469fce4b168934f6695846f2a4134e60df8c6b203233a269bc4751a0a15cc29e4d35876e34be8b2881e9a5708d4684820d229d3416237847507ed33a62b98143130923de07b88f68cdf05243fa866e97f3438c1714b19876e3dfa41cc829105e1dba337c3b71c2247aa0e3c1510faa010423281c70cde20e458c80270d5e1be45fc8cbb92be402a5fcc4df19d2337258cc8391116010241cc66f008211940a887d51072009c82e86af038e51c241cc66f008211940a887d500fe37ec5a2887f11021f6c0b18d9b138a135c2688a2305e61bfc20087851a4119be35a81511632009c02088392a122ce462081c70d5e1be47f68d2907c203bc636876124d61c443378e5d1bc920e635a8d05163204dc01381c7008211940a887d50d5e20e47f68d29077633745a28b3d14522a345548525099a134c26c8cbb004e010423281510faa019461a82f31f0e42ec0598bf8997705bc83a8cbb073d341658c81c700821ad46824d298e8a168a682c1371a0a12ec86880ed2ada342411a8fdf032e065410680870ca645841fb868d0597)) (q (ReplayFast.packedGroup 6 0x15a441688270aa620842a48ad894f71b3c018846514522a34600852d090a23dc2009015129a1b5420e8d2a91ef0bb4179842700e613cc5038a7a8fbf15a40a88831105a209c23287d3160a2bfc57e8a29151a2cfc4a88c010a5a220438087850c5e0bcc5a88073000d1c062428821121612e453b88d68da71a9c34e856902a220c4416803108ca1f4c63c875b13962b3c5a28b650c461aec04f8a5f11de2d440af89c514462204317c7850f02235c45d842d05d90b0e359856902a20b0c41a803f87e21ee43e285b71c962c145a2887d007e18462b486110fbe1d6c5f388210da644fa01fc1510ad220d42db8e4b168a21f456783f10f8a1ee408b81870c4e1c64389923f1542356c2c887e1007e012c0b08cc7070516de0a88569106a1c042db87190e2618ba2dbc1510b6e3a8a3dac19d0f272d6468443f18ad20b566a581508587061c0b2844323d604f40a194a281970b0c16a80cb0d6615a40a887d30062119460a918a81970b5416180cb0b8615e435983f08d330f4466f43f1830e05443e9856901424dc40b78835020a397443f42d58f2605442b485790196170c16187d307e21acc16a43f1906a045c73642d5858600c423281510fa6032c2b481870f3a0b541f888f700b6033c0078d41184d0b5616a869921160eb216ac18700c21ed416a85a9086a1a3472f499d8656085247bc3b50f670cac84543f1872201843da82d50b520fd41f881c10d1a458413880d304291e7626690530a251a6606a813d1b590b0e359818702ca501c3c985790196170c38083b7030e05942b4949d1e8e3844148828f07ee47ac8a482c300b61a623c9c0cb0b8615e42b481870aae045499386228e0305442b48835022e18942dbce4b159d07568da81510ffe2c343b78ced118e033622d852c81971acc065803108ca03340c380a1006215a40a886090ac23f744ce8e48819b061c304855d0ac2424406581510fa615a46a581510ad2032c3e9860b0d9e156c0c386090b6e075406646998f6616a20cecfe10e020672066c13d019907562b48187022a31e40ea40cd865600340058e890f261ed42d482d50ca21a541f884351de1032e34c8579030e1824305855d0ac216dc84894070d661b3c2b480cd0e421c6438980ca8c5f045c0a880311a7e001405f815f138231dc6e48c6115122d0c1c191b510fe1e7415f86a71bc5032e0a880310ad202cc3178105019604f441a8d3f0c4a2b3c6738a8d167246d443f88d50d4e14b456c945111ed18be0598151006215a4717862f022e34fc3128acf19ce2a3459c91b510fe2354353852d15b2193ca2888c70e0934fe69f8ddb82a221fc43e87b90f8a52c2066c1510ad21d6c57f8d0f019a3a8c56b84751bb53a8e41a81170c5123f647e8944819b05447518105019a18a441a83b706c53a8e0a88ea3022a18a441a862f876e18bc1514ea39c5e18a408b83b70a264a02717c835076e3a8a3aac0a3280d1a66359818702ca501c2b4871f0af2054434c8e2f19ce182c57c87548d3315e42b4815110621c7c34c860a9c5f20c4a4c8629020a045c8f588fd88ea2b5a34cc6cf0eb62bfc68794990c52041408b83b723d618be1468ed28ad3061c2b488fd170d15a60c385690c5e50fc42d462f830e115c2ee862f0b7e061c76445699d5615a42ee85db1c5e3b340c3855d0ac2157c329800f0eee1d1c45e864700ae1a62766ceab0ad217740c3943c9d931acc6a04eb58f3e2cca755ce2f030e3aaa717ceb50ad205440138ec903061acc7174ec9830e347c0c3855d0ac245fc4db86468ad317742ed81870ad13ad60a88027030e3f54304855d0ac245fc0c19311030e47e2756c1870b3202445b08747166a194a755cfd50e8e194c748c55d0c1139de0c38e7688af061c013860b0c1215742b0855f0c1e06048bf89b708ad06de3a38fe1036e194a5fbc1870bb617746c18bf69d07061c0b2803102a216242248d549cf3061c7f44ac7958e14a2736cd151cbb12743124861830e165c4308b609ca3339c3114e49877603bc0c3912a932712f440989929c8f28ac19343eb878a061c9db912107d538fe46f83269c6f44840bb4e33a0fa394a717c18728ea13f2711c1870ec2357e6af8f1c9c3b061c37d92b49c1312fc9394e018b522cd217fc2ff1b0537ee03881629be3438c0af811129593786009801529c208924f8cbd31cd6089410d834b0daa124c4f84dc7830e0284076813702dd337e0c3913c99a34c240c994209977061c0a8838d0c8e09b413785db0b2a166489681cf08824ce2658d1f720b1318e0c38165196217042ae9274956b388c10d4a5ba9b6475a2ebcbdf0aa5126623b82d392da1d3a131c8df03ee139452d849913fa2e446fc821b1b3a30420c3c1870081071e839881e830f098c0e38151030e009c3e882d30bae1abc37c8ab50fb620d443f8b45151a38842eb8187004e05440e382630d5e0b4c37c8ab50fb620d409287d110fe2d144d0845d09b6255459c8c4119ce12d41a394710e621ac44a08ad111661b1c8e28ab714a52ad635787d10976318c65d45d7830e03bc0e383cd02a21f44013826306c60c4466f812509b620d4668895485a705440c381c705a612f440985d7078230347c945d782a20b4c3e8881311022ce46738b45151a268459d8e6b097a061c0138263038e049426d883520d206d422e8d490a4a) (ReplayFast.packedGroup 6 0x21fca878552886f05440c3852d0a52113c22d894d091e123431788ef10fe3a046f58b3b021604445e984368c5f001c0a8950f101e254a308c5131ca606fc0a1901e8197032c3044569800e1824057804b0b6e00c40c38afb160a2f4c4c58a8d02c637c429685290026113c22d8569129918260c383c1227902be00385b70096032c0a888310e3e061c0b280310d3a1a9c05787b90f8a23544658e2b0a5a15e45418ce718821884128893a815f1a740a880310ab633745a28a8d0b5a14b48408449015d16de01884bb21a2358a2d6d50b0b5906762698cec8197054406587c50096001c01881870d3a1a9c46a85b7033a12ec2abd1db0a5a2a145448e6b18ee438c6f88013002a0d2c1a987e113e106762898151000e061c0b2819d0aae1c443898a8907e2027c59f83a311de2eac43e45b78196235434e81510f8a1ee4025800700621c7c41892831ac612ec8ed852d1b162a2c4018b011ab6532221bd2ff0435032e025800702a200c4065887f168a262c8718a8d16762f4c21b8557097614b4294815f02c6113c22d894d022225f42b4c48f0435155e289818702ca00c4003819d0e220fc422483a321a214b221bc69d02a2001c01880cb10fe2d0c5808b45151a262c59d8e6b0096061c38f855b0d9e358c25d94092992058c2698a2d17fa37c21f8c1f115590e8e682820d16f608c2065c04b02a2001c34e86a701961c4c30f809f11de373ca8740cb8d4e1a740258151106220b441380070062061c0ce84bb0196543c4078b3b168a4b54735898b1be20d5e00a8352833b001c018818702ca07c40ce813d0286003c8e593090326112412b928304610676289819d22c24b947bc42cf84b637b2025c18702ca39e40a4804b18c649dc30741d5830e4a340a8838d25c645fa065cd5b02a2532404f8afb160a1b545e9898b044a08840af8163002602d401c865e8097061c946814908ae1914748917e800f15a400380ef01ee012c06587210d660454707803118f21a743538c7708ca1d6c54486d51466361c29640cb82a215a400380ef00961f4c6a586b3009600c42328151000e03bc3e98b87006e03dc2b480cb10fe3a04a8a8b45167a01cc4c58a29151a25440af852d021612ac25b8a0717be2944508950b0852516447b40cb809600c42328151000e03bc3e98569104e20b441880cb0e32187c0af89c518ee37244a88a891686300429685d111021c043c088d6819715a40a88831104600c4003804b0fa611943ce8b870286061c04780cb0ef207541ab8e8900c238aa0eac3b31a360b3c75340cb8d3a05442b488ef0096001c5c3803701de03dca648c7902161f7a025c477000e2e1c01b80ef01ee15a402587210d660454707869d0d4e270463b8a0115122bfc8cd875b0daa420456c8dc128a2094c29684d10689012e0a8800701de2e1c01b8569030e00fc41a81171c761acc4e08c771b9216dc1f88c6119ce2a2457f8b430f721f148da887d03aa184441086270fc21c647b88382807f2e1c0c38091058a0edc0a18dff007b0edc2b991bf0755001e23b803d104615a40a88007007e1f4c43f8b45151a012c86c86b3030e3f740c38561001643ec3f98608809700f40c380070776195c1b19047074605c201fc007030e1d52003c03d104615a40a8803f0fa621fc5a2898b0f4a38ec003403f807a15a40a8804b10461acc01f404b876e00f40c38d6906c63a9475b8ea1051a0a441ce83a30652360c4c8877707ee1ebc21b8062807b11dc359804b0ad2054406587d308ca305401e918a819700f40c380a1280d012e3598187007a032c0508f731fb900f62b48151009604542ab87d30d6600c4232869d0d4e1e945828b4516ca425475c887f1102345457e878502be271463b8a23151218bc17682f314662d5c01e847e8aaf1acc2b4804b022a061c2ab81510f6a1e9441a83f1159e2c145a286291d1e21f43dc87c50c211ed60c381650062012c2ab80cb0ad205443d28b910f6a232c2de855f0886172c41884df12851ed6025869d0f4a2d1458286a702a215a443f8cdd11022bf422187790b97172c4a247a58ad21b4e08a89ca8c3b1ee43e2876e8587466c46380cd118e364c676404b8ad2054416187d31a960b0c003c6b30f6a1b4c018846502a21f4c2b4869d0d4e001c5828b4516ca425443f8eb911022bf43c2878111ae17445438a230c5e0bb45ab842d009611fa2e8c465180214b4214848509e622ec5888a78800f1a9c34e87b50da605442b480310fa611943ce8187131628a45468c010a5a187443f906116722cf45a186cf19ce254458085d102be041408887a50b222a745508007299201cc290884e8f4b1da43d487a505da0bc446b840100e624345a3461d8c3a057a3dac151006211943e98a7b2a2a21fc5a28a8d0a5a12145148b3b17a615a438987190e3e1c443ce86a70eb2272c3278105021604444f987b5131a23dc1048019043929ee2b4861f02a220b438987190e3e00c423287d30d4e027c52f88ef16a2272c5a28b6511021e0431788d7144622ec543842918011b4e0a887d30ad2061c369887f20c22ce434e86a719ce18a431085d102221aec327898d00e63a02369c56902a220c4416882700621f4c232879d0d3a1a9c3698105021604443ef875b0d9e29ec5a2888115fa1e1442794c9140e01cc8d48162909f213c3da4afd82a2)))) (q (q (q (ReplayFast.packedGroup 6 0x23bc3b7809f251e1afc35d89c10c46280469280490499033e3598027015e0544003802b0fa600c423281d5168a1a7443f888110460a8c06784bb0a5a2a145448bd318ee1a9caa480f3a106027a067c0071026061c07980cf09f90a8e01580af04d7436411bca8918ee3bea079c1870ac203cc69341d580561194057800713162a345198c010a5a134425a9132819f061c2ca85991ca64162057c6b302a2001c01587d30062119406780af097614b45448c77167e4d0443f9085106a2e8c01340af800e00ac0188151019e0f843e98187227a352c0a8803100561f4c23280cf0b12061c3a680af1ca616640a2808f038b39dc66c40af830e00c40a8800700561f4c05789b70ac2064c6938d0911021c1406ecb45151a515a057c151006200ac3e98465019e16243a680af0f25033e015803108ca054400387d3030e033c3ce81c5097614b45448c77167e4d0475c8f8b0ede4a3c050813702de03a406e9075073e06fc1f983f5230e11e4a7541c5819e00c4003802b030e371c444870503aa4acc68486110e3e07120eac007019e00ac0188dc71112064c0ca8197060645843888f79038b054401587d3030e4254418855b168a2ce434e86a704d6262c6738c410d7a1aec947893b0c42189c55288af02221642067c02b006211940a880070fa6061c01380cf0976476c296806515122cfc43f8fe903a9033e0a48187288e02bc9598d091ca606fc83e859900c60e9c59a94f6815f00c40a8800700563f845d59185099a07fa015c02b015e033c23b81b7804e054441a8125000e1c8426d81b7217a12ec5428a8315122b1c5e98ce7167e0c5431395491bb506de0138151106a0494003872101da129c5448a0515fe1a743538e2123364d9c3ad84b51865033e35980af01970f047c940af8056001c0a880cb022602bc39088350d6600c426d85b71562182434e875b0d4e09ac35f86bb26ce344431340af8d6600ac06581130062001c26d8ab11cf2061c0678557015d033e353869d000e054425e8e2115122a2c59f8b01289e4142065c6b3000e00ac01881b7022a032c25d8e0f1562270c63b84d709a21a743538bd3151255242968ad922a9032e0158031036e16dc2b481150e42182434e875b0d4e09ac35d8747015e032c0e28823264e3a3a065c705030e059401580cf176a05343d288eb00ae032c328877312464574455847503d1032e3ba87510ca6032c746846f11890716057802b038a1d443469318838b1c140c381650eb208dc2b0855f229207145e642378eb2061c0b286d50ee6395c2f385bd0a1e0a8c349823705ea256c696891b0f291b563ac818702ca1b543ac818702ca1e042de47a58a1e14240ca8eca8f03061c0b291490d26064c01a80cb0526143a3acc705030e194c2ae81970cea227c451850f046e32dc16388c501961dda11bc23718391d1e08a872102a2001c0c38e5302be00dc4e08dc919ce2d0c74786232a1e209c4168d24838b0b140e280628dab1ddc2cd85bc8c1300ac08a8c788b6f001c0a886090d3a430c2a486a70586027c5448b3f0b6d182600384bd02a22c1457f8a8d167e465c2dbd50f11de42c22b4c1150e42054400383fb09be20c443a85690d3a1a9c409905b04d61afc35e8d451f4625020dbc031000e00ac0db84bb0ad216dc30480c30f3603e463b8029151235fc296460990ce39e40c381650c8a1d1c303d2e30ca516de73c88671d5a061c0b2802b000e0544303864516c21e6c2ca85b729e9181e0c387470ca607442ae866d0c0d15a60a8800709be21d434e86a72812416c54486d5167e2b6499e950f28f22f9a0dbce79030e15a443386091c6606da304d50716c216547f041b7830e06da2b4ce790056001c0a8887520b61b3c2b4860a886f085496143e58bb630bc32241a9812216740d442d98092349211bc7fb076906a6162814320f500ae359802a819721743fb895a80970b1416385a8805700ac02580cb01d241d40df818702ca2abc6f6847525c606a2065c02b030e3f740c38561219d012e0c3802b02ca03b411b402b8096001c01880cb086e0b6425d8759086e061c0b2802b0c06398a015ce79000e10dc06582d920f20544025803107ca061c0b2802b2062216a015c74d10c239c44db802b25890b660c381651ca606fc70f91b31bda089c16c44378096001c01884370c1212ec3ac4609886e012c01880070eb24344304475982a200c471d8d4b18ee23546ea47558e262b62304c18702ca34ac2378d54886f032c025818702ca39e43a684370c16182493b885a8c5f3b9c85b92c48c13001c0c3815116c24a2c2ca815f0b6f536465a44378e9a39e40c384370c16216c96c8fe0886f061c5b086450b2a26dc7f09472819705440258833000e00c426e8993030e059421b8e79019615a4558810523ee318c7158cb5207915a60c38557a16e394a21bc04b00621374003811715623a0c46a88cb0a5633dc59240cb82a2012c4198007006213744c981871cf2032c55881051961032e73c8151009620cc003803109ba264c057c7050c15012e02588d5086d012e0c381650c1202bc06586110096001c2db8557006110de353869d030e059430480af019618442b4804b000e16dc018862f0e261d6404f8437150a2a245e98c77044a058c380c0131be118be353869d02a2001ca64875b0daa2b6421b8a89167e) (ReplayFast.packedGroup 6 0x131c4098151015e05143e98007253225d44b881f30312208c43c8b3b17a6169c1104189800e25d40a483e502a202bc94c8971225a14040188027028a01ec65d83b50552310a028c007030e062439d8d1d206e05140c38189019e1c4402880af07720544018802700f61f4c015819f03ae098c1278b871b0200dc2cc80530c8636b41d985c30622133470382b7047620ac45794c510f10ade412947f11b6369a11dc02b015e00c40138151028a1f4c234807b0d4630443568ad914362f9c80a888f05e651ec51389f9138a27a410d823b1e65098e0578031004e00ac0a881450fa611a403d80510d461ab40eb8ad9030e033c1dc84c5096651549cf88b3035e093c5c38d81006e166402986431b5a170c1888e0718220bd44f389e1167e28944dc947f05e60acc80a424f830e001c754818883af061c0c480cf0e2200ac02880af077200c40fc86db11ba098c5c38d810b32014c32183b30b861334532903b1412075c1274263830e001c754419f828a061c0038189019e3c642ae873b1a3a1c440578031004e00ac0a8807b00a21a8c1dc86ad10161ffc3028c6d0b8618d45c3803700a636b4188819f10562f945f38d0302c6027ca4b89c103f2298a0c4c051030e001c0c4860f0abe033c1f38b87245a551a0cfc151004e0514057803100f600ac70386a30d5a061c3ff819f04c60fac6d18ad914be027c6088a1b17ce2a74503858d07ea11544fc8b8b056d11560578031028a11a40a887d312a22b9c159841687eb05440578031004e051403d84690fa600ac799902f138a2424a3d43eb83f21ca46fc86db11ba40e20cfc1510ffe02bc018814508d200ac3e986ad098a242c482819f1b46419c5af88d6833f2414487802b02a205143e980af006207e43948a6320762d6c0bd8a07033d0f9e01380af000e013c636418983120e9e0678187170e36046e64189800e01440578027009e1d82028c145015e00c401380070a021f240678051170e1d4c0c48bbe873f204c7358c3f069e244c4498f48828b061c0038bf7028a347439d859515da2d841cf8457259e216a1cfc1870c06494a0a2cbf7030e001c0a290231e310bd60ef946b08a90ade10d824104863692126c8d71252244a0eac1f703ea4e920c5c24d1272092a09fcdf917da39ca057c027005604fc0c581d520f20adc4398007015e0adc0c38f190aba1cec68e8d410bba181215bc007015e061c9718f1883ab062c0578007030e3c645c385991dfd071625584b71499062e0c380071d5202be09f802b004e02bc0c38007028a1b3c68e86f90cee165425f8cb9094616fc54480651a8231dc0ac81050c8104fe0c3800717ee04fc39d8f191a3a408a0a3c107221904fe09f8bf7030e001c0a28d1d0c0616549298aec828b001c3b0413f815e009c0158187000e0e9c3678d1d0df219dc2ca84a323c902be0c38007015e03b468e86010b2a44948fb40f7800e25d40c38144815f001c0a880270056061c05787d308ca03b468e86f90b2a12fc2df8cb900ca2a145438e6b14460bcc139818907ce3c947e78d691026322a076c0071a6102be003818717ee0e9c68e91f7027e26dc6c18c268057001c0a880af0fa6051c07680f71ca600dc0c5802b006211a403d946f106242548e98b4516722cf478f898b145231044b6815d0f7a42ec17886a3022e26345ef8a1b28f6488c448864f0e4a49b2015c02b015e11940a8814701da062c07b87d3022a37ac0af8827105a31dc6e48a891686466c600852d2682134425a8d20805705440a380ed031602bc00386fb00561d843a288311d09062e0a381871ca6166400382f51dfe3c620a3c0070df6062c0a381c507d6020c71141c58316001ca378151028e20c401880af0fa601ec6758007030e0bd437d8d5e8317062c0a380af08ca05443e9905d05ea001c37d81870389062e17a8007030e05440ea8f1e828f0bd400382b681eb05443e984df1062554c60040cf800e061c4e340af800e061c0a8839f015e51bc06780ed01ee394c0c080910e9e25b4a828569028d033e0a880af000e51bc1cf83f5094e1f6c3a7896d2a0a02bc003946f07ea0e7c25382f529ce0efc06786fb046a3424a5b8c1f01ea062a253c181010502be1cf80cf000e1bec0c382f5015e03b407b8e53012215a408a84a702be31dc544942b09be257c4b74569830e001c78c8599166902be17a8711019e0e7c00386fb015e136ca158a831402155c86a93668aaf001c01381810e8102be00386fb05ea0e9c3ed8187015e071639e8d88828f061c0488599028e071227ed49f094f054423384bd0a5a2a2463b8b3f1bf623ec871950f0bae42c21fac007030e162a057c39f022a054406781870e62137c41880af2856523c3dc87c515062a246738c4118ee5264a52894111f61fa469243a7800e061c5aa439f800e1bec0c382f51e3a15741cf80071c450e7e72980910b810bd600392c88547061c003815103ab1d1478e895720ad05162cc814519b106de39e8606819f061c0b280070df61d848f285c10d1a3f1a057cdeb02a100ae70e80078d6602bc067872102a2001c01587d30062119494181d5036e0a8c25d852d15122a2c59f8b01268221fc34e88ef29910a8e0c380a101da05bc8c788c283ab02bc067872102a2001c01587d3030e04540ea8acf160a2d1434e875b268221fc7c58eb90d4e)) (q (ReplayFast.packedGroup 6 0x45c26e8ab10302061c003803f170e268c0488467259900fe019803f000e1be40c08e22807f00cc0c080af00a100ce003803328de001c01f803328e1029e003895f0df2061c84c85c0807f054401584bf014e32e45448b3f187200fa02ec2a9076900fe015805d014e12fc65c8a871446119401f8033030e001c077838b1cf625e44618863007e0eec07781510fa6061c0b88065208e0bc41959126814f00fc01981870146029c8fd8862814f029c409803f078200ac25f80cb20ea04cc162910b1b5a119c18888a4819700fc86040a7807e11aa02ec02b097e054401f8033000e144c3a2813719be09bc1e083bb0fa6119440980a7285a2a145438a891cd6288c59f920902a200fc66f83c10fa60eec0198513026e001c3a2826f04da061c065816f20ea0d3c02e83111d11032e09b8065208e0bc406882a91d11029e00381c321c900fe0198007007e51bc021c007004e383c4e18bd3187e31dc5448dc9168651c40a88027005612fc6fc82c3184a25848cb8b7509a223a444b88ef297e1dba01fc033000e00fc4539298807f001c0198745004e00ac021803f0976084c27e403f800e00cc3a285a30086119c0a8802b004e12fc2968a8918ee2cfc4b0803f08be21fc3dc80a6807f00ac0218e09007e208c065802b0086119c25f852d151231dc99840cb8066110c4a240438056001c01987450a264a644af8761097e1b3c68e81c3083100ce0c38033031203e401580cb019e009c39881511062137c233940915062a1c5448a011882288c59f910f1b76287402180f510062f9c0cf806d00ee2f7a0cfc1510fa600ac013910f1f0e42ec4328d168087054401388310196137c398802b01f250245418c4112822364019800700861be40c380a30782067c0b8907501d20b146498ec71245067e015802701961cc406784df01f250245418a01221e00cc08288c329b6094c008836681f300cc00380430df2061c07783bb0c1631b48708c36819f00cc01380cb0e62001c02186f902a220c401581870062028426f90771f260f04a0487d308ca03d45418a87101e200c5008c41144639ec8878dbb1286230c5f388b302de41d401b955108e62f7a019c02701961cc400380430df20544418802b030e045406780311d0a00cc6f581cd1c1e1ee43e28803138627045f38d5b17a628046738ab7294a170c52d86050c161394275856114a203e40be80b32a0252ba019c00712da1be40c38033028b2e1c048896e819f009c39881511062137c70789c118ee37246208a891686250c29588cd10fd032e00380430df2061c0658cdf0ec23c7482b816b030e001c94840cb808605440d180270056032c23380cf0976476c296807100ce2a2463b8b3f21c626345f440cf80860544065802710623a1401f80070df2182c01383b70f660d8a065c043000e1be40c3926b25c2033c06540f790fa038e6c5957e819f194400386f9004e00ac0c390570c0a41e495380c90eea350470040cb800e1be40c3876125c24a640a881a30546038c6274043830e010c06780f7019605140c4c3c5165e061c89141458056009c39884c71026054441884df08ce2e1460388b10f8a0d843768dbc819703dc06780431026009c01880f5019503de067802b0086131c409802702a220c466f83c1078a1f4caa98cb8819f00ac02184c71026009c0a888312162073459d8b45167201447358c3f1316310405788fb1d0a0d3c739910521c637ec0af891d0a020efc1888a07020a28bc04f908d0e5622c43ec8e3f1275010e0138151106200ac0c3804301de0eec7c78cdf0e62033c26f84bf08ce149c5428a8317a631044a088db2432202c07a856c819f0eec07781871c6e049a021c043019d03b645794ce8087010c01880270e6200ac08a8151039a383c40587ff138627046e48bd31402339c5a194a528f22f9c6ad8ab714b613942758a51098a05f46fc8ab4819f009c0a8883100a202bc74288f0815f00ac0138151106212fc233852d151231dc59f896128f2117c053c91d17cd014600381511b8a00c2027cd5308e20edc1868307013a0a34a2540438056009c08a84df25f5009e00380af009e009c4b692990aae0142013c151028a02bc01580270062013c5e0807b08d21f4c00386ad014e010c453929902263ccc4e189c51b922f4c5118b430d460bcc792887918ba1e145f3904d15b2525c0fc821c814f05440a280af0056009c018804f178201ec3e98813098e310c43c82ab055e41c2021c04f004e060405380ed008603dc5c384568087061c02781510bb617f402140a7800e02bc0278027030225d40c38031028a01ec23481510fa61ab45e080cf074e49e407686cf1a3a1bcc33b8595175e39fc31f80a70ea6170c2ed801106ca0c4419f848303120abc0d2880b0ffe356c681819f013d06960a88145015e009c018804f178201ec3e987a6833f05140a887d3004e02bc018846900f6013c0158bc10312202c3ff8f6d1c0a224c262817d03f626ac3738a6683130bc48328382809f013c00386f9015e4e0a028c0070df202bc4b6875e809f02bc0188145004e00ac0c3800700a21d04433804f074e41e4439901a809f001c05788a725321d04013804f0ebd01460578031004e051403d8469005605443e986ad00a2204c2638fa1146a09e40c486a3027e027c9038be5034a3cca0c4c02b00a2) (ReplayFast.packedGroup 6 0x2f541d4829525a6067c1fb402f805e0a4c18181271a3500be8e8800f005e34ea054c0e9097a03e40a282c5196e221c42b8c8d10b22f541d4877903120c3c03281a507ee0fe40548d470166001c646877910b212f4409860d02c637f420f89c319f229447358abd145a283c1a78353064e0a242e385470be902a603284bd015233e46fe41a5800e120c0548d47033f08442f180d68153019425e88130152386497c8dfd0022270c54a841f1cd6326490b8352831303a40c3c4bd0892054424188130a5a18345428a8900ea39ac61f8c77069e0d4c87182e1142228bc1448327112648720aac8851a35054622492f91a0905160a28151191a0a5c14a8303237505461d68dad0ae60a4c1814145860e0c2422480650c1903e607484bd10260c441a78a3b1cd6372454280f9196e0b141638e19028a34141fb82d7061e0a5414987770672003a0a2c337066a1ddc07a92d2824f133429440f981d2204c25e8311069e28ec6e48e6b150a03d416b830c81eb112429640ef876e0a3414780ef0ae60c0c8de40e981d20edc7088f4707ee35a4077ccb70ae60edc148828f060647ac1d588630c1e0cac6408869001e1ebc0e482c90602018a013c3b71c22009a074c3b72299034674e8bea814f001c2e388db15d5010e1488794807f38f400340338886009c015c3b7191a0a448e78c1e804f15cc1db91650bd1001e01f800715ea00fc018802702a200cc41a802b000e010c3e9846928de029c40984c710f23e8459d8b451cd630fc5149107220a39cc067cbc3015f1a8c5ee40a7807e061c05380ef07a2049c0bb8ebb208d029e019815100861f4c01f8031004e20d408b807b2081010e0a8803f0062009c01988350056061c05383cb00861b3c06880af024a033c70780f5138627044e28dc90f721f145e98c6113ca2d0c5de89610ede356c4c78a3101f201946c180b301d225541c184e714a20afc230948081f300fc0c38007014e010c0688d1d079616fc613859b0b3a1d2400740f580660b5401340d1800e061c68e8b870c06024491840af804e00cc053803f0d32045c0a88007030e4a6445380430de6347436783cb006200ac41a80af0f721f140af89c3138227146e48bd318c227945a1858112c21dbc6ad942f131e28c44548e5501a201946c180b301d225541c184e909c6294415f846102fa011c0ef40e986220c948168493044103460c385bf0b3a00cc0138151000e00fc0c39299114e0da439f802b0b7e309c2cd86952292003c3bb84a506661ff2057c0270066029c01f82d50d31029e01f8187014e028c1eb817702ea41d4074805b00b22d047dd40a782a200cc0138835022e540a021c0cf0066010c01f8187000e05440c188a7028a001c01f88a7030e2e7a021c007004e061c3b0873f1e3a157477f8c6d1e1e167c5c3403f800e010ca3880a708ca05443e980430066009c41a800701ea02bc68e8677007e049426d90d915062a1c5448a0118c2254459f8189132e0e1c43c8c5d055e202c6ad8b57013e196c654403f800e03d40578d1d0cee00ac25f80a708ca05443e98033004e20d465c8a87151227945118b3f10f2317440580f9178600fc0328f251f9e41343b78c8503bd00fe01f818701ea03bc06840f9800e00fc07a80af0de6061c0509377190d03d60a880a70fa600fc0198027106a204c1f0887919be43e45a240af805612fc0a880a70fa600cc0138835015e049426d90d9158e2a0c5448a0118c22cfc0c4838710f23174157880b0ede356c51880f501f21cb45e240f9804e00cc092802b24ae443c19240f5807e061c0508154814f010c07a8187007e028c05340f581f2054401580332ab22a0c500818915122cfc6738c61150a30fc0138835024a12fc26d8ac7030e00fc05180f51026301c0da8315143a44143dc8d5b0b7e15e4a57809f0e5a18aa0c4c02b0066009c0fc872726cd05560218187000e06dc3b040f9830e00fc0518007015e34742dd80d19a9a05ba057c0070806010e0198151004e20d401584dd008602bc0688731024a43645418a0118c23104a6d910f24ae450c4aa8d9d1bca36ec3f58207054a239a068c007015e1be4021803f0066054466f876707c203bc1518760815f010c23281510fa600cc26e8027106a00ac00384bf12ae14945428a8315122f4c6208b3f10f2317440580af0de632b43989218808700cc26e8151004e20d4015800700861be406880f5097614945418a89140231846208b3f143a03e4398812529b611746f28dbb036a3ca447340f9800e010c37c87610056010c019815109ba001c37c80d101ea12ec2928a89167e2a0c6208a851cd62f4c01388350e223c746f286550f621af4a9b40f5807e033a068c187007e028c003844908ce07bc3b081ab0e22033c9488033004e00ac6ee8cbd2179033e0c380a301de501a021c187007e028c01984dd02a2009c41a802b000e12fc4ab80430a4a2a145418c3f1402318462080af0d9e1bcc95c8cad0e6204945c28ddd1b760e1c4598047057e055450a880b14d502be0a88957000e1d9a021c0070892119c3b3876503de1a4468e403f807e033c23280ae807f001c01f80431a51033e0158027006612fc2968a89019731dc71d40af800e00fc0218745030e112423381651a7607bc3b0866d26ed00fe0198151007e01463e984650b1100fe01580270066))) (q (q (ReplayFast.packedGroup 6 0x414088810b01fa0eac64682a90ef24b4c062826d06e6261217ac813097a0bd426c83cb074e36da1e5c57b0e56363a17ac525152a113c17a43a7800e1ba436b84bd09a613641d343a98786010c01f81271efe0e2c40984bd005e05743de8105022203f4646877925a6031c06283ab04da261415483738e223c740d5865506e61a7c0038d4f076a2b0422784d91166293a1b9c00710261b5c1b9438b805e208c7ec80fc85df20f441b869f04c503f68b28d1b018e472a021c007007e204c25e8127078600bc2248d0508ea120c1068a7116f60ea47c180fd00860f2c0ae82ef138631dc55e8c3f151217ec48b85250a860e2a1e5ca71020a04448b087111e3a19546de84d90d3e0ed60038db71bce353a07ec007041a031c01080fd22d2547a1d4c03f024e11d468286cf148d0e9e00388130c9e36c4676891305020e2e499843086e713ec74b851b0d3e0dae29a8d748087208c41e883723da05744e18c77187e2a2429284d91262244c4478a6c807f0f0c01780f11d66037c18182c5007e15cc6ff86b51a8d00fe16283c322ca0eac6469513012e00fc718804286d305f4a098289141a27b2017c02f00810d9e1ec89671aad0cfe00388331c5224f438a8b73041e20044734335822e25520e4c00718ee2cfc0e48b0320222034842842510fd0cce204835283f7119c97c402f8d5e00ba0ebc3cf11f107260038c77167e2c0c4409011084900be00381d7005e1f4419981fb09aa133c0e48335096e0cfa19ac0070fa235445a2888110fe203441c8ced07f2116c2b7860c83930cd4003802f03f6133c26a81d70fa220444408b451316072425c8b0314a507260eb802f03f613742668c0d036f06dc68281c883f7001c0eb87d1005e07ec19b84b709560ce4227833fa32233b46e48b43110221fc40688388673001c3e8852b2a2a2a2463b8b3f1606530219bc0070fa235446fe8ad5168a01d4440887f101a2e920fdc33303ae1f440fd83358dfa34f20fdc00712ea20444408b45151a50ac43781fa8667075c3e88d4b005d0c1e1068d0486030b8452941c98a2221bc0e48f0923650bd690d824e83af075c5b542df80fa374216ad193054b2ee41b18d690eee1fe48d641d783ae0a944b19439000e049c25e802f05aa27ac4e18e3a85ab049c01782d5099a0b2414a82d780ca548214ac4cf09aa045c25e881309de270c4e089c51cd630fc673834f06e60dac16b869f000e204c7358353157a045c6a782950dae1ba41418c8908610b5e003857f133e363c31286850d8231ec3748c88859334141068e6105910b56093802f056e0194035807505761124a8b82c999923b8215dc4bd0a4a2a1434f8294856f001c25e881309de270c4e28c771cd630fc5548a891e2a46dc1a985251a922a546768c9916ea282c62482890ede151c3df857d0b690a9600381d7024e12f401784dd05460a944f58a8507250a964ba82a5040e112468284750a4a457c2b78a8918ee4c3a152c1c3282d0a8e26e84bd022e210c90d823b00d601d414a8a41150a0e142928d49152a3d2214ac007102639ac55e834f1a9e0c5436b82de84771374277823b18ee2a246a441d7879e075c14a829792c6300a14ac4bf005e137473a8ad5022e38442b7421390de25d40fdc207139e34146a3952d22bd075e35a81fb10de0f3c0eb8212852729045228c3f171a093a131c0070a8a150c670423b800e045c421921b09de270c4e089c518ee30fc6308ce718822aa454483870a4a2a5411d824f04c615f49eb85ed0c49098e00382bf131e4e8a127c0071b6e1ba4908893d1192244a11dc0071086486c2bf82bb0c4a08ec7c18db7259617b42da423b800e1ba42f58d750f9616d2109ccf50dee3c746bd8aaf239608a475d8268840f25d44e78d472a4107ee0db8d050392070429c8415012e3c720ebc3cf28ca34120e4c1b707ee21bc78441b7841a21bc0cfc0e103d905162198e1108f500be0178040824f119c25e92f8805f1abc01740e98e2238d42b881c30d1d00be093802f07860514074819f034b001c25d881526962cec5a28e6b13162a340af85290a5a0d3c5f8848d083e14c20cfc6fd19e9049e3578007024e144c26680e9097a00bc1e18145102a4d2c3e88b3b168a2f4c7358c3f151a067c2928cf5089e1b3ca438cc8831325d40a4826c824f001c074802f07860514093934b0fa22cec5e98e6b187e06240cfc007097a2054377891f157644140cc803917e2004c6288c948313054467a4155a5e254820a8c6f71e3a2aac4da4145800e03a401783c31c3237245a1934a805f1abc35a8145024e3dfc0178007024e03a440a815125e2257ca8b920e82a3001c40a934b0fa24bc45a281992a2e35c460d84bb1fbd049e00380e91a0a141c9a58b45151a03d425d820d024d033625a80cc828b00bc3578b6a824f2dec11740a99e3a09b2017c0a9005d03e65948326815303a425e88130152208c43e8b3b168a39ac4c58a8d06a609cc07a82d7061d02a600380e9028a12f440980f9024e0544187827301520d4a0a8c0651a8e04f40aa4145897a204c03e8e1925f237f44e18dc91cd62d0c6c84127800e03a425e81510a0e346c339934a81f3001c07484bd10260c441a780a99cd62cec9a5402f800e03a425e881301f2051465b82c5015209cc17b82f906a628ec7358dc9150a38640178c8d10b2) (ReplayFast.packedGroup 6 0xf3c0c28297000e00bc25f81fb01fe13741318e7500ca0a4e2b7819f851a11d41874185833e06140fec96319a9067e003801f005e03fc91c4185803e12fc13184d309b2067c0c289fb17a631dc542815f0a5a042c54a8300830b001c03a806b04c6136426984bf03f61bbc110818502be270c4e08c77157a339c544852d152a4e643928b2a830b1364269810b030a0c020cfc007005e007c13184cd097e07ec37780ff079e07f40b1844913862f4c55d822102f207cc0cf4263800e12fc0fd86ef1cea309456a806b00ea2a145418a8902162f4c6208c7705c626341d8822113de4e8c41e88af225e24f439288df041107f600384d909a6133425f802f0dde3e0c07f81fd020a0444085826314a633b452683ef17be28545158011057a0c8407d832b1a36208c14989fb13fe09349dc4293800e33043778bdf0a8e28e4564822104121a7c2e28725076a18842be93a284c7001c25f86ef1f06224c0c289f913fa25445c08915125a235c354869f0f7e340a0c2c007020a133401780ff07f2341c41188930216044426c84d3097e1bbc55d8221030a2f7c503898d143627bc15e82090c9a36d41da8b7d27461efc13141fd800e136426984bf0dde3e0c0ad89c31382262c5e98c3f19ce2aec11086b505460a4c5268a15057a1a7c12681fc8527001c26c84d3097e1bbc2058293122a172449889330c4d0a8e00386ef097e2f4c1108c3f000200141498b2b0c964912149c007097e1bbc2058db50d3e478a131c57d115e2b9a115c00700ea01ac25f86ef1f06149c5428a8317a62af46738c4104c6486c6a7880524321c941154263800e1bbc41e88370ede26342e485b30be50966467893e849b1efc41e857d28c507f600386ef1b6e20149d18be719da237c0fe8395122908ee1e791eb1a3611d41958ad6833f067c78e80971a75067e13680c315ad007e017801f12d21ad437e875f00871bf478e819701c20c1c9a7401f805e007c02189631e36067c032807d00d601d411d8eb3049a13341649520849b0aec2249520847708ec0df9202833f00bc0cf84cd052a3acc35a823b85922aba0cfc02f05be0adc759808d037e2cb2021c01f09ba0b7c0218065033e07c42b7419f800e010c00f84dd1086067c11d84ad0972093440b8805120a03b449e8e4b1721093600384dd1086045c90d806b1a9e392c562423b800e00bc0cf82a301be210c03284dd05be3e0c11d864b0e4a410c2248dbc8477001c017806b09ba210c08b921b033e080c7c182df05463acc11d8449155d08ee003880509ba210c08b921b0a4a2a0c673822b8d52001c299824c84070ed422782f4833f001c26e8843022e486c03a806b0dae1ba43278533131a08ac10184ad097200fc5c48b8d157a343c0cf422b800e1ba436b8817100a240c6d18e97127a2e3c312420389ba210c90d82030a4a352454a829319da0c741c24203800e2a145418abd19ce067e2fa85af0c49061e6f68227033d010e017801f09ba0b7c02184bd10260a8c0a88187020a06364ba8d31282e08ac3db418789ba05744e18c77187e2a2448c88d30a4905463678d30808700bc26e82df01e23acc01b81bf008625d410389b70183457c6824043800e137408b884309de08ec1e589c3138212b425c8abd188200fc6ef8d4f100a2414076893c807f001c36b86e9120e193ca66893c803f00bc1e1801f10ae144c4b1874522ca3acc09382c902a21d7a00fc03f024e010c2b9847501820b5c00f40c18ae6065423a820703860964a8f401f808615cc1fc84cd007e204c25e80c1003e1a7c0c6844f076a061c680418d8a4a0bd4544811125d1007e34f80070dd21b5c40984bd024e193c56c898f13aa27cc0c680fd0a4a113c9088ced030e05743de81110406263460782bd003e098c18c8b0714b1007e40987cb111e0a0c00f8ad284c72f9c6d18e970f7e24f45908b8c830f270c4e08c3f1882093a07ec0070dae1ba43278813097a2a145448e6b157a31dc1a9815d0f7a044429d898d0bea0a0c2e3836a8183001c021857307f2133401f8813097a20f441b80c11f061dbc50980fd1e7e000408882891392057207ed529000d030601f8127008615cc0ca847507f21334017869f000e1ba436b8837107a204c25e826315b22f9c44780c1089e48444898b8316fe262c560815d0c3617d2060c007111e1f2c37486d7102612f42928a85151226043c68c7701660a0c335815c808700fc093804300ca54840038043007e12f409384491a0a11d42418a7101fa03047c1818685eb001c6a783b5158a136495140c1807e049c538869f000e1ba436b807500d6204c25e87070c9e263c4f9898d040a042c1b9852509b20af46d88ced018215143e593dd05022b0c56d40c1800e1ba436b88130716244c5c18b7f0182343c17a438b800e1ba436b88db125a24cc6818e970c4e1efc56687aa86e7001c5428a83157a26a467393dd05eb0c6c126ce970c4903f6003803f024e11d4538844900d6204c25e883d01fa3cfc5628ac1151a2dfc29284d922dd03f601f812708ea29c4224807500d6204c25e869f000e1ba436b8837107a1c1c1318ad90bea2f9c55f8ac10f96223c4a88b7f0499010e01f8127078600bc02182f50292216407e42f5878600fc09380430716204c25e802f1efe0ea44e189c118ee39ac61f8c4115120d4c1a7831105ea)) (q (ReplayFast.packedGroup 6 0x4c00b8ab7043a0b5c18081f906e617620e6c47701ef180c0e680f7086e0cc41d24391a36a104c29584cf14a10cc61c8882309ba39341988a8918ee2cfc0b1815f0b9a51e443e8109021e0e9c5f38bdf00e234c48f28595183510de6a581171c7618ac3dc87c518ee0dcc6ad8a89236a104c52884ab099e2b52209c45b096e14b21c8c391074b257ca1c439192ea13747268331151231dc0af81050cd90cc6a15852b1a621124a8b8c1a85ff257c30340f7839a180c07b83b706160bf410880ef05fe0c22108c3b7196e0b14163839d0bc21ddc1af87f10f5a0a3c1fb800f04220cc2185c3b7099a0e942b942fd876e459416c80ef0c110b661db865d05b20a349e88d8285b30b1c1db865d0cd61eb41468e1108260d7c1958d9481ef03dc30184bb06d60b64411887d16762d14735898b151a0d4c0b1815f21c614b400a811108ce52b216cc6030976059c0e680f701c6144c4af874506d634b46ae88ed11d60b6417e864082cf01940b3816485b323ac476874506160fdc1c8877105b10e46475895f0eee261c49288bd1146194a185c95f0872230445f830b18361d8c3bb42fd89760bf41c88cb7058e0bec1fb88c50eee0fe4a8b92c3086e1de423381f30166476c296806700e22a145ef8a11172d19065d48cb7058e0b6646286970949038e1b585dd1062038a07bc1cd12ea03dc1db82d90c1e0a442f083091b060cac75845e1876e178216cc3b7029247ac3228647051a165c3378e2501921ddc6c182d91bfd03de30180f710ce190207bc36b0c0612ec339882301ed19ce0e68975029219b632385950c5b306c69841cd8c06073430ecefb25e631dc6e484b709562a245a1919b06af1734676861d05ef21fc44083a71071073630182f71c1e31dc6e48a891686466c1ab81cd12be196c316882310c621fc43e87790f720dcc3b78d5b1816465a32dc3b7099a143c726942b060b0a3418287088c5b0edc31683ad076602ac6408329029a360c2db899100b637fc5dc83f71bde1dda316c3b7196e0b1c32e8743051a23ac708835f0eee0cac16cc8a11b2907367078dc9168627046208ce71402137c0e688311c065264a3c83a706e6367416c435789760daca878799232d0bde3018357076e0bdc30788670522137c72683090bc30e7475842f7876e0bdc4af8607099a143c1d2ce4d07330a341848305876e0e641af42f789be393426f8305076e0bdc6b58cb7058e0e941cc85191d62127c1af87770ffa0a3c2f0862d0b7d0bde26f83b7089210cc295851915120ca463b879b1b5a0bdc1af4305876e41cc32d866b01562a9c182466b876e0b1c32e8b991129197665b83b707ee18d47a3465b876e11242958a8918ee1e6c68383b31a360a34209832b190236547084635876e0fdc683832901860d7c14780fa86af12ec31a83570c83257c3a08607099a2ac408286051ea5181e3a0860686af0dac25d84df1b5635c45589409168a04340838a8517d239ac1ab898c8c6b0dac41188671b1636aa301c96d0c06068c7fc836b0c2218ae41a8c7f1c7518464b694388c171fb4193460981563b0a301c2d3006225b40c181131df6270c4e08dc91cd628045a1860306d6543ca308f1310fa20e457988350c12133465583f919da06bc129824b0d8a1a8c3994609906a1d044118607973a0af4302c5952685180e4b68ffa800f27ac00345f98bf2001a300d4e3000d17f69e980068bf72aec00345f78cba001a2fac9d9000d143628680068be72e4c00345f197ae001a14fc29f000d17be51c80068bdb50d400345eb8de2001a2f4c78d000d15d62ba80068bcf297400345e59172001a2f1d3fd000d0db61b680068843108400345dd9332001a299c533000d0ae615c8006854f0a9c00345db9e46001a0ccc199000d114e22980068baf454400345cfaade001a2e6d011000d008601080068b9345cc00345c78e0e001a2e2cd9f000d017e02f800687630ec400345bbaace001a2dbd0a7000d16be74580068b47247c003420f841e001a2cfd1fd000d16766cb800685bb0b74003459ba7d2001a2c9d3c5000d1636a998006847f08fc003458baa62001a2c0c807000d15ee6c280068aef48dc003436f86de001a2b8c593000d15b63be80068ad34ee400345619bbe001a2afd16f000d15769d180068aaf4dec0034551a696001a2a6cf03000d151e78880068a8b353c00345439312001a29dcf3f000d14d67c180068a633e24003451b8bca001a07dc0fb000d040608080068a2339f400345079b52001a27ec5e3000d13ee387800689cf35dc00344e59aea001a1aec35d000d138e6d08006894717bc00344738dd6001a238c6e9000d11ae2a1800688c31b74003445f8b8a001a22bc6d9000d115636b800688631b4400344258b9a001a20cc5c9000d10562a680068807151400343f58b9e001a1f5c5c7000d0f9e2a8800687cb151c00343cb8dc6001a1dac6e5000d0ea640d8006874f20340034395900a001a1c5c809000d0dce400800686d72054003431d8be2001a180c5f3000d0bd62fa800685af17ec00342c98dde001a15ecbb3000d0aee2fb8006856f303c00342a39762001a142c577000d061640b800681ff2044003401f800e00bc00f80ff030a0a12131c00701fe0f3c5f58157800e03fc1e78c8d1d620cac1ce81572a2507ee392943a830b001c017801f01fe) (q (ReplayFast.packedGroup 6 0x466c2fb887f09a213064778a50893f0bfc009846501a2257c3a082d1099a366c0328e5b26850bfe068895f002600c4131850308d201ec3e98163138a37245118b430d460bcc16882ff08ae11cc56c9363086f0dac13c855310f50bfe06880130062098c03d816313862f4c55e89c51b922d0c3e9846914460bcc28182d105fe257c9b142ff8d461f4c1b5827905760b5c43d85530d5a1412168c86705fd034600980d105a20ed4359803108ca13748798c010e2a1c6c54486a7013e31dc34442d18026034421b8465134613746008a89167e0b4434583df1be510de0688181002600c44b686111c7637245a190951fe2522419fce3b13823184706807b08d22714511956b022e210c6b289c3157a2f4c2dd833f1946066c11287cd02fa3db219fc07b08d238ec4e28a232ad6045c42189c118c235944e18abd0b7638342608ca303361f347b640d1802603441da833f086e11942eb849f0e3e1d6c2fe8c9d160a01cc03484d913165144480815e8baf11941da852d1f4e183224fc8590976458a21cc72309be327221bc47701a10cfe1da87d30d6600c423280e3067e058c733815f00d210dc2968a8515122f4c55e8b3f0442141c2fb8d7910fd10de1da86b300620cfc0b1806902be399c3e984b7095610dca288a5117be02e421c8be5074e17dc24dd379057510e643f9061167638a455e8659060110de23287d32a1613644598a8703fe32744a8869d0d4e0e9c38a877f11ad0cfe3e98c771b922a2457f8b4318021d6c49c887e81a303445b580d104c6004c26f8c01151231dc70780d110b25052185ca3717cd0bf65db8cc484c725a44bf420f878e44e2068c0130fa6034423280e3041e098c84a8831168a5454740898b151a134c26c807300d2057c20992f684c7004c23281491a62306c72d86152309083e93984b7095611943e9807b1d0a366c96a882b104a136407bc3a71a41038e23287d309be07fc6008d9b2a2a0e9c1b98a8900e620ac63b8bc917cd03463e9803112da068c234807b1d0a44740cc816325aa208c415882505520ee44e283a714d629a46a989e51446285450582f304e60d7c6b4832b190203ec5d68011111a17c4a40947a8027004c06880e301ee0ed4107940d1c7631dc5448aff236a1d6c34e86a70e262b6410cd45122ad083e07b83b501a2497400980d101c603dc10783cf0d663014722940f136e098c42882191dca0a448a3870d0181083e26e83b50976437ca048ab11bfa1c5438d8a850212083a131c0d101ee004ca0780e309ba0ed472285bf0b32003c44380b31a1a12ec86f9409156237f438a871b150a083e08792ff27d503de00980d101c603dc8a584bb25e62daa0e6c969234503de068801303022daa071c01328865092068c01302ae0ed407b80d112ba507c38f875b15f62f4c10780e30399083e4ae8157076a1c7c3ad8b05151a28244c58afb157a2f4c1e1811509be380c0ad8ab1221e00ec0328c13096e31f4a568011002e0c042e18263191a083a131cbb91d620cac07d420f92ba0f0c727820f2716146424d849f1e8e1ff407d877701860b1c6b9420f8786341c32e8e93015632041948b1b0299038e1e18e4f0976083c0718c8c841f15cc8f5865d06060a3c43640d18026335400983c31e6a055c1da80f70e3e1d6c57d8bd301a20736112875b160a262c4fb86b30e0103461e184bb04c603420abc9691fe903de00983c32886459a071c1571771004e07b83b501c6073417e820f150a2a245e98c77044a08840b1815f002602d408786b32959083e1858373074e083c1da8477236a104c29484cf14a233b46ad88390f7221fc8308b3b168a2f4c4c5822102be02d4479430b876a11dc2eb816302be0424087830b150a2a245e98abd167e089416b946100362f7a185d1570a522f7c1be80170c010bf610783b508ee10dc25b82fd074e0dcc18591b509aa113c5428a89193a366c5e98c770d3a1a9c0af92890212043c362897d04390c2e1da8477095612dc107843728a229446768af31ab620e43dc887f1d02418459d8b4517a6262c0af8109021e1a744be87390d8a087217ec3b508ee175c0b1815f0212043c17e91b5150a1acc55e94ad002e0b5a17ec4ab096e51446768bdf002e0b5c3008abd10722ceca24420f8c3a11da0e6c3b508ee20cc26e81cd074e0dcc10784b7095603b417e91b5089e2a0c64e8c410d4e0cfa17ec0ed14a233b46ad8b7528f21ee459c906118821c5441d420f89ba20cc62a87b90d3a1a9c46a8be71ab6027c71489ae839b20cc1da820f10fa1c5463341478f721f145f340e381ee0ed40e681471c8a10e407183b706160bf4304c2110c0703bc18440e389760dac071848f150a2a2455e8c77167e0aec0af861b10f910e60a381cd01ee0ed421c84bb06d60e942478a8515162f4c7358abd160208841a782bb0eb61b142499354891f12ec20985290a5a113c4a6848f091a2fec110443981ee39141db84392402183a21cc3b7028e052407b82fd0d6647ac0b28304874b12ec1b583a517a639ac55e8221069e0aec24986c926a90e965428b3b0b5a2fa20a3c0f7076a051c16cc72119e5051e0e680f705ba0edc0a388670d66059416c83050a1d0b661db907305b202ac007828f0c11051e1da872320b6137c64e85fd15f62c14359844f17a62af45048a8d2726051c29494ad28a2) (ReplayFast.packedGroup 6 0x3c6c03d833112bd080605a801302c2015c37e942b09ba19c20b0c05700261bf405a818312be0584077c4db046e50aa071cf1d01c2065c167405780261bf405a805701c6257c11882d101de05863af8f97032e55c449040ef8fa6119403d816128d231d44e28c771b920e9c1b98a2315122d0c37f82011802253c6ad84012329038e02b87d3016a119400986fd01c603bc6988831212a1e74a8a8b4509a613644c58a8d1cce14b4635816302be0194034810b030e281c0df8a51096a3aca077c013016a015c07187d3093201ec61d4057802603bc02b823192be1bf4770405781de257c00986fd016a0b440af8c771b9208c45448b4302ca466c78d875f0e7a3e5c18f877b032e0b142248d051bda14ac296848300ae0e441db85b885a304549754231816a119c077895f00261bf463b8dc915122d0ca15894f0a5a133426882d107220edc40f8eaf1d3e249449082c501221d5c9f8823106120a441ac886307590e461b5950f096a130443e4263a8f2098a077c0130dfa0e4407781651a6207c42b98437168a262c0af810522c21cfc02183a30ef510de37e85dd1a72207a077c39100261bf421b816302be041424c8831123a03bc5448b3f28f2126e121887c81df02d4a85942b0c66133426983b714a60fe4683821101de4bba24cc6fd1a6110de6e48b431a6217741db881f058a0244301439180261bf405a84df1c9a09ac1c8815f022a537c32890b7063d0e4626f89c118ee2804544852b089234ec0f781970356380ca6f426b89be119ca158d9b151201c463b8b3f02be51e416682638486220443e87c52371090e1d3837317cd07363e69316816b004c05a847712d6034637e8766816b00c435980d10fa602d4018807b002626b451f40d188ee03420dec3730edd03de230809e81a302d40098a3f12da290c07b80d11ff503de2538ff901a30dac31540b588ee00c424c807b08d2004c51f86fd12da098c3e981a3197e270c4e28dc9157a288c5a186a305e642549b1836b217609e421b887b153220b42c084e50caa425a009c01301ee0ed40de84650d66073410e8b050eb61a7435380d10a5a46d405a875528a103465428a8917a631dc34481631cce057c04f806902121b149ec40b581a202d4a0641cd81a202d44ae81bd0026119442b81cd18ee2a2429684bb2125073600980d101ee06f423280b5048601a4039895d039a215c1da815f0216281c84984bb0a5a2a145458bd3160208843ad86c52481090e42b895d23b6424a0e6c3b505fa12ec2968a8515122a2c5e98c77160208840af875b0d8a1a743538243251102d60de80130fa602d410e8b450bee21fc37081cc843b11944c58a8d0d120e420e6c465105242146ad8ba3188a0e4205ac0130fa603dc0de83b501a202d410e81cd1d7220b45a290611d02262c38c871300e601a40af810b1d9d08763e983a70bee4b5459d807300d21a743538abd0b8e0aea0e6c7d3076a07340398069043a154c5f3887f06e62cec55e8542843b2a645ef810b0832057c4e18abd06021a9c2ac41cd8bae1f4c23283b502c617f474089c3138a31dc38c86170e2623bc55e8951151217441808871013d02d600987d301ee06f423283b501a20734135807300d2141c0af849b0ed202d45108a271446289455e8b01167a2a1c5b1875b10fe104c34e86a70f3e174c46b8301113a440c2ac40b58026034407b83b5037a073423287d304d601cc034850702be126c3b68769016a21fca8a8b45167a2a344a8852d082612ac4a68a77084e17ac17640b58026034407b83b5037a073423287d304d601cc034850702be126c3b687690d661e8c3cf865f05da02d405c85eb16ba2d945e98abd151a087415d8301082617c433289d28bd7004c06880f7076a06f40e684650fa609ac03980690a0e057c24d876911ae1a743538409113a2d345a58a99141e15642f8828b0bf2123a24dc7d308ca18542f58b63167e17dc24d887e8c2b1f4c30e849b0bee2d1434e86148c3b1f4c43f9061168a1a0c30aca8d0ba117ae3e988d70d3a1a9c2f583a70bee1e1c308cb3b157a0b5a2f5c49b10fe418459d85d3157a17ac1b982ba89372ccc1b987e509362202283c7d308ca0ed44e189c518ee372455e8a2312a22a245a1850708260a8c2fb887f16661a9c3d1879f05da18e446b426b82c64b5474089c51b920e9c1b98a2316861bfc59941cd8fa611941da82390bee220443f837316661e8c0e680730c22420c2788b0514522a34135461188ca271463b8a23151209ae176852d2336305a0e6c163234e1bfa0dec47701ef0344009895f01ee06f45b587d31a9650e20dec013037a09ac07b41bd81ee034400981bd039a11763a2835a839b004c07b81bd1fe200c403d846901a2044c79989c1138a37246308ce714461a8cab581cd2836208c632845d054e1de43568ad909ca2dcc5f388e507160c5c58441bd806201ec23487d31782058c88e89c3138a372415682ab055e2f4c4f28a23168621ec1d3836b06e641346ad8be703be276c35686a3037a2b640fc849f88ae087217fc2211d3216ec91981d5069503de06880f710ae505207bc2ff01a2257c009849f0bae1d1428980f70ce2306c0e18e5f094a4f1cab983f308f103de3e9846500f6447474292731b364b543d18827096e12ac21380f68baf1f4c7078c771b922a245a18c010826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x300429484370892116c0b28237091607a619d81e906b1122e27b83458d3a1a9c56c8431278108de1b584a92a1e08da11cc1c70252015c05a8013099a136c359843706b20dac11c887d15120df471c4239899e13541b5950f047221f42968345107110de18284051c962c121acc41b1a820cec1688e35038637b219dc74d03262c52182d461074e090c84294be8473133c26a836b2a1e12d411bd54d10f9071e0948057016a20cc26e81c715062a246208b3f04c621fc35388cb1c52250a0e3c0130252060405a805709ba1acc8da852b180214a4224845b02ca071c59d8b451cd62af44c5823704030dac25481631c76057c5298a5102122adc9098017002a0b5c17a834d08623be20e3c8330b9a51e443e887f074e0dac466876f0f76263c243848b127a2e444d083850702043c15f412980ae004c11c81c70a26080419d8129037b2a245458b3f086d04a600980b500ae08e409481c704020d64289833b037a2d145a18a8d160210145398a7d0996119429684850609132e289833b059e059434e86a70996193a0dec513067606f454584379602101412cc259074e090c2a994be880b44fc167c4312ab5071e00981290472015c05a86b3038e0b3c5a28a8d2a1614ac60085290892116c0b28236859f071c00980b500ae08e409486b304c60b3c2329095288e0b443678c9d0d4e38a2168ce411a12350490f8eb2859f059421b81f10ae5071e0098239016a015c09486b312ee13340e38a8715122a2c4a88b3f1602098c21b82d108ca1f4c0a4918510fe38d449a8e9b1249071e05a84d909a613340098057047204a435982cf168a2cf45a18a2912a22c040e384650fa614b43dd84050802235c17982ed0d3a1a9c4578935126e01a483082c10862378a0e3c165038e0b4452983f9094e0c0c0788cd0894f0edc30491ea859f02d426c84d3099a004c11c805702521acc21b8465212a14b40a49447230a1eec71a83f91c8208cc8b08d41059d10de0b281c7103e06a492443598a5630042248165094d06f6289833b086e11943e985f71d7214b44408359037910de0b2843709970d642968449094f34ec67d83f0886f0edc0b2851306760e441d38373103e1dbc0a181bf22ca1e5c137901f128e0a921c8c88110fa1ee43e288270edd0d662428a7514fe0c1626583e909e507a63a581e885a31c7c34e86a7094e1d6a0e3c3b7038e1fd430793031d6504a611c801306d60b445428a89157a31dc59f815f02c60a8c43e80390fa604a42898201060904a6a87836b17d2177413189bf02522a6400180b90b010c1619d8df10c36005c17a42d186d608e405a8013060a50ac0ff852b0a52113c22d84a914a233b44d88359168a262c0af816300720b44042435989522fa41c8851306750c1611c8057016a004c266820106b2057c0b1810500ca0c141cb870303d6065c6f6916104b608ca1cbcf7913690c1601c836b2a16134c1828b3b168a39ac55e89bd096a294452989b1152e0b440428bdf016e02e42cd858085a3000c1684359899a0dac4e18dc91cd62af45a1950f054621f43e987b9060a0cec2a9882715320d64254848d069d0d663b78a1314620d6400194cb069a007416b82f508c21a742724359a9e2160405f832686771d340a489b503d64582182d50b09a62fa42d684b519d903de34e80f684b3220443e87c50aa508e61008057016a004c12c815f02c6041408a806504720d641cb852b180210dc224848309e20cec18244f1876e183c2f0830c86770edc0e3833b0a310e5e05a8057040209640af816304720d640328115020a004c5458b010d3a1304a208305210603de278843101ed0c161db8397060a2512260ca8b16021a745448b3f0e46416c13185e3094f10c456c4437a33614ac294845b0f750d66083810d06d607fca568017002a0d64254937d0a510d661b58115086e0cc45428e6b157a0d3417a82d708624d52198d19b1092465a11cc0b500ae09640af811502c6004c26684df09ae1344a208331038e11943e990831cce529c1668239110221fc12187a30f3e0d645438a2312a20bb420488d686b3465c2008358847308e4218846128150d663e9846506b2220443f8b65048628a43d182ec86630924268843706622a2c580869d0eb6178c218809e886f041c90382d1802e00541684331a94e12d48cb42d186d628b41688b3b1cd62af41a6860b05e90b461b5950f054621f43dc8d5b0fca1f9c9b282f484b3015c05a80131386270463b8dc91cd62af45008c4115122d0c8cd869d066214ac600852908b60b443dd848b0912096432d8397022a342a1cbc867038d0966391825885a30daca8782a3095221f43dc8a5105a2356a198c057016a31dc57f869d1512466c6e48b43138a25441008013099a137c268833106b21c84353875b08622b6452983f9072e1f4c2fb855310fd0e5e1db83972606207a1cbc8630b950d6643381c708ca1f4c2fb852d10fe22043dd840506e63ad446b433189a2137c63b869d1512466c6e48b4313862af4735836b2a1e0a8c43e87b905a2356c5998391232d0b463f287e705760d3c2188461096a2952100c6b300ad071e1db81c682c3065c9bf405780ae004c37e80b502c20804698867109ba045c4d18d4b0c562b54224844f08b60e5c1b582378a72120c3dd42018026058402b80b504022a2463b8e3b02c6) (ReplayFast.packedGroup 6 0x111a068c4b9294d02d602b8bb710ae144c697805700261acc2898bb710ae032c05b80cb016a032c2898d6906c63abc06883290ee20a6429c83b319a20d52068cd691d6e1ddc14d829d06064582065c5131d66050c04781bf203d02de04d8d4106064f2205acf79032e37b412d859c80af015c5fa868b00b30f3c443405780262b8434d801315c213540658056801335642e085bf2a720024142405795122bfc29685490d4e231c2b5401380ae004c0b0895d01a202d405b805903ae045c10092d121b1016602b801301d21acc009805700b213340d4816103d63de41cb82331a823604105930103d908ce1198e35038633c4730423392ba330c63289250f1e1702100c0b703ae045c0d4805702c225741e78beb1c2e208c1488eb11c8a057c184831113820aa4630838280b302dc0eb8117016a49fc009805701d206a40b0895d079e40348c982a51c2e46cc3598eb3052205940f5830900b20e5a0d4c05702c2257405a80b7002606a40eb8e3b25e631dc2548a89236a080406841d780ae0584a0641a982c202d405b8057002603a4a068e3b18ee2a2457f91b5080a4ca48ab4161816a02dc02b8013030203a40b081a9022e1c7c0eb820588ca268a0ebc1d71ef506a60b08057016e1a2c0d441eb8e06065c16841a980ae004c05b818101d20f3c44386b310a2212c0b2862e82c3004c02b80b7030203a405a81a902c20f7c12f8cc48353137408b8e3b13462b5463b844f26522bfc202416180ae004c05b818101d202d426e8e4d02c2099ca0786b31c5650042ca8cee82c3015c05a80b709ba3934493412986a60d2c1c583131b4620ea07bc9b704de38548c040e992d23c7a05bc05701d22edc67280e900ae02dc09480b501ee30045448a8b18ee2c0473392390e3e0b3c2f1869d013e057c0858111140d03de00980e900ae40245db8d83103e0b1418482911bad03a605b812900ae02d407480f70a260d642958d9b15122a2c63b8b0102be50341678105172a01ec94783970caa15aa07bc05701d2257405b8129016a3fd4079cc0115122a2c63b8b01210603da074c0b7025202d40d4871f01d211946008c9d15121a74353843118ee4a3c32740e9825206a438f80f3016e015c05a80131c9a0f0c727857301d22a245458c771602057c359875b020a1b3c6ac820d02c103a62b9852b28560334294950b089212a41868a53196e10141fb8b05041a262c2cf815f01d204140b0c23302c226120d4c0f3016e04a402b80b500262164a0f84650d66366ca238065040a1c0c0f581a9148e34ea102c14922fe47e432341a983d6555a079c0b70252015c05a872301e6507c08a8ba702be1a7435384b5138231dc5008a8915fe35148cd8c330eb503ce2328c0108722a2434e86a7086231dc07940b780ae02dc0d481e992ba431a0d4c057099a07a405b92390026402409480b509a613640d48b0504722a341024239802602d409484cd03d202dc02b90092472134c26c81a9160a262c57d8abd0f760fe401e816300d2399c0af810b131a2a6c34e86a70c9e171c218858d06021e0c2ac403d976e360c40f82c50286459401e802a840b14b4359844908ca2b5a0d4c71f080a1acc3ad8a531a821b3c1fc82d10326065c181800f136a06fc92d81ef0d1a06a41658478816f07a4266812900ae08145448a8b18ee2c040b1815f020a00e405b895d10ae503487182cf05d62e541cb8e670caa47d205bc129040a2a2463b816302be00e45458b01150e25445428abd1cd6015c05a84d309b202dca0f90e3080a28bc52986b3096a52b400a833b06a502de094816302be00e405a84651cce08e425a827506a60d2c1c580b7274908e65288ced152e281c5a780b70172166c2c0838b01da356c3e08264840b07a4266812900ae02d400980cd04720cd44ae885706b214b4242894d083a08140b1815f00ca04141758b95072e07ac0cb84791a750bae02b8f650699081605a812904720cd406681e900ae0d642968485129a109c00989c3138a31dc55e8a2315fe0b3c1758b9500e601a434e86a70b8e027c3278a97140e27cc085820513520d0c1a382ed0f9a1602175cc7715fe101416789c51446270c55e8359172a073417882eb0f8209dc1a48be707d616ec2c0846115221a74637435990ae2574232834d87862faa19ac0cd09a613645298405160a262c0b1815f21c600e45ef801706690cee1a5838b064d0cd62028afb157a44fc218845f060108e60f48149099a04a402b80b50026507c3599447230a38d47218d4114ae194c62b81eb08f107a60948057016a137c5e7895d212602d426884d709be015c1008a8918ee07a2100c057016a03345298345160a262c0f4c15f022a50320e3c465096a12a4528923314320bcc17587c1058104a602b80130dfa02164b4876680af02d400980570252071c0428b3b168a39ac55e898b13422a348da8239285614ac60085290892116c0b282010f76121c19a8efb03d108e605a8057025202145a28a8d236a262c59d8abd1cd6071c00984cd09b608e43598e3b06b108e61b5815f06e20d3c25a8200810b071c0948057016a004c18282390d6610dc5428a89151639ac63b8b01080a0d143a6833b010a0d643a589cf2399021618289b306d6058c0af887d03fe00e40428375002a0d3221bc013016a015c094830504721acc0e391b50a56)) (q (ReplayFast.packedGroup 6 0x2a145448bd318ee1a8c22c400b89be4b5c0b291e50b8200cc293844915ae0c34187800b00960a44328828480671cc408a84df1f3e07d45428a8315122f4c5008c77044a380c0ad803b25b9009e01c8009002612fc96b8057011e0b24013846700b2149c5428a8315122f4c55e8c3f188231dc1128f9b06ba05fc01980651b06056c0598111131a2a6c2ac830105ae1864897855c80670f3c01983990ae50166009802708ce0f3c25f82c9099a134c26c803300ca02746c18091012e0c0c059832b1e3a0eac68d8cb705f2208c68c80c504e206ac0e790c90cee150402c89e317a617bc0818c5a80b31ab40ef817b02fa33b41f78a510c9e27b4503845f0e4a17bc0888ac90c4d00ce02c85c10b7e0f3c6468bd51dce159c2b1803306120c0c78e80fb009603144974027879e0594013819f0ae5009e0b285c10136009c11d80c3005a03ea04dc1650b8247941e78c8d10a64c0c2b385630b520c0c78e917c811f004c25f82c908ca49cc65c860d150a2a24032806917a631dc112815f02f2042c69d8c5708f20fe44be4009801200e404781812471023e004805712ea48e404783cf03da503c85b94171d66003c2ca8e15139e3b740a2843d0ee20a4457b408f801200f63459238801302a401c8ba7011e0f3c004803d013a360c181820b0656037c06b81a109f900f610285730079002604783cf007243dc00484671345023e0548057035249cc78f80f30136023c1818eb3047106a623280a900ae00e400984dd1086045c2928a8515062a2461f8c6118ee35948a183871fce0abc0d4807b1b7106a607980971a8249ac05986cf131a15742af40a9807206a40c080a9247106a6054805712ea48e40d483cf281e26dc85b94171d66003c87091f6846725d42df82138b2a505a0f6d40f136e063410941a98d1602a602b80390152060494a81ed035108a6180890f05e907b608a84df205506a65db81650b8242a440f8e9f26060a12079c0e3282e1d840e195171bda06541148479086607b2054c05701e60f3c0d480a90ae60a341028d830656037c60f4205879e37fc22182c51d6502a601e809d1b06025c181820b015100f61e7881f1d5e0b146ff803c835303cc0d4400982ca00220d4c03909ba268c726844908ce5482079c05700720814119810501e630045448c770352058a11cc0b718d621bc2b9875d04d2065490241a980ca01ec071941722c2070c0ca8dec81e708cc088810b0072004c25684b9040a119426684d9118e294450c8a0700e6399c4e189c1138a2af46208951027a03cc22a8471121a241c327947b11621cac0d441918322077a05bcc6b10de02dc3ae826f26120c0a119c039002612b425c820508ca057c4e189c1138a31dc55e8c4112a22a245378c01099a04f4079845508e22434483864f11621cac46b81a992761f043e688370edd03ce15d82d708be150407986ad233d04f60c283951216157453b87c111ad03ce62785c1027a037c9e440578072004c02b84bd102606a42fa816280af00e4009885f00ae0bf205ac2c5103d015e01c801310be0f2c57084dd0a56327454487150e3631dc60186a71cce566201cc01300ae00e401880b501e61174a218e1b1026131c16481131e66270c5e98e6b187e08848db8577220a1a8c9f340f392ca329a05ac4770073015c00984bf0072258c05a823301e6215c0f18a8528ae0d320f1c81305922f4c7358c3f1bf23a645de834f0aee078caa740f3902612fc1648e210d562a145448bd31cd630fc63b82251bf20d3c1a98577220a03ccaa78efd1c2508ce00980b5102600e44b18057059208cc42b8513091e357454288d9187e15da119c039016a258c02b80130402468c5bb8813097e38ec08b89c315262b545e98abd09aa0a7a100c813097e0b24a2b8a8515122f4c7358c3f000e31dc11090e90aee3ccc90986cb13de504a05ac03900ae0a5c05a81eb92c6431a05ac013097e32e45448c771c761a2a01cc057002612fc16481eb102602d40d4815f02c6378401c848f240e465a01cc039102612fc1648a8517a639ac61f822517e231444be41eb80ae004c25f81eb25e6215c8b14161976e215c0b082011a360cac47e4201976e215c0a6832b0186110c60f82910b9507ae359801300ae07ac28988572472080411d8027027a2b5c23a846f0c69080625f82c908ca32e41f6860d15160914034807316022b5464e86a70a92042c38c8bdc83d712fc1648ae107da14b41228a8515aa32745e9811704421a9c362869d2511015e00980570062259423b90a51e3e04542408e1b0a6e01ec66289c307a639ac4098f150a8e07ac411941a83d711a44e28a232ad61a8c0e689c119ce318415394ef0b05015e02b89631f3103ce4098e6b06a60d3c61f8113236e3c5418a81591e664cac033807116e62844624828907d2224c1cf89190d7a553a02bc01300ae02d442b81eb166e12f440981a902be119407982490ad907ae02b8013097a204c0d4815f020a058c03280b510ae0f2c28981eb0e9a19142e182bb0d662b148b08a8d28ae07c20f5c4bd102606a40af8105079622241e18d1b06220d3c51d8ac316020aec0ebc6190eb506a61e589c318ee30fc544891911a614b205ac813097a0f2c54f852d150a2a2455e8c77057638ec0af85c317ea4a2a02bc0572472004c1e582d90169058616293030e12) (ReplayFast.packedGroup 6 0x3603480090016004c468807b01861b3c22a847105922b7433d8679001a032c41885af093a1882065c1651ab207c406f40c3806203fc15d8abd15822cec5bf887d123220d441884bf097a144c06581b680f7234446a80090f8a1ee4034800b02ca004c22f83eb0ede356c5b880c308e201ea061c0090f8a1ee41f58d5b16e21dbc5098a310832117c46888d500d200c40058165002603fc27280d70d9e0b246ac8483020628f40068327018605946ac820d0e8a142c13683f106060e8c00894f10195003641a800d093a16ba081c165159e00e41648d5903e21b3c07f8b4510fa20c406fc745148e0fc206bc0090016059403d80128187255c071875e80f700c407f807b012312fc64b407b81fe00c43158d5903e2120c03d898b151a057c53781050e8a458203dc0ff168a2e0c43e8911106223a2034c0090062002c00980ff07961a74353807b0122220459d8b4516862af45468b0100d20aea048c3cb006203fc3dc87c511aa234404882bb158a2af44c58a8d15f62cec0af852d0a561d6c43e8105097e12f4266882306fa24e420d88fc81231a9c34e83cb04a224445c18b81151a2c04034407b80260f2c004800b02ca03fc03d888116762d145a18abd13162c0415d81d702bd01ee3dc87c50b8213942a082bb0c022af42a98afb080901ce4ba91f7282d002e005807b0012004c07f87d325a901a63ad869d0d82193c53792888017002400980ff0fa6220459d8abd001601a401880911a621b3c15d82d72872255c32c8072812303fc3e98881168a2a344c5908303fe034465c40738b86002c009800900d200c423280ff0fa622045a28a2916762af4698928d0d9e0b5c03980910cee0874664409195ba1adc3638adf151e1722034c0ff0fa622045a18b01168a262c59d8abd07961a9c3ad8e6702c6057c15d869d00d2174a047c5c7056a1392005c08f0026002400580ff0fa622045a2898b006201ec65f8a2916762af404e815d020a045c085809108aa11c435185010fa600c423482f105520bcc327898d2176007413f83b905ea0cb41d983ab09ca229c640879710d1024604780310012004c07f87d311022d144c5809d145211a459e895116762af416b82bb00e6026a047c013001203fc3e98881168a2a344c58f650122515c047409181fe1f4c44086d31689023e00980090016024404780b792ae3c7a048c0130012002c048851301861b3c1648ee1019602da061c4650012004c07f87d311022cf44a88b451452262c59d8abd05ae0aec039809d013502a654d8f42813b01a4680407380e60074179409b8cb210644c685c7153619f42ac888f11ad02460098009001603fc3e988811672339c0488009002603fc3e98881168a045c4d08835132e002c0048b3b002603fc04d845f0bc9026e59c8ce7167630fc55e8013001203fc04b8039063a22441f58919122212b4463838e812f196401c409188aa11c401ccadd001b19e433d8ea2801703fc3e9888116862c045a2898b25250026004800d07b2002a006c0390012025c0068090812f060470d409188ee01664ba835a80af19141348cd928521322006c00d001200c401c847712ce25fc00981811e3e0b2419f400d80120f4c005d10908ee0026005800d0012507a025cd831a650026005800d281e002402b8039030226dc025844908ce059469885c12a2e1552025c4dd0302004c40984bd0a4a2a145e98e6b157a30fc1a9804b0592001c7cd8225044239cc917836880970604025400d8122119400580130012204c25e80570072515c5428a8717a639ac55e8c3f14460d4c874834f04f2016400682c904423a6425792ed299607543e08069056a0bc2006c0390026015c00484bd1026002c232809128ae2a145e98abd187e2a1c4f28e6b069e016426f835304f243a42a38a8918ee2a0c620800d00f63ccc90382cd13a2064412381af14a2237c18c830a801b00e40098057001212f4409800b08ca0244a079457150a2f4c55e8c3f150e39ac1a7805909be0d4c13c90e9151231dc5418c4110b23c6ca00800d02823d5c0328159021a0b3404b86430c8e03240698f190eba370a04bca1b00ca1654664865329ba065c76b87e7111a2f9c3e0947a80b3016416482211ce64bb42498d8c8123119400580130012204c25e80570072060426e82010a4a2a1455e8059a81e26dc025c9750ec2505c367859523ee347c2e185410639002e0098009097a015c01c800b20fe0f0c5d380590892119c0b291e52a2e012c1864059802612f42968a850026204c25e81670b7e17042a08e6b157a0d4c16b82730d9e0c243b0873f009500f625e84d309b2009e4098c3f004e079401d400b8072002c004403b902639ac01383530a8e43a43c5837a8067188c49c8624804f204c7358abd0a8e0d3c17a83ef16520fac723400b88ca004c40984bd0a5a18345428a89151a019403980691cd62af463b85bf0b820d4c1a790e302be15e42a0827905b60ba45ef85cf05ea115423883eb0c362f9c6d18ae88013002c91c800b004e00cc0098009097e0b2401c84dd07262a145418a8917a630fc6208c7706ba004c164822502fe3e6c110940f216e003c059803b00ca05640878bdf065e1b1433c8c10807742dc1e7871680670f3c0b291e5216e1922013c03d0017004c00484bf059200e404783cf004e137c00584670a4e))) (q (q (ReplayFast.packedGroup 6 0x12a027c0390012003405a94fd02c601c40af810712f62a44054932b04c62cec55e801301fe16045f38f0d01ae1154415860080970efc07f87ed29e2534c027854b06120e7402580f1183d015e164805705ad02d601c80090152060c039800d0016004c07f89c3138237245e98e6b157a30fc5008b43110221f4a3c82630f8a208c4128be515321dbc50980b90006041c2c080bd017e10940c594f10362013c11f8ad8809f02d402740b9956e002400b800d002603fc05c82bb0bb22374468891081731154057c47128f902a60398039002e003435988a70e8202a45d0815f1df60414a2085031832191468d87f701aa146a054c013002e01cc004800d00721acc08182c90e8203fc4e18dc917a62af45a182bb05ae220443e85c30fca1ee43e281471046191431f8b33156e16640a580b30bb21934325850480e700e4006800904d6005c0068009007203bc433801301fe1acc3a080a9020a043408386450b8601cca7c816300e2263454d80af150a2a2455e8b3f28921602057c4670a5a0344a15407381fe270c63b8abd15120aec161807281530034004803901de005c00980ff02be31dc6e48a8916860b0c440887d0f721f1459980af00e71154238919e80cf311c182405791b60fd4488898d015100e6006807300260b2400b800b001203fc084810f028a057c0b186b3020a01c4033897502a221f43008b3b17a62af415d85c3017247dc4c68057153607cc11f85c911ba00e20a8c975104620cc32383bf0a021f242ca8599076632dc0e7414581fe270c6e48abd16860aec359887d0b8625d41c6410f8026002400680730212005c3a686b30bfd042616480ff08ce12fc296860d150a2a24038806717a62af461f8c77167e088415d835d02be21f458e80bd0cbd01ce00980730796005c0a840738012002c00b8109021e051400980ff00e621f20a2c823088a20cc1df85010e9e3fbc4b884a1163d01ce00b800d0026002407f8072821f042400b800d0012004c4ab86b31e35042600b800d02121acc081410982b2051400487c50f72005c006801301fe119c087876f14d62cc40b3815f02c64cac08480b916660aec9bc887c82cf03fc63b8dc915122d0c296887d118e46d4423410f801a002400b801301fe043a0acc017001a004c00480ff110201ce59d8b45157a262c15d815f0d66170c0828072828b005c0068013001203fc0a3810f815e041435980730b860aec562898b02c601941194103914e3c6a057c15f1386372455e8b4305761f9443e40978e6222bc2c380af127500e64c68a071536035c20a947c802f005c0058013001200e408a80971062373c2d740af91be2de42758942812f03fc3158531150100e600b8013012e11c422a8009007220c42d78b451316003400580ff123a040c0a388fb02be4b540858071015d040e41885af168a262c59c80ff0fb2029c188862b02be0efc28081052119035e32c8558812f00240068013007220c42d78b451316247400b8b3b157a025c0a388fb167a254400580ff0c564b5430082bb0a0201c493484490135025e07f80de8073005c006800b0026002407f86b3114e18ac3a74017801a0024009801701ae040c04b8038820720c42d78b4513162a3448e88b481af119c07f8881168a2cf44c58a8d12a22474296942b095a12e44868a530852235a01cc017001a119c004801301fe1ee43e2803916762d144c58a8d123a14b45178be70aa612b425e84b9120e0fac3f78a53236a438c19040398026005c16480d6802f00342338009002603fc00b810304b221f448e883118ee2a242968039097e043a00bc00d0012004c07f888116762d1455e898b11f61ab435182d70576058c00b85c6821f035c081c0090f8a1ee4006801301fe2cec5a28abd131624745f380df87d60aea06bc01300120034233800b01fe096443e8823106a144c48e8c77151214b425e8d348197117c18e40c38b8219a427d40919d6621ba006c0310012004c061800d0d9e0f2c1648f1b0ec2255c3a0400d81860034004800b002603fc06586590122184444040cb82ca00c407f80cb0122220459d8b45167a30fc546895105862b8c35b86770cfa035c469852b0a5a133426d84df097e12f41db886720e60c7a06bc0311232235c25f84490ef5024601888d511a20244a4640cb81fe1a740658881168a2d0c5468b010586513c32740cb8d3a03fc3dc87c511a2032ca278afb160a30fc5468911058623843b740cb81fe193c04f82c31ab62a145448c3f167e24443f1887c8187003400480310026025e08a815f007303fc63b8dc915122d0c01c407b87964f0a034c0ff160a2bfc5468b3f00730b0c1c8400d801200c40058165002603fc034800d1a621b3c01c888116762af483582d6807323442e082330a8212fc16b8de71231003603480090016004c07f800d11022cec59c8abd19ce00e42ab82bb05ea1154238809715ba19dc33d8679018620c431040398012004c07f800d11022cf44a88b391882339c034800b02ca117c03d847105922b7401c86770cf219f40618831127623fc3bd844911ad01ee20c845f001200c400980ff001a220459e89511672339c59d8abd00d2002c16b85410cb2025c56e86770cfa01ec25f85a302220ec203dc1650062332403d888d0186255caa281970ce9030e66480ca80f7235c22480e307e1) (ReplayFast.packedGroup 6 0x271451182f105520bcc55489c114022edc0a08523099a135c05583b3029a00dc0a283e504f64f5c23f94a6828b0004086803100d6002403f816318ee2a248bc8857176e1f5c23289c514460bc415489c114022aa41798d23020e050429184cd01560ecc0a68037075a0c4408a89c317a6050c203821b044a07e40fa8473131a1b7a0a1c4d7294e0ef45038419134d05060008bb7055209cc00487d700fe04340188d6906be16dc19580fb029a00441d984cd0282071460b8a150ed2100c52482c082830454004842b0562092c12981f903ea1cb44c686a90c9d041ea08803110b2431c3a084bb0a4613345ce8d2d057a1d7c3498c1a80d700040ab800103fa043405c803109be002416484bf0a6a04543988f9f03ee041c54a844f00d6056c4e189c1157a3104897804a820f12fc004822b195d01ae018844f09be0b2425f800900d601d49ae934c81ef2edc72791ae81e31344256852681730004a0f407da7fe3fd2025ca5119da356c2ae80de80871bf4a4f402f88ca071c91984d30a490006084800108ca002403f87d111164b540b18d9b074e0dcc4e28dc9090a288c5a186ff05e20bcc3b78427080233b2009c0c1040d000e45980b910d50006084800100260024001802f0fa2352c0218e81033220cc75980f10e9a043404681bf0095010e08480090fa200046a58013000600bc032807d008637245a182a310fe3acc0788833037e1d34025ce1f236603da021c00302120004009800900fa01940e48a89236a1f446a5802f1606455c9948eb3037e387c357856e802700243e881c91512104c8da80131b922d0c17b8ced099e12ac19b4013a36a0024581919122ad000e000810900121f449798efb0226136c0e489c11b920ce45028c611686113c22d887f05ee20bc4c78ced0912121c125837f008e0afa000c01300060024000802f02121f440b18e810332372441183b71d662d0c8b284cd0a260b7c66e82a08027000c0048001005e004c3e8806500fa010c151887f076e3acc41182c502861c248f54043801201f4032802f168a262c0af81050d5e010c0f8916080070004084801300121f44001816325aa3a0463b8dc9074e0dcc4118a891686012c28986af01531d144af95851aba34b425286970ca5012e209950b28f22f943b78a51095616b2001c0090d5e000400980030e8a257c3b240038012000408481a50fa2000c66e8bf9168a12dc255898b151a057ca858bda8007002403e8065076e0a4a000c0090d5e043400980090fa2012c740819900021bf40834001821200240b18c771512466c6e48b430fa24b541b983a71d0200040a881090012058c63b8a890826466c4e289511552270c5e987d125aa0e9c4e08e81021a004c3d0879f0f4616d432c807107ca128c34f800304424d34294823d0482266a001c4ab28a249149d540018012058c6e48b43138a2aa43e891d30282098ca3c8001000615c2025c10d002600243e8804b0dfa02a40af8dc916860a8c43f8107903e0a8441893568153004c02586fd022a52840048075059a012c086810909be098c5a28a8d263e14ac29784490151012e004807500d6043408486a90d3e012c4e18c7717a62a24209919b077a041c2559451248a127c56c41078a52086c268924480e3104c29688d70956292a025c0090d3e1aa408487d100ea01c45a2887f104605045b2804b06e60e9c0d2806b002605140af8e0f0f362d2c04f8107059a2ccc4a2845703f21e7c1fc897d294e22749af88d7089e51420a8cd5b166603448cb40718012262c546931f02be466c03841418212137c0258373074e51e41318d5b059a057c56a8c77096e12ac6e5404b821200243e885a5110212dc2558b4513162a340a2919c802f25b46ab401380121f4407f810911022d14546898b002635445818b0d236a4efa009c10900121f4407f8881168a262c0af810525aa01fc0a0804b0026005c087874522c211d40aa414ba336002403582e1140e226c8cb404b821a00c400487d101fe22045a28a8d2336262c2d281450095050600480ff29e5005e0048141002d040e22a85d905e9005e00487d1021a00c40878103002e3c7a081c0090fa203fc4408b45151a262c26f8103233614a454a84ad14a20516004815f020e0b8a0a0c9570081043e3578008802f03fc00b8880821b1ad4004410980820022081c4df208903be11289f505ad035e39084db1939034625b84ab016b33b4528876f11de02d205ed1df23d24ca205cc93d0d86250a039c0bd168a2a348ef8073017102f6172849a817314ac29684d928a102d61b9887c815f15cc25340a9876e3abc56b407388965142038c2cd28a1015e2e182ba809f12f41a9404b895a12e4528403982ca52341194013897e03fc1648b3b168a2f4c55e8c3f151a17ec11082bb122e30942968c51017a125c3658012802f12fc07f82c916762d145e98abd187e2a342fd8221057639cc48b8d6d184a314405e84970027107c62c400d931a2a6c55c804b0bb1002e0a09280801302a401c8017001a004c00480ff016a53f4a7c815f02c6041c038932b162625ec1318ab315222cec55e800b0ed6012c2ec80af0575012e325845511ba1722005c009015200e405a8163001a057c083932b04c62cec61f8abd1cd653f4038897b152228440328183002e1e6c039800b002603fc2c0804f00ae)) (q (ReplayFast.packedGroup 6 0x1c4010803308ca258c004807f024e12f48ed809d021e1bdc770409d803e01c4004807f0002011c010803308ca12f43eb8813146a09dc8ed80751e56215c4b185131aba236451182f101561aa40478ee10d9e37a415d403392c63c5a010c01f00e200243eb807f00020084084846509ba476c01789691e36045c42184ef22ea27044e28c6114460734734402f902612f451a8f2b0a4a09d45428a871cd6288c8db8f15226100860178071003e00cc232800900fe476c37e8047000225a408680210ebd00ce000802f12d2011c107402f803e01c400487d700fe204c0898107022a119425e8a35005e2a1c4e28525013a1ef426c84d3246500be00f8071001201fc08a846510261f5c25e8a3504ea09dc7958113020e288c55480fb05e202ac354808f005e057401980e3138215fc3928ce70b6a0bbc312402f803e044c08380ab022a01c425e80fb1446002403f846510261f5c51a81110216080c07e802e81c700240ae8033138215fc72840219e3a065c0718c6b1c86008208ac0470002259c1074107808e01c4409801f0012000442c814912ea19142e1811508ca049c25e8d31108a1b3c08382bb099a4a8c562411590b225d40a48645078e1404774933b0ff644b2089c0711026007c004807f098e0b2429a81631386262c7358abd187e43a41a782bb220a39cc2bb92ed017e237ca659355049a02ac04740b992c63c7a038c071017102ae34f800880e304f40898047046204f400f810908ca002403f87d70156045427789c514460bcc2008fcf05e231dc54489510226011c0008d9b0956133405486a90d3e3194501877900e104f600f80ab0212002403f87d708ca045427789c514460bc4156956b1f9e270c55e80010226258c02388c70aba14ec3678ee0822b007c0848465001201fc09e81150c1904f6000804716d504560898001021212fc03a41138012007c03f810908ca36bc0554091837e0242087ca87138a14940ae84cd020a041e78e89b4806700240ae89c118ee339c544852509a600cc528857d08fd03ee00487d708ca2544354869f00fe288c17888b309b20acc46b8525111e2a0c5448d03188231dc49f893d0c3e0572055c0ab0173007c084888b001102ae08680470156042400f8001001202e44b1810710b205244ba864501e6063442680fb0a3502e600080b9218e041e055801f0212119400487d700fe011c0b18d9b1386271426c84d3157a288c4a882f30d3e10043dd8a5319da1aa456c813d08be115415d40fb976e3ada05ccbb71e6902ae0008bb7003e0424232800900fe011c0b18c77151250446918f350132222c004807f02c631dc544950b1802000469184650fae271451182f304e62aa45db8d6906be3204195832901f600445d68521111a305c50c8403149251ea04cc8570a2602a2035c985133a0eaa00fc0470002002400f804700020d9a023c06b0012011c03f83af18ee2a2486c8108808f011c0358efb18ee2a24710806b03020004240408d92ba0f3c16a404780121abc0358113030200044b1810d0062057c4e08a01008e023425e86fd0ebe00c40c087110e7a3e5c50f819703e6547a023c06b0302000414b4005800a011ca2e408d8976131c800407592c63c6a035c0090d5e04340188075001201fc0b18c77151245e4000808d12ba1f5c23289c514460bc455489c119ce01ac37e8f1b022a026465784d109ae1d7c3888f970caa07a40e68f8709c6529c67687a31432179c16083eb18590266086803100ea002403f816318ee2a248bc8001011a25740358f1b0dfa1f5c23289c514460bcc20081e9039a12a408a800112ba00240b18c77151227144a880311b36466c6768b4f0ebe1c447cb8655113a138c34f88d70f3e436a046c001021a00c403a800900fe058c63b8a8922f2215c3eb8465138a288c17882a905e62bfc554806b28ae32e46cd919b01e22edc25c84cd294e294c05583b31432283c1a289631e36053401b82c10ed24f5c1f2828a80eb002435780750002055a03ac0090d5e0434018800100d6041c05c89631e36045456a8009021a000403580b912c63c6c08a807502b631dc54489c119ce270c55e8e6b10ae041c01883c3099a134426b808d10260cc41a780cd145a0c44529927b1a36053405983270eda1dac2dd87e708e21712046c8570786043c04680991a8e3acc667832b05f2307a03ac10d000201ac05c89631e36045408380310012019403a810f10262a4c98f815f1706270c63b8e6b15120d3c0a5831b0282123456a414185862dd406688130662283c13040b9821a00c40838ba70171041e035810d000200c425e941f020e043c046881e821f05840f8850e820f00040868031283e045425c84ad0012137c398810702b6270c4e089c5157a28046208aa91c0644bc08788c70282100c3e585610b6a08a433f8613007d0506004876f009620dc34f803e821f1cc426f88b3192206e449f8905120e1512083c001283e1cc408a80090d521a7c2d985b10a662074114406b821e04340188001001201ac03f87d708ca058c4e189c518ee2f4c7358abd14462a2417982f11a4645e40838141097607347c382770a46134426b8ced14a6051415a86a90d3e1dbc56c84570b75051601884bb05fe0ef4239924504350506000810d006201ac004807f02c631dc544917910ae119469181070fae) (ReplayFast.packedGroup 6 0x6960008f4e834300047c7419f80023d720a9c00102a506660008f4c832300047af408b8002022a09ac001026904ce0008132831b00046664139800204e2098c0010261062e0008c4c810f000404340e5800203920c2c001186903ae00080ea830700041e6418180020eea0bfc00107ad022600080888143000405040a38002028a0b4c00102d105ae000816a82f300047134177800230820bac00119fd05ce0008cda82e300045f7416f800230220b6c00118bd059e00083c082cb00041ed4163800205ba0b0c00102e5057e00083d082bb0004461412f800204ba0adc0010791056600083d482ab00041ee415180022ffa0a6c001162d052e00083c48277000409d4137800204da0a4c00102d904b6000812c8257000409540db8002036a06cc00101b105160008c3c812b000404a413d800205d2089c00102e1038e00081768133000462f832b07760eac17c8972808b0004022809901c61abcaae40e38002011407180eb013203fc089883310fa2d0c580813c828300040508ccc827b00042108ccd0d5e000488d41278d5e045e000955c822b03fc26e883329690266000804501c603ac04c83d518e6338c6268025000203ac6b440998132011407180b68227000407180eb008a0eec09b80fd021231cc00087d101fe20c443b8b45151a03ac022809902261ad46008cda8227000407584cd0d6a30a2071c0010132045425f80e3008a045c1ea8112822f1f4462a411580020eec04c84bf01c60114089c6b502a5038e00080450132557407c80ff1ebe137441984650fa6554c2924045808a026407186af10be044c07dc00101f5044e00080eb0e460f2c26f80ff20b6143457d8aff15f20eec61f8b3f188241246df912f07d212e42af40fb87aa3312071c099008a1c8c1e5875b160a2a340524045800201141ea80e301d631cc07d8ebd21d9044600093f481f7000407d80e3008a03ac6718c7307aa044c0888f2121ea16ac0d341118002418c011811082270004071804501d6338c63983d50b42230c088c025021f00040758c1f296e08ba07dc00101c601140758ce318e604141ea809909be4ed405080f901461cc442190d9291e2a0c5008c6118824d9c1c281fb0d5a3282071c001008a0f5404c84df097e038c12a8f4f10861cc407d810f030a0444224846518123d347ec8ce282231aa46de410f89be0494421921b0e620b240878b7f1582343c229410f859212fc1ae91051b6e113c6de40fb80020f540508ce302ea40947ad40e38d6a000404c804507aa039c058c4bf0592137c2338527150a30fc1ae8a8318821cc489786a301620e545f394ef0127117c36640458002026426f80ff12ae038c07d80930fa2043c4198877168a2ce44d08ce718823c6c3988125045a1ac4897858b244e334c4aa88b3008a0f8c15f8a171455043e000809912ae038c07d80930fa203ac07f84df02121cc4418887716762ce461f8c410d3e25044a188db11ba22cc70586a91b4a2b6490885e9113609f41ae8acb0d9e463a049c0010142024a07dc0e30132255c07f84df01f5042600080eb0776041a07dcf1b106252cca1540f980020eec08740e3800203fc04c84df01c61ad407c8f4f03fe0f3207cc7d1059212fc07f84df0e6220c443b8b3b167230fc620869f06ba441448b912f1a05038e0008099059212fc4ab84df01c602843b390770eca20ccaac87110be62a1454184fb11b6237461f8c410caa0d746d1894281c703fc04c82c90d460d8204cc47701f6000404c83d101c6259c9fa8ebf0211038e000809907a200c407c81108133000404c83d12211026600083d1006202ac07f82c9013204343e98113106621e459d8c3f1232224c0714113800200c41e881118d6a043e0008dd301f9026600083d1013203ac9fa8c9f1ad103e600080f9106603ac1e8808309da1384873817702e62d14082906313420e14012926e81f3000408780831ebd026600083d101f200041e8809927fe331204cc099098a038e00084ed0062038c086c0310d6a0432087c0011e9a3d4431b410d80020f440518f4d02ee3d6c02d810b8002028c2df4109800203ac1e8853f065a3b1427a8411081e08bc4b98216813300041e8809901d600c435a80fc820f000409d817281fb00048914099813203ee00083d101f300c4055c6b5013b00047b04099898a027404c800107a203e49ff80ab17d614fc76283a1081e0d7a07cc0010062038e3e980e301fe1cc44188877167231044a189411b3a22cc356921081c71ad4270409d80020f4426680ab013a0262055d3ff06590276000803108d213ac25982c901fe1f4c35a81e70e6220c443b8b3b16722cf461f8c4112a21a8c64d88af125a244444788911b6213943664099800200c41e886b50002028c6fa817680ff000409d8f4c80e330fc7b1404f8d2a548a023c813009d00ce25e942c805f1f0c3e7802f25da1dba017c7c30f9e15a2010c47108aa193a00fc34f057616ec07c400985922ef40774005949a0fbc4eb8a2b000a06ea000c0090d5e011c01080010462007c0848465006601c400487d700fe058c25d89c3138a31dc7358a23151207347e7956b1f0e0bc42918c8b099e0e2c7b64001803e04242328033004201c400487d700fe011c0008201005e0a5403a40338042011c0198231006600040238021013100ce00f8001008e)))) (q (q (q (ReplayFast.packedGroup 6 0x210c0048031008a16bc59d8e6b187e1ad40bf881304f6046c0c5801101ca131c1648353245e180448c9105081204fe14491a50ab104d6004817f006204dc35a811a822b204c25881148237028c09e400982fe00c40068009026901f608d86268013058403e9443001a04942768843008a1cc440985af19a61ac459d842d17a639ac55e800906a501f603e80310d6a0034418804502c2204c018813f059205fc05180fd027a04140ae8011005a05ac5e98abd187e089416b9105123248bc205855915222a64637939f291d05ae0068ac91ed6489a0b0c17f0062003402284c7026b020c097c6b5017d045667680210a8902fe07e822901ca057205bc4650a49029674c82250442491464a80a5023e3242052c31102b604ec42c81d52996346c6d680370f2e4a12026c1552211003602686af00190166037834f05ae0c5415b404f82b6068410180d903090036022804f00b201341e580a5022a12f405b86b3028204e412684dd08ca003461840b78e46437c09d824c814b013c0268115008a016405286b30d5e014e09c821d07c2511c050921f041d013602c804f008a013405b8053025e12f426e84650a4a2a145418a87187e310409a86a90d3e0db405f845514be2b645778735065d04d64ba81391e3e087444182130c8d04be4ba8139006207740aa8135045616ac08ec05509cd02de08a804d00b202da08ac05900820772026c059009e01140b084bd09be0294029804d08ca14945428a83150e30fc62080bd06da1aa434f80bf0d9e115456c843a817f1f5c34f86a9144601144098917123236dc46d88dd1a06382c1558fcf107e16c457340bd81423d9a026c059014a058426f8045097a013c4098463285a2a145418a87151639ac6308a2321d202f435a8053281e02fc03282172ad61a8c0e680b3004201344c68317023e32ca05fc1b702c62d240bc40bd8d6a01144098161097a013ca168a85187e246448b8a871446118c02c80a500a648bc448940f036e00340b180652ad61a8c681400d808a204c61f891711b6013c73590e9157a01640bc834f057600dc18a800c80a7056c09d8859026a041c06c817900a601546d68ec10ff6190a052c16109be0114027881303fd02561a782bb017e532a02cc045098e0164052811d012a016408e804f008a045405282c902b604bc5428afb006602f43ad86a50409045608e81150525047623b805985920114263804f10260474052813912ea01640b584dd11ea11942928a8515062a1c7358abd187e31042a39107236e0aec73991050b86176465286451566208c34383ee82d7056c42c8107027a1914064854c814b0b2402284c71026058405284df150a2a0c09f8bd31cd62af461f812f18823a6411291b705ae0aec48c85110cce17646528ab70e5e0cba0b0c0310d6a079a08ec11d022a0a4c08e412f8592011426388131cd62af461f834f057639cc2bb88df26a9047608e804f008a0b242638813006204bc47a883310fa2cec59e8e6b157a30fc8748547220e46dc15d8e730bb22acc55c83ef03663f2a097c1390a02052c99d8161027a03142a6411d808a204c08e92ad10660a4a08ec04f008a0b2426388130062079c615813f16762f4c55e8c3f044a3a6415d89192572199c3508ca48113503c0b281b70279013e044812f009e0594134404f808a0a1402784dd0539013e0448167043a1abc0274103955e05e2044c04f050a09f40228299011202567378a850d66001a044c29f283d013e142827d008a204c0978975009e0a6c26e82690112059466b883316762d147358abd151a040c292408982d605bc044816d012a082c70a89cf087a145c0e783f30ca20472081ca95089204e440981631b6605e402391b7069e00dc5578315089a25647a48ab9003a040c3004269827204d4044822a809f04bc09c8975008a0a840b28175027a153404480a3018a03247798269009e3362150c2c9008a0a1413e8813053e137466b883316762d143008e6b157a30fc5468511220e011c8db82bb1ce614941fe9386853f0a4c142412f85320a7c0b28135011205b40bc812f02c104d6071813d026a05e214fc045050a0a6414d84df053b20cc4c9429b82ce041c123808902f10a66142827d008a204c164813f053239bc5428bd31cd62af461f82251d32011c8db82bb123231443c4801916450a6614a86b502de091a14ac0a3048d0a4e16483a500890a16020826484fb011425e84c7046305fc11880d902f205b409a813c84f7028c07142738b7e058c2ca863b282d09c60c181a702da038a135c63d03ea2f7a000c001161d099e000953a83cf00040f34265800213e2131c0010cad098600085a084bf000449542558002095212dc001258d077600081dc84a3000456540e78002039a126c0011329020e0008082849300042ed424780021f72122c001231509060008f5a847b0004ab6423b800254f211cc0012a6908ce00085928463000431b422d8002324a115c0011dd508a600093b6843b00049da42178002411a107c00127f1081e00093fa840b00047ca420380024e5a100c00127ed07f6000936883f7000498a41f180021c2a0f6c00126dd07960008fea83bf00049b841d7800244620e4c00126e9071e000936a838b000498241b980024f520dbc00120c506c600090c08357000486b41a98002442a0d3c0011eb1) (ReplayFast.packedGroup 6 0x11ea011c0a302ce044c120825f25ea2642006c00902ae00240b384cd2476137c02687d1001a00cc2ee8b3d12a22cec55e8e6b06d600bc26981c90d3e0d4c1a7803706221b3c68d83ab211a1fc416287d90076024c0bc8d091246000401187568077115c23988ad012e193a01bc01f05ae0aec515846b08be2982019c167020e062412380c502d900be0048167099a48ec26f804d001a12ec014c6b5012500362668167247613340b381c909be026412f8000801300bc004800d079600a426e8045097a31c2017c033005e11542388045001200a426e800d108612f440980951cd643a48838037150631846209143140e016404f403781b200ce017845508e2011400484bd102600cc01b8a8515062a1c7358c3f1882254434f809f0076023c449891311b6011c14088ad0f7e356a047c021188211542388009005213740068843008a12f4409921119da244c49e8313014e382a01dc6cf001200a426e800d108622cc8038942806f03940048045097a00a426e8525089200cc01782c91026119c0b7803719ae0594071813d16d205e201bca95001200a426e800d1086011425e881316762ce461f8c410d3e093a019c02f059211542388045001200a426e800d108612f4409803b1cd600cc5418a8919ce310459f8cd702ca09ec02081790e622b446ce8353006e43f414185c6806700cc01d8e6b005e0114004802909ba003442184bd102614940588a9510fa2ce46208db319da008402cc72b1f7900ce01782c9001a00a44218045102603945418a8918822cfc66b8165008222cc398924e805f0114004802909ba003442184bd102600cc01780591cd630fc883891711be02ec0228009097a00a401984dd016d016604a8032805f00cc006808f008a002401484dd108612f4409844b2a4a2a145418a87151239ac55e8c3f18c2288c8749107122e450c46d88dd17be263401792b10d3e0162019c045011e00cc7358abd1026002425e8c3f1232245c46e8045001212f440983530812033a072c045001200a425e8d48819f01144098009097a00a4883800d09ba210c1a9856105ae0f942358289141631bc4bd8123243500ce006808f008a002401484dd097a204c5428b890066149454a80cf17062dfc51e8ac1008a002401484bd102623d464c8a0b0a6a0d4c16b83e50511036602280090052137425e80b6819f36dc2af872b225d02c6022802902ca3314051800909ba12f429284491a86046c7ec80e2811f0114004802909ba12f4409808f012a30fc48b88df016202dc0228813001212f401480951cd6441c26e800d108602ee5418c6122864f8204dc81321d2151c859809a816301144098009097a023c04a8c3f123200a4735910721d22af426e800d108654945418c61228625ec548809b85ae2f842c24095808a002401484dd097a2a1405b408f808a002425e88130076022e7358abd187e246400ec333003900ee0518045001200a426e800d108612f44098a41150a2cec2928cd70892059408d830d020a396200ec35305ae1e24331801d027d00ce0228009005212f45428d48805302540ad808b034200cc0bc82c9005100ce09981a8805300cc01487d70012119404a815b01160684022800d097a204c01d809b026e06a409e817900ca061451a80c5018e09dc05884cd0a4a2a145438abd187e288c15d910505e21a7c04740b1826e346c1d5898508823a1a04dc00d008a002425e881309be1cc42928a8515062af462082bb225e1aa434f84e4812f13640ce4095805200cc0228813001203746154029801a011400484bd1026059c01e82c9011605bc0d0813d020a04dc0e4815d0e6200440148f9f1a7607dc0fa84490a4e2a145418bd3187e0ec45008225220a32446289244812705bc0b98179037e387c2b9818681171ad4019403d82ce06c406c817902da04cc09e4033811600f40ad80bf006602840d0813d026e05740998029005a07446f686950b7900ce1648045001212f44098033150a2f4c7358c3f044208941a78e731232124c05d866725da0c9c51586a314c100f600688310012011404585af168a2a3459d84bd08ca00f4292408b801200340b3804d017e02c405181670342046c2e0802d02b901360b38137023500fe0b381a11fb2046a004c477001100ee20182790af5002602680451026002400688310b5e2cec735803b007e441c8748b45145200c4045847108aa11a43e980ce811700fc01d800d1062002402285af167a00c43e984690d462d145148b3b187e204c48b92b91b6e237c0cd81d91f9500fe01d800d1062002402285af168a28a459d8abd167200c4261803f0faa020435085d5022a0ab40918bc303b6559201fc00d0076011426184b1106200242d78b3d12a22ce46208b4514522cec55e80310fa61a8c045803f004213a4676408b808a12c4018800908d22f0c006804510260aec16b85bb033601dc04d4041845204ac0c5821701ca038a01dc0410126140409b8135029600344188009008a16bc59d8c3f157a00c440980fd017e04f41648577042e022c16b891911be031433181d3083a00ea049c041026a052c0068831001201142d78b3d12a22ce46208b3b187e2af47358bd30062204c05f82c901262ef488285bb06f2025401387d31b46025c1598ae4826b052c0228031098e04ba004c0310d6600241b3800d026a)) (q (ReplayFast.packedGroup 6 0x2af462086a30d5a40147d28b9b0d9e20c425782bb0b76117c91d8a61099a2dbc4738e64802f00c4359815f006202ac0af800912da14fc0188003247610cc23e83f30a3a003635a80f88007000c0b2802b002e00343578040801b005c006800900060594015916709ba0ed401b84bb0d5e028c6388202806f000c0158127002f0024024800380060034419803706d621f45a28b39151a339c620801701121abc4d2871f09ba02dc4678524811300ac04480090dfa03040b780cf08de3414695820d01c20712067c23d03dd030600480890dfa003400b84dd106600dc001836b10fa2ce46208ce7168a2a3423385250d6a401c05bc4a9096a13740048dbb1bca250c45988b101334ca46768aa316ea02649f740178056002400b4089801a20cc01b836b10fa2d14546802b0012005c26e9408802f00c40bf801680b70224133403780b600ac01b405b801a016c0c1802b019e0272044ce9f0315016e0c1802b0012005e35980168007016c01580030062003426e8833006e0dac43e8b45151a5024004823d0d5e018e0b78139040a0504081817905f61664031405b8056000c09c800912ea18b40b781c30182545a01bc18302a5000e359805b006e000c01580090931000e00684dd06d620cc0158009097650245428a8315122f4c7358c41167e3c4c883834f143a21e418b87b9028e356c6608b71000629440be86310436115c104405b801a00dc0c180cf01cd00de35a8264805700ac01b8165001233143578968805702dc0b7800d005600dc0b2800901120924024822901c605e402d81e4811300dc0b78088805700dc004802b0d5e01260b28df28057002401b8165005600340518cc5110e25a4411935b016e06e402480d981d6038a024c12509da00241da875b160a2bfc57c8a091a1e31046ee925729b62b443148d9d249e250421780490376445c40c40b7801200dc0b28cc50d6625a201bc00d006e00ac06c8009016e1bf46be802b006e00341b585df119e1ac206cc36b0f8e233c2ef4037816e00dc0b7800d106613b40c180eb0226041406c87d110fe2d144d083850622044206cc0b7019500de01b836b0056003423385de806f00ac0068037019f119c05840cb81d6060c13d40b7801a20cc01580b706d62c6205bc0b70306032c39881a4819702dc015800d1066032c3e880b110fe2ce462088cf249d032e0c1827b0236090402d91e4816f00ac0068467016200dc41984ed28562a2459f808f150631046ce8a851cd62f4c004836b097621e41a787b9062e2f9c6ad8b710006524422b847315b102c63e88588806f00dc398800d005620cc276942b150631840518183016e0aa41c38105016102de051818306120a3c0db80b18216029e08980458b32090201bc00d005620cc276942b15122cfc5418c4118c228042338dbb006e493c4a088b30089023e1d39492808b0034419802b09da16242e687c50ede263c51882bf070e0e0408c8495064900ae004817f18a600340158083046100de08f9494805711dc006810d06d600c441984ed001200ac398812510fa1ac442a8cd3168a2ce445788b314122684620825329b606d44a081ad11ce0afc50b8b6e805700244b68fad04c900360048167006e393c05881370ae6023c0b78149001a08f480f400d806e059c0588137001200340538e4f005615cc022871f076a12ec3ad8afb17a608840f9826d130a1a445e5402b8ae604dc0b391eb016e08440b683ab2a2600aa058c0b1007902ee2248167040e3dfc0bc8250816302c40048167001a00dc05384df008a1c7c1da84bb0eb62bec5828af917a639ac55e8a8d188212bc74c8527097608941ff85bb225e113c6768a510ede28b41d4832701de0d42058c009006e02c407580f6816f059c06d812d065634647a395191b5902c60048037001a059c05383b50d6610e422480af95ae036c13140a789fe459a022d41f006f002401b80a7001a1acc0b3816f029208f40bc81031c3e0c1c6744037806e0dac00680af07f60112057c00d014e059c357821c814f00dc00680a710621c7c2ba40a7801a0ed401b8009014e0e940d140a7801a00dc16e8476812b06640d88133048100de01b816701d63adc5dc8777058e023c075816f04a20a3c116408f8d66003201bc045001a02540478037076a1c7c3ad8af918822bfc59f8b05151a282441884df0d6633f48978d9d0a4e22cc466845b10ee0e9c1b9824301da27740fb8bc717a102560538037812a00da053c045096e12ac00683b500121c8c26f905b15f62bfc57c8abd1a1e3104047883100fa33f48978d9d128222cca288ced15462dd404c862127de15fc5ef83e50601026622f8818811f0034357808e808b11dc006c00902ae00241698045013217745a28a8d001a14a4022800905a602642ee8b3918822cec55e883106d600340b384bb017e1a7c05387310051029e25484b50012250c4a088b32652029c1f588e315b211ac17a40a7916633b45ba80ed11ce100c35e80ca80fb106403e4099808a0024169829b097600342948a89167e154414a4045801201140ab4095851a059c0a68e10811f028c11c90b7048101660c98250808b03e403f8831001a1f4466e8b3918822d14546800905a65454a15803b0e62498201dcd37048205ca01bc1370ae60264057402f8146059c011815d025a0a3c6ec822d086a) (ReplayFast.packedGroup 6 0x21dc5a28a8d16762af47358c070586465c2688a2d0d3e008400f4103800612f40f140838106037a02cc6b501d60164128828f021d03ee07f802b0fa221dc5a28a8d167630fc55e8bd3097e0b2448c89171126040c293844f0012224c16480fa8207134426b80fb99da2dd407bc0032abe033c47440df81be03bc07b8cc481f3000c25e846509b614945428e6b220e43a45418c61187e2f4c1648577245e1aacaaf91b71cd223a408f898281ef000c01580ed168a2a34aac8f9881df000c01580bf097e32e45428a89167e03b40f181ea81db03fc66540df81be032c662802b01d3136c4c940e5800612f440984db059242f42f98c07150a1aac3e287b917a639acaaf91b71f01032e001802b052e032caac80e195122cfc2d740df816202da017c0a3005e0a346ff814d0736044a058c03d014603e40588246816f000c64740b1800642c404fc2b9167500ae015800303c100ae00188a7006200ac3a290048133000c3a285fe8057000c453802b02aa3312015c0310d6a00aa03ec003016d00ae04c802b01fe026405887d310ee2d1459c8a2919ce037c0018099024a0a9c01884691786027c45387650e223e5c03e858b0c52195433485790b7a0194351956b2251037e00188a7016f140c0a5832c8163000c453817f1ff6028c124874e813f000c85640998006053a044c45708be0aea039c2250442384c1a58313062a0822028c31707160d3a01bc36b1855005e25b8450801312ac5dd4003806e1abc039800900a2005c00180370d6608f402080a103ae07bc6f68163082211e41138433130901ce00b8037076a000c03984dd18021abc5418c41150a39ac5e9808900a2119400486b321e61a9c38d87151c522984637809f022e2dcc4f689cd0976088411294131c260e2c1d490f10251022600b800308ca022403940978282014c0754073806e1abc0288137012e056c03980a10279025e0288137006e005c0018009012e01cc11e80a10132014c98490171bda07bc0ca857322c211e4346923d086a52e204cc0eb03bd025e01b80030fa6005c02883b50ab601cc10283a5030101ce359803680a300dc3578003002e00dc02890d9150631046308a0100e6137c391846508721a9c359869d0862193c4ef8097164a210c6ee88b32649025e12d81e480a300dc00180511fa601aa039c037076a00dc00b800308ca10e2028c037002e137c00184c1180100de0048051006e03a4001801708ca01cc0588073006e002402886fd026e1ad411e8085032e065458540859bda39040c24073806e002402886fd002e000c020807307c203ac0fe820b042e1d8412e816280e700dc0288017000601cc05080f280e7000c00b87d300a2002437e80371a62337459c8c4119ce2d14546883101f2119435180850a4a401c00b84a9096a0024039408580061f4c02880090dfa00dc6988cdd167a25443518b3919ce2cec735883101f20dac04c926b200e1954042827506a5021600b8097154a021204cc01709b21a8c01b800900a21bf425a9329012e2a8c9358655200e0216327845f010a1da49f74085969e000c00b84650012193c44e845f11ae22bc9f740378012014437e8037010901e60758159124a34243c88d68806f01e4419803680f3002402886fd010a01e400b800309be0dac0ff40798012014437e80eb04c23422039d12f12862504459809880a30024028896916a60024028896900d6005c00184df22f22a145418e6b1402318462080fb097601cc4218731024a36ec42a8941070a536c7b487eb11ce0ea4794407380a200244b48b9a80d7056c66240518006005c232800900a202dc06f807300d612ec1b5855116762d147358abd151a153c292869f012e133426c84d314a228b403c801f08ae11cc3274079826e25d48c2952680e70144001801708ca02c2035c003002e1f4c05b80c119ba2d145468a2916762af441880df00a211943ce80730a5a542c03582a905e203840378079074e100c5ef841905e901ae0c08137075614f4195806b030a07b40e340e185e20bb403c8c1681bf1ad402840c1830204dc4ba81a7020e067c08e8240816f0144001801708ca137c05881ff06d60604041c6b504a9014600187d3002e11940048083016e030466e8b3b168a39ac55e8a8d00a203e425d836b0a9e43a41bc834f0a4a1364269809714a22a6c516858108320fac19340cf86e6037a060c0a11a62396c60d40b780061f4c00b84650012137c2958a85150e2a245e98e6b12a22cfc02880f909760dac2a78379069e21e45f2882510562d2c055845708e6198493240ab895e3a64a6540518006014400b40898fa61622041c0030fa6005c23280090106022425d836b0a5a2a2459f8cdd10f204e44ba88230c8e1654a934089802e000c3e984650b1203e2041c01700061f4c232800922f22a145438a8917a639ac4a88b3f0d46337404184bb06d6153c1bc887917ca20945a586ad113a027c46b8457095e03b2041c003002e45e45438a230fa6119401b8833030201240328217028a0bc41958898809308e45a48240806f000c00b84df0fa61194a8a401780621acc00b8155001225b466240178012005c4b68031200a3e9437a8f1c802f002401880170d6a28fc015c083029602fa00bc003002e00244b68b9b0846052c018801706d6000c3e9800912da220459d8b3917a6))) (q (q (ReplayFast.packedGroup 6 0x7ec664406f8006011c02c8745003e144c09b826f0d6a0e5c0e081bf0dee05e46954057808e0164015801f000a05940c180ff0fa212f443c8b45151a1ad40b780f52a41011e00180590e8a011c4b18764808f007c015800500b2011c3eb8465059212fc07f80ed181a2cec5a28c3f151a245c48c85250922224c266805707c235245288a53141e01bc030c0030e8a030c0c280872381015e0018abd0592060415c80572519011e25f816502ce060c07f87d110f22cec5a28bd31cd630fc5468d49008d0166001802b003e0014045805908ca01840ac815b102612f426d8525150a2a0c735836d18c243a4734812500e9018602c802b0162001202ec64500c201940c282f101aa0172030c20f00c22db2045c08b02ce00640c1401f8006007c025c95f019d007e001802b003e012c05080cb0e8a1d8405980f2818704e40c6826f037e0902059c0a1018502c60768b45151a02c204ec00301424e9c0bb408b9a462a2459f80ed02b2056c40980f88097000c015801f08ca001404580cb1e3e258c07f87d301da2cec5a28b39157a28a44d08a8d19ce020c1f080eb0096149404e810506ee058c0328c42813b000c04580cb1e3e258c002802b003e020c1f080eb01da2d1454684650fa62cec55e8a2913422ce4673804b0a4a133405984cf1a9230fc07f8745013902ce00181390836085c0b1404b8006020c5e18f1f12c603fc01584ad0972036406d816300ca085c79285d505e602cc105889b046a2f7c367827f0095036e001802b020a062c4cb801111362a645518af317be106431286270d02164439b86b90ed2192c2ac831c81b3000c78f87450272058c10b841b0416273c4a4823518461a547a9408380061d142898137010609b410582168197000c045801f005600140588a8515062a247358c3f18c22cfc076896302b2056c78d8767102612f487484db024a1b3caa040b1a1b2515c0c0408b800600ac00f8005097e32e45448b3f01da258c0ac815b102603e406e401f800600ac002816502ce060c25e801f011602c468280cb0a1608343a28e61282d032e05884490056136c07085248163000c05181ef1a76065c7cb876119921a548f2408b800a059407080590056119c00f8005030612f40b280ff02ce352429284cf0b5e2cec55e8c3f01150276a0b87610cee1b3c63d89171232189c3618db08117000c3a280a3282e1d842e086770d9e150463d831c8107000c3a2816304de05e40e5941680b300ac002818302ca03a40b34021a16e05e200fc003000a060c0b3802b00321d143b080a301850016001802b0106257c4b180ff000a007c3e88877168a2a3401086b528ae054a01dc0031ace064c0c54021803e001401086b5007604c40bc81748077000c0b7874504ce35840e240218006020c4b1802b0042007c3e8895f01fe21dc5a28a8d167630fc7358bd3000a12fc6a48047032100a606d81ec8043000c0418963003e257c00280290075007e00180050106257c4b180ff0056010404e84bf0592007c01080ed16762d147358abd187e2a3478989191a92026a010c041013a00ac16484bf01fe16bc0458b3a803f000c3a28513026e03f4136813d018a085a002c0030106257c4b180ff0056007c26d80050fa221dc5a28b39167a26845468ce712a250ac01084650a4a12f425684b9034a04942368cd3054e265c50184168043000c015808312c6007c26d895f1326000c015808312c6007c26d80050fa2257c07f8877168a2a34a15816f13420694092895519a6041c154810a800b000c04189630056007c26d800512be08a42d78b45151a50ac05080d901c612f47ec84490a49007e00180050106257c4b180ff005602fc3e88877168a2a3400f94570006020c4b1802b003e001405f802112bd007e0018005017e020c4b1895f00560a6c00f800500b202fa002c0030106258c4af802b01620394aac8a89167e03b400280ca8163000c015808312be258c07f80b10fa221dc59d810301f61ad40d240b18006020c4af89630162000c04180ef12bd000600181370a2605b4000817901d60b148b283ab10ba0cf2041c083019f000c0c78766800b00ac26d87d110fe2d14546942b1672339c4d08a0916762af485e8413233614a42558a5119da28b40d281250d3e0e1415380050c9e092c23981f5019e0c92084c25f022503c6064851a8107020c06f4047897a03fc16485770c0224642ab8f13069e011c4fa88930d8e2c9c11140df800603763a287648053000c289804d006616bc59d82b9005100ee35a803a81073314015808308ca037c3eb80ff10ee2d1459c89a1151a339c3548d2301ba03c426d85251e36049423682a7132e231c32740dd805603fc3eb80dd10ed03c6015808301fe037c3eb8877168a2a346918021821203fc3eb8877168a2a342328cb914660b0c07884b911362944507806f0d3e0082037c0ff10ee2d145148b3b157a18042b082bb07ca10641458bdf00de0bca041c0831989043648c891711224f9200cc003097a204c16490bd150a1aac5e98e6b187e08946fc91b7008e15dc9178c5100320a244748b671415020e015808309b603fc43e8b45151a5564a158f1b024a00ac07f887d168a26841c28387055205bc546810702173a54292410786220802041cff501be00ac07f87d110ee2cec04181030536007e25e80ff0fa2) (ReplayFast.packedGroup 6 0x1140a040278042001400b8835001a00c40c88465004603fc6158061168a133495140178006008400288230a2600bc0548003002e00bc01080051046009c3e980330356170c2ab403380060dac04f8c82805f000c00680210e8a144c09b826f037e070c66481791fbd009e001800d002e00842898093009a00cc04f8550804300340188005004e20d441484db004603fc01784bd007211941f08525150a2a245e98e6b157a30fc59f90e9220e00dc10e802106f237e41734039801a00140138835004600bc01880190072000c0068005004e20d40118031005e12f43a084db0aa22cec5a28e6b187e2a342928d4908b600fc2d3922e807f03fc41c8f1519d900be0028027106a00340d28183006200bc05e800301fe00340028027106a06940c187d3006211943a084db18562cec5a28abd14522a3429284ad097200fc3b086cf0ac100fe41488391eda284c00a402f81fe1f4c23288291a460b2425f8a85150e2f4c61f8a2312320d744498839142600545de8f6c802b0bc417680150515009e001804b001a00c4017801706d612f401f8465008602746418b3b168a2a3429284d109ae009a021c003007e1f4c006803108ca005c25e802f06d60014411855116762d147358c3f06da28a45468525099a00ac3a0813b00ba05da015c82711de00aa01fc003002e003401884bd005e0dac002829b02ce209c05f855116762d1461f8a8d01761aa429284d1005623bc34f922f18921154a0e402f801a00c400b802f0046040c5428e2d1a46112401f402f8006003401880170aa22cec081804a804b104ca53852a802f0034008c18104a900360068099000600340028823002220d409c8f53002e009435a821d0b320f840bc80a302c500960018017000a208c0068011106a04e47a987450426000c0028823001a004441a81391ea6005c075816300aa06440d585ab015a146c01287fb06c9005e001800d000a004441a8467104606ac2e181391ea61d1400b836b097630342968a8517a62af461f802305923e6c010c36b0592441418e922f0ab22a64842401782721ad42ca85990482058c10b80d3284d004600680110d6a020a008c003001a119c3a281370a2609b40f98011097614b406f8a8512be2f4c16482208023000c00687450a2604dc1368005104603040c092bf25ce346a006c003000a004400688a700fa20d478d400d8006001400687410022208c35a821d0ec233242ca8e5b02d23d4a006c003002e0084a16800d097a012a006c005106a0032010c005106a005c3e98a89167e0a8c0064017800600440028017106a1d040178021097a010a010c005002e20d4008802f06d63034051802104e500be07582708057000c2688b71294e224c5f18918802f00440b3812e8023000c0028011114e2f0403e4011802211a43e98005005e00ac41786b521b22a145418a8717a6288c5e18059002e000c00887d308d20014017874100561ad486c8a8712a201645118bc3150a2af45e9882f104612ac25b84bf12be181c02b8a53149a33b45a88839074e51b4326864b1176017c46b87870639015e00184db083a06bc1558515137623b45ec401780ae005a02cc00300b1005e26d8469002e0894110800914a607e40fa81af0556304445b89ba80af000c551858f00ae016636782c92941015e112822102f609aa015c003000a0044017874108d2208c02b84cd00560164716402b827619140c0800b0056146a02bc005002200bc6348a871446015c02cc00315122cfc542874102ee040c01b895f0c09015e0028823027611a43e9818100ae0bc41548dad06561ad410b804880af01940408074805f11a441a8827105a015c03784ab096e016426b94a728a228b44778323074e17dc59d8b4516722af45148089005e0aec16b861b1dc60f9c036814280b31f4c0ff8c69074e090c5428a83150e2f4c50089e514460162037c82d104e20d43e9942d150a2a0c5438a8917a628044f28a23167e17dc12c88ef00b2529c00b8457005d0166234805900de2f7c0fa910f047e558a037c07702f60bc4a6b955080b304840d686ad0d4655841294011800600440a780030022001402c84db28562a145418e6b157a2804037836b09760d3c1a9837500fe1e2c14082831a2e1a8c3568af10d82115c18e407f80060164037801912be136ca158a8509762f4c0088005210a1a8c35692eb15b21b3c6fb406f80221ad403740758006001441180a71ea501be0c180e680b3000c23380110e820014411813b02ee191403f836b097638b46068a85014616542cb810302e210fc07840118006001441a80111502015e1b5882d104e20d423384bb1c5a011c5428a8917a639ac59f834f2a1e0964055802f88e651aa008c003000a20d454080110047000c02540118006119c002883502ce20b416484bf0d6a00bc008888f06ba2e0c5be86a30d5a27fc54689510a4e235c26b90db117605f45a8821f03f2297a008c6b5097e0b2407f8467106a20b441388ef14d22dc45058011294e149c5428bd3157a30fc48b800901ed004625f82c908ce0fe4449817d004624640ae8b8300220a1c206404783f2115c044803b9b320882015c00310ba4e6a00fc003051e0a44146815d10c62512002c0030096000c02c80470172000c02b804700b21d14015801f000a01bc35a83e1007602446f681d7010a)) (q (ReplayFast.packedGroup 6 0x2960068021000e0292027c00d000e013a029c021001a001c02940b98826008205ac2370041000e0018007281902ce0068007028102c69948020815f0334010400b800e002a002c6a7000902b61a280048157000c0038b3281530034003825a814f001c12340a3801a08f2050c02105ba001204fc0070471027600682328137001c0019288813355240024093a8a20082048d19b0041023e0068206811b001ca07408b801a001c0dc4089a36a0082043d0bd0041021600381b68107001c00190ea8103455c010407f9c42008203ed0d9004101ee00681a080f3001c2cc4077800e000c5fa40758006001c4334073801a06fa037c003000e1d32036c0070006344a035c0030a2501a60018d6e80cf001c09c4065801a021a030c00d0309017e00680a080bb001c323405b80420d0400240598006252a02bc00d02dd01560018150809b001c09d404b98020082023c69d000901162188004808712ac01040418e3a001201fc4cf004100f62688020807300340c9403589760082019c465004100b61e5800480570ed400240278a52008200fc52b0041007626d802080371d6c0024017800e1912008c4bd0041003e10e800780060014010800d001e001c00883cb08c210c44ae8151003601ac39090d9024a136c541869d140231846ee936719424372008c0030042003c008801f160a2a3400b84bd12ba054400d90d900d5005e010801f160a2a3400b8e210039005e0078037000e056c01e80170081007e016801d801a00dc0508007004e37b40df81792842083a00dc00d006e02840038030802f00842328c4b00590026001810c800f0084002800d00220ed425d8009002e2f4c735800706de004c5458b010d4e0b3c34e864f13aa27cc03940078006008400680170022002400784bb02a20064003401780420014008800909762a1457d802a8013008400180110976003c0048013150a0ae44ae806a8013001400680030042003c00884bb076a0544011881300f61c840238afb160a2f4c55e8c3f1412089474c80090b7617b42bb8c510762006c4748121254a2dba009ccb900410046002800f00221b3c1e583b5002d0046002800f024e0084001800f005a2c14546801101d6004c86c808d00420034002802d160a2824390936703e61672009c00d002203ac12240118006003c0ac8ffd000a0084390802d160a282400884db221e2bfc68781250b16495c54689a115f630fc25f835d0a4e116c2278a51145a356c192884107121ea43144011800600b45828a8d001e07a40108d23001a000c42b8159003e00446828509065235a493d824080230034057400f801a001401b80a1001e0f2c1da8031000a003c218846100221a7456c40118042004412c8b45151a466c0668a532652364a008c00d0042001400783b50d9e00dc05080eb03fa34240f98193004e1c840089367140a280459f8af9068a0962008c18102ba044a007c00d006e02840088033006200840098835001e0dac43e8b45151a2cec61f8abd1cd600dc25e89191a9200742328525099e026a00ec021001e12f4009883506d621f459d8c3f12322af47358037003900ce0108005002620d4007836b10fa2d0c5808b45151a12ec015c40522ad004e001800d0042004401b80a10a2604dc0098027072e315c69d8ded037e05e411d8479081e3424117866904162fca009c02100060014008800f06d606f424740118042003c1b5802d160a2bfc5468b3f2336033443e83912a1e33b447784a9232d003e00680370142003c0098031000a00840068011005a049426d80d7160a2bfc224846513422cfc0c191dc802700140108037005600cc0098b4516862a3458091b5080a0862009c005004220d412c808f10fe10143dc8b05151a104c8da801323de02d2019c00d000600140508513026e077c0c080390052071c06287d30e22418410a88231e7500ae010802d160a2bfc5468b3f006600460068010801f00840068003006e028401580eb007e009c0218c571a7637b423c81bf0e9608bc207825704160e5c00785650069010e00680eb0306016a01fc02100d200b2015c00d000a008401b80a1097e00ac01f875b080a1c44014806722ad00a6001800d0a2604dc0ef8181038e00a4137403f804203fc01b8b0515fe2a3459f8d2328be00e60068003030602842898137021100ae01084bf01fe00b457d8aff187e2cfc48c802b11a221da015c021000a12fc07f802d15f630fc48c889306ba2c145468bd3105a209c015876f0a4e113c28f8cec804f00340cb8026806f1abc002403380263882018c00d047a00c40138dec806300340cb8651047a38d4042402da7860012013c00d0006064c7bc818b16b1008e006816f026e059c09e4021801a00c200bc00312ba01e2009c835011e21fc8da87b901a100060018167026e144c136820b041a0002006c6b3000b000c006800512c64332006c005001a00c40108017106a04e4013802300260f840d4822a8027000c0118021000a005c41a81390e8a00340b78013037e083a011c003004e00144118021002e20d40d585c3001a008c0188033005a0f84102402d8006003400b8021000a20d401188230356170c013803302de06340648101005a313a019c7d10aad009e001800d000a005c41a80231046008409c8f530e8a00c40178027097e03ac0f89416805f) (q (ReplayFast.packedGroup 4 0x17c029820f00e6018a00bc0eb006e02ca003c00d0012005c01b801b000a011c04d86c50d82001c1b5803500760aea003c05f000e16fa00bcb0515fe2a3459f80b901120d5c01f8043004d00360048017006e019c00640178012022c037806700ee005c01b80b301920234080400d80be020c10740098012013403a800d002a00dc00d805f0e22017403c820f0142012200acaff167e005400cc5510546017c3e980a6802b2bfc59f8b05009a02543e985f7110221fc1b980ab0f4602740198a8d145202e40108a0f00290036004808b006e01340ad805f0226003403a8018801b056c026813d001a01ea00cc08d016e040406480c7002e016468d4009803a00245828aff151a2cfc03e8057001e060c00c8089004e007c2248a9506ae010c075808f010a044a00cc009160a2a3457f8b3f0116003e03e80af00fe022400880b500a9002600e80370012022c0568305168a2a3402580810112060c049800e80130094017800900320152004c02f006a021c5428e6b00a22f4c5418a01187e00940018035013212bc409835d220a151c874834f00120104052402f806e017c05485be804b02b41828b45151a020404480b0801b01940bc4007800e00340174021804a008200cc0190041025e0068007012e0082024c0070091018e003800d00c5) (ReplayFast.packedGroup 3 0x1006e017a000c00b001200c4004800700060004007801101d600340424001800a00040018015015a011c3278013002e2a2459f8018802f024405780b119da00f40134013801203ac04f401180060044007c025160a2bfc5468b3f001d004600480eb02c5003601c8d088007002c0014001808a0002005c02d000100260158000800f1b3c000c00900ce01bc003807500d601b4005800d009e000404e80a3012e30ac008805b167601c4034400d8012001c005806700de01ac13681f3006a08845e98a850026008a005c06b00ea01bc0c0802900160182003c00900ce00340038017006e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700452 : (runProg 6 (evenMask 217) (s700452,get4 s700452 0) p700452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  intro h6 h16 h24 h40 h44 h60 h64 h80 h94 h104 h109 h116 h118
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u108 := (R u44 Z2223 44)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2737,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z634,Z3460,Z634,Z634⟩,(R u25 Z1293 25),Z1959⟩,⟨⟨Z161,(R (R (R Z2866 u24 24) u40 40) u64 64),Z161,Z161⟩,⟨Z901,Z3613,Z901,Z901⟩,(R Z1446 u124 124),(R u41 Z2181 41)⟩,⟨⟨Z298,Z3165,Z298,Z298⟩,⟨Z1029,Z3762,Z1029,Z1029⟩,Z1587,Z2373⟩,⟨⟨Z474,Z3320,Z474,Z474⟩,⟨(R Z1170 u24 24),Z3878,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1773,(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z695 u6 6) u16 16),Z3509,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,(R u25 Z1343 25),(R Z1998 u40 40)⟩,⟨⟨Z185,Z2990,Z185,Z185⟩,⟨(R Z931 u81 81),Z3647,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u89 Z1490 89),(R u44 Z2232 44)⟩,⟨⟨Z318,(R (R Z3208 u94 94) u118 118),Z318,Z318⟩,⟨(R Z1063 u17 17),Z3789,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1607,Z2391⟩,⟨⟨Z504,Z3339,Z504,Z504⟩,⟨Z1189,Z3904,Z1189,Z1189⟩,Z1808,(R u49 Z2587 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2806,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z738,Z3538,Z738,Z738⟩,(R u89 Z1381 89),(R Z2025 u104 104)⟩,⟨⟨(R Z218 u6 6),Z3044,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R Z962 u17 17),Z3675,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1517,(R u41 Z2287 41)⟩,⟨⟨Z342,(R Z3235 u64 64),Z342,Z342⟩,⟨Z1095,Z3830,Z1095,Z1095⟩,Z1712,Z2416⟩,⟨⟨Z544,Z3392,Z544,Z544⟩,Z1233,(R (R (R Z1870 u104 104) u108 108) u116 116),(R u60 Z2637 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z767,Z3577,Z767,Z767⟩,(R u60 Z1410 60),(R u41 Z2123 41)⟩,⟨⟨Z282,Z3113,Z282,Z282⟩,⟨Z998,Z3729,Z998,Z998⟩,Z1567,Z2342⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3294,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1144 u118 118),Z3861,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1751,(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨⟨Z593,Z3432,Z593,Z593⟩,Z1249,Z1913,(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2744,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z644 u9 9),Z3467,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1297 25),(R (R Z1973 u104 104) u118 118)⟩,⟨⟨Z173,(R (R Z2890 u104 104) u118 118),Z173,Z173⟩,⟨(R Z907 u17 17),Z3617,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1453 25),(R u41 Z2185 41)⟩,⟨⟨Z303,Z3175,Z303,Z303⟩,⟨(R Z1038 u116 116),Z3767,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1594,(R Z2377 u109 109)⟩,⟨⟨Z478,Z3325,Z478,Z478⟩,⟨Z1174,Z3882,Z1174,Z1174⟩,Z1784,(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2791,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z704,Z3515,Z704,Z704⟩,(R u25 Z1354 25),(R Z2002 u40 40)⟩,⟨⟨Z189,(R (R Z2995 u121 121) u124 124),Z189,Z189⟩,⟨Z936,Z3654,Z936,Z936⟩,Z1502,(R u60 (R u44 Z2237 44) 60)⟩,⟨⟨Z326,Z3222,Z326,Z326⟩,⟨Z1070,Z3803,Z1070,Z1070⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2398⟩,⟨⟨(R Z510 u73 73),Z3345,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1193,Z3910,Z1193,Z1193⟩,(R Z1817 u97 97),(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2815,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z744,Z3543,Z744,Z744⟩,Z1394,(R u41 Z2085 41)⟩,⟨⟨(R u65 Z227 65),(R u60 Z3056 60),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z971,Z3682,Z971,Z971⟩,Z1523,(R u41 Z2294 41)⟩,⟨⟨Z346,Z3246,Z346,Z346⟩,⟨Z1113,Z3845,Z1113,Z1113⟩,Z1726,Z2426⟩,⟨⟨Z555,Z3397,Z555,Z555⟩,Z1237,Z1875,Z2641⟩⟩,⟨⟨⟨Z147,Z2834,Z147,Z147⟩,⟨(R Z772 u80 80),Z3594,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u60 Z1414 60),(R u105 Z2148 105)⟩,⟨⟨Z286,(R Z3131 u57 57),Z286,Z286⟩,⟨Z1005,Z3738,Z1005,Z1005⟩,Z1571,Z2346⟩,⟨⟨Z385,Z3304,Z385,Z385⟩,⟨Z1148,Z3866,Z1148,Z1148⟩,Z1755,(R u49 Z2490 49)⟩,⟨⟨(R Z612 u80 80),Z3437,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u25 Z1256 25),Z1924,(R u49 Z2698 49)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2748,Z35,Z35⟩,⟨Z658,Z3495,Z658,Z658⟩,(R u89 Z1317 89),Z1988⟩,⟨⟨Z177,(R u60 Z2958 60),Z177,Z177⟩,⟨Z922,Z3632,Z922,Z922⟩,(R u25 Z1460 25),(R u105 Z2209 105)⟩,⟨⟨Z307,(R Z3179 u64 64),Z307,Z307⟩,⟨Z1042,Z3774,Z1042,Z1042⟩,Z1598,Z2382⟩,⟨⟨(R Z484 u9 9),Z3330,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1180,Z3886,Z1180,Z1180⟩,(R Z1789 u33 33),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2795,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z719 u80 80),Z3525,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1366,Z2016⟩,⟨⟨Z193,(R u60 Z3005 60),Z193,Z193⟩,⟨Z944,Z3663,Z944,Z944⟩,Z1509,(R u44 Z2241 44)⟩,⟨⟨Z331,Z3226,Z331,Z331⟩,⟨Z1077,Z3820,Z1077,Z1077⟩,Z1639,Z2402⟩,⟨⟨Z519,Z3355,Z519,Z519⟩,Z1198,(R u44 Z1827 44),(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2819,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z748 u16 16),Z3559,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1402,(R u105 Z2101 105)⟩,⟨⟨(R u65 Z237 65),(R u60 (R u44 Z3066 44) 60),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z983 u81 81),Z3697,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1556,Z2331⟩,⟨⟨Z350,Z3258,Z350,Z350⟩,⟨(R Z1120 u6 6),Z3852,(R Z1120 u6 6),(R Z1120 u6 6)⟩,Z1731,(R Z2430 u109 109)⟩,⟨⟨(R Z564 u73 73),Z3417,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1241,Z1886,(R u60 Z2645 60)⟩⟩,⟨⟨⟨Z152,Z2839,Z152,Z152⟩,⟨Z776,Z3601,Z776,Z776⟩,Z1431,(R u105 Z2152 105)⟩,⟨⟨Z290,Z3146,Z290,Z290⟩,⟨(R Z1014 u24 24),Z3753,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1576,Z2354⟩,⟨⟨(R Z402 u104 104),(R Z3311 u124 124),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1162,Z3870,Z1162,Z1162⟩,(R Z1760 u97 97),(R u113 Z2506 113)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3447,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u89 Z1272 89),(R Z1945 u40 40),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2752,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z671,Z3503,Z671,Z671⟩,(R u89 Z1324 89),Z1992⟩,⟨⟨Z181,Z2964,Z181,Z181⟩,⟨Z926,Z3639,Z926,Z926⟩,Z1471,(R Z2221 u108 108)⟩,⟨⟨Z314,(R Z3184 u64 64),Z314,Z314⟩,⟨Z1051,Z3782,Z1051,Z1051⟩,Z1602,Z2387⟩,⟨⟨Z499,Z3335,Z499,Z499⟩,⟨Z1185,Z3898,Z1185,Z1185⟩,Z1798,(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2802,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z724,Z3531,Z724,Z724⟩,(R u89 Z1371 89),Z2020⟩,⟨⟨(R u1 Z207 1),Z3017,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z954,Z3670,Z954,Z954⟩,Z1513,(R u41 Z2277 41)⟩,⟨⟨Z335,Z3231,Z335,Z335⟩,⟨Z1084,Z3826,Z1084,Z1084⟩,(R Z1654 u94 94),Z2408⟩,⟨⟨Z531,Z3366,Z531,Z531⟩,Z1229,(R (R (R Z1865 u104 104) u108 108) u116 116),(R u60 Z2633 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z762,Z3566,Z762,Z762⟩,Z1406,(R u44 (R u41 Z2119 41) 44)⟩,⟨⟨Z275,Z3105,Z275,Z275⟩,⟨Z989,Z3704,Z989,Z989⟩,Z1560,Z2338⟩,⟨⟨(R (R (R Z374 u6 6) u16 16) u24 24),Z3262,(R (R (R Z374 u6 6) u16 16) u24 24),(R (R (R Z374 u6 6) u16 16) u24 24)⟩,⟨Z1127,Z3857,Z1127,Z1127⟩,(R Z1736 u33 33),(R u44 Z2436 44)⟩,⟨⟨(R u44 Z574 44),Z3425,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1245,(R Z1897 u33 33),Z2681⟩⟩,⟨⟨⟨Z157,(R (R Z2862 u24 24) u64 64),Z157,Z157⟩,⟨Z896,Z3609,Z896,Z896⟩,(R Z1442 u124 124),(R u44 (R u41 Z2171 41) 44)⟩,⟨⟨Z294,(R (R Z3157 u109 109) u121 121),Z294,Z294⟩,⟨Z1018,Z3758,Z1018,Z1018⟩,Z1583,Z2369⟩,⟨⟨Z459,(R Z3316 u124 124),Z459,Z459⟩,⟨Z1166,Z3874,Z1166,Z1166⟩,Z1765,Z2522⟩,⟨⟨Z622,Z3454,Z622,Z622⟩,Z1288,(R Z1949 u6 6),(R u113 Z2725 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z640 u9 9),Z3462,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u25 Z1294 25),Z1968⟩,⟨⟨Z163,Z2875,Z163,Z163⟩,⟨Z902,Z3614,Z902,Z902⟩,Z1447,(R u41 Z2182 41)⟩,⟨⟨Z299,Z3166,Z299,Z299⟩,⟨Z1032,Z3763,Z1032,Z1032⟩,Z1588,Z2374⟩,⟨⟨Z475,Z3321,Z475,Z475⟩,⟨(R Z1171 u24 24),Z3879,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1774,(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2787,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z696 u6 6),Z3510,(R Z696 u6 6),(R Z696 u6 6)⟩,(R u25 Z1344 25),(R Z1999 u40 40)⟩,⟨⟨Z186,Z2991,Z186,Z186⟩,⟨(R Z932 u81 81),Z3649,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u89 Z1491 89),(R u60 (R u44 Z2233 44) 60)⟩,⟨⟨Z319,(R (R Z3209 u94 94) u118 118),Z319,Z319⟩,⟨(R Z1064 u17 17),Z3791,(R Z1064 u17 17),(R Z1064 u17 17)⟩,(R (R Z1627 u16 16) u24 24),Z2392⟩,⟨⟨Z505,Z3340,Z505,Z505⟩,⟨Z1190,Z3907,Z1190,Z1190⟩,Z1809,(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2807,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z739,Z3539,Z739,Z739⟩,(R u89 Z1382 89),(R Z2026 u104 104)⟩,⟨⟨(R u65 Z221 65),(R (R Z3047 u121 121) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z967,Z3677,Z967,Z967⟩,Z1518,(R u41 Z2288 41)⟩,⟨⟨Z343,(R Z3236 u64 64),Z343,Z343⟩,⟨Z1100,Z3831,Z1100,Z1100⟩,Z1723,Z2417⟩,⟨⟨Z545,Z3393,Z545,Z545⟩,Z1234,Z1871,Z2638⟩⟩,⟨⟨⟨Z139,Z2831,Z139,Z139⟩,⟨Z768,Z3578,Z768,Z768⟩,Z1411,(R u41 Z2125 41)⟩,⟨⟨Z283,Z3119,Z283,Z283⟩,⟨Z999,Z3732,Z999,Z999⟩,Z1568,Z2343⟩,⟨⟨(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),Z3298,(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40)⟩,⟨(R (R Z1145 u94 94) u118 118),Z3862,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1752,(R (R Z2485 u80 80) u104 104)⟩,⟨⟨Z594,Z3433,Z594,Z594⟩,Z1250,(R (R Z1918 u97 97) u109 109),(R u49 Z2692 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2745,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z646,Z3488,Z646,Z646⟩,(R u25 Z1298 25),(R (R Z1974 u104 104) u118 118)⟩,⟨⟨Z174,(R (R (R Z2892 u104 104) u116 116) u118 118),Z174,Z174⟩,⟨(R Z908 u17 17),Z3618,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u25 Z1454 25),(R u41 Z2186 41)⟩,⟨⟨Z304,Z3176,Z304,Z304⟩,⟨(R Z1039 u116 116),Z3769,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1595,(R Z2378 u109 109)⟩,⟨⟨Z479,Z3326,Z479,Z479⟩,⟨Z1176,Z3883,Z1176,Z1176⟩,(R Z1786 u33 33),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2792,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z706,Z3521,Z706,Z706⟩,(R u25 Z1355 25),Z2003⟩,⟨⟨Z190,(R (R Z2996 u121 121) u124 124),Z190,Z190⟩,⟨Z941,Z3656,Z941,Z941⟩,Z1503,(R u44 Z2238 44)⟩,⟨⟨Z328,Z3223,Z328,Z328⟩,⟨Z1071,Z3806,Z1071,Z1071⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2399⟩,⟨⟨Z512,Z3347,Z512,Z512⟩,⟨Z1195,Z3911,Z1195,Z1195⟩,Z1818,Z2600⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2816,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z745 u16 16),Z3553,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1399,(R u41 Z2086 41)⟩,⟨⟨(R u65 Z231 65),(R u60 (R u44 Z3060 44) 60),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z979,Z3684,Z979,Z979⟩,Z1525,(R u41 Z2295 41)⟩,⟨⟨Z347,Z3247,Z347,Z347⟩,⟨(R (R Z1116 u6 6) u24 24),Z3847,(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,Z1728,Z2427⟩,⟨⟨Z556,Z3399,Z556,Z556⟩,Z1238,Z1879,(R u60 Z2642 60)⟩⟩,⟨⟨⟨Z148,Z2835,Z148,Z148⟩,⟨(R Z773 u80 80),Z3595,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1425,(R u105 Z2149 105)⟩,⟨⟨Z287,Z3133,Z287,Z287⟩,⟨(R Z1010 u24 24),Z3741,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1572,Z2347⟩,⟨⟨Z391,Z3305,Z391,Z391⟩,⟨Z1159,Z3867,Z1159,Z1159⟩,Z1756,(R u49 Z2491 49)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3441,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u25 Z1257 25),Z1929,(R u49 Z2699 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2749,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z666 u73 73) u109 109),Z3496,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u89 Z1318 89),Z1989⟩,⟨⟨Z178,(R u60 Z2959 60),Z178,Z178⟩,⟨Z923,Z3633,Z923,Z923⟩,(R u25 Z1464 25),(R u105 Z2210 105)⟩,⟨⟨Z308,(R Z3180 u64 64),Z308,Z308⟩,⟨Z1044,Z3776,Z1044,Z1044⟩,Z1599,Z2384⟩,⟨⟨Z496,Z3331,Z496,Z496⟩,⟨Z1181,Z3893,Z1181,Z1181⟩,(R Z1791 u33 33),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2796,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z720 u80 80) u94 94),Z3527,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u89 Z1368 89),Z2017⟩,⟨⟨Z194,(R u60 Z3006 60),Z194,Z194⟩,⟨Z945,Z3665,Z945,Z945⟩,Z1510,(R u60 (R u44 Z2242 44) 60)⟩,⟨⟨Z332,Z3227,Z332,Z332⟩,⟨Z1078,Z3821,Z1078,Z1078⟩,Z1641,Z2403⟩,⟨⟨Z520,Z3357,Z520,Z520⟩,Z1199,(R u44 Z1833 44),(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z749 u16 16),Z3560,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u60 Z1403 60),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨(R u65 Z238 65),(R u60 (R u44 Z3068 44) 60),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z984 u81 81),Z3699,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1557,Z2332⟩,⟨⟨Z351,Z3259,Z351,Z351⟩,⟨(R (R Z1121 u6 6) u24 24),Z3853,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,Z1732,(R Z2432 u109 109)⟩,⟨⟨Z565,Z3418,Z565,Z565⟩,Z1242,Z1887,(R u60 Z2646 60)⟩⟩,⟨⟨⟨Z153,Z2840,Z153,Z153⟩,⟨Z883,Z3603,Z883,Z883⟩,Z1432,(R u105 Z2153 105)⟩,⟨⟨Z291,(R (R Z3152 u109 109) u121 121),Z291,Z291⟩,⟨(R Z1015 u24 24),Z3755,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1579,Z2366⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z3312 u124 124),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1163,Z3871,Z1163,Z1163⟩,(R Z1761 u97 97),(R u113 Z2507 113)⟩,⟨⟨Z618,Z3449,Z618,Z618⟩,(R u89 Z1273 89),(R (R Z1946 u6 6) u40 40),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2753,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z692 u6 6) u16 16),Z3505,(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,(R Z1340 u94 94),Z1993⟩,⟨⟨Z182,Z2965,Z182,Z182⟩,⟨Z927,Z3641,Z927,Z927⟩,(R u89 Z1484 89),(R u44 Z2228 44)⟩,⟨⟨Z315,Z3185,Z315,Z315⟩,⟨Z1052,Z3783,Z1052,Z1052⟩,Z1604,Z2388⟩,⟨⟨Z500,Z3336,Z500,Z500⟩,⟨Z1186,Z3901,Z1186,Z1186⟩,Z1799,(R u49 Z2578 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2803,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z735,Z3533,Z735,Z735⟩,(R u89 Z1378 89),Z2021⟩,⟨⟨(R u1 Z211 1),(R Z3025 u57 57),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z955,Z3671,Z955,Z955⟩,Z1514,(R u41 Z2281 41)⟩,⟨⟨Z336,(R Z3232 u64 64),Z336,Z336⟩,⟨(R Z1091 u81 81),Z3827,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R (R Z1655 u80 80) u94 94),Z2413⟩,⟨⟨(R Z536 u9 9),Z3370,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1230,(R (R Z1866 u104 104) u108 108),Z2634⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2827,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z763,Z3570,Z763,Z763⟩,(R u60 Z1407 60),(R u44 (R u41 Z2120 41) 44)⟩,⟨⟨Z276,Z3107,Z276,Z276⟩,⟨Z992,Z3706,Z992,Z992⟩,Z1561,Z2339⟩,⟨⟨(R (R (R Z375 u6 6) u16 16) u40 40),Z3263,(R (R (R Z375 u6 6) u16 16) u40 40),(R (R (R Z375 u6 6) u16 16) u40 40)⟩,⟨Z1133,Z3858,Z1133,Z1133⟩,(R Z1737 u33 33),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨(R u44 Z575 44),Z3427,(R u44 Z575 44),(R u44 Z575 44)⟩,Z1246,Z1900,(R u49 Z2682 49)⟩⟩,⟨⟨⟨Z158,(R (R Z2863 u24 24) u40 40),Z158,Z158⟩,⟨Z897,Z3610,Z897,Z897⟩,(R Z1443 u124 124),(R u44 (R u41 Z2172 41) 44)⟩,⟨⟨Z295,Z3158,Z295,Z295⟩,⟨Z1020,Z3759,Z1020,Z1020⟩,Z1584,Z2370⟩,⟨⟨Z470,Z3317,Z470,Z470⟩,⟨Z1167,Z3875,Z1167,Z1167⟩,Z1770,(R u49 Z2523 49)⟩,⟨⟨Z627,Z3455,Z627,Z627⟩,(R u25 Z1289 25),(R (R Z1950 u6 6) u40 40),(R u113 Z2726 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2742,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z641 u9 9),Z3464,(R Z641 u9 9),(R Z641 u9 9)⟩,(R u25 Z1295 25),(R (R Z1971 u104 104) u118 118)⟩,⟨⟨Z165,(R (R (R Z2887 u104 104) u116 116) u118 118),Z165,Z165⟩,⟨(R Z904 u17 17),Z3615,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u25 Z1448 25),(R u41 Z2183 41)⟩,⟨⟨Z300,Z3167,Z300,Z300⟩,⟨Z1036,Z3764,Z1036,Z1036⟩,Z1589,Z2375⟩,⟨⟨Z476,Z3323,Z476,Z476⟩,⟨(R Z1172 u24 24),Z3880,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1775,(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z697 u6 6) u16 16),Z3512,(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,(R u25 Z1345 25),(R Z2000 u40 40)⟩,⟨⟨Z187,Z2992,Z187,Z187⟩,⟨(R Z933 u81 81),Z3651,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u89 Z1492 89),(R u44 Z2234 44)⟩,⟨⟨Z320,(R (R Z3210 u94 94) u118 118),Z320,Z320⟩,⟨(R Z1067 u17 17),Z3792,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (R Z1628 u24 24) u64 64),Z2396⟩,⟨⟨(R Z507 u73 73),Z3341,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1191,Z3908,Z1191,Z1191⟩,Z1810,(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2810,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z740,Z3540,Z740,Z740⟩,(R u89 Z1383 89),(R Z2027 u104 104)⟩,⟨⟨(R u65 Z225 65),(R (R Z3049 u121 121) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z968,Z3679,Z968,Z968⟩,Z1519,(R u41 Z2289 41)⟩,⟨⟨Z344,Z3240,Z344,Z344⟩,⟨Z1102,Z3832,Z1102,Z1102⟩,Z1724,Z2418⟩,⟨⟨Z547,Z3394,Z547,Z547⟩,Z1235,Z1873,(R u60 Z2639 60)⟩⟩,⟨⟨⟨Z141,Z2832,Z141,Z141⟩,⟨Z769,Z3579,Z769,Z769⟩,(R u60 Z1412 60),(R u41 Z2126 41)⟩,⟨⟨Z284,(R Z3128 u57 57),Z284,Z284⟩,⟨Z1003,Z3733,Z1003,Z1003⟩,Z1569,Z2344⟩,⟨⟨Z380,Z3299,Z380,Z380⟩,⟨(R (R Z1146 u94 94) u118 118),Z3864,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1753,(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨⟨Z599,Z3434,Z599,Z599⟩,Z1251,(R (R Z1922 u97 97) u109 109),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2746,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z647,Z3491,Z647,Z647⟩,Z1314,(R (R Z1976 u104 104) u118 118)⟩,⟨⟨Z175,Z2946,Z175,Z175⟩,⟨Z920,Z3619,Z920,Z920⟩,(R u25 Z1458 25),(R u105 Z2207 105)⟩,⟨⟨Z305,Z3177,Z305,Z305⟩,⟨(R Z1040 u116 116),Z3771,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1596,(R Z2379 u109 109)⟩,⟨⟨(R Z482 u9 9),Z3327,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1177,Z3884,Z1177,Z1177⟩,(R Z1787 u33 33),Z2548⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z715,Z3522,Z715,Z715⟩,(R u25 Z1356 25),Z2014⟩,⟨⟨Z191,Z2999,Z191,Z191⟩,⟨Z942,Z3660,Z942,Z942⟩,Z1504,(R u60 (R u44 Z2239 44) 60)⟩,⟨⟨Z329,Z3224,Z329,Z329⟩,⟨Z1072,Z3808,Z1072,Z1072⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2400⟩,⟨⟨Z517,Z3351,Z517,Z517⟩,⟨Z1196,Z3915,Z1196,Z1196⟩,Z1821,(R u113 Z2612 113)⟩⟩,⟨⟨⟨Z113,Z2817,Z113,Z113⟩,⟨(R Z746 u16 16),Z3555,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1400,(R u41 Z2090 41)⟩,⟨⟨(R u65 Z232 65),(R u60 Z3061 60),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z980,Z3686,Z980,Z980⟩,Z1553,Z2300⟩,⟨⟨Z348,Z3251,Z348,Z348⟩,⟨(R (R Z1118 u6 6) u24 24),Z3848,(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,Z1729,Z2428⟩,⟨⟨Z557,Z3412,Z557,Z557⟩,Z1239,Z1880,(R u60 Z2643 60)⟩⟩,⟨⟨⟨Z149,Z2837,Z149,Z149⟩,⟨(R Z774 u80 80),Z3596,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1426,(R u105 Z2150 105)⟩,⟨⟨Z288,Z3135,Z288,Z288⟩,⟨(R Z1011 u24 24),Z3745,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1573,Z2348⟩,⟨⟨(R Z400 u80 80),Z3306,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1160,Z3868,Z1160,Z1160⟩,Z1757,(R u49 Z2495 49)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3445,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u25 Z1261 25),Z1930,(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2750,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z669 u73 73) u109 109),Z3500,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u89 Z1322 89),Z1990⟩,⟨⟨Z179,(R u60 Z2960 60),Z179,Z179⟩,⟨Z924,Z3635,Z924,Z924⟩,(R u25 Z1465 25),(R u105 Z2211 105)⟩,⟨⟨Z309,(R Z3181 u64 64),Z309,Z309⟩,⟨Z1045,Z3778,Z1045,Z1045⟩,Z1600,Z2385⟩,⟨⟨Z497,Z3332,Z497,Z497⟩,⟨Z1182,Z3896,Z1182,Z1182⟩,Z1796,(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨Z87,Z2797,Z87,Z87⟩,⟨(R (R Z721 u80 80) u94 94),Z3528,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u89 Z1369 89),Z2018⟩,⟨⟨(R u1 Z205 1),(R u60 Z3008 60),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z946,Z3666,Z946,Z946⟩,Z1511,(R u60 (R u44 Z2243 44) 60)⟩,⟨⟨Z333,Z3229,Z333,Z333⟩,⟨Z1082,Z3823,Z1082,Z1082⟩,Z1650,Z2404⟩,⟨⟨Z529,Z3361,Z529,Z529⟩,Z1200,(R Z1841 u40 40),(R u113 Z2617 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2821,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z750,Z3561,Z750,Z750⟩,(R u60 Z1404 60),Z2117⟩,⟨⟨(R u65 Z239 65),(R u60 (R u44 Z3072 44) 60),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z986 u81 81),Z3701,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1558,Z2333⟩,⟨⟨Z352,Z3260,Z352,Z352⟩,⟨Z1122,Z3854,Z1122,Z1122⟩,(R Z1733 u33 33),(R Z2434 u109 109)⟩,⟨⟨Z567,Z3420,Z567,Z567⟩,Z1243,(R Z1894 u33 33),Z2647⟩⟩,⟨⟨⟨Z154,Z2841,Z154,Z154⟩,⟨Z894,Z3604,Z894,Z894⟩,Z1434,(R Z2169 u108 108)⟩,⟨⟨Z292,(R (R Z3154 u109 109) u121 121),Z292,Z292⟩,⟨Z1016,Z3756,Z1016,Z1016⟩,Z1581,Z2367⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z3313 u124 124),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1164,Z3872,Z1164,Z1164⟩,(R Z1762 u97 97),(R u113 Z2511 113)⟩,⟨⟨Z620,Z3451,Z620,Z620⟩,(R u89 Z1277 89),(R (R Z1947 u6 6) u40 40),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2754,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z693 u6 6) u16 16),Z3506,(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,Z1341,Z1996⟩,⟨⟨Z183,(R Z2971 u57 57),Z183,Z183⟩,⟨Z928,Z3644,Z928,Z928⟩,(R u89 Z1485 89),(R u60 (R u44 Z2229 44) 60)⟩,⟨⟨Z316,(R (R Z3206 u94 94) u118 118),Z316,Z316⟩,⟨Z1056,Z3784,Z1056,Z1056⟩,Z1605,Z2389⟩,⟨⟨Z501,Z3337,Z501,Z501⟩,⟨Z1187,Z3902,Z1187,Z1187⟩,Z1800,(R u49 Z2579 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2804,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z736,Z3534,Z736,Z736⟩,(R u89 Z1379 89),Z2022⟩,⟨⟨(R u1 Z212 1),Z3042,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z957 u17 17),Z3672,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1515,(R u41 Z2282 41)⟩,⟨⟨Z340,(R Z3233 u64 64),Z340,Z340⟩,⟨(R Z1093 u81 81),Z3828,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R (R Z1656 u80 80) u94 94),Z2414⟩,⟨⟨(R Z538 u9 9),Z3384,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1231,(R (R Z1867 u104 104) u116 116),Z2635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2828,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z765,Z3572,Z765,Z765⟩,Z1408,(R u44 (R u41 Z2121 41) 44)⟩,⟨⟨Z277,Z3108,Z277,Z277⟩,⟨Z993,Z3725,Z993,Z993⟩,Z1562,Z2340⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3292,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R Z1142 u94 94),Z3859,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1749,Z2464⟩,⟨⟨(R u44 Z580 44),Z3428,(R u44 Z580 44),(R u44 Z580 44)⟩,Z1247,Z1901,(R u49 Z2686 49)⟩⟩,⟨⟨⟨Z159,(R (R (R Z2864 u24 24) u40 40) u64 64),Z159,Z159⟩,⟨Z898,Z3611,Z898,Z898⟩,(R Z1444 u124 124),(R u44 (R u41 Z2173 41) 44)⟩,⟨⟨Z296,Z3163,Z296,Z296⟩,⟨Z1021,Z3760,Z1021,Z1021⟩,Z1585,Z2371⟩,⟨⟨Z471,Z3318,Z471,Z471⟩,⟨Z1168,Z3876,Z1168,Z1168⟩,Z1771,(R u49 Z2525 49)⟩,⟨⟨Z628,Z3456,Z628,Z628⟩,(R u25 Z1290 25),Z1955,(R Z2731 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2743,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z643 u9 9),Z3465,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1296 25),(R Z1972 u104 104)⟩,⟨⟨Z172,(R (R (R Z2889 u104 104) u116 116) u118 118),Z172,Z172⟩,⟨(R Z906 u17 17),Z3616,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u25 Z1452 25),(R u41 Z2184 41)⟩,⟨⟨Z302,Z3168,Z302,Z302⟩,⟨(R Z1037 u116 116),Z3765,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1593,(R Z2376 u109 109)⟩,⟨⟨Z477,Z3324,Z477,Z477⟩,⟨(R Z1173 u24 24),Z3881,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1782,(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2790,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z702,Z3514,Z702,Z702⟩,(R u25 Z1352 25),(R Z2001 u40 40)⟩,⟨⟨Z188,(R (R Z2993 u121 121) u124 124),Z188,Z188⟩,⟨(R Z934 u81 81),Z3652,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1497 u94 94),(R u60 (R u44 Z2235 44) 60)⟩,⟨⟨Z322,Z3211,Z322,Z322⟩,⟨(R Z1068 u17 17),Z3801,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (R Z1629 u16 16) u64 64),Z2397⟩,⟨⟨(R Z509 u73 73),Z3343,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1192,Z3909,Z1192,Z1192⟩,(R Z1815 u97 97),(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2813,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z742,Z3542,Z742,Z742⟩,Z1392,(R Z2028 u104 104)⟩,⟨⟨(R u65 Z226 65),(R u60 (R u44 Z3055 44) 60),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z969,Z3680,Z969,Z969⟩,Z1520,(R u41 Z2293 41)⟩,⟨⟨Z345,Z3245,Z345,Z345⟩,⟨Z1104,Z3842,Z1104,Z1104⟩,Z1725,Z2425⟩,⟨⟨Z548,Z3395,Z548,Z548⟩,Z1236,Z1874,Z2640⟩⟩,⟨⟨⟨Z146,Z2833,Z146,Z146⟩,⟨(R Z771 u80 80),Z3591,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u60 Z1413 60),(R u41 Z2127 41)⟩,⟨⟨Z285,(R Z3130 u57 57),Z285,Z285⟩,⟨Z1004,Z3735,Z1004,Z1004⟩,Z1570,Z2345⟩,⟨⟨Z382,Z3300,Z382,Z382⟩,⟨(R (R Z1147 u94 94) u118 118),Z3865,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1754,(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨⟨Z605,Z3436,Z605,Z605⟩,Z1252,(R (R Z1923 u97 97) u109 109),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2747,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z652,Z3493,Z652,Z652⟩,(R u89 Z1316 89),Z1977⟩,⟨⟨Z176,(R u60 Z2957 60),Z176,Z176⟩,⟨Z921,Z3620,Z921,Z921⟩,(R u25 Z1459 25),(R u105 Z2208 105)⟩,⟨⟨Z306,Z3178,Z306,Z306⟩,⟨(R Z1041 u116 116),Z3773,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1597,(R Z2380 u109 109)⟩,⟨⟨(R Z483 u9 9),Z3328,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1179,Z3885,Z1179,Z1179⟩,(R Z1788 u33 33),(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z718 u80 80) u94 94),Z3524,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u25 Z1357 25),Z2015⟩,⟨⟨Z192,(R u60 Z3004 60),Z192,Z192⟩,⟨Z943,Z3661,Z943,Z943⟩,Z1508,(R u60 (R u44 Z2240 44) 60)⟩,⟨⟨Z330,Z3225,Z330,Z330⟩,⟨Z1076,Z3813,Z1076,Z1076⟩,Z1637,Z2401⟩,⟨⟨Z518,Z3352,Z518,Z518⟩,⟨Z1197,Z3916,Z1197,Z1197⟩,Z1822,(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2818,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z747 u16 16),Z3557,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u60 Z1401 60),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u65 Z233 65),(R u60 (R u44 Z3062 44) 60),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z981,Z3688,Z981,Z981⟩,Z1555,Z2329⟩,⟨⟨Z349,Z3253,Z349,Z349⟩,⟨(R (R Z1119 u6 6) u24 24),Z3849,(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,Z1730,(R Z2429 u109 109)⟩,⟨⟨(R Z562 u73 73),Z3413,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1240,Z1881,Z2644⟩⟩,⟨⟨⟨Z151,Z2838,Z151,Z151⟩,⟨(R Z775 u80 80),Z3598,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1428,(R u105 Z2151 105)⟩,⟨⟨Z289,Z3140,Z289,Z289⟩,⟨(R Z1012 u24 24),Z3752,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1574,Z2349⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3310,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1161,Z3869,Z1161,Z1161⟩,Z1758,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3446,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1941,Z2705⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2751,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z670 u73 73) u109 109),Z3501,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u89 Z1323 89),Z1991⟩,⟨⟨Z180,Z2963,Z180,Z180⟩,⟨Z925,Z3637,Z925,Z925⟩,(R u25 Z1466 25),(R u105 Z2212 105)⟩,⟨⟨Z310,(R Z3182 u64 64),Z310,Z310⟩,⟨Z1046,Z3780,Z1046,Z1046⟩,Z1601,Z2386⟩,⟨⟨Z498,Z3333,Z498,Z498⟩,⟨Z1184,Z3897,Z1184,Z1184⟩,Z1797,Z2575⟩⟩,⟨⟨⟨Z88,Z2801,Z88,Z88⟩,⟨(R (R Z723 u80 80) u94 94),Z3530,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u89 Z1370 89),Z2019⟩,⟨⟨(R u1 Z206 1),(R u60 Z3009 60),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z953,Z3668,Z953,Z953⟩,Z1512,(R u44 Z2245 44)⟩,⟨⟨Z334,Z3230,Z334,Z334⟩,⟨Z1083,Z3824,Z1083,Z1083⟩,(R (R Z1653 u80 80) u94 94),Z2405⟩,⟨⟨Z530,Z3363,Z530,Z530⟩,Z1228,Z1848,(R Z2626 u116 116)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2822,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z761,Z3564,Z761,Z761⟩,Z1405,(R u44 (R u41 Z2118 41) 44)⟩,⟨⟨Z244,(R (R u60 Z3074 60) u64 64),Z244,Z244⟩,⟨(R Z988 u81 81),Z3703,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1559,Z2337⟩,⟨⟨Z353,Z3261,Z353,Z353⟩,⟨Z1124,Z3855,Z1124,Z1124⟩,(R Z1734 u33 33),Z2435⟩,⟨⟨(R u44 Z569 44),Z3424,(R u44 Z569 44),(R u44 Z569 44)⟩,Z1244,(R Z1896 u33 33),(R u60 Z2648 60)⟩⟩,⟨⟨⟨Z155,(R (R Z2861 u40 40) u64 64),Z155,Z155⟩,⟨Z895,Z3608,Z895,Z895⟩,Z1437,Z2170⟩,⟨⟨Z293,(R (R Z3156 u109 109) u121 121),Z293,Z293⟩,⟨Z1017,Z3757,Z1017,Z1017⟩,Z1582,Z2368⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z3315 u124 124),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1165,Z3873,Z1165,Z1165⟩,(R Z1763 u97 97),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z621,Z3452,Z621,Z621⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R Z1948 u6 6) u40 40),(R u113 Z2724 113)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u6 6),Z2757,(R Z61 u6 6),(R Z61 u6 6)⟩,⟨(R Z694 u16 16),Z3508,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u25 Z1342 25),Z1997⟩,⟨⟨Z184,Z2989,Z184,Z184⟩,⟨(R Z930 u81 81),Z3645,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u89 Z1486 89),(R u60 (R u44 Z2231 44) 60)⟩,⟨⟨Z317,(R Z3207 u94 94),Z317,Z317⟩,⟨Z1058,Z3787,Z1058,Z1058⟩,Z1606,Z2390⟩,⟨⟨Z503,Z3338,Z503,Z503⟩,⟨Z1188,Z3903,Z1188,Z1188⟩,Z1801,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2805,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z737,Z3536,Z737,Z737⟩,(R u89 Z1380 89),(R Z2024 u104 104)⟩,⟨⟨(R u1 Z213 1),Z3043,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z960 u17 17),Z3674,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1516,(R u41 Z2283 41)⟩,⟨⟨Z341,(R Z3234 u64 64),Z341,Z341⟩,⟨(R Z1094 u81 81),Z3829,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R (R Z1658 u80 80) u94 94),Z2415⟩,⟨⟨Z543,Z3390,Z543,Z543⟩,Z1232,(R (R (R Z1869 u104 104) u108 108) u116 116),(R u60 Z2636 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z766,Z3575,Z766,Z766⟩,(R u60 Z1409 60),(R u41 Z2122 41)⟩,⟨⟨Z281,Z3109,Z281,Z281⟩,⟨Z997,Z3726,Z997,Z997⟩,Z1563,Z2341⟩,⟨⟨(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),Z3293,(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40)⟩,⟨(R (R Z1143 u94 94) u118 118),Z3860,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,Z1750,(R (R Z2482 u104 104) u108 108)⟩,⟨⟨(R Z586 u16 16),Z3430,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1248,Z1907,(R u49 Z2687 49)⟩⟩,⟨⟨⟨Z160,(R (R (R Z2865 u24 24) u40 40) u64 64),Z160,Z160⟩,⟨Z899,Z3612,Z899,Z899⟩,(R Z1445 u124 124),(R u44 (R u41 Z2174 41) 44)⟩,⟨⟨Z297,Z3164,Z297,Z297⟩,⟨Z1027,Z3761,Z1027,Z1027⟩,Z1586,Z2372⟩,⟨⟨Z472,Z3319,Z472,Z472⟩,⟨(R Z1169 u24 24),Z3877,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1772,(R u49 Z2526 49)⟩,⟨⟨Z633,Z3458,Z633,Z633⟩,(R u25 Z1291 25),Z1957,Z2736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700452 ok700452)
