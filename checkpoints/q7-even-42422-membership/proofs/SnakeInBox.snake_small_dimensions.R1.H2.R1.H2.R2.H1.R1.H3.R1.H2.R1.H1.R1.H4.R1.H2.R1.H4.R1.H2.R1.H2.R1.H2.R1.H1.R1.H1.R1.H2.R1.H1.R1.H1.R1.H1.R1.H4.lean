import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s699581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140203907735727) (lf 57349) (lf 57349)) (node (lf 119307280490633) (lf 3227973) (lf 119307280490633) (lf 119307280490633)) (lf 16443187381) (lf 1080977173958426768)) (node (node (lf 84122371432583) (lf 2072701) (lf 84122371432583) (lf 84122371432583)) (node (lf 10551960982613777367054) (lf 3391851) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12819325099) (lf 8255135771)) (node (node (lf 112710479093899) (lf 3195139) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318121824421) (lf 1671244) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260921) (lf 193520556818524)) (node (node (lf 792713258540826760) (lf 3522845) (lf 792713258540826760) (lf 792713258540826760)) (lf 11142328842320922066958) (lf 12175328519692063694858) (lf 1925227))) (node (node (node (lf 4630683653) (lf 16175194289) (lf 4630683653) (lf 4630683653)) (node (lf 50031738740763) (lf 3342667) (lf 50031738740763) (lf 50031738740763)) (lf 93696104730989123407757334) (lf 12544308438262509764628)) (node (node (lf 7379382255801213173892) (lf 140754468946140) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351717) (lf 3506545) (lf 1351717) (lf 1351717)) (lf 35738221912093) (lf 51132995575837)) (node (node (lf 7527046286980976582788) (lf 3547567) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 32438747504683) (lf 46734412161093) (lf 194620672491620)) (node (node (lf 117108525703317) (lf 3522857) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651726) (lf 12249052438445024641036) (lf 16846250155))) (node (node (node (lf 2617319431) (lf 2023543) (lf 2617319431) (lf 2617319431)) (node (lf 51129237069837) (lf 3277139) (lf 51129237069837) (lf 51129237069837)) (lf 3825655833) (lf 5839052823)) (node (node (lf 9597722763) (lf 14093884496544365527102) (lf 9597722763) (lf 9597722763)) (node (lf 99517413499013) (lf 3506553) (lf 99517413499013) (lf 99517413499013)) (lf 35738356146207) (lf 1135030266232406172)) (node (node (lf 43433863536647) (lf 3440913) (lf 43433863536647) (lf 43433863536647)) (lf 129205167055019) (lf 1026932878649892996) (lf 16443547813)) (node (node (lf 47832447000599) (lf 3162419) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 52232104501263) (lf 68726792429613))) (node (node (node (lf 11208417415) (lf 206716105818168) (lf 11208417415) (lf 11208417415)) (node (lf 120956816408724) (lf 3318163) (lf 120956816408724) (lf 120956816408724)) (lf 106115288604825) (lf 119311441666201)) (node (node (lf 42333143932939) (lf 141304359002337) (lf 42333143932939) (lf 42333143932939)) (node (lf 100617059377319) (lf 3359103) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117047) (lf 69825364418591)) (node (node (lf 113811198828687) (lf 3375385) (lf 113811198828687) (lf 113811198828687)) (lf 97318390243469) (lf 1646665) (lf 925799)) (node (node (lf 963870386017198214) (lf 3522875) (lf 963870386017198214) (lf 963870386017198214)) (lf 1532087) (lf 16174932169) (lf 61030076637231)))) (node (node (node (node (lf 1106053) (lf 140203773452463) (lf 1106053) (lf 1106053)) (node (lf 972878684850667668) (lf 3211591) (lf 972878684850667668) (lf 972878684850667668)) (lf 1098979476296204436) (lf 745557)) (node (node (lf 110511187370119) (lf 68727732019293) (lf 110511187370119) (lf 110511187370119)) (node (lf 105014032031887) (lf 3244397) (lf 105014032031887) (lf 105014032031887)) (lf 16845856939) (lf 68725987057755)) (node (node (lf 112709673787525) (lf 3260675) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318121824393) (lf 2064508) (lf 97318121824393) (lf 97318121824393)) (lf 175926223028284) (lf 23623114844)) (node (node (lf 46731190542357) (lf 3490079) (lf 46731190542357) (lf 46731190542357)) (lf 97318524477583) (lf 128656686538890) (lf 7315742763))) (node (node (node (lf 10000343173) (lf 8389566565) (lf 10000343173) (lf 10000343173)) (node (lf 10404369013426501148682) (lf 3457357) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 16577405111) (lf 14564368533)) (node (node (lf 1138699) (lf 69827243729007) (lf 1138699) (lf 1138699)) (node (lf 29139809902597) (lf 3309941) (lf 29139809902597) (lf 29139809902597)) (lf 68723570810925) (lf 123709890928845)) (node (node (lf 43431850270731) (lf 3211529) (lf 43431850270731) (lf 43431850270731)) (lf 58826892337163) (lf 46734412128261) (lf 15705358564)) (node (node (lf 99516339626117) (lf 3326251) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783085) (lf 13758980293) (lf 62129722712141))) (node (node (node (lf 4764852231) (lf 69826975031351) (lf 4764852231) (lf 4764852231)) (node (lf 51131384569877) (lf 3424597) (lf 51131384569877) (lf 51131384569877)) (lf 3825639449) (lf 14564384967)) (node (node (lf 10403045515) (lf 141304358985951) (lf 10403045515) (lf 10403045515)) (node (lf 1026915284316102788) (lf 3219847) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 69823216705583) (lf 53332690034719)) (node (node (lf 96216999387275) (lf 3178773) (lf 96216999387275) (lf 96216999387275)) (lf 1417261) (lf 47834058006599) (lf 909415)) (node (node (lf 47832446984199) (lf 3309875) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607913) (lf 12322848423038629232654) (lf 110016824868412175078228012))) (node (node (node (lf 13745036271623) (lf 69827377979451) (lf 13745036271623) (lf 13745036271623)) (node (lf 1302559) (lf 3473761) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 123709622395033)) (node (node (lf 42332338626565) (lf 141304358772929) (lf 42332338626565) (lf 42332338626565)) (node (lf 127005875314855) (lf 3473791) (lf 127005875314855) (lf 127005875314855)) (lf 105015911243935) (lf 140202833862871)) (node (node (lf 9346855575561) (lf 3490073) (lf 9346855575561) (lf 9346855575561)) (lf 96768634470540) (lf 4899512329) (lf 843817)) (node (node (lf 31337759301653) (lf 3211583) (lf 31337759301653) (lf 31337759301653)) (lf 3825639461) (lf 16174932113) (lf 69826438094895)))) (node (node (node (node (lf 1089541) (lf 8855513644349823500462) (lf 1089541) (lf 1089541)) (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (lf 3825655831) (lf 1753300)) (node (node (lf 110510650499205) (lf 68726792364093) (lf 110510650499205) (lf 110510650499205)) (node (lf 122606218043535) (lf 3260783) (lf 122606218043535) (lf 122606218043535)) (lf 35738222026781) (lf 68725718605853)) (node (node (lf 112710479093893) (lf 3326211) (lf 112710479093893) (lf 112710479093893)) (lf 101716168319113) (lf 141300197695665) (lf 17248821471)) (node (node (lf 29139004465157) (lf 3309861) (lf 29139004465157) (lf 29139004465157)) (lf 131404458746027) (lf 42336231399437) (lf 8255266891))) (node (node (node (lf 11074117765) (lf 7852433461) (lf 11074117765) (lf 11074117765)) (node (lf 102815008776331) (lf 3408207) (lf 102815008776331) (lf 102815008776331)) (lf 12282290327) (lf 16443416773)) (node (node (lf 5033271307) (lf 69827243663423) (lf 5033271307) (lf 5033271307)) (node (lf 10773348927599102173188) (lf 3277175) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 95509714816837451367415836) (lf 123709890863261)) (node (node (lf 25840603766799) (lf 3522827) (lf 25840603766799) (lf 25840603766799)) (lf 10994736881380318601226) (lf 117111747322053) (lf 827461)) (node (node (lf 954862087250813060) (lf 3457325) (lf 954862087250813060) (lf 954862087250813060)) (lf 97318524493969) (lf 121509793800333) (lf 59930564993069))) (node (node (node (lf 79187223900077411688054791) (lf 140204310192311) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10478164998020038606868) (lf 3490135) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 3825541145) (lf 16577716439)) (node (node (lf 13624369291) (lf 140204578824415) (lf 13624369291) (lf 13624369291)) (node (lf 30239724216359) (lf 3342715) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672799) (lf 69825498701903)) (node (node (lf 113810124972175) (lf 3293461) (lf 113810124972175) (lf 113810124972175)) (lf 11068316684945203691532) (lf 12027736550504451858438) (lf 7449927719)) (node (node (lf 87421443301511) (lf 3424567) (lf 87421443301511) (lf 87421443301511)) (lf 8855234388183685070992) (lf 14966972615) (lf 62129856929839))) (node (node (node (lf 13745036271621) (lf 13946297033705294348346) (lf 13745036271621) (lf 13745036271621)) (node (lf 52228882915343) (lf 3162467) (lf 52228882915343) (lf 52228882915343)) (lf 8254890043) (lf 6241869899)) (node (node (lf 24740957888517) (lf 141303419248833) (lf 24740957888517) (lf 24740957888517)) (node (lf 1035927981128999046) (lf 1245208) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 140200551833775) (lf 122609976598687)) (node (node (lf 149534722342920) (lf 3277083) (lf 149534722342920) (lf 149534722342920)) (lf 34637770743847) (lf 13490495625) (lf 827465)) (node (node (lf 1261038683667218440) (lf 3375425) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 4094074901) (lf 16175079629) (lf 110621361574202983892762670)))) (node (node (node (node (lf 4630585349) (lf 1974385) (lf 4630585349) (lf 4630585349)) (node (lf 50029725442059) (lf 3457353) (lf 50029725442059) (lf 50029725442059)) (lf 7986470967) (lf 6241820693)) (node (node (lf 92919001391241) (lf 14020088513050138345532) (lf 92919001391241) (lf 92919001391241)) (node (lf 999903581552459926) (lf 3408241) (lf 999903581552459926) (lf 999903581552459926)) (lf 68723570860061) (lf 68725987057741)) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 828755251310133384) (lf 140750441922736) (lf 1153045214564942040)) (node (node (lf 10182981059645284720644) (lf 3260711) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 131403384938639) (lf 59929625468997) (lf 16846282987))) (node (node (node (lf 7231862348606289805445) (lf 139104664330421) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1286173) (lf 3539279) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 1761367)) (node (node (lf 2885902347) (lf 69826438225983) (lf 2885902347) (lf 2885902347)) (node (lf 125905692598437) (lf 3408249) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956091) (lf 139103053717661)) (node (node (lf 43432789794827) (lf 3244303) (lf 43432789794827) (lf 43432789794827)) (lf 102815948431499) (lf 125907571875973) (lf 7852564549)) (node (node (lf 30238650343447) (lf 3408175) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849681) (lf 43435743043599) (lf 68727060930637))) (node (node (node (lf 13355786375) (lf 974965) (lf 13355786375) (lf 13355786375)) (node (lf 86322065875085) (lf 3244381) (lf 86322065875085) (lf 86322065875085)) (lf 101717107875993) (lf 16577650839)) (node (node (lf 15944059559947) (lf 9445881521099197104318) (lf 15944059559947) (lf 15944059559947)) (node (lf 56628003266567) (lf 3441021) (lf 56628003266567) (lf 56628003266567)) (lf 106115691405471) (lf 52232909873183)) (node (node (lf 113811198697611) (lf 3227927) (lf 113811198697611) (lf 113811198697611)) (lf 90673421238057828838834188) (lf 127007486173319) (lf 16040911015)) (node (node (lf 118209782161559) (lf 3211577) (lf 118209782161559) (lf 118209782161559)) (lf 483383) (lf 15101190349) (lf 69826572574767))) (node (node (node (lf 22541666230281) (lf 139105067163835) (lf 22541666230281) (lf 22541666230281)) (node (lf 10551816850382935736334) (lf 3309923) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 3959775259) (lf 8255168603)) (node (node (lf 81000834017453136196747268) (lf 1157564758318907584) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 2751782921) (lf 1409068) (lf 2751782921) (lf 2751782921)) (lf 9371810785588751548574) (lf 1008928926440472734)) (node (node (lf 9731956873) (lf 3391773) (lf 9731956873) (lf 9731956873)) (lf 61026049777679) (lf 58829174317131) (lf 925737)) (node (node (lf 119307280507029) (lf 3506497) (lf 119307280507029) (lf 119307280507029)) (lf 7852171285) (lf 16174882961) (lf 140203907735783))))) (node (node (node (node (node (lf 90117) (lf 132507191861423) (lf 90117) (lf 90117)) (node (lf 119309428007061) (lf 3260741) (lf 119309428007061) (lf 119309428007061)) (lf 12148056213) (lf 1080987069697327248)) (node (node (lf 92918464454791) (lf 68727732084845) (lf 92918464454791) (lf 92918464454791)) (node (lf 87421577519247) (lf 3457387) (lf 87421577519247) (lf 87421577519247)) (lf 12819325083) (lf 104576584825608357357895706)) (node (node (lf 112711552835723) (lf 3219847) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716168335525) (lf 1687630) (lf 101716168335525) (lf 101716168335525)) (lf 1441187619047702584) (lf 193520556818524)) (node (node (lf 1220629) (lf 3359007) (lf 1220629) (lf 1220629)) (lf 11142328850567594852366) (lf 113813212455051) (lf 7449976939))) (node (node (node (lf 4630814725) (lf 17248952497) (lf 4630814725) (lf 4630814725)) (node (lf 10404368998033204142090) (lf 3375437) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 12819308727) (lf 14832836821)) (node (node (lf 7379454313395251101828) (lf 139105000128732) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 29140078370853) (lf 3539313) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311917) (lf 68725718556701)) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (lf 25841543503883) (lf 55530505183301) (lf 1892581)) (node (node (lf 99516071190661) (lf 3244331) (lf 99516071190661) (lf 99516071190661)) (lf 8781505959783715618958) (lf 12249124496039062568972) (lf 15772246187))) (node (node (node (lf 4764803079) (lf 8523800679) (lf 4764803079) (lf 4764803079)) (node (lf 51131384569883) (lf 3293523) (lf 51131384569883) (lf 51131384569883)) (lf 35737953542169) (lf 7986667543)) (node (node (lf 10403029131) (lf 14093884494345342271550) (lf 10403029131) (lf 10403029131)) (node (lf 125906229502117) (lf 3539321) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956079) (lf 1826911)) (node (node (lf 43433863667727) (lf 3457297) (lf 43433863667727) (lf 43433863667727)) (lf 129204361715851) (lf 1026937276696404100) (lf 15369543845)) (node (node (lf 30238650327047) (lf 3195187) (lf 30238650327047) (lf 30238650327047)) (lf 132504104607917) (lf 61028197523471) (lf 59930162339885))) (node (node (node (lf 13355901063) (lf 2056315) (lf 13355901063) (lf 13355901063)) (node (lf 120956816408716) (lf 3375457) (lf 120956816408716) (lf 120956816408716)) (lf 864792845495992488) (lf 123709622493385)) (node (node (lf 42334217674763) (lf 141304359002305) (lf 42334217674763) (lf 42334217674763)) (node (lf 96218610196615) (lf 3383707) (lf 96218610196615) (lf 96218610196615)) (lf 106115691307167) (lf 69825364353055)) (node (node (lf 7600770206283894702214) (lf 3408153) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 792728653582860428) (lf 4899528773) (lf 7584145481)) (node (node (lf 963870386419851398) (lf 3178813) (lf 963870386419851398) (lf 963870386419851398)) (lf 12483739828) (lf 13893181585) (lf 69826438291535)))) (node (node (node (node (lf 1138821) (lf 131407143362735) (lf 1138821) (lf 1138821)) (node (lf 7969822186296669536392) (lf 3227975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 745559)) (node (node (lf 110512261111943) (lf 68727732019261) (lf 110512261111943) (lf 110512261111943)) (node (lf 122606218076303) (lf 3260781) (lf 122606218076303) (lf 122606218076303)) (lf 16845856923) (lf 53332555816989)) (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716168335497) (lf 2080894) (lf 101716168335497) (lf 101716168335497)) (lf 175926223028280) (lf 15101321437)) (node (node (lf 29138736029701) (lf 3522847) (lf 29138736029701) (lf 29138736029701)) (lf 105015105904807) (lf 1679437) (lf 8255299691))) (node (node (node (lf 11074084997) (lf 8389566549) (lf 11074084997) (lf 11074084997)) (node (lf 87421711769739) (lf 3490125) (lf 87421711769739) (lf 87421711769739)) (lf 12819292327) (lf 14832804037)) (node (node (lf 1006739467) (lf 69827243728991) (lf 1006739467) (lf 1006739467)) (node (lf 55528894341157) (lf 3342709) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 139103322218709)) (node (node (lf 17043571204103) (lf 3260681) (lf 17043571204103) (lf 17043571204103)) (lf 32438747488267) (lf 55531042021381) (lf 1876069)) (node (node (lf 117108525670533) (lf 3375405) (lf 117108525670533) (lf 117108525670533)) (lf 97318524526737) (lf 14832738501) (lf 62129722712109))) (node (node (node (lf 2617434119) (lf 13798732086115580952630) (lf 2617434119) (lf 2617434119)) (node (lf 51131384569869) (lf 3473749) (lf 51131384569869) (lf 51131384569869)) (lf 35737953443865) (lf 16577667287)) (node (node (lf 11476787339) (lf 141304358985919) (lf 11476787339) (lf 11476787339)) (node (lf 1026919682362613892) (lf 3244411) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 69823216705567) (lf 53332690001999)) (node (node (lf 87420906365063) (lf 3195157) (lf 87420906365063) (lf 87420906365063)) (lf 33538124898317) (lf 56630151028807) (lf 843847)) (node (node (lf 10256632915856673923078) (lf 3326259) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 132503030800529) (lf 12322920480632667160590) (lf 1957999))) (node (node (node (lf 22541129293831) (lf 69827243630683) (lf 22541129293831) (lf 22541129293831)) (node (lf 17044242358287) (lf 3490145) (lf 17044242358287) (lf 17044242358287)) (lf 4228358203) (lf 1008925627905638600)) (node (node (lf 24740957921293) (lf 141304224686305) (lf 24740957921293) (lf 24740957921293)) (node (lf 127004935774343) (lf 3506559) (lf 127004935774343) (lf 127004935774343)) (lf 140200551866543) (lf 123710025162911)) (node (node (lf 1224988445433233416) (lf 3522841) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 95119165653132) (lf 1477220814650114056) (lf 925797)) (node (node (lf 31337759285257) (lf 3277119) (lf 31337759285257) (lf 31337759285257)) (lf 3825639445) (lf 15101173961) (lf 110621361578709332567834702)))) (node (node (node (node (lf 872488965) (lf 9372026984762365821102) (lf 872488965) (lf 872488965)) (node (lf 17044376608779) (lf 3375433) (lf 17044376608779) (lf 17044376608779)) (lf 7986421815) (lf 1744981)) (node (node (lf 92919001325701) (lf 14020088513050675347548) (lf 92919001325701) (lf 92919001325701)) (node (lf 122608365592727) (lf 3285391) (lf 122608365592727) (lf 122608365592727)) (lf 68723839311931) (lf 53332555767885)) (node (node (lf 112711552835717) (lf 3350935) (lf 112711552835717) (lf 112711552835717)) (lf 6789194545579406164104) (lf 106115624272048) (lf 141302345474265)) (node (node (lf 46732801187861) (lf 3326245) (lf 46732801187861) (lf 46732801187861)) (lf 131403384971407) (lf 59929625469003) (lf 8255266859))) (node (node (node (lf 13221601413) (lf 13724936101521842143284) (lf 13221601413) (lf 13221601413)) (node (lf 86871888846986) (lf 3440975) (lf 86871888846986) (lf 86871888846986)) (lf 16577388695) (lf 14295802005)) (node (node (lf 1812062219) (lf 69827243532351) (lf 1812062219) (lf 1812062219)) (node (lf 10773348927599370608644) (lf 3309943) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1564735) (lf 139103322218653)) (node (node (lf 43432789811215) (lf 3178765) (lf 43432789811215) (lf 43432789811215)) (lf 102816082665643) (lf 125907840344261) (lf 827429)) (node (node (lf 954862087519248516) (lf 3506477) (lf 954862087519248516) (lf 954862087519248516)) (lf 132503030849705) (lf 990904631520952460) (lf 68727060930661))) (node (node (node (lf 9597689991) (lf 139654554501334) (lf 9597689991) (lf 9597689991)) (node (lf 10478164998020038606860) (lf 3359067) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 94298575369917379513745432) (lf 14967038103)) (node (node (lf 13624500363) (lf 140204578824383) (lf 13624500363) (lf 13624500363)) (node (lf 25841275035655) (lf 3375485) (lf 25841275035655) (lf 25841275035655)) (lf 69823216607263) (lf 53332689936415)) (node (node (lf 113811198713999) (lf 3326229) (lf 113811198713999) (lf 113811198713999)) (lf 11068532865973856059428) (lf 12027736550504854511622) (lf 6912794663)) (node (node (lf 100615985504407) (lf 3473719) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497320592) (lf 16040845519) (lf 62129856897103))) (node (node (node (lf 22541129293829) (lf 13946306040904549089338) (lf 22541129293829) (lf 22541129293829)) (node (lf 34636696838159) (lf 3195235) (lf 34636696838159) (lf 34636696838159)) (lf 4228341803) (lf 8255152219)) (node (node (lf 42333143932933) (lf 1157564759124345056) (lf 42333143932933) (lf 42333143932933)) (node (lf 1035927981531652230) (lf 1277980) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 140200551833759) (lf 140202699579551)) (node (node (lf 149534722326536) (lf 3293467) (lf 149534722326536) (lf 149534722326536)) (lf 34637770743823) (lf 972888033719779464) (lf 827433)) (node (node (lf 1261038683667202056) (lf 3408193) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 7852236853) (lf 16174915729) (lf 140203907735787)))) (node (node (node (node (lf 1409392645) (lf 7584211053) (lf 1409392645) (lf 1409392645)) (node (lf 50031738724379) (lf 3539273) (lf 50031738724379) (lf 50031738724379)) (lf 3691307031) (lf 7852433477)) (node (node (lf 110511187435657) (lf 14020088509751603462204) (lf 110511187435657) (lf 110511187435657)) (node (lf 999903581552459918) (lf 3441009) (lf 999903581552459918) (lf 999903581552459918)) (lf 35738221977645) (lf 53332555702301)) (node (node (lf 7527046280383705464964) (lf 3457285) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 828759099802173576) (lf 1153027620231119024) (lf 843877)) (node (node (lf 10182981059645553156100) (lf 3309863) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 7010555477762724118670) (lf 51132458639373) (lf 16040943819))) (node (node (node (lf 1105927) (lf 138554908639412) (lf 1105927) (lf 1105927)) (node (lf 15944730714125) (lf 3162451) (lf 15944730714125) (lf 15944730714125)) (lf 35737953558553) (lf 6376054855)) (node (node (lf 5033385995) (lf 14093884496544902529118) (lf 5033385995) (lf 5033385995)) (node (lf 99517145063557) (lf 3424633) (lf 99517145063557) (lf 99517145063557)) (lf 35738356211759) (lf 139103053652125)) (node (node (lf 43433863536651) (lf 3326223) (lf 43433863536651) (lf 43433863536651)) (lf 129205167038635) (lf 125907840311429) (lf 7852564517)) (node (node (lf 47830836387863) (lf 3457327) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766697) (lf 61029271330891) (lf 68727060930605))) (node (node (node (lf 10134610055) (lf 7986913337) (lf 10134610055) (lf 10134610055)) (node (lf 121506572230805) (lf 3211615) (lf 121506572230805) (lf 121506572230805)) (lf 106115288703145) (lf 9076798002144061472918)) (node (node (lf 24740152582155) (lf 9445881518900173848766) (lf 24740152582155) (lf 24740152582155)) (node (lf 10847144907794660253702) (lf 3473789) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 140200686117051) (lf 69825364451359)) (node (node (lf 96217938911367) (lf 3277079) (lf 96217938911367) (lf 96217938911367)) (lf 11068532865973856010252) (lf 1035945575865450695) (lf 16577781959)) (node (node (lf 100615985488007) (lf 3326265) (lf 100615985488007) (lf 100615985488007)) (lf 168229171806260) (lf 16174932173) (lf 62129856700463))) (node (node (node (lf 40133852274697) (lf 140204578791611) (lf 40133852274697) (lf 40133852274697)) (node (lf 10551960965571011592206) (lf 3342691) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8254873643) (lf 6376087579)) (node (node (lf 86321394720907) (lf 1157563658807279808) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825541157) (lf 1425454) (lf 3825541157) (lf 3825541157)) (lf 9371810785588751483038) (lf 1144036915261587614)) (node (node (lf 11879456911) (lf 3440925) (lf 11879456911) (lf 11879456911)) (lf 61027123585039) (lf 43435877294091) (lf 7583899689)) (node (node (lf 101715094462601) (lf 3522881) (lf 101715094462601) (lf 101715094462601)) (lf 93091568025198314593222676) (lf 16175079569) (lf 132507192058063))))) (node (node (node (node (node (lf 90119) (lf 140203773485231) (lf 90119) (lf 90119)) (node (lf 828746454143238280) (lf 3293509) (lf 828746454143238280) (lf 828746454143238280)) (lf 16443154597) (lf 1080987069697294480)) (node (node (lf 110510650499207) (lf 68727732084829) (lf 110510650499207) (lf 110510650499207)) (node (lf 105014032031895) (lf 3506539) (lf 105014032031895) (lf 105014032031895)) (lf 16845889723) (lf 1810525)) (node (node (lf 86321394720901) (lf 3227907) (lf 86321394720901) (lf 86321394720901)) (node (lf 92919941079177) (lf 1835104) (lf 92919941079177) (lf 92919941079177)) (lf 1441187619047702584) (lf 193520556818524)) (node (node (lf 15944596496389) (lf 3440927) (lf 15944596496389) (lf 15944596496389)) (lf 11142328850567594819598) (lf 128656686547147) (lf 8255283307))) (node (node (node (lf 78582687194285503361908741) (lf 140753663541424) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10404369013426501156891) (lf 3391821) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416639143) (lf 14564368581)) (node (node (lf 7379454317793767399558) (lf 140754468896988) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 24741763391493) (lf 3178869) (lf 24741763391493) (lf 24741763391493)) (lf 68723839311901) (lf 68725718491165)) (node (node (lf 17043571204107) (lf 3424519) (lf 17043571204107) (lf 17043571204107)) (lf 58827026571307) (lf 42336097181701) (lf 1925349)) (node (node (lf 117108257235077) (lf 3260715) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959233624260750) (lf 12249124504285601153036) (lf 1126030764498567338))) (node (node (node (lf 1543626759) (lf 8523800663) (lf 1543626759) (lf 1543626759)) (node (lf 33537050976269) (lf 3342675) (lf 33537050976269) (lf 33537050976269)) (lf 4362543157) (lf 12618104422856248573974)) (node (node (lf 11476770955) (lf 141304358985975) (lf 11476770955) (lf 11476770955)) (node (lf 125905692565637) (lf 3187075) (lf 125905692565637) (lf 125905692565637)) (lf 69823350956063) (lf 53332690034767)) (node (node (lf 81605370723245044522893318) (lf 3490065) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1053944578930204810) (lf 1026937276964839556) (lf 134155788124324)) (node (node (lf 47830836371463) (lf 3227955) (lf 47830836371463) (lf 47830836371463)) (lf 132503030833297) (lf 61029271330831) (lf 68726792233005))) (node (node (node (lf 7305658333200028598407) (lf 69827377979499) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 990878240020267148) (lf 3408225) (lf 990878240020267148) (lf 990878240020267148)) (lf 864792845495992472) (lf 123709622493337)) (node (node (lf 15944059559941) (lf 141304358904033) (lf 15944059559941) (lf 15944059559941)) (node (lf 127005338443943) (lf 3408255) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117039) (lf 105785658228184424664186910)) (node (node (lf 7600842263877932630150) (lf 3424537) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 96768634470564) (lf 40136939708425) (lf 7584145449)) (node (node (lf 1253401) (lf 3244349) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 16175079631) (lf 69826438291503)))) (node (node (node (node (lf 1138823) (lf 140203773255855) (lf 1138823) (lf 1138823)) (node (lf 972878684850667656) (lf 3260743) (lf 972878684850667656) (lf 972878684850667656)) (lf 4228325431) (lf 185823505596500)) (node (node (lf 84122371432581) (lf 68727731888189) (lf 84122371432581) (lf 84122371432581)) (node (lf 122608365592731) (lf 3211631) (lf 122608365592731) (lf 122608365592731)) (lf 1126004372998013082) (lf 68725718605901)) (node (node (lf 112711552868493) (lf 3293443) (lf 112711552868493) (lf 112711552868493)) (lf 101716705222821) (lf 175926223011896) (lf 141302345490653)) (node (node (lf 46730922074117) (lf 3178789) (lf 46730922074117) (lf 46730922074117)) (lf 96218744414351) (lf 51132458688581) (lf 7449960523))) (node (node (node (lf 13221568645) (lf 8389566517) (lf 13221568645) (lf 13221568645)) (node (lf 102815008792731) (lf 3539277) (lf 102815008792731) (lf 102815008792731)) (lf 12819292311) (lf 16443482325)) (node (node (lf 1812045835) (lf 69827243728959) (lf 1812045835) (lf 1812045835)) (node (lf 55528357404677) (lf 3211639) (lf 55528357404677) (lf 55528357404677)) (lf 68723570745373) (lf 123709890928797)) (node (node (lf 25839664226311) (lf 3293449) (lf 25839664226311) (lf 25839664226311)) (lf 10994520702001000833034) (lf 11953940565910847266820) (lf 893029)) (node (node (lf 117110136348821) (lf 3391789) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849709) (lf 13758931085) (lf 68726792478797))) (node (node (node (lf 4764917767) (lf 140204310323415) (lf 4764917767) (lf 4764917767)) (node (lf 10478020865789331144716) (lf 3359063) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4362543145) (lf 14564384919)) (node (node (lf 13624270987) (lf 141304358887647) (lf 13624270987) (lf 13624270987)) (node (lf 1026919682631049348) (lf 3277179) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 34638307647519) (lf 69825498701911)) (node (node (lf 96216999387271) (lf 3227925) (lf 96216999387271) (lf 96216999387271)) (lf 59927477723179) (lf 43435608825863) (lf 843815)) (node (node (lf 10256777044238889312262) (lf 3391797) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 132504104607889) (lf 12322920488879339945998) (lf 69826572574827))) (node (node (node (lf 40133315338247) (lf 69827243499579) (lf 40133315338247) (lf 40133315338247)) (node (lf 34636696870935) (lf 3514795) (lf 34636696870935) (lf 34636696870935)) (lf 4094124075) (lf 1008925627905638552)) (node (node (lf 42333143965709) (lf 141304224686273) (lf 42333143965709) (lf 42333143965709)) (node (lf 127005875364007) (lf 3539327) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866527) (lf 123710025097375)) (node (node (lf 1224988445433233416) (lf 3162395) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 96768634421388) (lf 13490512069) (lf 7584129097)) (node (node (lf 1261021641035644936) (lf 3309887) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 7852204085) (lf 16174915785) (lf 110621361578709332567834670)))) (node (node (node (node (lf 1409359877) (lf 9372026984762097385646) (lf 1409359877) (lf 1409359877)) (node (lf 32437673631771) (lf 3408201) (lf 32437673631771) (lf 32437673631771)) (lf 4228309031) (lf 6241820741)) (node (node (lf 110511187370117) (lf 14020088513050675347516) (lf 110511187370117) (lf 110511187370117)) (node (lf 855771350710796430) (lf 3309935) (lf 855771350710796430) (lf 855771350710796430)) (lf 33539064438813) (lf 68725987057749)) (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (lf 828759099802173604) (lf 1153027620231119024) (lf 17248821469)) (node (node (lf 46732801122309) (lf 3162407) (lf 46732801122309) (lf 46732801122309)) (lf 105015105872015) (lf 51132458688525) (lf 7181262891))) (node (node (node (lf 11074183301) (lf 139104664461525) (lf 11074183301) (lf 11074183301)) (node (lf 102265051635850) (lf 3457359) (lf 102265051635850) (lf 102265051635850)) (lf 9076653869361651826838) (lf 16443416725)) (node (node (lf 2885804043) (lf 69826975227967) (lf 2885804043) (lf 2885804043)) (node (lf 99517413531813) (lf 3342711) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244527) (lf 139103053717709)) (node (node (lf 43433863553039) (lf 3244301) (lf 43433863553039) (lf 43433863553039)) (lf 96218878664843) (lf 112713432342661) (lf 7852630117)) (node (node (lf 1237015) (lf 3522861) (lf 1237015) (lf 1237015)) (lf 106114751783057) (lf 1695823) (lf 62129722662989))) (node (node (node (lf 10134560903) (lf 139654554370230) (lf 10134560903) (lf 10134560903)) (node (lf 85837127663780156267462668) (lf 3391835) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115288719529) (lf 16577650887)) (node (node (lf 7453250302387237781643) (lf 9445881521099734106302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 56628003282983) (lf 3391869) (lf 56628003282983) (lf 56628003282983)) (lf 96114251522628260181950494) (lf 69825498701855)) (node (node (lf 96217938911371) (lf 3162391) (lf 96217938911371) (lf 96217938911371)) (lf 11068532857727317475340) (lf 118211393167559) (lf 16577847527)) (node (node (lf 118208171548823) (lf 3506487) (lf 118208171548823) (lf 118208171548823)) (lf 450613) (lf 8781650092016033906830) (lf 62129856897071))) (node (node (node (lf 40133315338245) (lf 140204713140459) (lf 40133315338245) (lf 40133315338245)) (node (lf 52231030431767) (lf 3228003) (lf 52231030431767) (lf 52231030431767)) (lf 4228341787) (lf 6241869851)) (node (node (lf 42334217674757) (lf 1157564759124345024) (lf 42334217674757) (lf 42334217674757)) (node (lf 1384489) (lf 1294366) (lf 1384489) (lf 1384489)) (lf 140200551768223) (lf 140202699514015)) (node (node (lf 79724190736521) (lf 3326235) (lf 79724190736521) (lf 79724190736521)) (lf 61027123585067) (lf 1663051) (lf 6778593321)) (node (node (lf 84122774184073) (lf 3440961) (lf 84122774184073) (lf 84122774184073)) (lf 3557072917) (lf 16175079625) (lf 132507192090831)))) (node (node (node (node (lf 4630618117) (lf 202317723713644) (lf 4630618117) (lf 4630618117)) (node (lf 32437673615371) (lf 3244363) (lf 32437673615371) (lf 32437673615371)) (lf 7986405415) (lf 5704818709)) (node (node (lf 110512261177481) (lf 140754468946164) (lf 110512261177481) (lf 110512261177481)) (node (lf 999903581552427150) (lf 3457393) (lf 999903581552427150) (lf 999903581552427150)) (lf 35738221977629) (lf 68725987057693)) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 828759099802157192) (lf 140750441873584) (lf 876645)) (node (node (lf 86321931657349) (lf 3326247) (lf 86321931657349) (lf 86321931657349)) (lf 8781505959783715651750) (lf 59928551661581) (lf 16040943787))) (node (node (node (lf 1006706695) (lf 138554908508340) (lf 1006706695) (lf 1006706695)) (node (lf 33537051025429) (lf 3195219) (lf 33537051025429) (lf 33537051025429)) (lf 4362543159) (lf 7986733143)) (node (node (lf 5033517067) (lf 14093884496544902529086) (lf 5033517067) (lf 5033517067)) (node (lf 125906229469349) (lf 3449251) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211743) (lf 1135030266232471756)) (node (node (lf 25840603750407) (lf 3375377) (lf 25840603750407) (lf 25840603750407)) (lf 129204227498123) (lf 1026937276964864197) (lf 6778560549)) (node (node (lf 30238247673863) (lf 3506479) (lf 30238247673863) (lf 30238247673863)) (lf 97318390276241) (lf 52232104534031) (lf 62129722466349))) (node (node (node (lf 11208351879) (lf 974905) (lf 11208351879) (lf 11208351879)) (node (lf 86321998758028) (lf 3244383) (lf 86321998758028) (lf 86321998758028)) (lf 106115288703129) (lf 123709622509769)) (node (node (lf 42332338626571) (lf 9408965512754617893054) (lf 42332338626571) (lf 42332338626571)) (node (lf 10847144912192706764806) (lf 3506557) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 106115691372719) (lf 69825364418639)) (node (node (lf 113810124955783) (lf 3293463) (lf 113810124955783) (lf 113810124955783)) (lf 97318390292621) (lf 963883583378350214) (lf 16577781927)) (node (node (lf 118208171532423) (lf 3391803) (lf 118208171532423) (lf 118208171532423)) (lf 1499317) (lf 13893214353) (lf 69826438324303))) (node (node (node (lf 40134926016521) (lf 139654890217706) (lf 40134926016521) (lf 40134926016521)) (node (lf 10551960982613777399830) (lf 3178857) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8254873627) (lf 8255135819)) (node (node (lf 95117487743115) (lf 3162371) (lf 95117487743115) (lf 95117487743115)) (node (lf 2751766537) (lf 1572928) (lf 2751766537) (lf 2751766537)) (lf 9371806279240076607646) (lf 1843297)) (node (node (lf 9731940489) (lf 3473693) (lf 9731940489) (lf 9731940489)) (lf 11142112669538808283150) (lf 50032947060747) (lf 598057)) (node (node (lf 119309428007063) (lf 3547567) (lf 119309428007063) (lf 119309428007063)) (lf 12416622757) (lf 1080987069697327304) (lf 132507192058031))))) (node (node (node (node (node (lf 141837671120900) (lf 131407411798191) (lf 141837671120900) (lf 141837671120900)) (node (lf 972861642219094152) (lf 3342661) (lf 972861642219094152) (lf 972861642219094152)) (lf 16443154581) (lf 712789)) (node (node (lf 92919001325703) (lf 68727732084797) (lf 92919001325703) (lf 92919001325703)) (node (lf 122606218076311) (lf 3178861) (lf 122606218076311) (lf 122606218076311)) (lf 12550758555) (lf 53332555817037)) (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716705222823) (lf 1966192) (lf 101716705222823) (lf 101716705222823)) (lf 1441187619047702584) (lf 23623114846)) (node (node (lf 29139004497941) (lf 3473695) (lf 29139004497941) (lf 29139004497941)) (lf 91277957943849737030778894) (lf 128656552321162) (lf 7315742795))) (node (node (node (lf 9463472261) (lf 2007157) (lf 9463472261) (lf 9463472261)) (node (lf 10404369013426366930954) (lf 3440973) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 12416639127) (lf 16443449557)) (node (node (lf 7379454317793767399556) (lf 2089087) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 55528357437477) (lf 3277173) (lf 55528357437477) (lf 55528357437477)) (lf 33538661785629) (lf 105181121531399715726983196)) (node (node (lf 25839664226315) (lf 3178761) (lf 25839664226315) (lf 25839664226315)) (lf 58827831877675) (lf 55531042086981) (lf 1925351)) (node (node (lf 117110136316053) (lf 3309867) (lf 117110136316053) (lf 117110136316053)) (lf 97318524526761) (lf 12249124504285601103884) (lf 68727060930667))) (node (node (node (lf 2617368583) (lf 8523800631) (lf 2617368583) (lf 2617368583)) (node (lf 51129237020685) (lf 3391829) (lf 51129237020685) (lf 51129237020685)) (lf 3825639465) (lf 14967054551)) (node (node (lf 13624254603) (lf 141304358985967) (lf 13624254603) (lf 13624254603)) (node (lf 1026919682631073957) (lf 3195259) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 34638576082975) (lf 69825498701915)) (node (node (lf 87420906365067) (lf 3522833) (lf 87420906365067) (lf 87420906365067)) (lf 1053944579064422538) (lf 1630279) (lf 1892455)) (node (node (lf 47832447049751) (lf 3277107) (lf 47832447049751) (lf 47832447049751)) (lf 106114751733905) (lf 12322920488879339946054) (lf 110016824881924623630630956))) (node (node (node (lf 1122313) (lf 69827377979483) (lf 1122313) (lf 1122313)) (node (lf 120956816359564) (lf 3440993) (lf 120956816359564) (lf 120956816359564)) (lf 833265998702641304) (lf 119311307448473)) (node (node (lf 24740152582149) (lf 141304358904001) (lf 24740152582149) (lf 24740152582149)) (node (lf 100616656707719) (lf 3441023) (lf 100616656707719) (lf 100616656707719)) (lf 140200686117023) (lf 105785658223678075989245982)) (node (node (lf 1187857) (lf 3473689) (lf 1187857) (lf 1187857)) (lf 792728653582860428) (lf 4899528713) (lf 843849)) (node (node (lf 13745439023113) (lf 3309885) (lf 13745439023113) (lf 13745439023113)) (lf 4094107701) (lf 15101190289) (lf 61029808201775)))) (node (node (node (node (lf 9262121092) (lf 9372026984762366017742) (lf 9262121092) (lf 9262121092)) (node (lf 972878684850651272) (lf 3293511) (lf 972878684850651272) (lf 972878684850651272)) (lf 3825655847) (lf 1761493)) (node (node (lf 92918464454789) (lf 68727329366077) (lf 92918464454789) (lf 92918464454789)) (node (lf 105014031999119) (lf 3244399) (lf 105014031999119) (lf 105014031999119)) (lf 35738222026797) (lf 51133398229021)) (node (node (lf 95118293049477) (lf 3318163) (lf 95118293049477) (lf 95118293049477)) (lf 97318121808009) (lf 141300197744825) (lf 15101321433)) (node (node (lf 46732801155093) (lf 3260709) (lf 46732801155093) (lf 46732801155093)) (lf 131403384971431) (lf 59928551710789) (lf 7449960491))) (node (node (node (lf 10000375941) (lf 7852564565) (lf 10000375941) (lf 10000375941)) (node (lf 102814874558603) (lf 3359055) (lf 102814874558603) (lf 102814874558603)) (lf 16577454263) (lf 14832803989)) (node (node (lf 2885787659) (lf 69827243663455) (lf 2885787659) (lf 2885787659)) (node (lf 10773348927599370633253) (lf 3252619) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 95509714830349899919622172) (lf 139103322218701)) (node (node (lf 43431850270727) (lf 3391755) (lf 43431850270727) (lf 43431850270727)) (lf 10994736881380184383498) (lf 11953940565911115702276) (lf 958565)) (node (node (lf 117110136283269) (lf 3440941) (lf 117110136283269) (lf 117110136283269)) (lf 106114751783081) (lf 14832738445) (lf 68726792478765))) (node (node (node (lf 4765048839) (lf 140204310323383) (lf 4765048839) (lf 4765048839)) (node (lf 10478164980977407000588) (lf 3424599) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 4362543129) (lf 14967038151)) (node (node (lf 11476885643) (lf 140204578889967) (lf 11476885643) (lf 11476885643)) (node (lf 1368103) (lf 3309947) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 53332690001951)) (node (node (lf 96217938927759) (lf 3277077) (lf 96217938927759) (lf 96217938927759)) (lf 59927477723149) (lf 56630151012359) (lf 7986864231)) (node (node (lf 10256777044239291965446) (lf 3359031) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 7084346957107568115856) (lf 12322920488879339913230) (lf 62129856929871))) (node (node (node (lf 40133852209159) (lf 13946306041455445885018) (lf 40133852209159) (lf 40133852209159)) (node (lf 34636696870927) (lf 3539297) (lf 34636696870927) (lf 34636696870927)) (lf 4094124059) (lf 6376104027)) (node (node (lf 42334217707533) (lf 141304224555201) (lf 42334217707533) (lf 42334217707533)) (node (lf 127005338427527) (lf 1179664) (lf 127005338427527) (lf 127005338427527)) (lf 105015642808479) (lf 140202833862815)) (node (node (lf 149534722342924) (lf 3244315) (lf 149534722342924) (lf 149534722342924)) (lf 1433647) (lf 14564270277) (lf 7584129065)) (node (node (lf 1261038683667218452) (lf 3350935) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 4094074917) (lf 13758963857) (lf 110620845065368920025317422)))) (node (node (node (node (lf 2483101701) (lf 9372022478413690945710) (lf 2483101701) (lf 2483101701)) (node (lf 50029859676187) (lf 3424585) (lf 50029859676187) (lf 50029859676187)) (lf 4228309015) (lf 7852499029)) (node (node (lf 110512261111941) (lf 14020088513050675216444) (lf 110512261111941) (lf 110512261111941)) (node (lf 999886538786652302) (lf 3375473) (lf 999886538786652302) (lf 999886538786652302)) (lf 68723570860077) (lf 53332555767837)) (node (node (lf 6346382602072256233604) (lf 3424517) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 792726454291169416) (lf 140750441922744) (lf 17248821465)) (node (node (lf 10182836931263069331460) (lf 3211559) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 131404458746023) (lf 59928551710733) (lf 109412288176133265261412394))) (node (node (node (lf 13221798021) (lf 139104664461493) (lf 13221798021) (lf 13221798021)) (node (lf 102265185853578) (lf 3490127) (lf 102265185853578) (lf 102265185853578)) (lf 1515577) (lf 9003002018649834291348)) (node (node (lf 5033287691) (lf 69826975096895) (lf 5033287691) (lf 5033287691)) (node (lf 95119098552453) (lf 3375481) (lf 95119098552453) (lf 95119098552453)) (lf 35738356244511) (lf 121510330736797)) (node (node (lf 25840603750411) (lf 3211535) (lf 25840603750411) (lf 25840603750411)) (lf 129204361732267) (lf 117111478853765) (lf 7315693605)) (node (node (lf 17044108140551) (lf 3359023) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607919) (lf 52232104534087) (lf 62129722662957))) (node (node (node (lf 11208302727) (lf 135805122822326) (lf 11208302727) (lf 11208302727)) (node (lf 10478164998020038557708) (lf 3490139) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 106115288719513) (lf 14430036119)) (node (node (lf 1155085) (lf 9445881521099733975230) (lf 1155085) (lf 1155085)) (node (lf 30239724199943) (lf 3416479) (lf 30239724199943) (lf 30239724199943)) (lf 106115691405487) (lf 69825364451407)) (node (node (lf 113810124955787) (lf 3211543) (lf 113810124955787) (lf 113810124955787)) (lf 11068532865973856059404) (lf 118210990497927) (lf 16040911047)) (node (node (lf 118207768879239) (lf 3522871) (lf 118207768879239) (lf 118207768879239)) (lf 483381) (lf 13893214409) (lf 69826572574799))) (node (node (node (lf 40133852209157) (lf 140204713140411) (lf 40133852209157) (lf 40133852209157)) (node (lf 52231030431759) (lf 3260771) (lf 52231030431759) (lf 52231030431759)) (lf 8254906427) (lf 6376087627)) (node (node (lf 42334217805837) (lf 1157564759124213952) (lf 42334217805837) (lf 42334217805837)) (node (lf 2751782949) (lf 1376296) (lf 2751782949) (lf 2751782949)) (lf 9371810785588751548590) (lf 1144037465621446862)) (node (node (lf 9731956877) (lf 3375389) (lf 9731956877) (lf 9731956877)) (lf 61026049810447) (lf 50033081294923) (lf 925769)) (node (node (lf 101715094462613) (lf 3473729) (lf 101715094462613) (lf 101715094462613)) (lf 7852171301) (lf 15101141137) (lf 132507192090799)))) (node (node (node (node (lf 2483200005) (lf 17248952559) (lf 2483200005) (lf 2483200005)) (node (lf 50029859659787) (lf 3293515) (lf 50029859659787) (lf 50029859659787)) (lf 7986405399) (lf 7852433429)) (node (node (lf 110512261243017) (lf 1153060609606975708) (lf 110512261243017) (lf 110512261243017)) (node (lf 8191210140077751713934) (lf 3482023) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 68723839311925) (lf 68725718556749)) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1400875) (lf 1613893) (lf 876647)) (node (node (lf 99516339658901) (lf 3424553) (lf 99516339658901) (lf 99516339658901)) (lf 8781442908838841073806) (lf 12249124504285601153092) (lf 16846250187))) (node (node (node (lf 1543577607) (lf 134705476960436) (lf 1543577607) (lf 1543577607)) (node (lf 33537051025421) (lf 3227987) (lf 33537051025421) (lf 33537051025421)) (lf 3825655849) (lf 6376054807)) (node (node (lf 80396297311661228071944203) (lf 14093884496544902398014) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 125905424130181) (lf 3473785) (lf 125905424130181) (lf 125905424130181)) (lf 69823350956087) (lf 1008927826794610844)) (node (node (lf 43432789794823) (lf 3408145) (lf 43432789794823) (lf 43432789794823)) (lf 102816082649227) (lf 954875284611965060) (lf 16443547845)) (node (node (lf 47830433718279) (lf 3522863) (lf 47830433718279) (lf 47830433718279)) (lf 132503030833321) (lf 61028197556239) (lf 68726792429645))) (node (node (node (lf 13355835527) (lf 958521) (lf 13355835527) (lf 13355835527)) (node (lf 990878240020267148) (lf 3293535) (lf 990878240020267148) (lf 990878240020267148)) (lf 101716973658265) (lf 123709622509721)) (node (node (lf 24740957888523) (lf 141304359002353) (lf 24740957888523) (lf 24740957888523)) (node (lf 10847144912193109417990) (lf 3539325) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 106115691372703) (lf 52232641437727)) (node (node (lf 113811198697607) (lf 3326231) (lf 113811198697607) (lf 113811198697607)) (lf 95119232770189) (lf 1035945575865442438) (lf 1108016365720617126)) (node (node (lf 963857191877664902) (lf 3473723) (lf 963857191877664902) (lf 963857191877664902)) (lf 1532085) (lf 15101190345) (lf 69826438324271))) (node (node (node (lf 79791760605869319544422404) (lf 139654822969530) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10551960982613777399822) (lf 3359083) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 94905178124558541550600218) (lf 6107521051)) (node (node (lf 95118293049483) (lf 3187075) (lf 95118293049483) (lf 95118293049483)) (node (lf 10920724715757726105608) (lf 1638472) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1581121) (lf 193520556818524)) (node (node (lf 11879456905) (lf 3490077) (lf 11879456905) (lf 11879456905)) (lf 11142328850567594852390) (lf 12175328519691929477130) (lf 13282160192310947151912)) (node (node (lf 101715094446217) (lf 3178821) (lf 101715094446217) (lf 101715094446217)) (lf 12416622741) (lf 1008919579920498832) (lf 140203907735759))))))
set_option maxRecDepth 524288 in
private def p699581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bcc0cb86b90d762524580861111fe037438488fd1382298c534800707b6248c48e803b1306250c62e877715fe027c330820b18b206d457a812b04f12dd634283eb003610f45ba80eb01da091406c8af916020efc41285ed0bb62bfc581870914d229ac48e891f128627e4634c50918c60f6c4e3890b1212001c633c06d18cb04bc0b84c63896a12e4331c66315f5316e2ed8b0296eb006c06b8af3032e1ae435d8949160223fc07789c115f20f6c1df8469104a0db41b482b505721e7441f8729113a1fe443f46c1960a1a141f5801b1612316c11c824501b21b0421e8b750e1229945358915123e2b544fc8b7318c60f6c4e089c711fe242c4a48a770332187c44d88970f0a2c72631cb090d0a318623b8c5f90be225a5bac43d07d6006c5ba4c218da2230a5bacb070bda176c57f8b030e12299c610891907b6285c4e089c711fe242c4a489090332001c30e806d16e931163fe87f70e520ae4622831498b72c145848af10d0a0fac21b801b03062bcc0cb894911fe270462d86b70c221c245348a6b123a247c4a189f9087a0f6c249850918bb12cc25b84b915ea2c2c0ea86f3053a0814091806702e130862498a6b123e27e428484b51842315a62dc3eb0036065c4a488ff138223f45798b0516122bc434284370306035c58080dd000e00ec62d843d15ea0f6c25b870909262eea62dcc590c461af262cc20f0126003c115825c98af12d425c8afb181a2c2a62ac43103c5314e57e844d15ed31465c589f0989f05c4626cbc30e092f6e5ed81989897305449e4c4987b6311e48989ca988b0e3c1b34c4388d20f8a620cbd5033130fe2e68c3d94c6305e5718a2e9267001c4998ac511f92c6e0cc894911fe23f44aa89c11476001c1ed84b71636305c2844c3995c627c258dc4b718722c6c3064c3b8c7e073261cc6cf038a09f2616c147185a0c7261bc709186b2e0c40e4c3397061c22046cafd089e0232618c33715f502365778af103062bf421b844d16f62bdc04c820f0c4619343084081810202325cfcc29173d30be0a5800e975f020c5d74c2d856e003a615cb8b14c530a63118610984f2f9c28448d788f60d4a219c8d711b21d542194c25879a0f1c583877915ed308e3a982dc98430ecc57d4c1f82e20e0c560cbb1127925a65608a6d12d130765308972983704cc0b84c198bea2bfa60bc9f1182b2b8c4c14c13924624f2608caf705c22bea3ffc7cb0ffe17345814c0f85a60df2482c905000d30364008824981705c4604cb930a05301e03c8af7077601ec57f88ed0bc22c0c41287cb0b9930162708515165e20fc43b889c89c3136c27083e296770e0c59d837c98070ad41b64c018ad61d2c2a94bff8f0a21ca5f5c007044e2fac4824bfd920a00ec0034bfb8fea1fec3944bc5978a1c1a4bac91312e92fe60dc8281081a07c25fbc9e309612fd60df81f097e711d41134bf18d9e1c125f7cb6310020e8a5f6c7f90fe52fae557896e97d3142c5f3cb990e112f963828be39732142a5f0ca6d13f117e62fc8afe97bf27041ed4bdd88fa225a5edc94f17b32cc40034989923e26225ebc1f104da141a0e1c4bd03860a025eac60d12922b1451d4bd3840e109c1074bd18ffa1fdc3944bcf813e2bda52dcac914b52f365c985089797229c37b4bc98a122e4c0b84bc78e122f160b88bc394d22f0654f8942977f05c45dec50d17272e4c4a14bbb94de14245dcc92113f52d065358b4111312ede3de8bb5970a20723f9c7f30e512e9e3618ba7160d2ece1c18a6317632b8c4db4baf811e003a5d6c96f155e27125d5c60f0d792ea654f8a9c974f1b543698b0b16061ffc46c4ba596061ffc5834ba385320a6c0a581e097430fe444d4b9f8412083c02a81e2973b141c5cdc703173327e45cbca6d14d52e5654e8b93953e27da5c8c9f5171f2af44b2423b84762bcc108818301ae09724d0c92113412e365698b8b95c62b825c4c65f04112e1e56b8ad48123024457f4b858dfe2e0e54e8a9f14d12e0646b8b0a96ff188c5bec6470c210236046800e96f710dc226820516f3026457b4b778a9a17225bac54d0ad525b64b68ac512912dce252850896e30adc1b64b6f85c20f8a5b6c36315f12d763e587d716ba0e825b1c4eb16c52dae586858901a60e925b4c6ab0c212d9e0da818303ce2d961028af096c713c41f14b61830a06245994b5f8a4a1484599c007166618325aec15316052d6e24e849107b52d660a68149001d2d5e091815304fe1b8c5814b55865604dc1c14809900a20243944b538006005c1ad83510f560cc25a8c357169f25f44d8ca9f13612d3601c800e89cb139457d4b4b8e022d262d38b4794ca2d1656b8a24968721843b0884a968329b456e4b3f8f562cf653c872096771d4416e4b398e6a1cec1ad4b37800e243c4864b358e0e1c24369869b160617745804b3394822cc65498908965f115422d83e2965b1fdc57d4b2b95ae25e2594c98315c6298a331c8011615197632e86630c212c9e34586970c192c9634e8708964717b42f08b010af62c0a590c61710652c7e07e833506cd2c763b0876b0e412c6e25b86c9044209f413f8045039910ce21981d510ad2c6631a8407107d2c5e17482b507c50b9657b82e515f52c3e40e876b161d2c5636286cb0c190c6618c8af696272bdc57c8b1185720db2587c7cf0fa61c82586c0cd0b11) (ReplayFast.packedGroup 6 0xeb45834c5d8412083c02a8c59804e003a629c437089a113c57b8af1041e30ee0438093001d30b61048af0980715dc2bc8be18c1a1c845e4cc8714812dd628f858d0c6e209c44d4b7180da01d400348d98dde23625b7c8d916152c76252850c963725145f0850a962b035c0778b0f86da2be254ec7c509520d6a51dc2d1099e0e124aac32109920e0a4a8c323070525365b48875109a1ca24a5caf7126b147428c84d9165d24a653b8720923f29d439046ed8dda2c0a483c5490b9d236e22e83e28ebb136411682988d6b15dc2bd8b5e8a37137c28d45db859e1d7a29dc4d90a2d10e635a861088271b54262827e8743208c0c04247889e2bf2102c089012a003a0cbc19b011b243c4a8401b95fa113c6298c97160a2bf4616808d07d610dc11d801b03062bc41d08af5032e091c12280d9184e083c102840d0c9a2c6c132c6130c21065e57a83eb0476006c0c180d715e6065c4a4894b129a23fc481890712aa270451d892913ca2dd429d85db000a02a406d8c3b130626144918919127a27c45318a4f02e21424384861904ca328c1ed84b10822104c21c868900fe18342b386cf0c89176e29d83eb0036065c4a488ff13822dd447e823b126a2f24003803f194209e229dc0ab02d22f221d0cc2d0bb6314c64b808d0036060c06b826715e603ac123824501b22dbc57c8183086e2bc457e8b07160a0fac226843d15ee1c245318a6914d6248c48e891f136e28bc4a18a9d13f205c42848c0315f614ec30983a107b6271c4858909000e01b446d43a1889a2bdc57c83a7096612e45858b710eba2c0c58788ff124e0e84007803b0eee01fa1d0c3a7066a05541b383a105722022587c8fd14e2001c5878043163a206c3c385ca8ebb05843ae453b95fa113457b843d03062c1458083eb0332252447f88fd147629c400380430a762c0c58a8b0f1036173a29dc1610a75300e25a83db138e242c4848a77000e010458e87d1103a1e241c04b6f985a035c0c1808d18a6099c57980eb15f203641228247160a325c580801b02d21c245338919142e2bf41f58b0517ce14242068c5d15f610dc2268af7074e300c581812f000e242448589c707b611a418e831b056a2dba601cafd089a2bdc57d840d0246060c21b8af104d20fac2da853b11fe25240cc86130c3a1d741ed89c3120624dc0a280490ad6236e57f8c590c211d761d384b309722c2c4068c030d8114ee1d384b311fa270400383db007612e458586f5101a236c36083a107460ad419a83370eba003c394853b0071176e57e8b05011a30b464b85db1601328e2348236987709e413f8411187532864c1892313e2315e284848f087a0f6a2edc0d70306099c57980eb15f20364122824707d6006c2ed870914d229ac48e891f128627e40b88509081a315c00389091216271c1ed8c63096a2bec1d6882498af01b42f68afe8bb70fac00d870914d6247c4fc8509081a317457d83ad0bb62c0c09780071212242c4e38c5707b5272e4e5860d12262912629cafd160a02346168c97089e314a64fc90b193b271c1ed4c69800e05144808ac9126d317609684b5192531161df8c44981b0ecc6064c5396022bf45788c5315ea31a4583844d18ba2bda5e4c3eb0476006c0cb893512922f2447f8411081a23f4003812b02e2312c13c4bc987d6006c0758197129223fc47e89c1000e2dd41ed812b091e2f22634caf116020fac00d8c9d15f2113457b80870126003c0548935048e09146344935803603e449a8196993b019c1f5823b003603ac06d8197129223fc47e89c1000e2dd40958171127a248c4c1827f0da6316a629caf115fa006c0c180d718a6021c049800f18aa2bcc0758247048a2be46348b0715e2317604f8c5c98d32bc40438093001e02a404f8aff07d60efc21e870914d229ac48e891f128627e42ed8b0318d22092637c3bf066a1fdc3fe8c6e993704bc2a681710ad632666388940992f30b404680d701da31fa64ac8db1615324e59883da985b2bf42278c2c992308c42464c2f828e30ba647c92113151fce15c88250eb21fca488c00712262442297c56b0e6214ba646c9031411322e27783e299130f6c39089c7190f2a4c53b4c39987226da642c91d14312a464858a90990713d437a829c9663001c59889c699030e8457d4c6f8e520ae41b34c558456097a616c08d15fa2bbc582844d15ee30b45808c5515ea006c06b8c7f048e09146418c2698ab2bc457b8099160a0fac21b801b0306035c1338c7d041e08145798afb03aa091c122870914d6247c4fc8509081a12d464083da985b060c21b8af1185a026406b820f040a193463780f715f20ef40c0831b00b63152616c09901ae099c1028af303a203dc57c83bd185a0602641caf1030610dc04c820f040a19341f58b751903270447f8949033217bc309866a98ff060c6354c7d813231ee1d88c7291ab23545854c79921a298453c4935929a2abc49a45f38be62c02331c4c50982198a63bca9f146931d6369827e98e7053c0c04bff912e2ffc44d4c71957a285a637c18318db035c635c26715e52dd620684b707b5023657e844f01191b061d383a307420b8419983e284170ae4394408d960a2bf4046843703062bc462986c116ea2c1c10580ed16021ad43088c5918bb1ddc57f4c59813e1984107420b887a2bc434283eb086e08ec00d818301ae)) (q (ReplayFast.packedGroup 6 0x227c5844ca18f962fb43958cbc8e1f12941d6c44d0a190d861d18afa851b23f4003424798720e0a0d6c00b001a028a0d5c5e519be17ec57781ab06c206b466a8027001e015c02a806716060a341d682590c6e19946708af1077e091c3878af5046e121c241839b0a322bec6748afc8e1f17ec5778ca10e1e0a72650c3bf126a2bf406b8067096632da1d6c3ad19aa06ac013800f00aa337c14a84b30bf62bbc2fa81ad01ae019c13081a115e202941df8247126a32dc57e4c8b95f62e4e2748c8a875b2c0c2fd8aef035617d40d680d700ce2bd409982610306068457880a5048e05ac16dc941123225940f9428d960617d41b081ad114a2c240d58115004e17ec66a86130c6618942a0872b0e860eb41468261046e121c1b2428d835a06ac08a80270bea150430985fb06c222945848b030c66189439583ad104a1c9439187190dde205c1b78261051a0b6c4b0c51915f90b6e1b081ad114a2c2431287190dde2c2c36182690356045401385f50a82184c2fd86330e560eb441287cb0e86147c5778b0115fe3354007803b01ae019c1088ca506ca0c7c5c98af1014a0bd412382db12c207c46628cd285b70f5425f82da972730ec65443ad95de04545808aff01ae019c1e183ad15fa2bec09a871904c205b43618211127a248c4c18cab15ea1bbc58587e919412e462838b9302d506b666a81ab004e003c0d68089187632b2481c16d0b8324844a341ad8bea337c2fd8af119aa06ac013800f00b2015c02a836100ce02942fd8aef01ae23c457e811516022bfc6678afb04160ccc19b8587063e0bd467188e5161623ac584800f0076184c3078b9107c621541f281ad04c2084411b8711053a12cc1c885d50ebe1c5c58187290c6e1cac28f8cc70a0e124c16d8b751482290c485890f14ee272466b83db108e17044918ae1117a21943b387208b8324f4509816b0b8215aa16dccc70a0e124c6528ca70fc6335c5398a771206242c4cb89c714820b6c1ed860d108e15240e0856b0842284c57189ce998f27c44fa89f71246246448e8a2f14a629fc50b89430ad605ac2a485c10b72170c6634ca7997a124c662860d1482290c485890f14ee27241ed84bf19822b845728ae91246245448e8a13150228d42b585b9194d33162a4856b142e24644a08172972317ec57780d7199e2bec5c8820b877e0e7c3fb87fd04160d925c8c3bf06be0cdc18a881f19c906ae66f8cd500ce331447888e50e22208c57e8b0b04ce0da41318183034206ac0d68487046e2bc400783e319c601545c8829d09de2bea662ccc515e206841334cc58bf617d40f280a5198a0c446754ced942615aa675c3bf06d92efe09a8bbe998b17d42fd81e5014a33546624ce989822c6c60d4cc5877e098c41283bf188a0da43ce8cc4848f0efc21b851d048d339e04b808b001d157602c855c99cb0f741f084230d820d1a664c39f15f525864b08967124624745178a5314fe286466485490ad52e462618b9099c723c41234b9183e62e4428543a5874a2bea650ca2f14a6173c2a585491941338632e866501490d9e1b383931049337e66a8053001e00a4013826699ab03fc66a826299bb0a0413f81b717d53366414889a99ab03fc1178cd507c606b41334cd58be217ec66c8cd519b7003400580a108b2028a66cc5f10bf6336466ac65d19a93366006800b06c202840518665034208241df86370862150415c831499ab0034005836119aa18dc0d085f50bf6028266ac0ff001a002c2fa85fb0a82028c15c8cd499af1f743f1872099ab002c00680cf01460efc1b34929921624a2053cc4b04fd0296053800901490d861b0863504cd334e0e78cd18c1a255c666cac91479328660185cd19421f745f04c798e4231e40034c518a0e31446604caf8d1a219c44b4b758dae1b74306458f8b1e2dd264bc1330dc632f21b0c02701fe042c0078057195e325c1b0835d06be3332667c8f111ca2bf4659cb0b089e32c62618cb686c3325c657802701fe003c029805702162bbc08a8b0101ae189c3098067199e2bec65884050e820d84165808b15fe20ec38c88250d86174c3e58b03026a1dc465e483b8e821014475883a996332cc6584ccf875a0e7c3fe87f70e521d04666c3151961332e5858b0910ea228265ac405059532ce1df8314992f32bc01380ff001e014c02b80550076042c0338cb10622022c57f83bf0c6a32cc65a840101fe209c1308c9706de332c1b28401090e0d1c41d87a111d62282665c72506ca33162438346992f08440858aef022a2c041df843701fe035c3098afb0d8220041cd8cb9066e1f2c3fe880316160c7c11b872916060a743958c970d862c2465e8129198a248c5178a5314fe33242a488450b8e21843b38579157e1c8448e8a791432243c2b5890d0a4a001a664ccc7133b1d9c601491392262672663cca1194e2f243064cc5927a05ca661c3db039e270c564895699832304461886510ce32fe422884317c132f60b5893d124628bc2e785cd0a9632ee2a48c0299730ccc1cd4cb7963605ca65ac40108461192659c3bf11e21464597848304c132c62fa80a6995f009c07f800f010e0224656cca915fd32ae260827e99531df457b4ca78b8e152c39088650f5a1e5a652c5770d1a32842d08a5315c6288a651c5cd182705b46098a2e9943219c3468682992f20d447588a4990f) (q (ReplayFast.packedGroup 6 0x2bcc3078b6916120db4252836315fa147422b845d0a3212041f14431804e04621b6c5f50bf605d405281ad01321aa458086ad15e62bbc38a862f0c46019c2188c5d06d910c621b88b715fa115c22e83e30a3212041b241758bf617d41df851b187605d466d831108be0f8c19c836482eb026431687150a3630ec3568af30bf62bbc1df86a9160203b430785f50bca2c0c57f870b16d22c24317862300ce082428e8afd094a2f5c0ba82b90862074c1f184e915f62c445858bed104910c6342861315ea04cc0b5893f122a2b5437d88250f962fb464b8b0a82eb0264316862f0e2a146c5eb860f16d22c241df851d15fa1ab457984a50c46082461d85fb15de1c2c3548175173e10c418a417596022bcc076806703a60f8c118833906c605d414d893589661502274c155046213a414d451b979e019c04c8715077e29e449a8afd0bf62bbc3568af30c1e2da458484a50bca2c0c578844f0d522efc57d85f514b6311428d4bd7856a10225e7c099077e17ec35686a90bea296c188836c94f3026435685f50bf61aa452d8af115e62bbc58080ed0bca2c0c3078b6916121a140338af5026605ac49f89411286245448c891d12f225944fb8a7915fa12942278bd704a52f2657d8bef16152eb625984c116eb32e457d4a7981321c541df851d06222cbc28c848106c5136e28e8b2f09b61462529c92112d528be10a8213192528660dd8cce942f2904306490f813e2262486c3fd05950a5e14b8af485330a6457a490b898a2dca47fcbcf15e11fde0dd81f08df71efc66c43678fee1bea0d5c0d702e502662f8836711e22bf404c8af7089a06ac57988eb161212940338b0109ee22de076855d977a05ca0bac027018205d408c4541979a05ca277c5c102e5026604c839f8bca2c0a19bc691042e094a04cc54106ce02645788ce303562bcc4758b090be22c0435282f511e22bf425288e516160d2430980670bea2bfc1cf8afb066e1cac15c8745104e1d9c277889b15a62b544918915145e27cc50a8ab90a0e23fc4308845116e22d42b18c030b8d13be35284a50f5a1c8453b890b138e29045ba84ef097212fc1ed818703e6258c4b38915123a25e450c82570b3a23fa277c50718a227cc4fa891512322b5455d83a3912e22a4430439f8fd2130c3b3839f0f7e1eb42778c50873f141c4f9891515aa226444d882918a21b7404f433789ee2f4404c85f50c1e16d42ae81ab0be20efc0b38a5b121a028402b805307460e7c6758333066e0ad41f18729085f10bc3af490d835617d42f8809902ce296c0158cea8a830d9c04c8af119c617c417a81ab15e623ac58488f115fa239458583490c26019c01685f50a3e2c042528aff0a821cac47f8a17123227d428648ff8d4a1d9c2b5854d0a92300c04f8bad0f5a1c845388a7714f223fc485890f131a29044868b750c1a294c44b882d055e2f242d08ca5144e086448c8007122e06140124bc981e603840034a5395a62b5456d8923122a2474529896314521a0c0f9823b0b412eb62cf8899107728a454f8ada813f21944338be0813306ac579836711d62c242f88b01077e23c457e84a511ca2c2c033809f187602640498aef01da2c4457d8335103e20ec0b58123073e0c141b2483b866a2c043328af311d62c2435283bf11e22bf4252893f122a25e412b818310760d925c9c3db175a08a241dc83b0572150431b4b11898604d45e6816a8df70cdc1cf43678be20d9c27bc5fb15dd0d9e0d58cad0bea0d9c33283bf02ce296c27b8ce106da2bf4188851c89ef13dc28dc3bf104913de1df8b1117d913be3908bc916e90d9e0d58af3195a17d457f83bf0c26183c03385fb0bca17c45778b03160203b438c86c306ce2bd437d8133194220921b3c1ab15e632b41df85fb15de1c6436185f1160203b42f28b030bea2bfc03386ef16160d9c49a8afd09de338461d80a9172605ac49e892315c2146c58484f711420f8c431848906ca0da418280c1104a0e6c3e58afb1967130c460451b81da05ac49f891515aa25e449e8923145e184c35284a504ae060c659851f0b1e18dc2e488270a9a152428d4cb382d624fc48a8a250b4e1efc65e87cb10492e4e091813515f60cd41b283050735146e6578b5e89df0efc49a8afd05262c045798aef01da019c2778afb1726338422f81a7041113de41c88a489df13fc259836f026a13dc0b584851286228448e8b0913ee2dca1b3c7190dde2c2c0d58af3195a17ec57786c30be22c0407685e5160617d457f82f50c26019c2058367096613bc57d81350fd205ac65e8ca3127a1c6c2bb8923136e28bc1c285cf0a9a152416e860d199a265a1b3ccad077e146c57e83e10e321bbc0d58af30bf62bbc2f88b0101da17d40338cd5062211642138cdb15e2296c11a8cb3052a0d9c57d4cd5995a0efc28d8afd0e321bbc0d58af30bf62bbc2f88b0101da17d40338ce103a633541048b0903061a94252825712f2245449f817299c32c045798aef01da0efc0338af114b60db415c882517a232cc57d4cd583a6082431a88a48a37115428d4a5b804e335408c46e58c1a1b9452d8a3c99bf1efc29185a699af113c65b4cd5801a0282656c5f51959333e3068a41152606dc4848006998f152c2a48cbb180628c45a285a4998b2d1450a4cbb8b9a32ec2e74ca985220a4c1d14ca78a3a11742708518913f) (ReplayFast.packedGroup 6 0xcf457c433595f20cd457d433f867e2bea1a1c34315f50ce619c8af8868f0dbc1a348a391462c2244ec89d16110e661cc8afa872f0e5c57d438d871a2bea1c7c38f15f50e2e1c58afa86070c0c57b4305860a2bda185c30b15ed0b8e57d82e315ed0bc617a82f086030c0457b438987122bea177c2ef15f52c5e57b8b1715f10bae1758af685e70dbc17942ed85da2bea174c2e915ed0b9e1738af686130c2457b4307860e2bda27ec36f04d2229c27e41e384d2078a0f0c1e503c12d8e5858b6315f520f6440883c88cb079427f846488cf0bd40f2846688c70bd427f846286672bec1998af889d72c2c2758afa89f313fc453826909f10e561ca8afa89af2bec26b8afc89bb2bf426e8afa89f70dbc13488a709fe13ea149c29315e90a3e1478af485130a2457a450f8a1e2bf227acb0b15ea13d457d44ed961613b457a44e795fa2bd42738b0a89cb2bf42728b0a89c72bf457a84e315f5137e57e84df15e9136657e84d915e917562ea8b028a672c042998afe8adb15b457f4531960214c457f453d8ac2162c29e45ad8b5a2c0229acb010a6a2bfa29cc53915fd14fe2c585610a7d15c62b88afe91e7220437e88a7103223ca47cc8190dfa229c27f88f896af2bbc5ab8afa96bb2bbc5ae8afa863b0c7457b420f841e2bc2106c20d15e1144e2898afc8ae715cc57f436586ca2be21b5c36b15f122964528b0891432284584436986d22be228ec51d15f9145e28b8afc8a2b145457e46018b6a20642b0858b02ce18022fec6fd0b6a162c40c85610bf9181637e81670b6a20642b086048bff1bf40b3858b0ac216d42ff408b95fe022c57b409d95fe2bbc04e8af682fb05f4577417982f22bba188c31115ed025657f809515e107fe0ff8af081372bfc577809b15e102460488aee812f2bfc04b8af681272bdc0498af0861f0c3c57b48ff91fe2bfa047caf7011e2bba041caef01062bda0bfc17f15dd02860b381e50ac202821e8c36f1032059c17a834907a10b2e17a82ca85930bd41a482c88b0f162c2c34b1f8b6a2dac57d45898b6a16222c2c5b50b1616122c1cb010b062c0a2d4c5a91601028e0b3856105ea028a0efc1e504d2077a08fc3490472162c08f411784720d240b3811682370d242c581670235058e2da816704d2058a0b2c36f0b6a059c0b2418183022bba14dc29b15e90a7e14f8af4853b0a7457a45458b1615120d9c239036506c60f281b08a8715842a141dd83ba2bd20eacaf503aa2bc21aec35d15f1043e57c810f15e5042e0858af2821b2c04577810d15f10ef657c8af7077a2bba1d3cafb15f20e9c57b43c395f22bf41e18b0687832bf457783c115f10ea657c8afd07522bea089caf902262c02083caef020e2be21d5caf915de0eac57d43d386de206427f816706920f4a1e7c36f09fe0bd40b38349079d0446580811115e517765808aef0bba2c0a2eccb01160a176458141039602040c57c41099602042457745ef95fe2bbc2f78b008bdb2c1c57f85ed160117c65808b070be22c122f9cb070be62bba2d5c5ab16011aee35d8af28b6316c458046ab960a1aac58446b996121ae457946b395e62c243598b0491ef2c245b48b048d6f2c0435b8af28e1b1c3458247158e2a2c122d7c5af16011abe5808b050d5e2c2235fc2390b161bf435f46b196022bcc3588b048d7b220437e858b0d791ba658586e916091bce58586f315e91c2e3858b048df31bf413485b50df123d637e85b517951bc657a86f116051bd65818b0b0dea2bd2148c29115e91bbe5828b0b0dde2bd2376cb050dda2bd2375caf50dd62c12412cafb15de2c7c57c480b904a2c1a403c88109fe229c40c88f48def220445384ff0dfa23da1dbcafb15fa0edc58343af875e2bf21dacafd15de0ed457d43c995fa2c1c1e48af6879b2c1c57783cd15f914de403880b0e51099e37b829c82172bbc0858af8840f067c1ef86b9107209841338637018614dc102800f046e07441034abb957a2aea679c7bb0f7a1aee58486bb160133c636a870699df05cc0b7807902620ebe57b83af15f533ae332865f0c2119a63348af099c321dc1b1851699b701ec0b94cd987ea066266ac13302dd333609a89549827304c2e74cbd908a210c2a8860d199a282265cc45f033e083a656c82b105232fa650c4ad161d0b5616a82d318f1248649089be992f131462cc1330dc60a02622c20715e12fbe5508bcf94da25125cfc899113621a44338b11905620b44e54ad581823162354c6a90c210a5653c80610529272e4e583da94f30a5414d865303c1296e34c870493070f8c2408512924704c448ec6d51789246619984d7073924565318a67124624644c1896504f608ec0f642e185c20f74360839d11b7014c065800e916f019c18d45fb86360c5401582cc8beb01e45e245e585460a9c644451b889a142a28cc44d196d115e626817286c7115c46d4209896613040bac29515e902961b4848704b90266307806701322da435486ad0c4618bc5848b0115e617d42fd85e50e2a2bbc0ba81ad014a14641b1802b001e015402b8053041210dc1fe890d0e461c94412851b15fa129445b451b994e115c40b83e309ae32e228cc5fb02ea2bdc04c86a916021ab45798aef01da183c5b48b0900ce0f0c57e84a506db05cc4a1891d13ee0eb21b1c0990d521ab42fd85f502ea06b421880a50e2a)))) (q (q (ReplayFast.packedGroup 6 0x2be40528af283cb079453c8af4852b079414a8af498b7322c57a4bd795ee2f5c57c4c5599222bd248ccafb15fa246457c4b7596ea2be2170caf715f60b8457c420b960e2bec57b820b15f122de45b8af689b72bf458584db15ed30ee57c8ce515ed236657a8b0511b22c2a4c1c98315f90d9e5838af906ce2bea4a5caf519522bea274cafb09d22bd22fdcafd12962bd2102caff040a2bc21a4c3490bf62bda29dcafd0a762bd21b1caf106c62bf25d6caf118762bda580cafd1616329c578494d975a2be2354cb010d522c122b0cb09160a253458541ad85ea15840b381ac98632be457d8b0718de2bda360caf915f61b0457b46638cc62c1a5d7cb0316162bec6418af495df2bbc5d78af681032bbc0408af0985f2bd462a8af289ff318c583401b8dfa13fc00d443396162bc42198af48fe72be45858b070fe62bda612caf115f62bdc5778c7d15e930365838afb1616303457b4c1995ee2bec5778c7b15e9301e5778afb18e62bd2602cafd184a2bba21ccb0108722c221d0cb0707422bba5e9caef185e2bd25e5caf916122c1c6038afc89c32bf42708b0a8fff2c2c3ff8b0697932f4c5784bab96122bf45858c0515ed2e265788b8916092e8e57781e517462bd2440c6fd0b1622045d54b7b97922c1a596caf116f62bba3fccb070ff22c2a3fecb070ffa2bea402cafb100a2c2a469cb2d160d1fd658187f5160d21ee43d8b0a90f321e458448d191a22c2a467c8d3161521d658488751615096e12d8af2835306a457948c5919e2c2a426c84d1615213e4278b0a90a32314585422d95e608b457a4835906a2c2241bc83716110a0e1418af4850f0a1c57a4285850a2bd21cdc39b15f520e64288b0a83b7076c57a426990722c2211bc269046d06960d28af0833b2bc40ce8af283432bc40d08af2833f2bcc0cf8af0834f069c57841a383462bc20ecc1d915e1074657881d115e907d60fa8af083a72bc40e98af488b32bdc22c8af0901b2c0c57d880d161521de5858877161113ce58584f315e913c658584f115f511865788afd08c22bda22ecaf108ba2bf222fcaf108be2bda0fdc1fb15e107de0fb8af083fb07f45784b2395fe2c8c58342c5858a2be215ccaf905722bda15fc2bf15ed0b0e1618af8857b0af457b42c185822be2186c30d15ed0c5618a8af6862f0c5c57b431386262bda15acaf7056a2be215bcaf9056e2bda18dc31b15ed0aee15d8af688b72bdc22d8afc88ab2bf422a8af6965f2bdc5978afc96f32bc45bc8aee8b6716cc58045578aae2bfa0ebc1d715e115662ac8b02810b2bfc0428aee81132bfc0448af0810f2bc40438af6845f08bc579423184622bd2115caf304562bd2145c28b15e9052657d814915dd053657d814d15dd057e581815f15f5056657d81591605051e577814715e9055657d815515e9056e57d815b15e9052e577814b15e90576581815d15e9055e57a81571605053e57a8afb029e2bba356cb050d5a2bca333caff0cce2bc2332caf10cca2c1242ac8a710a91556581855515fd054e5818afb02a62bba3fdcb030ff62c1a5d2cba51615200e5818b0710062bea0b0cb0315f6058457a415196062bbc0a88af490032c2c57d8801160d05ee0bd8aee87632bec57b83b115dd0f1657c8aef078a2c1a1ddcaf915fa0eec57b4b6b95f2321c57d43b395f62c1c1d98af687972c1c57b83cb15dd0ee657d8b0707722bba1e3cafd15de0f1c57b43bf95f22c1c1df8af68a23144457e47198e322c12101c20315e108061008af08cd32bfc3348b0483f307e4578456f8ade2bfa330caf10cc22bfa32fcb050cbe2bc232ecaff0cba2c12336c1e50dfa19b2335c6fd0ac219aa08acaf31602045457c417782ee2bba1afc35f15f103fe57c80ff15e503f657c80fd15dd096612c8af2820b2bcc0828aee81f72bcc07d8aee82032c040808af29043208458345e395fe2bbc2f18b028bbf2c1458185df15fd174e2e98b028ba3174458145d796022bfc2eb8b028bd72c0458285eb15fd17de5828aff0bee2bba5accb0518322c1a59acb3515dd17865838aff0bc22c0a411cb0718b62c021cfcb07073e2c1227bcb0709ee2c122f3cb051606179c57745f9960e17e457745e9960e2bbc2f48b029033208c58346038dfa059c2c585b51032180a464c8c91615232e4658b0a8e231c4458247178e2e2c1240fc81f160d1c4e3898b04918f231c58548cd919a2c2a470cb0b160a238458448e395fa2c2c4718b0891bf2c1c58588df161123b65838b0911da2bf2473cb071616239c57e48e5960e2c2c4728b0491d72c1c58288eb161123be57e8b0911de2c12478cafd160a23c458348e995fa2c144748b0a90a7229c42948fb9102206427f86fd11f50b361a482cc82430d2411c81670b16048208cc2390b16059c08c481195f62d64577411d84720d242c581670239203e2da8819114e203a2adc5610b6a156a2afc5b50abd0dbe1b788190b6a204240ac36f0b6a229c40c881490132c2c4048afa858f0bd41a482c6873b0e7457d487d9102229c43e4b0d8b6a2c3240bc36f0b6a229c40b481386de16d44538819102521fe453887e91bb23745854235847208d2119c269047208ca130c26115e5097612e8af284bf097c579426384c62bca1a0c34115f50d161a4834486770cec57c4b6998622be21c9c39315f50e461c88afa867b) (ReplayFast.packedGroup 6 0x1b443838a6f13fa26fc4fd8947190e130c3f4813519ce14241c1838502de10dc1a582cf056a0c52643c2e519c233cc03388a302e616bc35d80eb19d529ae39385ab190e237a512c92115d9251668080ef14d5234615a8ceb06ca03141a348c5928a0d6c53689b28ff331ac06182608feb08ac13042078cce081a2d5ca250fea023c1ee8c0d10162e945f687f91a0e20dc15e8745113a16ac31588d1118a17fc308856f0ae215b4670865b19b701841794a258fea341c3fa85f116b2023c34286b311ee3424076863900f6113c66d893f12862b5c54f8a2512ce07cc3b3818910160e7c2f88bed0e5620dc15e87451806147c2d04d098d561abc22f8b5910162fb441b82bd0e8a0c7429fc02d0a7d341e452883702f91ff658287188feb1ff43fa839f0fd2130c1ef8d07056a33ac1b2880b018a1e741a34d07811e0e7c09a85f101de341c4a1893d153e2b8c4fb89b70a12142c1c284a1089e0b3c359819f19c231ac13080c31759341e1cf8d05826a05ba3feccff1a0a1ff44054d0587be33e43944cff91a6202a65ccbc102dd315e54989c719fd29ae54f894302e5047e15a811e9483130c68080ef153e250c0b78173024e2dc44848a93138e290462b89f914da29ac38387090d9a1b1c349860c8feb32e41ef880b04721fd467c4d038d721842680c9f714d21c1c38486cd0d8e1a4c3068a4314c2272467fcc5719eb12e425f83da98af315c2854cb98da233d465c8cfd92862a7c67dca690e0d32e604783df101617b465c80ef02de04d43ae88d319f320dc62e4cb987be0ad46758365197203143ce83470b6133d6368808f0e0e29bc4fe894719ea0ad467580d702de05cc09a80670b620c7267ac08f0da21c1c5318ae315c229bc4fe85ff07ca023c4fd894716621aec45288a1106e218c67a88c119ef1f2c4054cf589862bd2598c4a10a1203ac25c84bf02de05cc1ed812f025201d45984cf38802101418a49798966130c262814f06c106a6342870282f303ec082800e823f2da41b2408f89ee17cc0bc81a90d361c2453789fd13f6023c46f881f19c233cc08f8437063a0ad415d84a1001e1424261881112f1023e0bc808f19c132ce3f48cb2811f023c08f83dd181a33d4179408f823e023c67b8cf9001d023e679843709ee06a42f9869b0e1229bc4fe89fb09421424261808e99f305e4679843705760c7267bc0fd19d533d63ac880a823f33cc16784f7035217cc34d870914de27f44fd89bf0bd20024006805d05c6018408f87e909860dfc284831f09420ad41b2411f82f2047c0c04c7b8982142208fc44f035217cc1ef811f165a0ad42038c7b06c933ce27b81a90be61a6c3848a6f13fa27ec1ef850b0a1a1284675810701fa05dc00782e300c208d410441a98bf213dc0bc85f30bd206a407d8105001e3384171806115f6113c67388df10162fb441b82bd0e8a229435c853e99cf1b442618be295f7117c29ec19f16c906a62fc81790be606a41ff8afa835306041ef825d019208dc67083dd183206045e9814b057606a401c82f318d61c8c35c853c97c72f8c383496592420e120becbed101505e627b85e900ce2bbc5bc817d02f2339c4b2496b8c5231aa4b2c44f12d612cc28589f513f22af4536896514d607cc38481830d0a31aa4b5c44f12d627f453787070d861b4c677c22b053525ae4fd896b0a1607cc0c1825d019e08ac33184c11901339e0be8ce7094233ae15a8b0e99cf13dc2f9869b16f233962278ce38e122e665cc850c94ef113c53b4ce1862e0ff418d4cc387fe100c18a4cb9856a2a245878cb5818a0d92654c2b506392a262c5831c94eb1c845448aaf14e9329e42188c2993f237c648c80110152bfe2d3852115fd28a654f8a289917271c5ad45b187be10041fe8365161e031463d83dd16d231f46418317004e162c007805900a6321c44e88a311d6322c3a2862b0a7e16c2645c75d0e521d7c2d788550ca217fc2c385d4990f0f7c43f4c8385ca0b8c394800f00661d1263ec10715de003c171831698f7237c44e8875068e3032639c771106531be42188ba98c7035c0c04c5d90fe22725fdc4b9097e131466149c39592270c1ed4b0b85760b8c0074af393f22e5c3834a7797ce141a4bccb0b07ba0f7c2f985e90bf20c7418d82bd05ca1ca41a18c81096613e45fd869b01ee12841a187810da20f943838a6514de298c56b89fd15c625e451289fb15c2141c129844f087a2bcc603820f018e19ac3d2861310c629dc45f4bfb81f63062585c18315f6019c5bc844f03e6259455e8a670bd22c26368870695f7100c18e408f95f6202c2fc85f307be1d744698b09057a1d14047853f0c5621fc44f4b098eba2c0e15e831c94ef211442180f715fe1f0c3908cbf14ee086c64f4aff8b4e16942918c0295f720dc57ac75d10152bce107864d16c92bc646f8c0c914f101c31a81b08dfb035c07780eb0d76098a2dac9610a3a135c5974537960614dc57d4267914e16d437e826715e9081e57f8af315e2081c5844b0799e62bca57eccef15f92c165788ceb16092be657e8b0b161233845784af795e62bc465c8af685eb0bd465a490d85ea243204ccb0715f202645824bd1960e338c582475d960e2f4457d458b95fe339c57b443195e62bf43ae8af484732c0c5fd8b0682cf08e40b3858b08612fb65858bed160d29e662e8af0814b)) (q (ReplayFast.packedGroup 6 0x1a6417586850e861c943d185b3161e00dc643474397fa1a6417586851aae2c9c2d98743161d355e42a8bfd0d3a1a641758685161e355c6a885890b65355e5878d51006e0d1c2a184870c66097a593c0d30b1126ee3a1854290ab1a642f647fb953e26ea2acc4c30da22bcc28442eb93061a141b283690062035c5fe82eb05ea229446f8d27098614642f042eb86d22ff406b836513061a1415a82b91ab2130c3fd88a31aae349c41185e10d3603fc69a82eb05ce278c65b8437089e2eb418d42eb8d3634d407f80d71a4e130c5fe83e308d221e44a187290b0e048c09882eb0ab21d7c2ea86f110a91fee1b48365056a1fec1f1898317fa0ae46ac84c301ae349c5934d5991be05f2593c2b9056a20fc58c862701ae208c2f0869b01fe34d417389e318a632da4f1c06700f6116418d47fb86ca0ae41b48bfd01ae260c34284690ff6237c58c84c31a4e250c09888230d362706116826092872ff406b816f12862a7c4fb8a690a12142c1f3843d07b627044e48ac514c2278c52184b1164e1b343834d578472349e09a86d11a0333f40b747fb93061a14450886310f221dc394880b0ff604d4368816f1966250c54f8ae893071a1468088ed114a260c1b2836900620bd469383650d0a23b4452836900620bd46aacb2f1aa723b428e49838d0a340447688a1114a260c69d800b018a0bd45874d018d0a1a6434e8bfd06d22c3c4c18b711aa20d1c39287a30b6600dc6804d518016034c06785b304be17b43a186330a85349e4c1868506d22ff447688a1090a25825fec6990d3a04524c1c983103e260c3ce8d270d321a7408a868517fa12044b04d278d0a23b445288a11a76002c06280d31aa22c3c34d82b91a4d260e6a98d550d0a1a6434e8d13022a2c3c15a89829aab354c34c869d022a0da26a9c8ed1015354669d80cf01fe098a6a7cb6905c60ccc1c88b2f062a0ad415c83e316621ca26a6c5c71a9716342b54d49880a1d041664d4789ae13741f14d45965e14526a1c58b062d350627283609a7f2c6412f4d3d81960da269dc7a109120d1a69ccb6906d134de69b82b71a5e003a69bcb0f1a6b03fc087800e9a630b8c6984d3386660d7c59783129a632cbc18d4d2f81fe345a689c10f1a2534b61ce839b0eba0ae45b6831715ab014c56a4d2b86921d0418a4d2991a61e841ce4d278b6617b4692c6310a85348e06b83689a432cbc26e85149a3f08345b2862903653476171875d0e5230ec029805f063633d6214875e9877332461d8cf506be0c5268dc4dd0a2534660818d17866a0da268ac1131a270adc5874d07965e0c5217ac74105e93406165840318d5334666881cc99eb2c3c1b482b5056e0ae41998b69066a0f8c007872918220c6c46d8059085d32c6589875c910b22ec442886097fb311c1a3498385722ff44c18cb10bd9330e17382e9001e0cf43944cb1988e0d1c3d185b3190f150c62bc63318d5311e067826293070f844c14bfd965e2dc6243826296bb0c6c18a802b11b52d6e0da853c91b70e7446d836085c30da45878333066a2da415b82b505722cbc1f1800f0e5213746088b3105c20c6a598c7550636015421a4a6b82661732520c5d9138f1ee440e451980fa14621d2c4f5074926b615a845f0631262e6238b5a928f1f645ae48ab90c222ac44b494590ce2262484c4c30a1116c65578bfc8b572b5c4d642d586460b52047c1d50531015e2d5881f00ae023c2d88909056a019c2f6831d00f6117a484c5b100ce015c04785ab11d6237c1f285ed1046338403d86d108be1c1c18e8a6f14c6101420182bb13fa2b8c4fd898b128e2b8459886bb1146218c65982e3001e04043fa825f098a04cc108827e91a3044400745b180ae023c2d588eb11be0f942d888230da21c1c5e28a6f025e04a44fe89fb128e05cc073800718ae24222d8c057011e16ac47588df19d6035c41181730da233f202bc08f0b5623ac46f805700ce234415a831d086e117c2d8807b19ce1782468c08f0b5623ac46f805700ce0f940778d01153e250c0b7803d11a20c7421b845f00f601c42f086d102521c1c0038a6f121227f454989fb138e33d428548d191a2015c04785ab11d603bc1f288df00ce340454f894302de00f40918ce107ba0f7c15e82bb0e5225142ff8a4105c6003c054834316e2320448084f9159224dc0a2494591a20af439482bb0806048c2d58ce1011e23ac46f85e10da204d4099870705c629bc00789fd068627ec64084b30a12142c250844f0fea1ae4308866115ed015e2d5808f11d6237c1f2894500ae023c2d588df056a29ac18e40578b56237c475808f07ca251415a8c8719d60d9402b8027018a003a643c2b5011e16ac46f8cc319e62f5c535cb15086e32c42d848d1811e16ac47588df14d6321c46882e519c233cc03388a31a0e1a1425984c506c2048c0b086d1189d23466438a6b0e4e2342685c06719ae23fa468c5ab11be130c04788eb07ca341c1678d0b11a203bc52085e11a1a344609a8d0f93fa251c0b74d0d95da29bc51c85e10da21fa409a87050b9e230c3498687008632f2685c5ab11be130c04788eb07ca23440778a4102e6178449e87e9026a2b8c4db838491a30f7c4684d078b56023c4758cc319c233cc03388a30d0a341c4fe8d0994de1c22683c9fb128e142c0b9843701de2f5a643ca6b011e16ac47588df1046) (q (ReplayFast.packedGroup 6 0x290e5308a429497298452f4a1f94c2287a507ca61141d28165308a04925b2984496495d94c22572524ca93151528365498a0c931f2a4c4c7492b952624aa4d2ca93134926665498998923f2abc48f49d1955e27421edcaaf07b52416557890494172abc5054a01955e280251ecac91479273e56489ce800f2b2400349fd95922b1a4f0cac513c12656562899488ff27f423f442193fa108205fc9fd017d26064fe89808d0729b4341464594da1912515ca6d145528de5368a3692ff29b44bf4a45953e2912012ca9f0049277655e89dc93a72af44e94925957a2492028cabd00a1240655e89008f2f2b5c3cb49df95ae277a310cad70c41273656b89cc87f72b5c1fd491795ae245a51fcae3147d275e57189d692372b8c48d479795021e5a523ca850f2d29165418796947f29fc3cb472194f61c8251eca730e41278653887208d07295c34149df94aa1a0a322ca510c892776527864493af29343224621948e18824eaca4b0c41274e52486208c1b291430649d1947e18324e7ca3d0c1911fe4f0847e939b277423f49c593be11fa210c9d7084124c64ea8420925f274c210492593a2108248dc9cf08410fee4e683fa87b727141ed40bf926202fa48bc92f017d01464928050804b246c0124901922e0092003c901000d35561df83df00ae35526e6c2f3062530ee6088c3a9b8b37342734d1d801a34726a8c7bf1b892eae4718baa96a7004c5a943498e460d22696c0c51aa132961d98d2c99371b5c65247f386021fca598c06d19350ba61748b30999b1fa46664a4194820e7a63ec3b118f92d5e5ab814e9acb02dc6b24d81874e36024f1c07d13c537f60778c62823f0e9c08f4d2b99e634aa690c3e11a4137ee5b58d2e995704c46554b2d889e2cb25aac4c716a937e64718b009bef238c26d45b5875e16d26fac3bb09b537ce1dd85fa975f05845d74919875224621b3cb6b06cd20961d5882499b3007c66c4df189c632026f7c22d011f1bcc0474ded82b6003a468c10111a137ae0d086109bd3074c21a4de78916098a6f2c0eb0d3a36da6f1c6b70c2137866358263033a08ac0074ddf833e31aa6eec157001d376e63f81f28aa700142a94dd9905a21826e6c4b309c209fc0cf8dcc9baf2f0c4db489f90ee227a667c7f7199e07c26b3c4951acd375619089c89ba70d8406583449ba306ec36782809b9f0b3418b4dcd842209826e5c4610a3937262ba85a49b8f0844129497784a609fc60a89769b8b148c37d883b0b4d2b865718ae09b87061412b4dc18da61c1a6dfc6e90c2136f612e86b9036136ee0f881f3037206dc0c3818519251ad62d286b50b4d2b8657088c29b730a8401c4d618daa35826dbcd6302e50d26172831506360d2415d88da946b04cc3698bc4937f04cc3698dac92b32abc4ac45db8fd229bc5348a6313fa2a7c57189bf146a2b841c285cf0bb6230a6dacc4d19a936ce5948cf09b6305cc5e1cbc319e136be04382e3063536b634c8dab8e0a36a65e1816e9b4f0c9443287df118228941c14c8d8e4215446468a7294fb154416e8a0f14c2266a3bfc74b0e421dfc5388ac514f9369634c87089b4713941ce4a039526280a6d0c0c3046d3596099812b1aca16026cfc07902e5367642d88be8bb7151c42085da9b3720ac04f4d99820e003a521ca430c19365e416889a9b2b138428a4d93836e2d826c8c5a50af615e463c4d8f90c623026c6c51d06c613644b046618cc218426c5c8550a25362619983689b0f067412e4d7d8a3a35f41b14d23878614744b0836309ae12040988d2302dd3616230831a9b071b345af48fd83e21fdc0f981b9036e001c47e8901158a2b244a48aad10962184416882b033522de03c88b69b032cbc17289189aff16942d385790af6148c2928c789afb135c4b04d7b89c614526bccb2b127d25ce114833112e629844d34d77945a26d64fe89b49aeb0d5c6b9c5ab127d0b5616a83829ae31bac3084d6f899e23026b6c61d0042066a6b5c67f0cee09ea6b4c4971acf0c841ab4a9d85462a724e4c9c907b535964888a209ac72f0c3844d6181de31344db4d5f989a34326aec1350da2356e626816c9aaf067c6164d0d81de05ca663c1351789321e1318261005e06c25efccc70b9d2d9e5628bde964f019c5b3428d958a0a324fdc4ef14dd26de098816e93070c942c042d5870a0c9416a4943985a06cc014c20d005230b242ac4d909be0f8a3a1c6d509a604c413f451984c6098401788a685d71a144c1874310aa14644a189b709862c9c175831f0efa34340338c87026233c453789fd137e27ec1be850b059e10dc18d4d0d90aa1a143a18519128626dc59382eb1246321e1318c6b04562c6469d88a2964f2c3c3be82b8933f2af44cf49438a321d0c175831f13061a1434d8823128626de46f8d59161e229415c82c505e9250e09a84c30fd20e0c2ac89b704962b8c49e816e8a3321543a182eb13061a1406b80c51a76228446f84c31a4e146402b89430d36208a4a1c4c306be035c69a8b27062e01844a18c4785ce0f8a4a1c4c308d212042438943024604c40ba4b2780ce335c04348558e860bac342885501ae031469d88a111be349c2f0485590aa1a6c2f648558e860bac34288551142311c69d48558e860bac18f898311be130c2f085ed026a1fa41c18c1f137e27f468647438d32208c42a8bfd0d3a) (ReplayFast.packedGroup 6 0x28d44114cfd8306097a571cae30be6208c17381330da611843838a6f191e28d4033831b1822144c25984d716b70a045ad83e295c717cc41182e71bae396403e8a3486db138c36888e712c10b9e3be8117104617cc173836c8e6f118428942e78be6208c08b82e701ce036c72f813519fa019c03d806d1b1a1184473831b0da21fa4167870714ca29bc5348a63170e248463b8b8b07020c941a58ae285cf0b9c1b6c5b511ce1b443838a6f14a6396c230807b1cd90b9e09a8cfd02de01ec5e08d8d14d22c2447341178be6035c08b82e709421cdc03e836c8e6f17cc41180d7022e0b9c25085af1cae01b403a8cd314ca29bc2d58bb90b821434284816f088a10f40948bd9166e32744c8847306a20d5c39b82b099a71c1c38486d10d3a334a72bc5f31046035c08b82e7094216bc0b98de5178229a43838e538da2334e46f8e8c8b5f04d40b78bc113ee29a428685090e0e1c24222843d096a1b2c6248a9e85cf17cc41180d7022e34042d788d100760b9c03d844f0efa36dc0b98e5312822f045c78a6903e607c43838619082e19bc3658cd29a031b4c0998d0085cf0744173815b1af601f42268173196e2f042598a69053a1b0c3834d7b82b6074404382e315f6019462d8b7b053a193c13342e783a21df409a8d27010e2bec0b78bc113ee29a438386c31cae128c46f88a110ee0f8c22c82e70635045e06b88230be6045c03d8d7b1d023a2c4768e91026605ac5e08a6919e213944b04e918efa17cc41180d7022e3a04747ce8b1cbd3a363688c0c9d1701ec256869d0e1229945378a6916562e1c2e08c851c46094c078816b0ece04bc0948911140e14bc2a4860d0d02225c44c88290f5e1c82740cd7b0be6045c03d80d7104623443be8e81026605ac5e08a691b813a062718e4f1cc3207c2da4e518d8a1c026bdc5f3022e01ec411877d19fb331c72c4117904617cc67e811700fa35ec6f28a351cf535ee4688a35155f138c0e88e80822f33f406b88230be6118408b86d31af62abc53785c119a92abe3808cf10d3a2aba6bdc4611b5e234208bc46119fa17cc7288d7b09c6207c08b80c1018a320208bcbad022d33f63be88230be6035c73086d319fa26da730c461104617cc09a80d71cf639dc6d48e609d1312cc2894e8783aa1bc414e4e8583a2003a741c6f10c213a060ad8175045a39fe1b185129cfb039c0b94e7b91da363273cc8e71b1939de47384e70a2939d60da817497fb0ae418a411388c2035c08a8113020639845fe81d114ca2d941068b2b030618a412781b30cd6084415a86470626017414b4e739cda144a738c82d1cdf21a44328c889cdb10dc59781f3045a39ae0c1825c822f045c018831c9cd31ebc59e4e6788ea08a2732c6950d121832728c46111a207440438b65041a29c43148e510c8e19aa731c6290cd5398638487070d3a1b0c36888d102ba3946230808703a239445b24e5f91da17ea72ec7090e0e1a5434486cd0c192b8e4828a1d0da21fa42e6857f15c61f044a24e5b89c6144a72cc8e709b5395e0e885090a1a12cc21b8a71053939565dc85c11c7205bc0938b369ca7035c0b98541196e2f042508437089e29a446881d1010e1c1c5388b650d86394612c82969c9f0b8c0ad83609c9b102c7244e4b8a12143425c84bf088a3272724c22d07c5331e3688cc69c8f0a7424182969c8b036c59b4e438f3e390658c88a29c7f2e5c71ec6850e1138ee64e898f056135d609380db064635d40b74e398a12143420684b5088a272271bc007132d38d60cf83e29c6715245f04dd799e2298c5c58a6f191e1b54098892309a61d0c6eb806700f601f403680750502084407580db08c2241400381b512de255c1068b65034219ac31c81cd07b2211c11388bf10ce1bf2718c12501b605ba717ccf1098a2eea716c9b113ed38264608e0911852e6e5cd850c9c57138c4b04e299332256a078c0f11b85389e18e82b717a5389624383449c47062434b8256928b1a244a24e218fc6329a70fc8691181382665f87931c1138764af8ad09c37089c2a88a0d12e1386609c8e17842609fa70ac95f15691a4634889449c27290c708c7671679383e0c2807703e5383619180df06ad382e41586a3113538263c283569c0f11240c381f29c0b2f6434a8689142d373e6708dce9c07130428d4e018946128435d4dff8f1622626cac7671251353e2508c7a9a431eec40e4d1d91d2136a63ec2b51b2931be50f89a69877135c5ba4ae3966e288459e886718dd28864888a210afd153e48f854f12092b5e1b08a4f07352b2602e805b086900b6029802c958f0e6c6408759101d2b163ea87d116792af643b88a0955f238c2728514953f1a5c345860c952701e46d8415f82be0b8c1b04a8f8e0629bc6478a8b84fe0a041098215150b06e46494a838fe2247c547476d8daa1c123b1c76d0ec624a2540c7ab14ff1f4440e4a7b8d9e285a539c17302e2036c073812b17b108be6358263033e08bc1f1402d805a003a048c091001d040e0818113001d26ee01b89ba94e3017418d46618cce1982536c1a70c2129860758db694bf33ac3604a5799020bbe19982ed965e144a160c2ef05da003c16083e294ab0e9c61d4a51877e3472527c3a91a9d293607e8c7c93df0ebc69049db93de276a49dc9ef1275254e4f78952932727bc4c949a993de26a24afc9ef12bd))))) (q (q (q (ReplayFast.packedGroup 6 0xa941518c928f8320a43e0889a9d3329943814e9792222a7c3844e958d2a1c0a615cc2b0e053a4e25a85089d23048c0998c5b19013a3e5cc87069d1b316c3604e8b897e142a740c0e5166d39de1b4831f070539b64688de09cd312e44e44e4181d612842ae4dd58d762292607ccd1148637546074c8b98b6055464041178972045a630c72b0eb906ae5d6800f033a083a08bc4431391044e3be81130be6045c41181ab00f6322c2f98c6101ae3402593cb2704ad334e1af8316964f141c1408437164d322e68c89e318c20b8c0ad8e408357322c0898117104617cc6698a6f0b8206ac6304e4b96ea0f8a720cbad062e26b41af8e2998b60e6a645c77d022e04540898c6098fb001c59b8957139207344348845117d31861b48b0f13c62da419982b5057224ca4f1cd151a32003a089c1130be6045c41182eb026a3184384807d00da01d45378bb90b8205bc4f18d2d18fa036459b8bd9191638e263ec0d718f934b621e84bb0a1531f635d8369161e34b46358d3b057239024f1c8230be604d4089811705d61c2453785c102de323c5dc8c6100ea01b463e80f913c602b43698caa98fb129406c8b371c71278e41185f3026a045c175870914de17040b78c6100da01d407c80b10152035c5348c7700fa3454587800f056a3a0403d81d10d861b44173829d0532017411689e307c50b9e27684f307c5044e2f982e700f601f42308067022e31f4714811301ae34c668a8d1906d2003c1998d309c5323b468a89ef0a2a346400784d705c60f8c6a9c2b50625044e2f988231a02044a63ec5f305ce01ec03e8c7d08c2354a63ec5f3022e0bac173807b00fa118403a806710461c245378a6914c6248464785c118ee2e2c08986d31c52392c63e4e53905a2ffa63ec8e718fa0c72725ce4b04261d0a714c4610be604546918e290a2633ac47388431ca5044e2f982e700f601f403381171b1a239c0898ceb08c2362a173c5f3104628d41734e6199d6395e6978b0f1a260da415c800f16d20ccc499ca5107c503e649980f89ca712cc27087e91185393667b85ce9c9704cc36987e90e86134c10b8a6b0b9e23042a68865144138a623081331a460da428988e7063e12cc3f4828111860e1c0258845083e0b746bdce2903990b7e71b82de99f7264c5034c99801e2eb415b831c86db239c405417d857205f2173c117104617cc17380d718c2138c1b68bc502461df47308a5e98c30bac09a8bc685cf36dc0b982eb17820db467d4117904617cc17381170da6340451a870701b6039c0368a6f17b22ee4132849b091e3274621c43d0a5f12f428542658a1a1424222843d096e327208bc5f305ce208c08b807b089e09945388ae302e605c406d80e7025e2f64297870714de2ee4529850b0a1a07c420b8b7b8936123c64e4a71889e04d45df8bc5178e05c424d848f0d961b144a08bc1171e27dc0f9850b0c3212ec4e54265889e01ec2518e4d0a1a036c07389f9172e1c1c64c8708822f17cc1738117104629c41328ae31af601f403680751ca61c1c5378bb916f605bc0758c6096f7015c2f9812302522f6463084a10a1a392c222843d16f632746088c4298c31aec6304d7b8be6208c538826515c6045c0b980eb0d761df4630cd7b1bc12b8e5e08a690e0e14be36888df0efa3a32132ca710be60b9c08b88230946099403e806d00ea14bc06d816917b22b8c3848a6514de2e1c5dc85090a1a111421e8c6119392b8e488868915c63994365870714d231dc736452f9cae1c1c29787089caf128c5328a6f0b562ee42e085090a1a05bc222843d02522f6459b8c9d132211cc1ab83510f820ac2297c69d1af61a143658e65122202a472b42658946393406d80e704ca1c1c5e28a6514de29a40978b87177232144888b370a1214343b38a07088a10f44e484770a5e225c44c88291cd114be34a8ae30a5d099636186d10d961b1427a8c99178e048c097829d12220754132860c99331b14365869515c6399450b8911140604bc2978c9902e139362518db702e615043448695127e2f042d589f714d21d9c2868707088a10f43658e651486312423983570f8239a2538c5f305ce045c41185af1caa1aec745807d00da01d402b8e7701b62cdc538870714de2ee471c849b091e098c72689c894e31b0c3688a709cef16bc09a8d2702de2f0453487070d8629c6131822b045a29c272ac4a31d1e01b403a8e770e1229bc5dc8e551c8a38e273bc4a31cee036c4888b371cca38e43658af29cef1a24251813502de39545e08a6f13ee1c1c3658e769d1f04d45e28bc702e219bc3658bc113ee39da2d7c0eb094216ba745c135178e2f1433786cb02e22f044fb8e770d0a1b0c6638263045608b43be8a7180ae2eb41f184f308b2074c14e8a7102c939de2518695148638e2736c5cf0b921e345104625841e2d9432681e285cf18942f9882305ce03ac6804e5b8e463562312c77d0be6208c17380eb1d1e396c27185f305ce03ac08b88231cf612b434e8b2514ca29a45958c7704ae094c0c182111cda019c03e84611cee2d9410786d103aa19ac311862511ea16cc14d857502463a062b385c89cdb0b9c73d8de50be5396e3be85f310460b9c075813502de2f045348b251cbd395e0078e05833a31aa571c5490a9a3812173c8230be60b9c369813315c6375e03e8bc495c717cc571807b05ce) (ReplayFast.packedGroup 6 0x15ca3cec14f0536079414a894b001201541cd879d0ba6203c3918dce97af033c71242ef8ef23d7c1d484e305de2f5c1d484e3073637c460882e505c6003c7b287290f32047c62a4f6585720d925ebc3a9056e0d9427182b71eca009c7b38c111ec600bc1998b69071e0f8c394883717ad3d9e1d48d3307353d961d48b0e9ebf056c0aa800f0ef23d7a7b1c2e507520c5a7b0c067062d3d7e15b83a9161e0d94013838d1a653d76477896097af3a345978bd69eb71df4230415d9d0607547348b65001e096c0ae82969e2b3cec07684911e2a05ca7accf3b01de34342478f1582de01d478a8c9c9eaf0a647a681f71a913d5603d8db69e371b1c3668a428c47188c3354f1985720d94783c38f062d3bee01881189dcb075479a4ed98942338a6f6c1551bd939a60ab80909c37113c5f44ddd8fd204d436884d30e0a29bc5348a63191e31dc5c58c5904fe29ac2e78e1f1186190402685770af6210c70d4a2581823bfc004811a920733045128aed00e6240a6ebc82b1485352669a825c924b10fc1688847124917c60728dc281bf037c1098252822304442f84ccb92ba073a5bdc7af1ad20d5c1918f1a94e30b741138c1d1335277e02d800e90472cdc25f8e688c63196414f45f382ba37722f6c6db13bd16be30f83f91881044e0108bda822317b408981111dc90f3e362868b0e0104462f681131e323c1c2f98dd711be35242f688230222044c2d78efb079e2dec318807b14e12dee3698d01146a1c1c07380db00da29bc59b8bd9177238e46968b7a95c7126c64e46318d763b641318ae30456332c35d85890b663d54394884d0c2218c46ea4f558e7e37527a9c8390c212b8e64a8263050a0b9c115845f175a14f22d7cf070be6208c2d780eb15c539566ef84e11e1917ce2f985ed0226208c7838f190bda044c7578e5507653b663798ed88433310410c8bda9ea32f9c1d64f4f896a27227a6c1d105313d2e3f389289e931a743814e9781b23a5a747c44f1d1d3d1e6968c489e8b08146224f2d95ee0b9c14c4eb592223ad2782cb6f0ca223526ebc1131bae3c141d94ef981ce2cda74ac14105a60e126ebc1131bae0f2c1e283cd10463be474a84c30da2146c4f88b8b1966218c45086d1089a2e6a74ac44d09861fa436884a30a0a27e45cb844d0ee63a546284dd7904604d436881130bda375c6938f2d0ab21df46738bc501620f9c1df843d00ea01b459b8f43891e27226ebc5ed104604d436881131bae0f227a0c3630a2d3cfe6f3887e9e7b305c531870698ab31541f14f3b80da3ce60968170812308ac14b4085810a024279bca1f16793cd60ce8c4493bf219c10b89de9e6712840758bcc9e63003c11582629e5f2f4c0e882969e5b1fa436884c31a4e04d42e68a3912422ee41c185090a360d2c1df4f2b83ba0a72794c86910ce272a793c867117d3c960338bc49c3f132470f4f23842a131c13f4f2190ca2252088c1110be13c7e03a8b369e3b113c2ae4f1b966e2b3c59e88731052225278cc77d077d1a8e66088c11186329c3518869108e1c8412b819318913c5e0968f15824e2f62789c1dd00c9311e34288a0822317cc08880d7188e2b8e08983b3104617b403e8ae302e535264108112988f044c08883b716d60ecc757882282233be40898f070bda3c5408a811111a20f3c4118f131e2e1aec06b813502de2f0453489f712822aec6968d010e0e1b0c36586c51e32126c24788a5114231244138d4910ee2ad430686130c220774623884b90c21d9c4254c47886e113c0438afb188e0c6278cc5090a1a12cc21b844f010e074414c825916c93c5e2f68f0710463c5472a81149e273c1c06b8823026a05bc5e089f7127a2e2c78a81151df21fa47894f159e0e044c4118f050b5e0efa789c4c30da2242446084a31c02218c4504f11850206dc5454f0f8efa0f22786c517157a0d8a785cdc50a2d3c2674182969e0f044c1e48f058efa17b2781c6f30c21078e6228bc903c53c060ba82590cc2311277fc0c102c93bf643287dd11813abe2518eae9df71df41d94ef99032044a77bcb370ed22cf277ac549108a173c4618ef3946e2baa76dcedb13913bc666087e58fca2cf2777c1b504f13bb60e88c449dd7099c323829c9dd301d45ec4ee7931a0ac2772c77d07953b8e5e08a6916493b8657d82e68f5f0c943d7835693f727ec3834edf9056188276ec07d1b6d3b6e1918b368227044c2f84ed98c2206846354ed7975a0b8c15c83169dab04c45e64ed3997227da768c07b0ab93b3e679883c9d9b19ec1294ecb8e9a0b7273bc7e91ced3b26432878911313b1e0d08c45050e097a762cbb90a093b0e48881bd18913b0609984c5179b2f340b74ebf801e2eb415f831c884b111421e885d1cde22f2179c317063a10941794ebd91fe0c6a75dc8670cea226275cc90503860f6a75bc865118138de71b82dc9d5f0eb44fb89f917822e5c75787070d963ad673287089d5f3acc757806b00e62442759c0db1d6304a40b74eaf82e605c406d80e7025e244252ec6e713a229725cdc6851c022e6a089c1130bd93ab63428c4e9d57320402e839c9d53112c03c855c89070a5c14e84830469361647f8d849d4f134c4614ea592523a8c0e38c9c9d4724a404f8c9d108e22fa512c2d5144a3302750cc9d105a225a74fc98915d53a764168c889d372d9c4a481988547)) (q (ReplayFast.packedGroup 6 0x2e2c1bc84b30a1e0fec22388c110d221942fc87710efa330439086130a42312476f8183031e2de45b2820f0c9a19aa223c44713a622a40888fd1160223b434c86ff14ca2e1c42c83cd0222224c3e2810b0bf217a43be87e91cc1111e1fd8379096604447e889d3160223b434c86ff14ce2aec5318b8b1f9a230c45f878b10d2176c3908c491bb20fec4e98b0111da3f4408886990dfe298c5c58379096622fc4348fcd11861e2c2ed87211892143c5328b87088e11241f68b790f8a17a43f48fba8bb71dc42fc43fb96020de428784b302220f347e889d311da1a6437f8a671576298c5c58a6f14a62e5c7e6840b07aa0f6442388c307f617e42f487e909ae0f8c0cf847f087e2de46d7862488ff2e2c45f88c30f1621843b8882b1d463a947d543fb888206e449881f1059e019c17c831a86f304447e889d3160223b434c83cd0dfe298c5c58a6f191e144c21b8e7107f606e442384d108420a0446182cf02460de43e5836087f739c41e681111fa23f344e98b0111da1a6437f8a65170e144c21b8a671576298c5c58a6f0bb61bec72687c50f5a3f2c0858b0f06d20a8418f847f10d2219c4418c4910c20fec0c78cbe88ff225c4168c49099611fc45f82211959176e1e681111fa2274c58088ed0d321bfc2898fd302162c3c1b485f90bd2207c3be8b2f1cc20ae419d84d30286176c3944a4590ca1eb45224fd79f961c844328a458af21f745224fd382223f447e689d3160223b434c86ff14ca298c5a28497095231247e94fd58fbe33027e9c1110f8a17e42f487710e4215e443287dd147e0d2c2d24e71879a144c7ad85f89c9b1bec44c8e7111352c061e689610966274c1e6851d08462fb472683e308d2135c58087e90bd12c061e681111602274c7e88fcd0e0629bc5348a63191e31dc5c588c110ce21942fc85e90ee2050c390827f0b9a25d42bd82269c9b274c1e6851d17da108c259811116023f447e683df07ca116c27e870314c62e2c3b9880b0f96200c61088c119ff211c7374bed88460f345f683df080213f467f8c5c97db0f341f184d7090a2274450862d107e1c94391880b102e17a2580c6850d32228428e88a512c21214200842306c6119c59749d391ce0f3440583cd11ce2c045f6872b0bd220040a187cb079a239c2fc8fd11f9a04443838a6f14d2299c5298c771c9a173465d857b0af21a4c29087211222063403b89d310be07ca7e8c6d30bd13f3e34d87029f9b1d9c2fc48cf90ee2cbc28a88cf10153f2e3df87ad0e41393663b8e4c892b12541294fb384a63ecc12b4e4d8a9a04fc7264fc9824a03740b54fc7826205c27e1c0ed0d4a3f0a7e2c8810c453f0e51782529f83132c4e440e18786239c58040b396ce32744a48bd90af603842d085210aca06642e480b304a93efe3f48e1f193a2f6409d857b0b993ef636885e89f770ed40858181180e20440a6819d16ca189421685129a3f0f742168d1e9f7315d406a43ed87da0f9c44d4fb78a2e377c2704fb589ce145a7d9c3eb145d3ec61e6851c9f5f0ed46be4fad8d3e2cca7d5c54913af21144eb4f8d83a607447c64fa9801e08cc0e84fa783aa1842716ce2d06b53e965158aa09f471314261814e9f430eac6034d9981fa36627cfc1d10506003c08381809f3b2cac5a282570b4214840cc4e85829e301c0ba80fd020e3a125ddc6d117761c12797c179020a3cba76dc3211db53e6e23c80b919253e6608582629f2f13040a1827e9aef35dc1aa4f95913226c456d486f8f0a21ba7c9c6cf0e0d3e46284897f13f12ca659487049f1f1b543698ba49f1b0f8c00784690152324a7c5c66f0c2a1832795c6f31e5531be3ca858118de0cc27c4c111024a04cc09585e1166e03a403a81729f0f237c55e4f858fea29e27c1c8df17da229441a86109f0317045dc817302de099403680751eff04945ec4f7d8f7a2072782ca990b560d5a46ac8d51e0a215a7bdc4e5075e14527bcc7d90fae05827bbc31f018a034c1ab87bd0b653dd60ea81fd11ee1c627b9cb1911493dc611682611edf06740fb8ded02e93db60aa800e821304243bc83ae9ed719841074f6980ce08327b3c7cd0f5620727afc6970e111946376829a8c6319443184f5d8d861c12712c1890a59373e0b78173007a05140388905127131563188856967f1b443eb870714de29a43b587610b822ea40b781731d66207401e8071166e2cfa4a5c761167d174e22885d28f3b18b441f41af84d206bc20446fd80d201c459b45d380f205cc21cc1f1171e2502177c07913f504263bc84e312c2238c28982ef02123d74597843902460584368870714de17040b780eb045a1bf221cc4e31eba144c230810908aa2cbc17785d30f3a0a6c0f282950d86252c329800900aa0e6c38387cb091229a45d4881d062e373c3de87410872228a3cec46108aa2cbc271848704620e6c6f882e306161ddc0f0800f0c9a195c2b985350a72180c29b45d3965e138c0ba829d090e08c411686c3073637c4075870705c61f2c3bb8a6f14d2003c2e08ba900221dac3b0817302de207401e87bd0f561c844888eb30bad04262718f5d05de053c289896111c61de4597879d02ea0a742438231073637c457782e30302003c08480330ba6099c77585fd0c9e15ca3cec45508c22cbc0a784e30f3a121c118839b15de0b8c0c081e1001e00cc32686570eee) (q (ReplayFast.packedGroup 6 0x2bf445088a51f0e3e0c0b78875128218445c7883504d21ca427083e3109e325437c85e100f61fdc21b8451043b0f2428a418b93b6239c0f4811104420b440c5807900f601a403883c90bc2202c10e8a1717b215ec3ff8d0f1471087608886870aee1c0461e87fe83170b4411081e9022205ac49f893d12822f042d58c1517622e3c5348bf90e021a1c5458a170c1a26640c58c49098e0c8413f828107060df4237821d036e1d4416e8351054a2f620c5c44903e60fc40c583f506a20c8c66742d193b6239c3698f8f07ce0f24405422193b6239c13881e90222038421089b7127e24f45e085ab182a2ec4534822115ea1b2430687eb1892133416847eb88420384473811107ca2a742708af9174d0b464ed811103d209c447380e1136e24f460a8bc114d22bd43648a1715221b4c5d8842105a20e141be83250e921faa57ec27111ce044434286991f0e395478684e1033e36841304af58e021a1434c8dc51e1908861ec83d7098e2bd413f82810442303a57ac4c706420df41c1875107ae0f6408886c90da6285c6078a9104f21fac23787b106ad17962f282fe952b256c0e64a8f854e1f0c1aa4a8b87860baa4efcbc302dd276e5e189b703d11e766d581e884e31e74138843f03d11e763ce86d503d2044407689d38d3636aa4b1c4d11f81205e0958f7e88af0edc57a427184e21e7436a81e9022203b434d807d08ad1046303852118010e5e076869b08ad09c60f4811101da1e7436a83971b5a0f24138846108220c74150831b072e1e740f48111024604c409989d31006304415a88170d81104608881e90d361e7436a83970e0a29bc2e08a65170e2d142d58b2b04e20f240768067175a05ac09181310266200c4b189d90f8a12b44e985a5128a095c44c801f0821276619a836493a704cc098869b0daa1c145328b87168a16ac59580ed092a1f1425685a5128a220c1ac496385420c14664831f066a1f142568358926304ac036816a915b100c0d9433b8676123240bc4d707c50e5e08881e90d361e7436a870514de1704476827108c20f24076880b115a17fc47f8d85063a1d641cb88170f320de21cbc3970a2922b64db88029153019c18e4883817a31ba424c6d30e091fbe3648704892b085424a479d8f3a3c3c47387ef174a202a3f7c79d03d217fc088479d83d21afe08880ed0d3617843698db487f72f0453483fb0e010f9e3be85e086db3e3c1b6427183d20444076869b04e210dc1f386d511ce1c2453785c115fa14722f6c3c91bed0f9e13881e9022203b434d85ed00d207ac038870114ca2cac12b824f07ce110451745ed83d2114e08880ed0d3636da208c7911ac909c613883fb082209c40f4811101da1a6c3828a6f0b8205ac21fc1330bc1104613881e9022203b434d807907920fec210870514de323c4c084110e86093c12985b503ce23b413d827d095a048c09984b31006295a208c11103d21a6c138807907f61c14537898114c62e2c5348c77084201c403480ed0426085410b8bd9159a10440dc81e704d609b4517825700f20f2408884ab094e23b45e5880b0bc21f2c2bc887111811046109821702221a6c3828a6f14a610445b081ee8823084c59b8a9502221a6c3828a63171629bc52981ef030e1044517442187923962208cc8f09a221245458c590842230c45f81310ea21e2c3f743fb8da617821d1cb69190109c60f48111074601ec076869b12c6259c5c78b2b1782299c7e4816b0e022fc409582710d922d8412743a383d201ec08880ed0d3607cc0f88e0f030e06e40db8a2f074623b43848a6514de2cac2e083fb04a50e8e0f4807b03e206dc0dc81f3030e383c088869b1e1e0e8c3848a6514de2cac2e08fc307f73f2424c8dba874701ec0f881b703e6061c707869b12c2147425983a307f61b5454781310efa16d21fdc4e109ca0ff42008365161e22740628d3a8747108c34d83a30efa116a1d1c4e107c6358426b43a1913a228431686be86f3227445084050e821e720f4c1e911da274c1e689610a3a23b45f641e99fa2274c1bc83fb02221a6c7e683a31f9e29945378b2b191e0e84220844908223f2c62482150996126412881e904f910460888b87088211247268499189217e420888931052216c39088bb0fba17a2208c86507db1dc439043a182223f444e9837907463f3c5378c8f14ca2e1c5a28a630d363f341e685f90bd20e841f684111c9a12644e189d90efa114a208c4d1087e10445bc8fab05022bfc0918c6287430f347e88fcd13a60de41fd83a3086e17a40888fcf14ca29bc6478a6918ee17e45a28b2b14c61a6c3df87ad1f9617b41ea83d9108e134421f841111862de47d582810a3a3a8c09185bf0a420e8406b85a08bdb276c34d877d16f2114c1f583e704a2095c10980d701e6165c0c0891102462dda2edc7c5095a393223fcc491f9500be107820d018200bc4ef43fb82221a6c61543a39fa23f344e9837902221a6c2fc85e90e1229945348a6314ce2e1c5c58abb0ee20e8c7e587211fae21942bc87dd1d9211b445d88930bda21144238b1087471dc45c58b870bb60fec1d1847f117e211c42c8c490932225a23fc869115211fa1d1c4ab105a0e8a2edc4d109963124255882d088f225c456886087f723044618cc110d2211c2908c4903263b7a1bcc9d31fa23f340888b0111da1a6437f8a6514c6) (ReplayFast.packedGroup 6 0x1046e2474b8e96010c63c48a981da36b434e870514de2ee42e08e3301d60e9c52f84a516e6242c28684b3086e2d74404880d057222a460d4b5d874e39845ae4a5f81da38cc52f8bfd02212b5e56b8d89165d2b5e1d38ceb1a8e39841b483a707260cd468382b715ae003a683c3a706292ff647985b494bf38cc07583a701da035c52f8809057239845b683331a0d297e2728e3301d60e9c07680d714be33ac7308da312322da45978bfd1cc224641f18b2f074e13944278ac913c539861d382e313c52ff65fe872894bf0e9c52f4dff84fe105c13d47838f0637fa72cc38d16d939561d38cea9c6703b46eec7790221376609981311019371664789211e460e043c4832e8e371e1c510860b051a001c5438a090f921c6c2a84db59b42175a20ac41505b936b60768d971b431ddc0884d978da6175a6c7c3bb19d535f63eb86e30b9d33463ed8385059e1ddc75e4c4184a609e412686a119a200046204d678dbe07326b2c6ef0e3135862a58e329a7f3e9c14e4d33850a340c130449790d2125c7ca8d68858f002c163811d0071343e7418293034e30b22aacd0f0c2107862aa81e093f7019c4fd4d0f83420972677ca691b49333e34c87c50b4d324e175870898df03b4252854082af055c6774c6383ea097261ec8450c7e230a615c3bf1a25303e24d8f4297e3113c2854bed8792397a5e5cbe70a352e9e141825c974b128c3848a6514de16ac2e08bb906ae05bc1b9850896ef130476a4b5b997e2182591ce0d1ace08a2585cc1d04512c0603c8db695fb019c6db4af98e82229257ac52d140328044b74a91895a226a3ffc17d09821ffa545c3b305ca0c5a4edc4a10a11258e3a08d3e922b05bc0b880dd00d62f62467c6930e091ffe36a817d0fd72bcc28d479d833a002c004808102f2189412e83e1046d1d4608583688e6f171c2e680490aa11cd64198a430e721cd42bb859e83d307a437cc77d0bf1153e5218acf10e5143e697808083d305f422681e911be11de262850b13f209c65cb8cf083d305f4226811103d209c413b850b13f22e5c6d24271822209c422bca6f1b490fee24f89c884e304440be85c11772062c0b781710a360eb406e806b097a12dc24f8c9283d3044434c817d0e0a29bc2e08bb90a360eb425e84b7093e272464e818b102e313c0b7806b031f037459b418b80e603a40b9417d83d205f409983e703d205f4098813310060edc092812b04e204441b686f90daa062c476869914b629945318b45170e2e2c2f083fb02be115c3e285a7031e149426884cb166e27242548d9688af0edc69a8e6087f704cc09883b70bc223b437c836d022212cc2878d47031e1f1473082b51a6a0b8c18a418f99be049409585a70b4a14842928cc1166e1e3459e8d6510863c9a0c5c17d03d204c40998803076e202a0bec17d076e062c0c788ed13de0fec27288011cb6233c46a43fb82fa0edc0c58271031e23b46be81e906da044436a8cf114de29a453185c118ee2e2c0b5807b00d201c42f0845710161cac3e58a6b0b9e2c8c2bb85790a9e24443908acb108622ec461847710e1063e0be818b076e063c6a3873702fa062c1fd86f991ce30321fdc17d031e351c08881e904e2062c1b686d514b629bc2e0816b00ce0fec3e281110d321b5452d8a65168a29bc2e0816b00e201a403d8a6918ee178408885a50af2169c3988d910efe1f8c2e743fb876e398469a82e31a6632921b6c3b70222035c0778e60831f044434c818b02fa0edc0f4845b06da145447386d5031e019c627418f8316116c0be83b706da145447386d5022207a40c78da514de323c2e083e507f60a044b186f9122a05aa37cc06900e22cdc18d831d01522c2a1fdc18b08b605f41db836d0a2a239c36a811103d2063c6d28a65170e0f9434c81b9036e06ec627807106360c7417182b505761f140078b9f0152125c649436d822207a40be83b7031609c40c78da514de323c5328b450b56116c1f286990966139436a827f050206e40db8c4f00ce01ec0388f9b06360c7417182a1056a0aec07787c5001e17842d28359015215dc2378cdc831f05f41db818b04e2116c088819f0842144c36a8a5b096629bc647827f050208440da826115f630b47e288fe831705f41db827103d204440c5818f11da296c5378c8f06da019c03c8dad01ae03bc1b4833306c6144c25984dd16b50db634c8c4e831f0db40f4817d076e35f40c58111101617843e5880100f233c42288a6f14d217045298c8f18ee05ac7e481f103e629ac07481b7047615dc59b827f199e063c4b1436d82fa0edc0f482d18222202c2ff880283170edc36a836c82fb07a4088818b01de2a2c168817d00f62f1a0bec2d103d204440c580ef01ae0f0c5878a8b07f6239c2f086d30e0229bc2e0855302f90fee0f48111031603bc13880d707862c3c54585e107f61fa426986d519e2377453183791716363a2a9c0791f8d0fee13881e90222377447642d183d204440c580ef04e2038436a8a8b0e0229bc2e08d2311da035c36a870114de323c3a182110443098c12e81a10d79062e0f4811113b608840c586090d260b4429083fb00fa10821fdc16b127e25045e08b4518e229a42d085a70ad61c043c3872d0e961b4c59e8a1f141e154c2c042d18442062c088869303d20fec4db422193b61b3c3ce863911ce07a408886850d32)))) (q (q (ReplayFast.packedGroup 6 0x1d2a0f1cdeb03c509c60d0820e83bf077c3bb82710bd511ee4de8bcf02dd10763b58a3c85a723bc45241df85a61f64269813103be05bc49e8bcf182a2ec45508383070a20743b087790ed61ea43de8a3d0e42265c42980050172232c16e41df85a609c43ec84d30262039406e80ef0aa6077c40e8aa3152e1704647892117163f1c1c28041166e241400389a712de255c1c1841d07b211ec23c88bd118209e431e81cc883b0cbc3c988bd118218f420e86db039a089c13c41df81de03943dc86b303bd154e06e82d30fb2134c09889bb0aa62fc44fb8bc117523f1c40e80690ec21dac3d48c7893770e0c60f8bb100d22a5c59b881d0ec21dac3d48b3c8aa70c7c07780dd01ae0b4c3ec84d3026226ec2a9893d179e30545d88aa104f2207423c876b0f523a7a4ddc0ef01ba035c0988553127a2f3c5d88aa1070a20743d489ba8aa7154c59449bb8e9a06dc0dc8b371c6e1dbc59e48cb883609e2429c3850706244474f804b08f209e2428c81d17de05b227dc81d1f4a169a21ac2170db609fa186c8451b890b4e3ec84d302620c0449e8bcf182a2ec45508383070a0b4c13c881d0f12106c000874d0e5a28f44cb877905b90b4e16986e30fb204c42698301127a2ec41c28383179e2a84001827108f220743a6872d0f12247c4d1832f0f7a1762169c7d90262134c180893d17620e141c18bcf15422e2c60a800304fe11e4460881d0e9a1a043c9872d1252247c56689a310e21eec197427185a609c45e18301826205bc0098fc685a71b543ec84d30262029c1c189bd179e26240b780ad0e85029e05780b9014e05ba138c13109a61f64138874d06020b4c488830d07060be43b78fc70e422f3c3c48aa110390c364de8bcf05f23f1a138c7d909a604c41c2827113790c0636a87d909a604c43a683011c6e01040258fc718960a02180c41d083636b20efc9bb01ca035c1318c6b0806034c01a88a51146122c7e083e306d213ec0ef81b10c22076418041df891608dc006840307c6183c0d081df06031de41dd830d060223e442888cb086913ee2458237001a100c1f1803511de238443f87250e4e0b2c18683a7061e0c0427d8b710c1e06840ef885308692dc60d88611160a315a4ddc0d706d626ec2438fc0937703943024571946e173a068c0e501ae1aec068857116e20daa2b8c6bb0ae23e6c45145718d76379a069c7411631034606980e50d76035c4dd82370016034406785b306d615bc2b885310a661844635840307c606c4165845918af07641064405880a20fa4ddc0e50d76181606b82628b071c9472140d381ca1aec06b8fbb137616cc0698c57114a228c3cf887f11c218142c18fc281a7035c07286bb137616cc7dd836b01a63f0e11b826298af1d0458c825f01a208da4ddc0e50d76035c7e1836b18ae26ea7e1c0e50d763eec06b82631f83033c11b4fbb81ae039435d826301ca1aec06b848b090e228c1b58f9b8e822c646354ebd8fae3af27cac7871e6e15fa7c7c28d124e01fa7c1cb630739278e1d389e29eff21ec3d24f4385721ca2792c7cf0fa63c363b587209dab12dc25e8c9c9d7b1b8c5354ea5801e0adc1d38ceb1b120f8c608845906252b265b188090d820e9c7558b6906661ca41f1884f08b22b22750c1b705013a7e1c18385065e268c48f82d9120938ce11d82789b8b1b840dd8dad91863a7c1404da395d234c65d4881c921f382c48742f5856e00ec050423f8f4e207201bc6af11de08fc01b424187520ccc5b6403784820bd401b4d2589020da268ac3a908c20ad4683cd470a252ca61dd836895af1f6c40e4a8786fa0e143c7832e81cb03b407281110eee17aa2a1c77908c10bd635788ef114a228424483e3080a09a441b8b0f075234ec00580d30b66150c2f5423f914a228401b8d3b0016034c2d985eb0e7e349201bc8ef0d5e2284452836906d60eec17a800b006e16cc3cf823e84830ea412083689153126425589c884832da419a83a90d5e23bc58788a513de0bd401b85b3047f16242ec40e581ca03ac06c80ed01ae38cc120823f074e36244f18ceb06d20f8c01d840b166e1e145278d068f0b124424e89c8847f090411f824b1b5a22a45948caa848336b43c281311152130428489f113f230545cb827f04821c12454c13101da044407588a91c6636b406b83bb06d20c7c6fb87d909a60e0c4de8989172e368c13f478581da03ac71980d7074e34c456b8d310f9622a46d680ed0222039407580d91a2a04cc0958dd90a6e0a34262872b150e14244f889f717162ea4460881d0f0a1f2268acd15098a14244fc8989172e104c6d1c2410ed934566988e3301d60e9c06b8d8919d60f8c608880905723d8468a4d3181ae03ac71980ed074e33ac6838d311c5e2d8a698c0ed01ae03ac7198d07074e36246d686c107c6048c6088f2506363a3c22c4d159b5a2f12683c3a719d639846988d1514bf351c46d48a981da22a43b58110915303b40888dad0d3a1c145348ba914de323c2e08a65170e039406c88a902623c8c0b88a5f103a1f6456287d10faa2cdc494803f159a09ec10b823f10e6226252fc0ed01b203ac07281111b5a22a4098869d0e0a29bc2e08171191e3c8c5328b870f4e297c3ec8ac50faa2cdc494803f159a09ec1408217047e13344398ea094bf04443d3869d0e0a29bc52f8b5d8ec21c8252fc9a91222) (q (ReplayFast.packedGroup 6 0x35e66bc816e9fa33f24138cb0504e218427e7c8ef0a753f363bb839e9e2b127478a4fc983aa197c1064fc38dc20982724cc5b053a0a6c0e98e489dd310f47454e459b62039c5ec4db182de05cc01e8ee896bb067c0d08c5b1d0634fa3dbc6d5014e29bc53485c117523d9c3b0876b167a1edc095881b02e212cc262806b00d22a4e2308a708f6f1edc0738e449037323c2e0812b02e200fc14047b795261edc0b78173017200f40928073166d1ede36a80a7098a36c46788a6514de29a453185ab0b822ee45d48b8b02de310c2848f67024a123c24d8c9d134a205c198801706aa1edc40d4a938daa029c549870716ba29bc2628fc197722fc27ddc8610ed63a727cdc17d16b13cde45d8843108a1542785c12b00d205aa6e5c2b50572351c6e54e9f82de05cc038881696bb2d7474f8dc11b4a3bbe3bb85d69d3f33c474ac3af1bed2d7653785c102de04ac09280b902e601c459b8991120a268c4888a69175229942d58e950f561edc5ae4e95903a1d2474a871d0e660d6c1aa846d06613a56390878f1c870d541ab83ef0561379e1298b4f969e0d6a6e5c5370d81371634b868b1a45206e40d8761118636ce3908d7b908e3122683c33118b326a439047ef8012003408c40b998b202e42108c59026202e468389b7179e2a843f78d7b103a1ddc3de85ea9af71f6c3bb85de8fdf316409880b91a0e11840be89b7127a2f045e78c1514d22a847c98d7b1a461b243f7870511c61a143458f0a9af71c2423086850d2e1a544718517096613840cf87f904c22eb41088eef0a79348e5408a17148634543db8d1b8ec224a268ac81d0ed62b123f7c6890fdd341e0b78bc114d237d447488e30776118428984e1164a369408a8d8e9873144c23083af09ba30e46a34ccd82fa23c262ccc5902fa19d262cc3af08c231642894c399b5e30e262ccd4709ba0ebc2308daf187231063bb88fe98730c74201862496ab0ebc68d4a71875e144a4e9cddf1a0d25963e68b3c92b30ea42308d150a26351c57b89d91759248e33e8892923b19a4457490181d201cc0b648af875e118457b8d068fff0ea428947e591e21d0e3eb881c8dc31ab4308461597de20722b8cf670ede1d9459e447b8daa296a208c5a30b4a185429640a783be1ffc05c807d1246029c1cf41959e6e1602053c1df022204c426987ff0172029c371819485ab07344ac896e814f029c3ff80b900fa077c491839e85531dc459e40a78ffe02e403e81df022204c40b8893d182e2ec460a894109a61b8c3f48c591d2a29ac2e7827f183e029c51d85770af2152423c8b5f065e268c4ac89d107b624140e6818d055203a448041958fd201f4077816d1946304c49e89410af615dc2bc854d0a92152c5d88c1716be333451d82a30eea0b5465d87211202065462440b98172077c0be8e2f017210442378db30e85104605c86d503be05f43ff841100da01d408884d3026233c453785c1191e2ee40b782810a16037407784450ae102e60ef87e503be104405c891d08f60e7a2b8cb37134e272420d8d2d18722a1a23dc7ff00da01d40ef811109a604c43f480a7166e15c44d38987178231dc3fd816f14d60e0c077857908da0cba053c131014e037423d83828173247420881df09a604c4370839f0dc61fa4457816f127a30545d8827f0ae202e41c148af8fd21b8c48e87ff082201b403d807503be0444269813101ba03bc2b88987182a2f0463b87fb13e2348c2e783850a06152c2078e368ae31ffc036807517b225c44ad87e90dc601ec0ef811109a604c462c827f0ae2089c3058577039a29ac20d8965147115c61ec8479039a0e0c2a4857113791b863ff806d00f601d40ef811109a604c447588f1179a142406e80ef13e627c45ec8b87182a2ec45c589d30dc21b6c50b869f10561bec44d88970f5a22bc4348e9e93a72f644b8895b166e269c269827f0502274c54382270836182c0e649d387b20f5c63e491d8ffe1044036807503be134c09880e513a605bc49e8c151762305c3f2827f0502084c59b899b123a1fa42e783850a96106c16e491d83be35ea3f2c6e3073d10460ef81110ffe134c098891d01ca274c0b8893f127a25045958c15176231c421a8a7107b20f5c10a8f2304f21b8437184111882124433a4411842a04440db84111b8a285c5068c010a462d7c5aa87df0fc937163508189049d1046507841094e3077c48e89d314e20e7a6d6c3850fbe160262bc5230f86168a538c13109a624740ef87ff02e224f460a8bb10dc61fa462c838518ae106c5384d7b93a60e7a538c7ff026205c449e8c171762305426986e30fd231642e78385009a152c16e85491af519d647883c91b9510462088a42843f087c33a867f166e14942d0491d8262247453881df073d29c60ef81110ffe04c40b8893d182e2ec460a84d30dc61fa462c8a6b0b9e09fc60f83850af615dc2a6854b08f2106c5384c57822203940b5893d182e173c2a58a6b0af225045c781b90ee2381c6444c4b96c200547c74bc38d4a1f1444c45db8d4a176a5b8c0711e21274e07281df022204c436a89d28fff2f0c5b881df0ffd2f0e0ef8b710daa134c09885e10fd234045d9c11101ae03bc1df82eb06d21c1418f8bb296e3077c5ac49bb841a083c0d0819d0c22075c00748cb88c206ac106820f03ae37aa429c8450dc2230a2a9c0b10f0e) (ReplayFast.packedGroup 6 0x1d2e392887c85f30bf46f3811109b21dec4b088ed0a263d5c1108d3503a205d40918aaf01ae1b0c34c80e108c21df43b985e10fd23f64480816d05f21bfc5378a69124231dc1c085cf0b9a3f8c05e874a9fb31a646264fb9982e288a7adc5770af62cca6f3c4d90ef6361e2a1851292872e5c59241a98352098a43cc1d51bc621e23a4c7b90e911f1669a8d868ef70f0c3bc83ba85fb0f7c108822d091608c43bd8f5b0f8a11843bc811107861a6c17e47c58cc208147b58943041a18440d28fa885fb0bf47dc83a1822223b41d042fd81d612b4129897d178205cc17e8de70f771f143dd81109eb708c43bd822d090e084426c851312c211847ec87790222239c4768efb0bc21a6c3e284ad0da2379c17e8d5e9df704441b48efb06c91dee26c877b1eb6144a7ecc0d701d60da23bdc77b1bcb1ddc1e4477b845a01f47ec8de50ef60eea7fccbad040a3ea4051805305393f6608883c30d3603bc6db4de59bca3ee61e881089ed708147b54f7780a605924a1c60f03aa250a548cd8d0ccb1de41e146378cca1aac38c42d391de35c435582d306c613be45290250a2d08762778aa2805b31045ac8f77053205d46b88b050e1602640168461043900b60298ad50246044403381ad0146059401681a502da0edc31b825f127e39ec4138b870d4a1f145484f77988223c47bb4c418ef231027bbc1fb0a2d0876478821c99530eec2894af58c222c147fc491d87c608c45d68fdc90f3074473646358bbe17ac230820d03a640ac43c820f195207447e4863505221c6447888e90fae348454c8b2b0b562d145c386110f8a060c30981a7034206941f184ad0d4a003c27482550d22169c37d8af516450a463e281d11ae21bbc1438291034e068431981a51fb212b408e86a5001e1f5c40e8a990b562d147bb8fb90b4921e647787190526145a31ad02b19521f1448e88790e322d643ed86351039247665487c511e223a43eb8d2115322a8c2d58b450b82409c00b802302da169c09a86a5123940ae230820f1f9240a63178610940328041144ca988c20eec654502788c23f243dd835b095a09c231ac0e91546170437686351a0a1de443cc4e3075e118428a46358b8201c40b681350ef216d2169c6ed11de13644b08d710d56184c37786c305a620d431a88a110f21ca43a3877902220edc5ac8c6d026a1fa403e8c13194615243ba8c0285a735c435582d2a04b09a442a502382121ef43ec8bb4a0430a6414e80c90469407e13087f9201140762d0834f0b3d406e0f781f3007e073a80cc1d503a2340c0bc8de0a02f1ec42bc85a4997732ec36f86d91485405624f8b9885b704d42218bbf02e20fc416d501397920f8a808cf17142d403e3f48c20a01b074469a481598220f8a090cb6b194a0c5c19a858a823b047400581209027205439388128d4712943514e73877639ca5aac45516a93d6624d8f589d33182474c4ef58dba3bd2805cb6b101533e667c83e2922b240448a415d8c1e05723f2c7e511d10d761ae8cd29daf003476b4a578776295a5e1c4ad17853eae0998d7c98db03b46364f618dba3eaa492c4cf12493a4603c8f609a3f108c68f4cd5826a3a4261dc0e519a91fce46f87f296bb05845ae402f95aa00ba068c0d1022122b61d48c3a90ff122c43f4741806a22b2202c7410809402624582369743127c5d04c638456318c0ba5007866a3202802c1d3045605d2801cbd302e940062618be49fff1dec2fb4a7f8f5229fa7fec4c10a153fee260814305013fe60d3820e815b095c12880ad0451090e26081430fb61b4c1c289bd176226245cb89f11f2e1c1412185089fef0ad45644ca98a2632a442a4b6184ae094c05d8b609feb054c29b83b506c1368e3ec8da31d4d007e3de869b0942007a253c4a7030e095a7f9c7bb02113fc634a8a42831306240f94fef85620d6a7f6c8290f82225433988729fd738dc1be4fe9836e07c233cc6791131370e78d8b3c803b00746e14049809e01241c24fe789862dca7a4c3b1062d3c4638487bb18691e4e3c98872971b22645c688ba99131f443ea8c88847b09f411e81ee9d331a5444d889308e221ca5c1c3b1133f2de40c04749986a296a2f2c795064615fa2ddc81d17063d221fac1430b990bee0d0819f05ce34fa17bc83314862aa200fc0f7003e095c4be8b2b145226c45d489f30b4e16941ad8357103a1424286873d0f2a0fa42398749097a322200fc0f705ee0f6425e801f0a1227cc4fb8b2b0b562d145d4825306b60d5c2d385a5103a085c109878f0e7a220c2c08a1f15890bde07b82f7145a2d144c089b5153212541ad8357103a0fd43c787330e92322217bc0f70b4e169430e802105ee142428684b707d6312474d844b1c760d6c2d58a99103a1e3439887490e410bde4f989f5165616ac4cf849506b60d5c71d879505ee0bf43b282fb0bc9007e07b83d5097a14244f989f113ee2cac2d58b45182a2ea4129835b0b4e169440e8213003e18742dd85bf1e22070c5ed4e3b80420fd439e8e3a96971a6c74c861d16953a6612b8b2b1d313f9634385770b493f8e2bc87e10b99140e25d85029fc3095c1298229172625bc0c989d0984f1a6c6134dd39ba60e727efcc350e0d3f767e88fc9160a1844107820d034a074c7d4823107c53f6e5168a2917722b6c282843d1c993f66478846110aa08727e9c9111f95))) (q (ReplayFast.packedGroup 6 0x150c28b41b3805a002c01c86ed09b2145c23083a10546002419c81b503a207ec0fb828703ea19943f4813509b211a407584ad0f76377414581b3063e0d5c4d589af13622ec44928adb07021d342ed41b387be12343a581b283eb136428b846105960e8201cc4d90a2e118415183a1005a002419c800b08d20a7414d81f5036a07540fd81f7042208c434286a915223ea430880ed023a12b43dd80110c2618ac01c82a106b626bc4d985ab136225fc54c8adb04aa226c4168e9b033224940468571076d0a8e004800b09b21bbc474829d0536122c21941b38f761a940d9428b81d628b451385c1136a24940b6835b1c1a01ac15141b3823a03ac2d285a70aea147c06a82c7001d0696102877d175900b6005802d0e2230146c6402d89b2002414d800b07be08c404081a51fb90026005802d05062c140048bd300520696230877909ed0026005802d160a0a0c14582310672136400488f10a8600a47fc820c8013136428b84610ef200b4145800b160a1c646c6828304620ce41ef839f076e3ddc0b28c45001218bc0d9402d8016136401683e682f71de41e8402d80161c4400584d9053206940bd81f511e200b40a380810a761ddc334453b841e3ffc230402d8016136414c817b03ea23c40d28d87001623c44748f7911de136409183390a2214ec10780670aaa05b40168bcf154229022aac0eb01da32a41d485d90bd615160d68f768a77002c58241f58a2e07f438c417b834a136414c81d50672002c354817b01da0e840fa83e78a2e11842a183d18efa2d620fac6a911ee048c47888e903ea1ee47bc806710a10e8600584d9074105ee00584d902f60e86289896108c207e63bc88f083eb1444389820e834b136414c81d52052002c26c829903ee145c47488f103f200bc7e7851303ea07547a6817b0742069431985f3001e0334065848d10fa1c9c2af85b30c0215ca1d0c4d91f4e0a6219cc00b09b208b41018431053607543708fc304c607dc0fc802e840735c437581a11f85002e00584d9040639c217ec8711175080e0058203054f1de41e342a586ae0d4c06b8db8840713646c341a98da21f5c2dd400b8352002a070c08f1bc60a94308400b80160bf426c846101c221e414c817503fe068410186bb04c62df4017420381c20bf4230800b10f213640ba81ff03420a641018b7d0419080e2308517175a032c2468545119107fe12e8ad516c9038607080eb08c207fc1018d05054d080e5e08ee314d214ec58488e283ff002c6da41a99bba002e17e84d9001607fc14d82991e9a07540d481570be6067413082030ef20f9a101c461185206aa0d4c2fd09b207fc14c81d50536002c07081a908c2144c1d78a250aa906a617e84d903fe3d3414c829b001603840d4819d03ee003c289851702aa0f4440c41a980160bf412e80e109b207fc14d80c1023600447a68eff024606a434c80ef0ef20e843688d5b01de01ac36886990f761bfc3b98a65168a1da46c841ff8352002c07082fd09b21b0c11081ff1bd609845bf86110c560ce439f88f5144a05d40e882030e921182101c51714f223241014749826a1a643dd80ef0e92019c035807300fa15cc2a3855f0e8e2abc2bc857b166e1dcc59e4aaf8b4a1dee7dc85c88e9304d434c80ef1ab51cfe26c81a90dea151439f8d8d11e60f9a39fc4d901c206a434c86c306721bd42a283d11abe1bc603e85e08a8b1184289851711e60f2219cc3390a8a1de4153454589b20edc28983e708c10ce600582fd09b203840d4822103fe37ac1308b7f11ea0ce453c84610ef20e861db8e788673136417e80e1001606a40ff822111ea031424688c91b1a16d4165c779076d080e062848c83ff08840ea86470de222040ba8261144a3dbc01741a98016038407782fd09b20be436181a917da39ec47683b70a2e0b2c1d081a1033a080c0ff8e830672098c3428d030c72023c3278c4d02da01ac03e85730a8a1cac39f889d10c61d2453186fe8e931fa460b8b8b1fc6173c45d884319190e861d082f88353136417e80e100160be408481a9074309741308d0303aa1bc4512817483531ef417c86c303423a0c3ed881d15422e5c0d48339944a3e9c0ba42f985360a640ea8d0304c2098c0ce80c102350b2e091813505363a1c7418d03054b0684130400b81c203bc17e84d90d36002c15281091ac634140b7812305361b0c81186f4854b038400580ef05fa13641528ee302de048c14d86c3054e341437a87d90e910a9e23084d914e1002e34d80e101de136416582a705fa39ec26c83b70792002c004877d0bc234140b28bc1053629a47ae42cb8d36038407782fd09b20be473d83c906720b2c3e187b10742048c2f9816f0da231321d0c69b053605d436181d11abe003c035807301523bda19cc2f910ee0e82165c4d905f2038408e869b01de0bf419c816f02460b2c24483a086731a6c6b142f989b20a9e15384610792144a165c29b02ea1b0c0e88705001e299406a8b451b910a9e07082fd09b20a961658ee3095a03bc3dd835b054e0a941ab869b02e605bc035807d024602d414d89110d86281c3838b4b0a5a2d22165c9431365038617e84d90ef6144c4b084611bce044447680e10d320be40768aaf05960ce41b442cb8fde0b2a557c11101da002c77d833986661df42f086d1189a3412165c3df001e0ce424683650596) (q (ReplayFast.packedGroup 6 0x11841d785b505a61c4c4e942d3801205ec05c80e501ae22bc5d682d309ba08bc35880ef12b10b4e0bd8a92858f0024151c77d0ef23e6a149c24f093208a20d1c4e30ffd002e6c788548013068c00483630016083410781d503a629b41f1400b9882002a148c4e314e10a3e0038911166e24dc3908ac50fa6051212ac155066a0e6a100cfed0561036606c8e808347028c00540538d1219e437f404784560974060829a807330b414e8299005e014c12d8de0805307540e8825480170444005800906c600a41e1851d11e2011c01c80ed0346144c27181111b4a29bc2e081731a0a1bc20d1c00906c600a41e1804700720444289885509c6137c6c782b50fde0d94062834702ce1c9c6e6403980120d8c01483c30a2621540cf8039034e14f461681a304562eb401483c300120d8c2898855033e069c1498c2c834f07441428d4880730a3c01c402980120d8c01484e3076e144a014c00906c600a427388e70a2d044e091829c80530a8c33a8047022203bc00587bb0d3200a42568ee31aea05bc09680c714ca3692063cb2b168a2e1c12b85a71c16226c1fc81128053044400582a3018e00a41008bad11fe08ac7e2826080530a8c1e4800906c600a429e8d8a80530f24004836303a60f8c0148512818f0a8c1e48d8d008e044400580ef0f761a6424b800906c60b2c0338bad11fe02a41158d5d034e12cc42a8d0f07ca067c12e82c7018e1b1c169882b0ece207c14842d38d9a1b1c78d89d1139e272450e8a0905a604b416b816d127e24f45a28bb11b5a1692169cb5f0b4e331460042c78d3203bc3dd86ff14ca29bc5318b450b822e2c2d38cdf02da1494290812d166e3f5477842a782de062c78b42a38016011c08882a3054e1df416385e08597083c106819f0593074c1f142c781de04d43f486d10dfe29945378a6914c616ac2e0892118ee2e2c54e816d120228ec0358fbe854f011c088800b01de1eec1518497073e04d43f48b5900fa05b449f893d0b562d145d88c17153a169c2d28cdf147614842bb8bdf13921b7452142a38526011c08880ef00161a1434c868d0d3e23c41cf871916b204d43f486c300fa328c60985790eea3582149c77d0cc10a4634c80a9018217542a38195127e2854532816d0ad61bfc0968d82832b2d145c385a519be224c3c8819485172d940d0819d0c222f4c144c6f31a7d09563708de0808f0a2c0d3828b00120d8c42a82550512139c005804711e63632145c2a7008d0a267e48af484ab3104023c25509ce138c023800906c623c47d8425580120d8c1e68512808f00241b183cd1d12011a0ffcb79063a2d9410686290e81011e00580470bd21b443f481110d321bfc5318b8b1c3e0f346108843108e3f2c62481a707ca2152023c3cd0222002c0ff81a7096621541f285e90d321b443f486ff14ca29bc5348a63168a2e1c4908c771716387c61088c1008e2114421884710ca169c64e8f290a4e24a2023c0f50fd21b4434c8c21108a211c5cf84a906963efc1c1804706fd07fe00581110d3200241b183cd0bf217a436886ff14ca29a45a281ff01ae144c58788550efa0ad20ffcc770fd21b4434c85a719be14842928bdf028207ee3b38d9083eb02dc4a841b38f2221c20d3c0091cfd002e00481a703aa074c1f18a6d001506b636881351a0a24f40bfcc170b99002e004800b11da0d8c0bf8c41041d069e00588ed00120d8c0bf8c410419068e14b8b7f04c100e6144803882ff002c47680a38eee1982005c00906c6002c28b402d8d361ef461b400b90aa00241b1800b033e028c616802d0cc1028e0ea8d32805b36343bb8f0e804f009c08d402b826a05b2014c19f0a7a083c0ea82850cc2188c130400b9b1a301400580290cc200ac03e8de480571ddc22940299b1a21540048363005218440d38269041e1024015830f0cca137c27382c90e4a33e2014c00b1b1a301401684e310aa139c004836303aa30b41068029080e100c03388a50d0a00dc2f98483052e030c0678a6106d500de3688135189d00b66c684e310aa3014005800906c600b43238b7f09de1842016c2930d8630b41068d0f080e019c09a8ead1149002e00588ef1b19002e0048363001600b40bf8fc90c2100b6477800906c600b2005c8ef00120d8c0058d71005b1aac277400b91de00241b1800b1be6145c42a803701ae03bc01686af1bbd00de005803711de37942fd40378cd223fc31a400b801623bc00483630a2e215427180370ef206b420381a303663f2402980a316b106ce47b88a4835b30b45b2839f0a8a19a201cc19f03fd002e477800906c6002c42a8037052e1de431b86111f922e245ac81ad046a067a01bc8ef0c6e3e9a016c0d701d603b401b400b9e82002626c800b001200b401c88ef1f9e11841698f75053900e6005803911e21de41d080390a22002c47882a3005a002419c84d907c20f7c65483af123a03ac25687bb0fb2194414d8175026a1b0c582870d0fca2a645518a970b562e1c2e08c171c1a0d6c3d7869102da173c2e68067002e010c1078291144100e61d084d90a2e118416584d9001206cc0ba8211005a002c01c86ed1ae2184c361851708c20e84151833908d204d43f481f502220f0c07686a5095a07ec56f85c1130226d4490890104aa2a7451d8e9a83f712b435280ed0fd204d43e08903099e1da42ed41f589b2) (ReplayFast.packedGroup 6 0xec021831d056e003c1e689590d863f8c7a585ce92b308ac69e829a926f002428084930d32214421e89c9193a34244d285c1126e254609a81271e2e03a46d885e0928f1a6442884c1026210f44928493139232744d2870914de24de2e0892102e205bc07480dd166e0104543492597ce31ea483c3a71b5e32621fac6e307e9240e4088b8292031f641d8894690471eec077882290a3111442848cb8d4a095a464c08703a20832457ce49113f056c0aa81aa90fb0adc007487982c2200c746485188920022411c35b1ae605ba40cc1610dda39223ffcee90d5e1f96284850d09721f4e2228c488cdf0444077816d127a305c49f8b450aee328c2e585630cdd1ede19189168cdf15dc33785a08f67316c7b8477596562d1412985a10cfe08a23a7c8c10e9e22fa22bc7bb094603bc0b7845707d300f44da8bb906b60d5c286850907d2005c05a88228e97048c0b781528e93130c610458d89862c6c68241178b1a303c08b47418fae3df20c7c0e9031d1cfe171808b063508fe3e7823e8e4b1f6c1c1452f887614ba389c9c313d21352388cb630d811c366cc8a4d05c60d7c1cd46358f6618d2378c69102e605bc03886b182522cda357c493093e3122355c01302e217ba354c67910391a9e15b8f6c8d2301a463246798fa61f3c4944665968a16942cf86650ceb2d145c3859f0e72224a332c0e90a5918de398872f1246167a31aca65170e1cbc44946338b1a045c1fdc49307f5180608f8728822f163428481170a1917761d38d368bb70e9c589853687bb2d9c5fb42f187ba0bc408f44ef89be03a406e84ee8bb31c146278a6f00d201c42e08bd901ba05ba19ec0d706d22c3c19e8f428b7703a448845ad8756345a2c6c43b1d1515c64f989f7168a2f042d385a302de1a1c05b8b328aab16b42b94545842212322a1c00d028e079229dc69b176d14ae3428d5f0d75149e3e987cf1679145e1dd830f013a0c6c17282e30e52366469c45118d8a1a2438244fd89be036c07384ef9e2e2f64034817089bf05cc0b780711e2d13763688a5a898f04a435a868d16bd125e1e18960890715e44328a45148e2b6c51b8e4d1126173424986d7162111ee097816c88c301b403a8f5a88a704442c6857b1ac2114c2b5845d1c21114e0048cbf022216542bd84530d4e29643b3891e88a7321455f8a131ec22e2c50d85c10dba114c2df87e3167a05b422ec06d1e3d114e61e8885097212fc2228db1193910b67b08cec8857171c5188a33168a168c4ee8b5e883b15e4432841d0a9221144ee8ae71175107643287bb09462d7c2d18a2314522e2c51f8adb19820c9c44a84bf1621103e6098ca30af2358217ac13500f605c45e089f7127a2ec43f484c3070a142c167840f0e9a10dc18d831505ea38da203c0f501c62cda1e6c6f502ad0c3e04e82b906390c361c2847307010b361168519113d07fe051817d0ef20f1c0ff85ef014605f43ed8009059a134c36981430e0e0c345328a6f14d2298c6478c7717160a0413f85cf0b9a3f8c0ec88c11d4e06dc23e80bb108632f466e8c8d0d2620bc295818d0c410b360be87db00121b4c0a18df70e0e1ee45328a6f14d22e1c6478c770b9a3f8c0ec876b0af61d84390891f125225d456582c7142e06ec1878dd0858f20ac74c41ff8806028a0ecc5770db21732051c2cd09ed002600480a3079a0b1c0ec84e50ef22a4a0ecc1ff03b21eec00480a3080e1f6c40e8aa1172e1ddc2f785f70d322122204c6df120d101e05183d18eee178a19cc7910cfa2f820eccc4101460f04163877908c20c7415a81d8858f028c16681ff01460b1c3bc846107820ce21d0c91313520dac1c3804f05b90dae05e832e867323cc28e42c7858e1f5c00486e303fe1eec19c84d3028620746d18da715462a5c42188471242305c1c285cf00921de416e841d132d0ce63bc85b5014607fc47982cd8eee17da163c1ff01461de41638bfd0bcd0b1e05181ff0bba1ee43ec881d15422e5c05185dd03fe002423d85e683ff07fc05183a103fe0b1c004836b0a3907fe16380a3078e144c204840701462de416381ff0cc208320ffc1ff058e028c004879d078e10242038b7907a20ce421684fd063a0f7c2408751059a36143918cda83ff0f4419c80090812101c0518b79078e0b1c0ff842d09fa121418e83e70c4a01846c2440981460f1c16388ef0a39101e00484038eee05f21f3c0d30e8218bc45143e188560c6a1e8c0a307a22de41da82c7187200221e8c00901460dac7d742c7858e11821e6c17d09ed0ea642188471392283c57f855087431de41e6436b8ef2333219cc0a3180a37e2117cd03114105ee0b7817300e6205a05cc12b024a2cda051c00902f6028c0be80e50ef202e2051c0a3067200240bd817d0ef202e406b84610776363c0ecc4e10a25028e004817b02fa1de4004817b02fa08bc05181d8845f00240bd8c4102f9076600480b901de035c230817b02fa22bc10788cb041a068430881d9045e1a145838eef06c71b4c3ed8bb4867305ec004817d06720d1e3db8cf086730ce400480a702f605f42a187fe86730024053817b02fa351c22e83470f6e0ea419c434782f633c40044339833e029c69787771ed50c3e263822704f50b4e1b080cb073905ee004817b08c202e406b80e505a6029c4748df501de1ac47db42d3801205ec05c80e501ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xadc6c18e8c819b36d40888da11b0a1f6c09a87610ed601044ca8a3914de2a8c40e85b70b9a13cc0d686c30d961b140278a170c261c2434a8d3f0f9203343c085888b6f36d42db8706835b04440048db50fb601044ca8aa3103a2b0c5378a390ed61d8409a8da1035a173436586c50092013c5588a170e121a1434b86950c2e15bc5a184371589013e50689290aa21e24021804f02e22b041c0404182221dac3b08db50fb635cc33886cb0d8a30cc0208aa3103a1e1c186c7c91fe22cf2020c1110ed61d846da81350fb636842e089211a0a05c435580b11f1e01041c0830d0f2a31641b5467182221f6c6a48a39182e170454b8a631a0a1c1405886711aa513ce6da8995147204443ed81350b9a1b2c0d6800915462074537876b0ec2368447f84b305ce13cc4d682cf070a26f45d88bcf13e234140b886ab0f4e010c74b86bb1695308e17d8c6a8093368469684bb13e22ec402483830f1232324cac1110fb600246d08bb91a5a249e09a85c1124234144938170835b04d408887db0012368436881ad0b9a28e42e08921177205c469689278026010c7c7807f015e249c1c08995184536166d088ff1caa3a340aa815b1d49360e72c83169af3393c4f14d73822200246da8da10fb604d42e58a39182e17044908bb9152e34140b88d2d103a004c3b0876b0f4e1f243c48381008201fc16e8995124d1e9e69681110f4e25643908c490d5e1ade222850c8513378c35b82889ab70e9c19a8ce11ab5357600689e29ab70e9c7c14c33826a30cc0588d6302dd30ce6198d53822220743b0876b1f2935263ed81350b9d331e388845f120d28860388069144115be6d0856f0b6530d661a8b248e5b04d436887d90012331c3998d27161201c43968a6918ee173c2a9c5530b9934ce05c817091af128c344425584aa162a399c7d70da23f7a344c7bb1d661a4469b8bd9166e24446998acd1a921a2473286cb1fbe1c1c3e7852714ca21cc39985ab11ad35263848a6514d22e1c5d4889b103a1cbc2934d3780e239f2699cb41166e244473286cb1fbe1c1c2938a650e5e2e1c44a4b4196821c2268bcb0914de17045dc8eb30d22045c77c86f0969f3acc0b7812f1f1d25ce00a8017169e095a345cb2b0b56095c12683510d1611e44b94d0f9b4217ba5d3cf35033a2e9a67fcb370a4d33e61e3851299df30446e947919e46134c21a88c1050206cc3c881b907422b42676c8e91be9275647785b4804b00944ea4cdd82be177266dc4c50fae230c4608e210ed633fa539c48f093617045dc8c43193a27245398e3108b9336605c816e998b117c6a94cbd889e17045298bb902e207c41398bf099531abc3904ca3896e142264cc809074e2d8c5648163066a033416982e518221ca47bf83e298cf0cfc1a08ebf0e51319658288c88a0710f42814c55877a389c0c049478b822ee471c80d99e7603644a34c3998722072627c161101a1bd427a836119020b9460883e310ee121c62a88dc96eb2dd45a4831a987330dc55146a7874e3a343538b0e986f17041f4816e96471bbc22c81d309e62c1401c8fd08c9f39b4171815b010e07440328afb16463924116864f16920b2c308862916c930b658286ef17aa3cb2614c8c9041a23446f081d51bc51f363e6872097ef098c1158bad17ed150e42a84d997a6144c188818085230024271829118322cbc22a8aef045a150a218c4d9045a10c4131829b00b62342602c3bb0012144c7398b2f171e08b45338e3d04c51946271810902c2194414d88f30de92ede0ad82e3074e2edc6d74bf7969611647e84a7583a229d45918b0517ab09646224bb788be2d2462d8b74976b105c3894ba5874e2df672785dc9697098c635822d1c692d2622c845f07c52c8e62d815b02e92bd66338eb31c891f463e887d50e412b1635d88c91cd91f363d38e5d0f9a30d2557c8e11ac919f644d88990cfa2c4234ec69d1ea102060a78fa118c6020253acc6b1bc206840cf815b1ae239223e4ca750f9102ae05a80ab06ad2a7605880bd06ad2a4e2a5892881b7036c094816c952308b414a8b7494f323a42da4a6d8fae185461d4a6185320a7410881231af2094a52dcf6714b31d8478641d783ae021c0324a4785ca1d7a520c69d19c518766b6861d17a928ee2608be889170a642459020946f126410a8252851f2b143e880b9024e04b41474a1d965616ac126835b030a0ac24b6c6df0b99187e3dd80f70d4a2cac2d58b8704ae094c1ad8bc311361a0430f8b2312da33621bec37f0b7e0df24e9c9c9172602342bd8f9c93a3130c80749b1822226c43848a6f177203bc0b9816f024e117421e8f591c7126c608880ef1a0a17824d7c11101de1eec34c8ba4935724dc07789ab1a0a2f0467749ab926e00240778699136236da49bc937135626bc1e186990e1229a45318c771716274403c807100d226c42fd885111ce11043688fbe93a31a6449b870914de17044d589af02e60f0c21b80d70a2621542288d8e936301ec2f049af8d32214421d870914de17045dc89591392327426f80e9031e3c5c0348bc6935724dc227817c930317cc17d495989263a4a4a8cf3b031e251e0b78173024e117249bc0090d32251c49b87090012214421b8a6514de29a45c385c1177231dc28484b3096a12ec26189c9193a113437d83bf12a205c40b7806701ae03a406e80ed166e) (ReplayFast.packedGroup 6 0x55411582890c62291c394429f85c6056c789428982aa08ac1a180d4819b113c066424d9b4215b4006c04f1b6a06b46d0800d0ae506b608880130d0a2c1c384876b14de29a42e08ba91a6e3acc3488cff103900362a38db5009e003408a85750b65045609a81110fb6004c2e587610ed628e460b85c1152e34dc7598691150231e2006c111002636d402785b301c213d400686f30cae195407c80d18b122c3406840f9900a1e7c46e400d81f204540d687570abe00342c441ad89ea2c7a08ac2e305ca157a07cc727100a1e8c2af82e302b60e92070cd171fe61cca068c22b053d033646b84a31779013e6d085ef009e044400980cd01a2035c07080f91b6903866d088ff11a2074457d82e70cc2311412c80e081a3013c08880131b6a034407580f99a0a2f045e78a6915421c1c38486cb1b89034602781111b6a1f6c00980d10d0a3c4435d40d19b4219846d088ff1696116461440cd809e044400980091b42175c6938559069e1cca027c013022a04440048da111fe36d40d6804f01ae034406680f9087a11143838709079e1b2c34b8a9f142e31243b0876b125219e43d583271e0a207207ccda111fe343c0d6804f01a2035c6da8013022a03e4004424b802a2d3a068c4f51b4223440e8815b1e01013e6878db5002604540888da10ec21dac02780eb019a1c1c38483cf0d961a5c50b867912521eac40e8a99154616ac2e0835b02e6005c5a740cd8026343c07581ad1b6a04540048da114ca29bc59585c1177205cc5a7850d0a12005421e844501a21c4a027c1ad09ea368447f824b009e033436189f901622e5c71e80ae8497368433041ad8026045408880091b6a1d843b5873316121eac53787211772043208ac00909423804327410d9dd21f92081c4b9189103e6720850d13e627dc2d58bc11d662d3c00a801706a20d6c3c4868a81a311d412640cd89ea368447f80090026013c36180b1086e02bc700850c81632bdc45740af969208b47b7825e809f004c0048da111fe2bdc027815502b6003c0d58f35033a10dc1418b9b04bd013e27a82891c923b1c7814041850e3112009c1110ef2004c08680d71b6a340402080090026043408a80d71b6a04446d080b10fb604d4682830d17822f3c2188a6915421b2c3628f5f103a285c3b0876b009d0106009810d01ae36d4680811100260434081803b01ae36d46d080b10fb604d468280af127a2f045e780411762305c4fb8a6915421d843b58d2d103a1e9c2db87c90b9a1e243658a7d070102c60818da101160b8c1d3815b19c201261d38c5b19a60e6a009c1110ef202c4024800900261f2c6da8da1019a1b4c0a1870714d231dc2e784310bdd033602483bb002636d408880b1102600243e58da11a1e092c186813517822f3c2188a6915421b2c3628552816304443bc80b08093343c08887791b6a012436980d08093004c6da81110162204c09a87cb1b4202bc02089950ec21dac51c8a6f15462b0c40e85b709e617340d686cb0d8a1e6c024804f06de2ac450b87550eb21c2434286970c2e2d0c5a584371bd102c61d380131b422c3c1b48d191a72278c15a82b9071e0e4c199858b0e7e1ca41f18757084e0192009cd0f1b6a36840668d970266004c2fa8694802736840668d970d5604446da8dc114d231dc53785c101a20eec0998d01178a30ec348801301f202c42e687db1cc2246459788b68d5703346d08d970d2b0024068c70701a229ba11fcc990e2103460888db5026617045dc816f01a219c43838a69175208fc52c467198861abc35b86af19463122066c1110ef236d40888da1019a19c43ed8135015e0eec396830d08621b2c362824b17822f3c5348aa10aa71c2440e87610ed6013c50b869511c617ea125cdb5061a10c436286cb022202bc39684e7077604d43ed8da10d223414355824b14d22ea440e87610ed6013c6468d8f142e08fc3098b13175510c609a81110fb61c1c7ef8bc50ed629bc53480710b8231dc2a98d04861b36d409a81110fb626b436586c5086224f45e08bcf182e29a455085cb0e1220743c387610ed60c32218cdb5022226b436280af0e5a139c09a87db1b421a4468286ab049629a463b8ba91582172a125cdb50d961b0c1dd87091d2e1a1421882ec815f36d409a81110fb636842278ce704961c6c36586c5015e29bc5518ac30e1220743b0876b0092013c5588a170c2e2d0a057cdb504961c6c365844f026a04443ed8da10b82294c4908bb90d2234146968bf10a1a1aac25a89bd141a2f642a880af0ea60e024dec95b193a0fc480d471b9b6a04d408887db1b421c1c7ef8bc50ec21dac5378a6900e201a42e08bb918ee34143d385cd01621c6a125c44f1b6a04d408887db1b4226b436289bd158a1c24510881d154617045dc86911a0a1434058824b0d5603e2510c1111b6a2b14384844f0f0e28845e089f70a1a22443b0876b0f91288609a8d0502e202c45104ac582221f6c5378a690b822ea46828ac18162354a4decdb5022226b4365844f19ce04d43ed85cb0ec21dac51c8a33182e17045298bb915762a5c5318d051a5a2fc4286881d0e12092c25a87a707ba0fc41f9901b1c2a2d0a4d6cf3d1a9119c60668db5137a19c436889ac937b0e9c6d08e6109c624641698b2f0b160c6a4d6c3a7089e2f8c2598d788ce30e9c27a8e4f1b4235742c5800f1caa)) (q (ReplayFast.packedGroup 6 0x15746868541081a24fc27f8c9d0b562d144d2898f06ae0d6c19882b10af214942d140a1801a019c25180ef014213fc2a044fd801a11a40508bad01ab08c42c280d48143003403384a30f7603bc05085331da21504008893f10a210342d58b671dce0d6a1efc38d0727003407784a3086e13f423487bb0a1a15744f989f700ea16ac5c38bc106ae0d6c759845d1322269c1588331105a3c821a1c00d071a03bc251833f057e3044405834307be13f418e8067072624d46404393801a019c0b081550bfe0e4a27ec4371da22d221a1c00d071a128c0778c5b1916320409181610bfe1c541a1831d00ce0e4e5d68bd10ab90d0e62d843708ca02bc7698b1c857f0d0c1c9875d057e0af46f68e2887270e746648c5b057637b21a1c315062e10dc033855c867f00341c684a30f7603bc18f8357136616ac5e789f309fa304417182e50a660cfc5a483e307260c7415e82bb0e520d0c00743938726003219fc341067e1ca42798ebe8a67003403d8d0c8a6312cc28444fd801a0e343dd80ef09460c7c1ab89b3179e16ac4f984f307260c6a279c4370a190e4e0338d0c83b70e9c15a82b703b6316c6f68e4a871b04441d38ceb1b120f8c58781db9822316c1d382b9056e37b4746839b101214dc19a8b6903b6203a188cd8f074e0c447468369161e0cd4527887c86230e9c6f682b704822db4597838d06290ba608a8e55074e316c1b48b0f1a720cd4199838f07260ae415b83e30e52076e007875703b60ba41888064822b0e9c6758114822300341d38ceb10f217fc08883a711d6120e658880a853f090459741f58ee20e9c0fa8123025204bc1b0829f0966141a218c00d0d0a1a94635442790c2221c45e4415801a15e44328a3e874b00343ee85c50b863a8c290856a853f00344f989f7168a3f5c2dd8afe83eb00343b881f509260a7c25f8847079e03a41d28a450fba2194202cae911790f3e1b7816a874b003459e80dd031e153400687211d8607c44b38c77190a15ac2c885210b921b5c709429f83ea1abc1f6829f001907d600681f5097e141c4f98b871132226c37d8d9a83eb003472681f515be15345298bb903e22fec283429f8fba120a0fac00d1c9a0a7c0fa8adb0a0e1dc410e8fd686df003449f8941168a2e3c57f8bf51afd077647885b4822300340ee8e5510f217fc04c830d074e20f41a7875d0222202a1a7c2b90e89044672a8c5b074e207c088430d8a7e003214fc00d053e05ac49f893d12822d1460b8c7115fe352c2e5429f801a0a7c2b58a1514262e1c60b8e4d0b2a172a14fc00d0b22166c2e58b9f170e28c20fac9f703ea0a265e0816a843b12e445a88b1189220b44308abb15b222520fac00d13e627d45c38c711c9a166c2b541dd9caa04540d6c3a70eba0ae47838b6c822b316c1d381119c9e1a9a080c861108a406a07ccc39043903ae4218db2812f246459783a706360c5404b82b514bd039e248849d138503960928e1681a300540cd40cd814e07fa048c7610ed624a2027cb8f030607ba006cda10bd604443bc800c802729bc383400d9b4217bc00680131b6a1b4c07c4013801a36d400980e51a01004e0068db50da61c1c00681330da6002408880131b4229bc53485c1191e31dc759816f02e21dac0738f8f008600fc40d85cf0b9209ec25b85271ad63074113400d9a1e004c00680eb009e02446da80f91a0a1b2c3628bc1061a29a47af4091802600340758111009e36d407c86cb0d8a0244084844f09423904286807100d227cc4fb8b2b1782388c7598b328123004c0758111167e12b4771868880c708d4318400d8222004c0278da1001a035c468803b00c636d407c87db026a341436586c5127a2f3c3b0876b17622a845408b3d191a28f450f8115132e15fc2f2828903e9018e6d0800d11a2022c08080d7009e004c08882e302b636d40d680f9167e1b0c27a8091053a018c0ed80d103ba19b431380cd1baa228c43b88c7068a0e92066c3cf019a1f2c1d78d4083bb36842aa40d189ea1c9c4028857074a1e8446e40918116155c14f400d8222013c6da81ad03ba003407c86c30d961b1406887db079e15bc18686130cda19341a78589161a02421a7c58318d50c360888013142e348c5f784fc81a3013c6da80f90d86077400681ad01a215ba07cc11100261c1c53785c11a6e3acc348876b166e149c4a58fde81a30444009804f1b6a038427a81dd001a06b407c830d0cda1934068430d8c5230bc2c440f989ea013c07c864b12d619b2066c111019a004a0eec111002636d40278da100ce162c05481dd0fb604d45e28171178e1b2c3628941179e1d843b58b8f1542348c5408d530c3204540f6824d809a32320eecda10b1608ac033804f0222004c6da81ad03ba1eec084844f049a33f40f9424d92ce2e3c5e089f502e60d3c28641dd9b42162c0aa81110026013c07084f5045602a4033829b0d8627ec5e28fdf01ce1d843b5812f0f9e31e2006c04f0222004c6da81ad1b42003429885350a6609343ed830d06de3c0c1e78611080a1ca4426865b03ba3cc2202c11110ea10541e988a3080a20fc200831c882b238c45043cf8222004c3dd8d211fbe2a8c55086cb0b822e5c69b8eb30d223ad21b7cd170e590c366d0856c851310541c0424d9b42003429985350a6204440098db5009e038427a8809049a16a4308829f001e) (q (ReplayFast.packedGroup 6 0x1a4c27980ef0a5614c43d887c30b2614d449f8bc113ee38e460e845d044a049c3db4535801a25447084531801a01d403680ef09d22b0c6ba845d122238e44e4860d13e6111431e85ab10c20fde1fb835a8a57003407781730aba24fc22285ab13923274521898f0c7615ac3b885250b323fba27fc44f1da10aee00682bb007200d427484fd14de01d438487070d0a1a1c34986c309e603bc5e681231e2e285c3668c22857700e415d803489fb00342a0850901de27e41df8b9719250aee70d82bb09e70efc17540398eee00e2089c0471692044a274c00d177217044a88e38886708b45a4442588ba2722089cb230052044c5fb82e70dc2067c5c442d99dea0bd201cc039073d0aee299844f181100e6006803911d600d416c80ef05761284682893f17822cac4fb89090dde10cc25984bb096a10943fe868511ee094c108808e884b113c2124433826a3cca15dc2d900721acc15d807b0a66113c4a08b8f1bb50dc603d8cd685b3003401c88eb006a0efc16c80ed06e210c672d8374884b00344a08b8f127a305c49f8b2b01da04d403d8e07031207c462489c312ae103430681cf0aee1a3c2a68ecd0b9110360068767127a305c31f87711fc61c821bacb1306d22c3c39487a106f10dc6682893d176204d42618e7685b31acc5898f7318d500e601c82d911ca0e7c0068343094603bc01a83710c3e24fc6824371868600d420684b303fa01440b2c0671fa1014600684b5097604d425187bb01de00ac49f893d128216ac5c38c1718e20d5c1ba837100a2059430585490ece15ac2928b7a82cb00343dd80ef0b560d6c5a281350d6a0594346869f055a1b942074051801a15340288c130b9618fc33b867d0d3e1b920fec6ef169208b404782990dc207f46b2440d801a0d0c07780350646019c036807507be10dc7e486e1160a35921efc4a30f7614144f985ab170e0594305876716f50c8e00684a30f7603bc015893f178216ac5c389f71ad21ebc282850310a231245688fed0ece1c8216cc039006a096e1cf81dd801a130c25180ef026a1fa477a804500da01d40b289b913e60e0c282850310a23b6a0b2c00d0f7616ac5a283570d6a0c8c3468fac808b130c01582d9178227dc2814039801a00d402281dd00721a94252894715be059447286ef073e04d46828bcd127e2f042598b2b13ee094c2868211053210cc4318c5e82cb129401a84c3179a04d47e64039808a00e401483bf02ca096a1ccc9b90ff62e1c57482f4871b0034291852117c10b6609a87e91dea00ac49f893d17822e1c5d88c17171627dc1c2850510a20b6417a874d0693003416e89131f950bd60068b9f0d3e3ca445e885b11290b6600687e91dea153416c85cb05ea354421242f5801a1a7c3b88c0283bb003402280ed005207741df825b97ee1ab43708d71160a2e2446481ab04b634f414b41fb801a16542cb8b9e83bb00340768165007106563768e69175a3f4201cc0471692044c0e98b05059600e404c8d7082cb0efc6928b488227011c1f18029160a355a023c22d0052080c14c4045806a011c08984b30089044e03d8bf113ee2f040b88135073d011e006844f00f600d47688173196e127c249894109762e3c62481f3073e060c09a876708623f2c1e74045801a03b4227807b077e0114377839f026a0b6c5df8171092625045e08b8f13ee07c40f98d2d036a060c4e4829d008e063c01d8164808b003407480dd089e01ec26182f517e21bb44fa89f7171e2f040f88171036a044a01ac38d006a1ddc1d78e5f001a1eec004807b01de077434c8da50ee229945378b45170e17045298ccf0b4a05ac29280b703f604bc02281f10ece217c491819483f700342d280b7120a24e40fd8144868332041b0834110290d0e006844f01de128c76842bd8d86340c5bf852b03aa3da215dc6b317ed02863568d711a7e2c1444f4035806a1ddc1d940358eee003401a805701420e3407782bb057a0afc40088030da227ec383831b14de30442e08bb907c62bd47748469193a0cfe24d86b6857f00346d78c5b069217fc0b08c8106c2304463383e2857b36bc02b8c5b11d6202c400875d11a63afc0aa82bd067e1c2c27442bd87c60af462e42bb814200d41c68437169211a415d82bf1002200c3688be30e0e12fc53785c117722bd457184f2857f00341c6803501420aec5a4843700ae316c077880b11be17fc0b08c8106c20c7c1a08bd705ca1ca439582bf09423dbc12e42bf801a14344f989f90b562e5c1ab87090e0e1ec434386930d9a384a15dc00d086e015c62d80ef11d60afc400875d11a60aec250850d13ee2f040b78123067e1a143858f7514c10cfe45288a1106a21fc6b8829a857f23ac40540a18eee028215ecc111a55028601a838d0a662f0453489f70142200440188d3089e14cc5e08a6900f6390458482bb91d61acc79f88a081ab1acc13140a1801a202c47588df0e121c1c08b86931e3500d63bb800d071a128c3dd80ef067e0afc60882e301420a84181830506b626cc2d58bcf13e614cc01a875d1006234c1cc82bd1d7e03541f14035901600d415d8ded0a62320201ac00d18b6322c640800f02c200d42ff8717041d0286006838d01de128c19f82bf05c630441a188010eba200c46983990e560f7c18e806709fa0f8c1f280a1175a02a4006875d0e56200c25187bb01de) (ReplayFast.packedGroup 6 0x2a2c42b4025804a0d0c0178c5b08be01640b2805480b3316c0cf845f032a07541428fc280ab00340178c5b07ca12cc01287bb09460d0c01a80d700aa01646a880db0c0e211436e830d171a3144097812910d210f414b89c881b7036c21e82bb02da11ea06dc50503ea27dc097828880b3003402c88450a921b744618ae715d231c463b8d4c80b3003434f868d0f76128c01a80d70c1a290c4ba80590a0a10f47948c4902da036c11187711c220c9c52289c482db24fc49e8b8717160bd202cc00d0d1a1a7c30687bb094627cc4fb85ab168a2f041ad816d01b604bc26389110b460ab44ce4055801a00bc62d83e5096600943dd84a3006a035c3f187dd00aa3544390899300b235fc000812f056223140b640599fb6003202ac7dd0fc600941a1803501ae01542a486dd00b210f410e812f02520aa414bc00d0a92257459b81cb0a4a10b210ec00d02da24f44a08c1718e202fe6a585c880b3003401a8025068600bc2598c5b07ca015434f868d0fba1f8c3dd84a301ae14143b889f30e42114c2d58b4513260d6c2d18525056100be0128343005e019c7e8800d005e00942518343006a035c21b8b4908be11a411688191ede0abc02c80bf1aa20e4a0fac00d0d6a0aec51684bf1d8902fe0068025068620641d9868d0d3e02fc42285490dba07d42e785c719aa15e4630845283eb28cc63b8abb15d2221205fc00d0d3e1a3403a806d094600d406b8f5b0c1a25d448882250252087428284bf16221dc4006869f0d1a1eec14b889515be2b6c05f8c7703e90a5e006869f0ece027a10ec00d13e627c45a28917182e315c0fac329018735842e54059801a00941a1845f103210dc03687bb094600d406b87e300b235fc5168a2917722b6c28284bf1c990166012834308be20643ee87e3086e1eec251805500b212fc10e83ec80b3003434f868d004a0d0c22f8819086e1eec251803501ae14144f987710ad22d1422985a280ab003434f868d0fba1f8c52182a8805f00941a183b3006a01540178161100606aa017c3b3004a0d0c02a802f0f76128c01a80d71b5e0aac49f893d178216ac5c38b8b13ee0d6c1ab831f052e048c097812903560e6c3ae82cf0e563afc061829b02ea1b0c6b881b50c263d8402c81f4852f1eec25182d9097e0c3414b8b9e861b152436e8c1285b31414428843d05b10a5e006869f0d1a128c25c84bf052d0aae00683b300aa00941a18daf005e02843dd84a3006a035c0b680db024604bc0d5875d0e563afc06280c307360a6c0ba82cf0d8635c458281b50c26068402c81f50c163d844228549085a2b4c2c7842a83eb003435a82bb145210f425f8847125d016600687bb068600d406b868d00b100be01a87cb03562c1401741ab9c9e32040628b050355015600680250f76128c1a183b3006a035c21b8b4908be11a411688191ede0aac6a882af00aa0c340b6866f127e2f045a28b8713ee169c44c85050a4207d2186c00d1032048c0978e4902ea1b0c6b881b50c26314425f82bb1ec2288c3b38d7e857700345cf883b0d690abe006822d018a009c08d8b051dca3f0a155c0250686117c5a486850f650a5e00687bb0c1a2c446248895055607d6459840e80b3107465f8d610856114c4ce40558f961f8c3ee8cd502da24fc5e08b8713ee141425f88b1112a20a474e4025801a0ecc01a810f1a6a03fc6f6803b05c60d9c15d8c5b07ca0ad46708cf3062a019c04c8bad061a015402c84371ae20a5c10885870c2218e41b2800d0ee212cc06b831f07220d3c2ea87290e8e1d7c42083c903ea1eb47e5892913260abc1d2816b025224442928c9b142e20ac0c68024874b25045e08abb13ee2184447850683eb00343b883c903ea0f3c35a84931446289c5c58c7115760e9421343c9801a1a3434f8a17013e24a43ee8a4508090aee17183b31c9e0e6c3ae835d01320c34767834e806b1ddc0068035001201ec1e482bb01da1a6c7aa42bb801a2fb46d28a6f0b82294c68682bb00110f2601a877702b90aee0058e7282bb0f2447885fa807304d439240358eee003401c815d0d3600d415d870914de17045dc8d2d1e290aee006803902ba1a6c01a823989d234220e7c1f303e2075c6b681cf009a15aa0ebc1f303e235b4320856a82bb003415d8039006a057426184bb096a14040eb84a309363d6462489c912822f045558abb14d21c2438386870d26290c31e88610ee22c820ebc00d077e13cc3848a6f0b8225444e4849f11be10c20aec039057600d411c837102ba126c24781d700da01d419e840b1a5a2d2c71f89f8867b0034247849b1eb2270c64e8edb127a265c78b8bb11675075e006803906e232dc6db8437087a1a143438693139237846358a43119218e4731415d801a00d401c823906e20aec1df84f31b6e1c24033806d00ea29bc2e08bb912a234140b7850b1a5a279c0918437126e11146aa8b13096230ac1b484691f1a0f8c1658b651986398c324815d03ae378211cc00d00720aec01a80e901de13cc3848e1b14de17044908bb912a23cec2858d2d1336279c21b8937088a35542588c2b08d211b47c683e3047205a459d4239801a03bc61583bf06d22c4c6618039006a13cc3848a6f0b8205c409181350472003407783bf06362eb47349005067a174421742bb807200d415d852b801a12d425d84e9143629bc38487070d0e)))) (q (q (ReplayFast.packedGroup 6 0xc9e290800c86471a4c00643158b2e0032186c57700190bd6347800c85b31a3400642bb8d0e0032071c0e300190abe2be800c855b15ec00640dd81ba0032155c52300190aa62bc800c81eb03d400640f381e60032074c0e900190a5e292800c851314a400640f781ee0032142c6990019096e34d800c84931f0c006421d8f6a003210dc7ad001907f63d8800c83eb1ea400641dd8f7a00320ebc59f0019072e2d0800c8357168c00641958b4e00320b6c6a50019059e2d2800c82cb2d7c00640bf8f7e0032012c7b900190006006803501ae00943f7811d077e00044758057073e02fc37782e702ca04d477f8d05127e25045e08b45171e2aec4fb8d2d02ce01ec22782db09fe07c40c481f30922039c3c2824918922ab4555840d0e6a212a0b3c29b053a3dd40e9891c82cb23ac60640bf806a009400088eb017e130c08740bf801a00d4012811d000223ac1cf83bf01ae059409a8d050b1a1fa45e6893f127a10f42228ef509222d145d88b8b139232741c189a5063e0d9415b83790232218c05488bd08ba0cbc42180bf0f122bfa0b2c035004a0004475810f801a04741df880b01b7003408e83bf0eba3d9419a838f02ce0d7205fc00d0d421a3c0b5893d1282305c5c58c710166290c3c2884719ee22f2059c00d0a921b7405f4001801a00d401287ef01ae1a94252800101661bbc1cf81351dfe34145e6893f09662cac6e3829a816700d406b84c3021e3f32000c39f000201464728c0c80030094252803501ae043c25c84bf000201444be8b2b178227cc0b7850d025221442124051801a01d4036803501ae043c25f84b9094a13fc352825300a205bc49f893d17822d1460b89f70a1a214405986d713a5014625f84b90252036c2124001801a00d406b8025021e12cc25284ff0d4a04741df800102e610dc49f8b2b1196094c0c1821100a1043e00684a509fe1a946378b73179a01b403a89f313e227dc0948b2b17162f046d88911018e094c4b88fcb0fc6210c71088bd0dae21a41144001801a12fc25c84b3094a00d406b86a51aa204740008123025e04a408789c918920f6c59b89a300220cb408c833519021f2c0b2897d0ece3f5a0b2c00d183a1a9459b85250eea28c412985f104520a5c2bb86d70576171c2a58fca821f003425286a5105a036c4bd897f15762b7422340db801a00d4094812f097e12e425286a501ae232c129819117b224444b882290c160aec3b38fca8003003425f84b9094a00d406b86a51aa205ac49f893d12822cac5c38abb1196094c06d8001021e27244ae81cb1ec21d9c04c410f801a12943528d51021d000600686a5094a2cac1298b870002043c4e986091d35043e00684a50d4a2e840c983f90f5a32bc5ad40db801a25045c786a51c0e1d9c23f836e81870efc18d402b801a01d4036802b094a1a946a8850713e627c44fa8b2b168a2e1c5c58abb1196030c77a86b50f5a1a8c36b85af1155030e00686a50fc61f7439089110af615a42d040a1971630f47b04099801a1a945cf87ad1f962cf462488690436375c44b4055877e3a34640845f066a241a028c0511ae22c1404c820e80a30a6c06089068057003425286a500f6113c28389f313ee2cac5a28bc10be21d9c0b5812f02523f4c6bf4025801a00d406b802511d61acc01586ef0e320e7c0288059144a0154227837109660a7403d8533036a10e202cc3bf1aaa03fc45288a11a76189c7b2883e80a323ac1d9880109ea015c46c8e4f10ee21d469a8cef07c500ae01286b311d600d406b802b09860dc4028402b804a23ac01a8055073e01ec01a802511d60ecc02b8c5b00aa113c06b802b06e213fc299846b097e126c4a089c9171e31c404681f103e6075c6b68b3117f5015635980518ffa01163598d71160a068410184331f0900ae1d986b311d634d445288a105c62edc694887f0a31009601a80d7004a0114472839f0056019c03d806d00ea014469a8055096607f47e8405587be10dc7e8405180b20744770402b806a035c09a802b12822e3c02a84b3097612d40288d350076016427f844f05b607c435789c9081a332a02cc1fd18c9015601a80d706e20c8c69a808703a230b2022cfcd001a011401284c3006a035c3f4805500b2124c24f80a10f7e1eb444580eb117a344457640a1801a130c3f481351dea01b435a8d1114590166006803501ae01540ee80ff0fd2019c26183711aa2016430486d7160a26ec21b8c5080b3003401a80d700da130c3f481351dea015402c8d5106e2077469a80a1086e3192050c00d0f5a130c3f481351dea01b428289f113ea2ec460b8abb070a028441588610ece211c1a440a1801a11840614059857610f40fa4055801a130c3f481351dea01d4036868d0d3e1834230891101420164249849f005e2b945748b4518ee0152050c00d0d3e1a343df87ad111232fc6b088bd1de6172a02cc4c30fd23bd402c85050a0621441cc8c4906560e0a02cc00d13e627c45a28c1700ab168c2b285ca808b009412d803501ae130c1b8810f1a6a00ec0e880450dda06542f98e471691011600684c3006a035c09a87e900560114186893f127a124c24f8b45171600bc66f86b50f5a222c07588bc805f0034346869f111a18346bd88bc804b00d41d98025100213d447286ef1c9e325469a8343164607f405081ab0e3237b456a865f0062) (ReplayFast.packedGroup 6 0x298c6db816f0d22079c62585b913ad017e3978832803f017c12d801f04aa2f9c18381f5043a03b412d80f91a5a018c28484b506110c1e076825b01f2358c0b9816f024e04b418389f313ee2cac5a28ba904ae065468a8021166d0c1e71c8509166e0dec00c84fa84ab03b412d80f9060e08740fa83190976095218cc0ed04b603e4248849d0613346c64e430781da096c07c8d6302e605bc093812d060e34b425d89f31c362d147c7801903290c1e248849d0f0a312459b801909f61dac3e84255887a2fa207cc0091b6e1c24038806914de29a42e08ba902de15bc0938b3701cb1d843b58b3c803f017c12d80ed04aa007c57e80e501f20e9c184830704d308c410bc1db062d03e607684a103ba03e412789f313ee2d145e08ba902ce05bc2df881c81cb007c12a805f04b603b410b84a103ba039412789f313f22cac2d58b45172e094c1ab81670e0a19ec23c8882849f128403185090a1a10f4389847508e62d44129421781da017c12d8afd074e085c78c8536842f0e9c00f816104aa017c18382171d1a23fc2d440e5894207740728b2b0b562d14129835702ce11e433f888281cb27cc54c810d14b5007e02f825b003e1b4c6268c3a803f095402f801f074e0394406821711fe093c2d48b62849f0e9c0af826905a6003c15b84e0842f0e9c12d80ed1c361c242598a6f02be1704134874b06c1039612d80ed0daa1db42628be5072e29945378e1b087a2cac5a28c8f1772206c07285091f1e1e1400a8019143e093c0ca81cb042e07d42c0425580be096c076800902120ebc3848a6f14d2298c6fb85c118ee2e2c1a386d51e16025c2898437165e11a412a81330fae3eac75e81d90b2e0ab4038891115a228440d98f3684ab0ebc04b8513165e0ccc7b28537075e144c0af8b2f04d2246202fc39100be09542ef42f19a5a018c28584b51939095607681351a0a166c3b0876b178207d449489f71a5a018c64e8491096a2f32031c445093a143202fc05f072203b403183a706120c1c11881db04aa0c5a118c3a718220b8c172838f049a1ca41b2879905e20adc1f1800f04620cea184c3a70966168c62d4307874e393c13481db09c109a61d3859f04d20ad44ec858a84d30b941d3859f0b420bc415a8ceb08020d9419a8c8280c7177c1c880ed0942077403187cb103a2a6455185ab0b822ee41ad817302de3acc2868017025e113c7c7406381da0e44250830700be177c07c84f511c21bbc0ee8c9511b221dc43a826900c61692183c0671e3a23fa134c87510ee1bbc18383e304d21c8c245426990ea23843948561114a21341348610860f23842148839109e0c6447b8af90e51018e25080ed06120e2460882e5060e0f8c42b872907ca3f2431880630e56113c10880a91c821434034807113e62cdc4c88a1c8b4b374c60882e50917215c32c848a81f307742bb87d701f109361d385a480bf0e44076805f136e2ddc5e08bcf093a12444fb8aa1188615bc6248a5880bf0e4407685df18762f045e789f71542310c2d3824d11c216bc02f87cb10122074395876103ea1c84494898b04c916be1d384b316c6342c5f885a9856a0e2c662405f874e16a41ce836105a62da419981630b16155c39f805f19c22c4c1f18cf50e5116a61d38c1105ca167c46a82b510ea33ac1b28729066a20dc641424d987624f45c58c17182a131453687d7192e3eac3b0821d03ea214c12645a7894207743b586a904c916961c78f648b47342c15a831707170e9c1c583648b430e9c172859f160618022cfcc11074e0f8c6c4859d874e0f8c360833301820d9415b8118872303b44778391021237cc0ee85df0b371f6c30a8d048b331e5419844e185a6350a1c8c4e113a9025e6a382b5075e0d941c58391012d165e09980ed02d624f44a08c17171e3af41568dba8b2b27bc1d784e51ef62cbc19988771eca20246c088d489c303b40ef89b7179e2a842ca81dd103a1f6c2ef4489877633ac587836909c20de42448d448b2b23bc6fa400d904600322c9c637001915c62b8800c89f713ec0064397872e00322c8c937001913be277800c88af115c006458f8bb200322c4c9ab0019161e33a800c831f063c0064407880e00322c2c9d30019160e3ba800c8aff333c006457d92a200321d4c3a9001914ee29d800c8af719940064579919e003226ec4dd001915de3a0800c83b30764006402d805a00322b7ca7f0019009e013800c854f0a9c006456da03a00322afccbb0019031e063800c8ab3405c00645578fde003208ec11d001915564e3800c85f30be400642218442003200fc01f0019154e547800c843f087c00645479fca00322a0cfe3001914fe613800c88231044006453597860032298ca45001914a639a800c8a4b3f5c006418b83160032291cda500191486636800c8a33337c00644ff922a0032263ce4d001911fe7df800c88f73f2c00644619e2a0032229ca250019111e7ac800c88733434006442f8d6a0032216cd91001910ae5ef800c884f35fc00644259abe003220ecd510019103e4df800c881b37f4006411982320032202c5fd00190fb62ff800c87bf180c00643cf8d7a00321e4c88100190e9657f800c8237046c0064399980600321c9cb1500190e1637d800c86df1644006434f8b3a0032076c0ed001903be077800c8693165400643438b360032195c69f0019)) (q (ReplayFast.packedGroup 6 0x2fa45f182bb064629ea13ac07302de04940b980711e16244474f844f03ba09d45f48be317e20c8c3678f8b0ae109d625e84b704ee327424d8e8e80e7113c4a08bc1171e27dc5348bf10a5e14343838f930e1212dc36482750646290c0f783f11391016e0d08fa6808b011400f86b30016016c03986690bbe2abc17580d70ef22fda175c4c3026a16342cd8bcd086e10f42228c4103ba0b2c23483dc80e7007c02d80450d66002c03980dd0cba2abc2618bf113ee2f045d480af031e1bf479c4073808a01cc4fb8bc11a0a177a039c00b003e016c02286b317e2130c470807280b7011400f86b30016077c470805b04e313045f889f717822ea44db8fc701ba080e37e81e39a2a076e3b081b0808335c410181a10081016e33487191b7e068480f88a0808b1de400f86b3008a23840f1805b03b619a42908719034236fa0edc045003e078c02d80ef0d6623841a382eb02e2076c1d38b63056a0e2c74841e391c21acc039405b808a238400f86b300160d1c0b78bc1179e0bac4fb8aa10cd223fc62185df0e321ba46df81e304e20684171843716923114285850d08d2016c06a83a712990bae005844f008a238400f86b317822f3c4fb8aa117e214bc28684b3096e177c06a81db874e17746978d13114a2284171808b114e402412f831705720d7c404839c81ab07743b5849b07122072022c01f0d66002c02280d701de0e9c1758bf701aa31ac227838f045a060c2ef8691031e02bc5518a5317723ba45f881f30972076c4e48ded07ca0adc1f18c111d210bae00f80e901ba035c359800b098a0bac47f831904c608442ef81330dc6306c13f8f8f130e010c63b8d7c85d713145f889f717822ea405786fd1a6502be3b082ea808b007c35982ef076e19a447f85df15ee316c2128aa30b8205bc0918e490dd601140578270884b1acc2bb8a750bb90ede177801f071e05cc0b781230bbe1f5c37881db13ee2ea43b081b11039076e0058ee917e2045c25984b9074e27241f286c10462076c748438f979e2a842ef8577042f0e9c2ee82e30116085a177c00b098a342c177831902de0d1e09985de863319a4262893d178230544fb850b086e08340da8c970bbd0bbe262844f17e232dc4fb807117822ea40b7876101720bae0d8881d0ed625920d8c21d03ea2cf2039c6ef0199002e00f81b100e62d640be800911da002c03c845105d6139c24b80ef1b3e2c0417785d312821a1415d83230d8618fc0da8b8f14ba0a740f9845318fd0bae03981b116b2002c0048079063203bc1e182eb006e178218cc1b116b20024005807902e62f0453482d38e0e0a9e36885e083631de400540cd8cba1c62005c073019a0a9c169800b11c63ed46fa8b2f01de21dc62380f88017007c03980cd054e0b4c004831901ae03bc1dd800b0a262cbc22d822d04ba18143178d1303610c663ec800901f20aec191834700d201c418c84df02de285c09386cd12223f7c3b0876b03ea1c821a3c17306331d843b58bc1179e29a455087070ade370a169c1df11c60b4c06b80ef09110c261918a1685a7077c471813102de03e45e08bcf05760c8c5348aa11f26348c6fa40cd80e6007c2ef88ef16b203341698df4819b03346f982d381de07742cd407380e60b4c3bc811982fa23b408c42d385a601ce4ea8073054f05f45f64073803e2754084807301ae03bc08782a711c61652153ccf114d231dc75e83150e65043e1d785db012e3372039ce95001227540848d01075e0d1c6788a6f0b8205cc3a58dcb0bba0b8c748401f803e0c2412d831900e60a9c6844073803e01cc1848319089a043c46f880104b63b6480542a7889a03b42e08bb9054e0bc21c4c67919390b4e3bc82d280e7007c076830904b61de418c844d071217843688705072e2f94537807300d612fc2e087850d6205ba1c4c44d04b6338a19dc6d5098a2f9218cc01f0612096c0768b0100110c260878b5885a723ac7cd8119876e38aa087c779003f03b400f810f0232096c2f08d631a09092e3c28e388233007c5ac410f803e2d6412d83b30632015c076810f11be1784368870514ca2cac08c8c5b0612095c125833a8233237c5ac825b0da21c145378bb9191e17045328b4516560ecc0768133098a325c0b58f331c3200fc0338b27093a2dc47c780110032072c2ba81190eba0b4a08ccb131eca0cd408c42d391be0ecc02b82d31a3e13e424084851b121e9408c872901820b9410542d387661b042cf8ca505a62da4199893302c50cee1c7833a86130ecc02b84a106760c243ae433b98b63a342cf8ded056e0482087c01f181a007c1d985e116b2096c18c805701da1b443828a6514de29a45318b2b0b82323c63b8b8b0676202c3e5875d0e560e4462d810f04ae0e24125c70514de17042128e8f04950e4609984c5192e29ac0b585cf1c42214c01f878719190cee00f8b5904b60c641d985e10da21c1453785c100ae03b461d8c5b021e0cec405838f8eba0e2612682b902410cee3828a6f186e1092087c3b30942043c2414319803e0ecc7cd8e5e8613036c589430784b62cac2f880ed1c461b44146877f0b9d0a36076825b1656094c0978129166e24141468b3d12de27fc421852d184211d42c1425584b617c40768253055a04bc2df8b61120a21144b78e671841079e368825b01da1c245328b4502ce0ab42a38a6f0b82) (q (ReplayFast.packedGroup 6 0x12ec26081e306320f741f883f302f60e5416d8a6f00d217040c78d0482f72574525817b14de299c5298abb03de406c321886082f71c1c38482bb0dce18fc31e817a863312d425d81dd0ed6126c0a2cc89103904b60228145003e004c053800b008a130c1f08d2d0a16146c2848437088a23fc0968a99154616ac5a285c10632104607781dd091e10e4682816f139232740938a1f1e2e006400b819503560d5415d8982825b1f642b78761103a08740ee885d0e420f74489846d08e222f4576892107060dfc09682dc87c305145f841db93ee27e45d48b97072a04ae0ed812a876f0aec72843958e0e1c2436286cb06bf0c8c521434795662d0c80d83f91391085e25883d507e62d0a009c7790025013e1ea841910c21dac4194013803e004c027821686330f74234866105950c260b08e4885d71fd463582051a6a19847764269874e09a4746414593ee27e45d48b97028904064ae80ab14de299c5298abb0201065e792881c828b02ac05740b5834e2d92055c7070e120c8c78d404f8026007c07781dd009e27cc4fb8b4517822ea40b78173103a00f43bc814509ea0bac005801301de013c4f98b4513ee2ea40228bc102de05cc01e8145016a1d843bc81dd103a1dac4fc8b970b56007c69b87071c36171415d83231506373c52e878d015505163b581dd14b615dc057893b028a281400180b7082102d6005804f13ee2ea43bc81dd103a03bc5e0817302de27cc5a285ab0026007c25980b5032e0bae1758b4f0b7e00640d541978ef21dac0ee84b9097e296c0578f671352264c6248a05017a126c5a940b58016013c4fb8ba90ef2077440e80ef008a2f040b789f9172e27cc2d58013003e34dc38387091172171415d83231b9e297405b80ab815618fc31e849b032d013e07780130016007c0278bf10ef2142c284843d088a123c64e8c49125602d455185c102de05cc01e831900fd02d62478a5b01aa13d4175404f81de004c005801f0966013c184816f02e6048c03380b501c2199c35c820703423114724828704c103867818d3e816b00f40ee8ee90972038454c8aa30b562d141f4849b193a27244958a03063201fc59b80b5016e154c208431980060d7a184c4b303ba24fc4a08bcf0b562d1455d8aa10ed620743bc876101c20bac33c85270f9e27ac5538a050612123c239835686131c844c989a909aa0f5421e8419017a000c6838355004606545908860817b390c20880bd06610bae37a8161021b34fc1038e4881c33ba425c8a5b021a126c624404f83ba03bc00980450016007c227850d0936123c027816f1b3e34dc07087130832105c0cb80b71b9e16f42df8fde832f113c0ee824d064605a454c8a9b168a2aec0d588610e7214b4501819682d30c8c227876b032e263c50182b10a5a05a2126c709168e059a0cbcaa7129e0c8c590819b02f721844b481ee81c334dc0778d9f02de113c286848f093607740708ee91b9e31245b380b5016e296c4c68a990b562d141aa8e430e7a06aa027c1dd12822f045e78b8f157629a455087070e121dac40e88b906461c4c20c841710c207bc0f88833002a065c5544013808a013c074817b102e004c4fc8b971f260c22009c17b0266048c126801f009e03bc06b80130016142c28d8389086e23fc2ed846905d505ee02780ef01d20374009801f02f605c43bc8f8f04ef00ec2ee417b849a007c02780ef01ae004c022800b127a2f0460a89f714d2146c284838911fe0e9c2378b1319e209fc404817b0da62d8c1db83951989093600f800b0026013c07784c50966035c3bc817b863239541a3412b903a1dac293404f80260114005801f009e05bc0b981230266019c13b812b02f6142c28d8389086e11a412682eb85d60eda126c3a70a6e093418d42eb874e0bac1f084f882f7002c0228013009e05bc0b982770256019c0998123003e27e45cb8f93073a37641db817b06131c2415d8308876f0e9c18c85a90e210e764fc8b971f2627dc5d486d50eda02bc1c7c5790576290a1c4cc430a16142422283dc8257049409581dd0ef23e3c00c80170712123c716850887130774099838f05de27cc2d58b4506aa06ac0ca82bb11050bbe6218ae304c909de0058045009e05bc0998173003e12cc2628dd905de09dc25b838f071227e45cb8f930e0a15e415d8a16871f049440b835f8032005c1af43899daa126c132435f83ba26940b48a990b562d141aa8599035505a60ee876b103a1d84494878d0f1e35dc0d5404f808a002c00f893f127a2f045e785ab168a30544fb8a691542310c7c981690a16146c2848445009e0f742378cf10b5e0c640998c7486332034175404f83ba1dac247881d0ec23274027892882d30114005801f096613140b48d0106310d1e1d383471dae17721a3c809047d0c6640682ef8ef20baa0b4c4b7098a2f045348f9313ee310c5e78aa1127e2d142d581dd0ed620743b0804f12522a0c06a8264809f1e343c7816706ae0aec191849b1395004e022800b003e113c13a80dd01d2004c5f48bf10d0a0aec19189f50a422864027401381de037406b82ef02d209dc65e801285df12dc25e84b300e6113c23b877902e20e9c37e8b131566272440482eb0da637047478a6f14ce0fc41f98a53157621845a1864303dd0bae1d38cdc84eb01cc22784771a021de44068e9f0e9609d438883e51daa) (ReplayFast.packedGroup 6 0x3c067822080ff142c4fc805d972e148a01ccc950eb60f3c330862b0ae5007e1428bcb026a0a1425d84b500262f0427f8acd193a127c41683ad13e627e45c38b970a222ffa009ca690a45002e0098b59001600e400f84c100fe1b4c3f5817e803f01fc09680130072002c00f8b5900ba12ec25a817f089a02d403c82db07ba2efa05ac01f00262d640bf80390016017425a84bb096601fc09a812d016a237c0868f0301c20b4c5e08d0509fe32741f282f910420b7a17cc0d707260da41bc80cb1a750b4e05a801f025a0434781800b00262d640bf844d0072017425a84bb0966237c4fb8a690a1a0f741f282d305bf32545b788771ea60f8a169c12d00262d6401c8821192505fe01c807f026a04b400980b511be0efc2798e5b06ea202c6ac80d70f960ae47b28afd02de0c5c18f893d059e2ec41c0405d80262d6401c807f026a002c02e844d0a3627dc4fc8bc1172e13fc02283b7142e1b2c5f1405d803e004c5ac812d016a237c0058039077e35542798e5b06ea35641738e1b1a6a0ae447f810d062e0174070412d81de002c01c801316b217846828bc113ee29a46968395181e38e205ac00b0072004c2618b59016a01fc09a87e90da204b4226851b200216344f8834902fd04b62798bb31b55043635c81a105d502d6009803916b2002c2f080ef098604d4682858d179a2f0421e8c0f14d20e5200bc6cd0d8e03bc2618f1b142e303c4e4890909fa2f3419089f31e2e16ac00b8350808b0c8c3844039802602d45b58c9f0026011401c800b025a113408642bd89fe04a40978bd8825b007c05a801316d6011401c800b0bba1cfc21b810d8a1627e45cb82d2816b011401c80130016007c07780b5057a13d4096850b196e27dc5e0816f02462bc403c810d0d862f8a15ec013016a03bc022800b0bc204cc0968b1b02dd02d60228039001601fc36887eb007201fc36880b501de0114009800b003e342c1d9805715e6016a103cb490595016e62d80ef0a162fc419f85091dd210dc247831b139230441ca83e314de08b42e082f902de0af4091826100b605d205ac0ef0072004c68085e0808b004c05a804502f7237c035c8012015011600980b50bc2007c6fd803900161b445848a6f008a2ee40bd4045803e002c01c84b3008a02d40098dfb0bc212e425f8b0914ce2aec5348c7714de26842e086d10a020f741f983ef07ca01240c5820700d60c0406e818f05bd0c060c586d102de04a459b82df922228444308845108622d43b98551167a085e15485c6840f062c0b9817105fe0374097876905bd069e03c81f280932dac2c585dd05c6056c7278049035905ee2868e8f086e113448340b5808a00e4009800b003e03bc05a89f313ea27dc4fc85ab15762f045cb843902de048c0d3812d0bc20e544c889ed040e13541ea841902f5081e03380ef096611a41eb848f08e60d5c1a88249002e0ac475480e10cce081c0d09012834f00e405a89f9172e004c16940b581de011425980390026002c00f833f00fe00f446f8801025a143423587130816069c21c816f00ce048c05a8af101c2199c10381a108c6083a05ac0ef0026367c05a41a7801600e403f803d067e0114009812d0a1a11ac389841912822f0455d8a6902f72bc41db870710c21c2436587730c2e0bda096c80111be113405ac3b3101500f619f80ef097212fc64e8c49139226941ca8a6514de16ac2e0843902de3acc01e8b37002a006400b80b50a020fa41a881fd066102d61ca8a671576298c5c58a65067e14345a280b515a21b4402f83230c4215642b6882f01d621c42df88ba80bf2aac306884500be218205ac2bb061a15b203fc0130bc1011601c80130016131433188df2016002c25b84bd002603bc03f89f71782011203fc0ef0026002c19f89c906be29bc2e08045887e05ba01ccb590027002c00f8045002604b403f8a99154616ac5a285c1191e24845dc8d2d02f62fc4285851b0a1210dc22288ff08220f74236846f007202d40988279136e3f1c180803f01ba3e3a0bdc00b008a004c03f8aa3177234b45508b9715362aec52985c115322d142d5812d003e12cc26084b502f6069c1e683951c7214041ca8ab313ce1c1c3658216834f12d42608d2d089e13bc383850d137a327431f83f103dd05ee07781dd02de0dcc1ab849b082101fe0968013008a002c00f81e302f610a421289f313ee27e42d58bc1172e0e541af86f5082e01fc1e681a71cd219847a2407f83c624b407781dd087205bc40e8779007a01fc1bb801706a9109600f800b008a004c0f1817b085204b4696850b0a3614242128437088a23fc0a283dd08de120405ac417016a0f32240c13106be29bc2e08c8f136e3f1c13c803f031d0d7e7c987070e121b241af414583ba123c3b58144885302342278bf11c362f8c4fa82bb06462e3c55d8a430c7e18f40f781f110c201c41bdc3f9033505ee0968013008a002c00f84b3098212ec0bd8425079a03bc0ee8429103a27dc1bd8cb8885312d425d81dd0ed60c6440e850d0fa61f42212c1e3026a1f6c1ca881d0ef229bc53485c1124e31dc68283150b950f361e68205082e0bac681866103aa311220bc6f5033a26020bdc4b5097613040f18a4b089e05ec747850d13ea27dc4fc8b8f15762f045cb84ef072a1c2464e82bb0dce18fc31e81ef07f221820bdc44f096a))))) (q (q (q (ReplayFast.packedGroup 6 0x207444d87db0fae129425184f50112044a03cc6ef0f6602c2024c80700821c6201fc779003d00de37788e90199007e2f08b59003e012400580ef09ba29945a2857f0e6200fc00f8f9b0016137453785c114ca2d142d580490f7603bc0048285049a0ab4154807909c600dc3488d370de229c44888991134e2cbc50384690179012601b803f1f3601244788df2809300fc01b801f1f36002400584dd0da229945378b2b0b8201e418880d70092022c2208285072e1bc40f588a904ad022e01f8f9b006e01e4024831101ae002c00f84dd14ce2aec5318b8b14d231dc53785c114ca1b4401f8009006e3e6c1cb869102de01c40948911011602fc10d847b0fc6210c183888f10c1022e01f80090016007c26e8a6f0b821a440b781290da20e5c0388bd912e2298c5c58a65168a2cac14280371f36151c12681e705260952024c4e3062234d4045804880f3002c00f84dd14ce2aec5318b8b14d231dc5378a5314ca2e1c3688285007e002401b8f9b0b121fa409a8e1f02aa20a41c28861108a211c2c789bc806f17845ac803f001201e4228801f00160a1426e877314ca29bc5a285c114a6069c01b80ed031206140b58129025e2444503852d0132065201bc03f02fa007c004807900160a1401b84e300f2114426e8a6f14a607c40da81a70306170436881730bea035c091811f98d60f24133403f807e2d6205dcc9d1fd22f6205ac1cb112206aa024c3bf0bba34bc1718ce1009102663b4847a807f007c005803f0026115c21c403f803e002c37b8285016a2dac2f084dd14ca29bc5348a6316562e1c5dc8b8b007e03b42528253023e026425c84bf19ee02ec0908ec90a610486005828509ba29945c38385165603b412b8a6317162d140908609061a0a3401081ca824304a4005828509ba29945c3838501da2cac129825714c62e2c7f08b930c0e064414640bb81da002c6d484dc81330a1425283850da21bdc710850710a210f404c8cf7108a308201fc0bb007e047e00f800b0dee02d42f086d109ba298c5c584c51c4229a463b8a6f1772323c2e08a65170e2dac14283850a0e10f467b84c714d60c541c8403f803e002c37b80b50bc21b4426e8a63171602ec2628e21026629bc6478413192e29a45328b6b050a124c24f803f01ba03a475c896f1346089c196860b0c12219c18685311d46045605f8586807f002c00f84dd14c62e2c5348c7714de17045328b4502d600fc09640bb803e002c05a85e1017613745378bb9023e048408a817f025e063c319417f8016007c37b80b50bc202ec26e8a6918ee1b445b5880b0f961d74395815482431bdc5b5828514ee12cc405875d0572048417185dc82ab17342e782a90efd045600f800b016a04542f0411f91fe047a096ccf70da20a1461088c10b9e211444583a8823f2dac2ee82e302b63b5c662875d1d19045624f849309ba298c5c58a6f177217045328b4514d21b441428ee902de05cc64e8129025e26941968bd90a6200640ca81cb017e222c2df80eb117502ee26e8a6f17721704226851b0316143477484b9093e0af464e40b5803e002c142859109860a9c5f2401f96b2007c05a8009001605b4076817d0a4629945378b2b168a2e1c2e08115095a1eec078857f0a6a1f041298e23049a14b423e86810176280208ac8e7078632442f080ed1a0902d65ac801f001612940b680ed022a1eec4d7801302de05cc4b980b5049e205c1324115803e1afc08a40c196d6200409680c119020cd466340c196d620040b18335018239545b682b9047d045600f800b02fe20045b584f5040a393c08a812319020d84746833516d20b9415a8a89001e1ca420085390e890456005801f02fe13d44008b6b040a393c252816d01da04542278a770a4629945378a6716562e1c2e08abb04a605ac10884750566019c205841903ca21846f68155104e0adc5448b0f062e119408f8c82822b002c00f817f09ea20041028055022a0554483845f08b21672159c4d50e2627a441689fd112e1a045ff428781da05bc5e6893f17822cac4fb825300c6143423a843d0e250816252869c82ff12942c88a40816b250c4fc401f8016007c5ac88e7001205f414284e70842125c0778b00803f2d64005801f01de004c0b7843f003e002c4d7880109ea178404ac0ef09461eec009816f02460a1475783b319020c7c1ab89b314562e5c0b385bd0e09004e5e08012803f178400f800b050a025409986d30e0a29bc2e08bb9016a2dac0bf8b63056a34bc2ee8365161e162c171835c82ff2004102817f16d639542ee82e30e7e3aac090846516d20ae4528420596d634d404582e306ba3aaa0bfcb6b11fe1774096c2e31dae331456440b5875a146c27f849f1da9025600f8b6b100213d45be801f09ea2dac400800b012a1134142807916021c245e380e914de048c09789a117720d840c783ad0ee60b3c4c8849f0259025627a8b6b1002022404a8089016a022427a8b0f06d21984697817f06661c8c16082cb06c22e9c486417f961e34e439482c3058a37b4724408989ea34d40ad808903a23c02096c2b305fd025604a82051bda318a05acf030342199c62282870441007e00f85e080ff19845e4401f8016164403f800b0b22007c1df8135097612d40098bc11a0a05c406b80dd01d202d4086c2850dfa1c2480a89c8816b3e3c01d8d1306d2) (ReplayFast.packedGroup 6 0x33342da4113993a3124494847b021f0aa40b340d99a5a002c06c84611c71043612d8db681f323bc2fd40cd8eee002a065cc43001601b422e8bd907f60992064c82d193902fe5a28583055a072a055c2571c76065204cc27b17e60a02045c6d309822f92044c49d092200fe6248c9d0e4219e401f407182520ab42e440478156045a01fc1f5103900e662d8268806f112c23b4029850a36da00fc159200d002e01c8037007e007c023800b03be01c406b80ef01da043a005c047007200dc014803f0016007c012807101ba03bc07683bb0bbe148c5378a690b822ea440e87cb0112139466e408984063f1a038c039006e00a400f800b0bbe0a1429180891b6e29bc03880e50b823362023c00b005200e402380dd0116026205ec3a71cb102de07480dd089e25045e08b8f13ee310c5f8850d096e127c4e486fd0175022e22782851c36148c25e84b714de043465e4047806e00a400f803904e209d42ef4039811603b407780dd01ae00dc014803f003e002c0238df3007202dc47985de816f139c6768523180a29a437e80799752078a023c0370016007c03c804680d32e540f14047806e177c014844f011603a401b800b003e00941428e1b0a4629945378a690ec21dac5c385c114a62ee45d4850d103a124c24f80471056221c034817103e20a3c5da406981d20374014800b003e009403486fd12220394503878d0af5022e005808b050a026601b85de8117007c01f80370116026405e800b004a02dc40e40bd8f963de43ec83af09c616d46f88651090e0bb205bc037017a002a04cc08b006e007c00580798ec21dac03c85de811700dc014803f0016007c01286f50116139c2ef80f9049a0ebc0b0880d175e15d40af8b5503c21752045c099003e1dac3b080370052002c012844f01161c8451e8a8d017e05bc0b986fd024e02dc54181671f4a207205fc02517822f3c4fb8aa10a1a20743578d2d0fe1022e00f80370116002a05ecaa1172e148c2ef4099806e002c00f80e50117177c044c0250a460934534878d1a61010e6e086d3187d00760108293003900e6044815b0bb900de0218029007e002c00f803701161f5c2aa8aa3152e170460b80391d7a0aa4072408b8116037407783bb1a3a370451a8a690dfa2ea4095408b804a166c2078a78806f010c005801f006e1f5c2aa8aa30b8200a401f803901ca1f5c2aa8aa30b822a5c0128781082a0c7c04580d701de2ca2045c59b02de0ebc2718123158d022627183af03462cbc22a8a90806f010c00580890d0a0a1401b4089808600a401f800b003e1dac3b0802501122a645518aa1168a17045cb80390a462cf447482a91be603bc0b34089804a04ac40e80390fb62f041d78a690a463472021c029003e002c04482d906561dac0458043026602fc04c817102de1a4401c807101ba0d24293891112da1832045c7d70aaa2a8c2e08bb9007218ca021c0890052113c00f800b004a1d843b5804315322a8c2e08bb9007214344d38b3d0a4e124c251849f111a0aa43cb89c91a5a0cb406e8eb08087002c044816d00850226014844f003e002c01280890256207401c87d7178227dc28680bf094a010c044c01f0ed61d84014844f0016009454c8aa315362d142e08bb9157600e42868bf1134e2cf429384930946127c15489c902ce34b420c80dd065a1e5c024c88710c1010e005801f0052113c01f8025025620743e587db09ea00e45e089f70086143201cc6910071010e2518ba48073063c3784029801600a414280390bbd00a601c85df007200a400f80090016009429187610ed629945378a6900f22e1c5dc8ba90ce220745038721008e1e2c3c6882b0af500e6014801f001200fc47f800b026602c405f809902de05c405e8c3b01ba03a43348af71f1e00ec0218d7d019a00e2020c30d03ad00e605f813302de03bc06b80250ec21dac390867113ee2ea440e87cb0fb61c441d38b6302c603240658d5b18220b941f18b6d091a0ae443d87288053007c004803f11fe002c0148685050a05b433485df0112155454c85ab00920102014c0290bbe00a400f8009007e23fc00580250a461d843b58a6514de29a45c38bb91752207403c80470072217c58e40798a4629bc5dc87ff0f9900e63e580250ed61d8400488fb0dea105c023885f17d2143425984a3192a01fc17583c90072215a023c89b1126124c24f878b0e423d1c541404191fe19a4103822d0012009437784ed00f2023c796804705361b8407784a308a60f4c1ad825f054207dc18e402980520102044c7db0fae01e2023c207045a13b4089900d1e5900a60908669003e002401f88ff0016009421b885f11920834044855515322e1c44d84a5094634d40144041824219a400f8009007e23fc005808b0aaa2a8c5dc850b0a1a12cc25284a30082081c1168047201a0a62045c121003e002401f800b004a1f6c3eb807901da1294286828713e604a4045407989ea19a447f807881130484334803f11fe007c3ed87d709ea022403cc2071bde01e2044c01f0fae1f6c0908009007e002c07684a5011216fc143412187be007a066c7cf0552172a04cc0251472305c5dc8a97013102fe0128bc1179e27dc5508098817b0a1442440b1804a29bc5348bb9175202663388196811704bc06340798dc223fc1038af700f10226004802502ce2d145148a9915b6)) (q (ReplayFast.packedGroup 6 0x3fda015c0070012033400680ef01ae03b405d802b1c5e001c0048cf114de2ee42e080cd0926127c0248f891dd22722024c0070012127c2498cf114c62e2c5378c8f14ca2e1c36a8285098a003407680e901ba104c75c896f044e182c304867f10ce045445f874f1d46086c42c88928057001c00484c5019a003407780d701da02ec1cf802b0a12001c004800d01ba03a407681330dc6012426289f313e22e1c60a8c171716325c13f8e2100d62f644888c7d12e211ec1eb8ebb044d01ae3718133001615340e281fb0b91012626283d9087a211c28389f1182a2e2c13f81c3117e219c5f5402b819a001c00680ed01de0e7c06b80090176012421e802a8093001c00480cd001a03bc06b80ed0176127c24980e901ba327413b8bd880571b8c09980070012131400680ed01de035c0668847005626144c48abb15d600ba015c40b00121b8c2628b6b04fe084412e819f1b120f8a006c00b0efa03340068af1000e00240158e2f0056001c03580088057001c004800d00560334005804919e229bc03981230266200c53983b3001237ec05d85dd175a0b8c1ae8cc880e7277c024c00700121314006802b019a002c47586b3073e04cc371804914e605bc5768bc113ee142c450886310ba22fa024c6b311d60ecc0048dfb0176177445288a1175a0b8c80f835d1eca2c62006c00d0a4629bc2e08bb9000e0122028cd9d112d0126004816f02e604940058075019500be02488be801b001c00480cd005e0e7c0998bcd0016001c066802b00e60e7c099800d02d62f044fb893d182e24fc5a285ab100200bc00483b3096612dc25e80510f760bbc1ab833f134a0c7c4e48eab1902058c05483310e3e1c742ac878f0656157a028c801076601440438093175a34d446d8335060a2db2006c007019a00ac039839f026600bc004800b00ce01d402887bb001a3e040b78adf127e2f042d589f706ae032c19480b308e62f32059c67115a20cfc3dd82ef131e0802039c007001200bc035cec102410186005807500da182c2a4807117d500be0158007019a0024251839f005e014404385dc80a30ecc0608b6309e2067c22f853d198a0184312402f819a001c004839f0266127c249800b098a1b8c028816b127e24f44a08b45182a305c5c58c71192e388403586af0ee2002c39081130fba02cc017406b8dc6131442381c3038e22fc445888d085d0146066800700560024251839f0dc6131424f84930766002c033806d00ea1774171831b086e014464e8bd9055a002c2b3856900e23ee405a4051908e01443718133001601ac43087670ace01cc44381c70c8a2bac45f40518dc62adc0288b8b1e4d01ce00587710ace15a41cc877b016901ae304882b10c20146005807500da04cc55c8ac3157e2d146478c7704fe2fac15680710aca02d2015c00b0056096c76e802b1a02002c01580070012096c3848a6f1f0200ac066880300a2096c3848a6f0b821d2c0668007001212841d980570d8201ac608836719920cd452a406b819a001c00484a10766015c1f183331b1212141b2820b0aae0f9c18283030c490146005802b000e002412d870914de17044988bb914ca2e1c5a28b2b094a0cdc28c8a3704a6084c063821b00a201ac2838851087a365464e406b842612940058931097a09bc0b5807508ba28bc5678e5280a3001c004802b001603341d980378dee0b42015c00b0efa03341d9802b11d63244066802b073e04cc003800911d6131479980cd000e00241d98057006e11641d9880b120e036c6184037819a0ecc1f183331b120d9406d8379090a1672015c0cd00a2001c0908009098a002c0b684a5083a04cc3718977042a00ac428843d006e05ac49f893d168a2e2c710811280571294005802b172100de004843d098a05b4252800b00da01d47c88fb2800f033403980d701de03b405b817d000e02ec0f4803700d5001e066817d089e03b407480dd001601ec291800714de299c5298abb0ece23f205bc0cd00e603bc5b580ed01ae02dc47586b31bf6229445083932012258a05bc11700e603340778b6b0252002c03d80b718360e7a094c0cd199a0e4c28e896107fa108c233411780e603b407780d7019a045c05d800711ca033403980d701de03b405d800700d502ee5b580571cad001e262844f01d20374005807b0ee202ec5c7800703e607c409987670dc608ec0db827f031e24444c38b3d18ee14943ca87dd14d502ee26289f517e1001e22780ed01d20374005807b171e31c40f987f703e208ec0db8bd9000e253c5048c01069e0d0c1b781651ada1b6c4338ba10d062b72039c07301731df40054073819a002c1d9812902fa02e405d8057025e20045b183ed02be17740398532825f04a4066817d089e11da05dc0b9019a05f4227800b00f6148c142877114ca29bc2e08a53177205ac0f8812d037209cc05d8a7704361d9c65440b9819a05f4227800b00f6096c3848a6514de2cac2e08a5302d607c4707826b017206e43c282528253033409488eb13aa303400584c506e104b625b84930a0d04a60668051001601ec0668117089e1dc4262812102661b8c0b5893f127a25045e08b45182a2e2c5c789f704fe38843fb8bf90a0e11bc357849f0e42044c3ee802e824303341cf40bb889e002c03d81f103721fdc0f98b45170e059c0ca8ba1052e187415780ba822f) (q (ReplayFast.packedGroup 6 0x1d4006806d088a3b6c009800300fa00d408e80d7000203344d8857d02de111c19182bb159e27240938f170a5613a471c8971142e29bc4f982230e0e16ac4e686cd10de0d5a014c013001a001c005807b00120004014894117822aec4fb8a69067e34b428687090e0e01142478c0f057600ae6248a43155600aa014c0290006002c03d807d006a003408e80d7000e002400080671a0a15f420b80370472143434289f30b561fe43b3877102362cf4019832503fa0a9201bc00b00ea001c001807d006a035c000807b001205bc78b857d1552004c006849b088e34b425d89f513f22f8c55d8b970e12011415d8a17005718f463988608053000c005807d006a035c003807b0012000403a84c30a162f8c4fb89f90d8e1b345e08b9702de01148084013801a0004005807b0012001c14284a304710036001800b00fa00d406b800700f600240008067019a13cc3848a6f0b822ee4682816f01b2048c69a81d1001a10dc5a4850b045a0822006c1d111922d9412c86291e11001e005877d0026001c00680ef0002002c00180cd006a0ecc08e8057006e00a40b98bc113ee29a4023802b0e0d00a601b80cd000e0ecc0098057001a000c0058035023a0004033807b00561c1c5378bb90052200c01e805a80530034000800b000e000c06683b30026015c01b8029086e0afa01bc0cd000e0ecc00980570002000c00583ed189d00a606680070766004c02b800d0006002c01a811d000200ac383802914dd00ae36186d1061100a6001800d001600d408e80cd000e0ecc009805718b603bc00085c1177205bc2858123007a200c5ae8e8719020d046818bd704c1004e003800d01de00040058003019a0a1429187bb094636dc5328a6f002630dc126806d00ea16ac0b7880109ea2a7404a8c68801b002c00180cd001a035c3be8110801b002c3be80cd16d60004003800b0006003402b83ed10f10036001800b006a0004142800d1a6a36dc066800305c6002c01a8b6b00ce01ec662835d18b63292006c0010a4629bc2e08a6516560a140038003019a12941298211001a05ac091802900561bdc40084f500a900ae0668b6b00160b440004029894a00042918a6f14a60a14001844f14ee07c42598e74801b0004142800b0a4629945958007094a095c1298a6918ee2e1c00180cd00f601b403a802910a210f401584f5001a00dc10c860910562f742c240378016181c2a486cb00e22f6a015c0cd0016001c0008b6b006d00a6000852314de2ee42868006801b200c0b08054800f002c066800701da1df41b64007819a000408c80090016000403d8028800302e400180cd0016000400180cd02b9000e005877d000e03340058003001a05f411c8b7701de13ca006c003000e003407789b7178227dc63d8007014e0334210400d800e029c06688e5073e012403580d7001a000c03980ed01d2037400384c10262002c2748509147227cc4f889f7182a2ec45e08f3b18362f64488895b0056021c6558ffb039a102403087e708f23faa043c6d90dbe18340b281cd065638cc76f402b87aa0f640154073800e1304098800b00f6113c605406b800e01240018b768093033400380a7077e3472001c0070262029c066800301ae037407480ef009205f42798709178e29bc5dc80cb00b3237c0064049800603bc07480dd01ae001c05380cd11ca10841cf800d0926127c0158c1b19d224f44a0843d182a2ec463886af193a26940438bd88057001c26080ed01de03a406e8131001601b4065845d17b227c44d389c912e230545d88a8708363fec13c86d9044d00361df84308007001c09880cd000605f40b78bc113ee29a4696835f0e12303c2794003800e04c405380cd11ca0034004816f127a3054001802b09461acc3fe8009014e1b0c3748dbf195606841088fc28007001c098800d001205bc5e089f7128231c449e8bb1182a029c06688e5077e0e7c0018d2d00d601243598e5b1f0e0dd45a480ff00b22eb44dd4049800e04c40b78bc113ee2504638893d176230542608493093e19c464e89c913322694043804905520dac1be8c1f0fce0b72024c131001605bc49f8b45016a0aac19380490262002c0b7893d182e305449f8b45195615042e4821f1ac101ae0068007014e03344728131001205bc49e8c1517622504638839f00060efc033806b0d66396c7c38375169203fc02c89ba80d7002c03a8007026205bc5e089f7127a305c49f8b450ce2032c15680b5064e159403880498db21b7c3064003819a0efc0038009098204c405384a5093a12446aa8e5b06ea155c039804907c6102c3c280e7193a31244ae8997134a021c03580031d962a1a043c007098204c4005854d000a3fec36c86df0c1a0c9c2b5406b801213040988a2f00d501261df8e5b06ea21dc0248379196a2eb2039c0cd077e00242528007014e396c1ba85571aaa127426081310016019c036807500920f8c2058785145e2574035ccab1ace09e2024c3bf1cb621dc1bc82f2800b00140258a86801b001c09880a7019a002c03d816b127a250460b8b8f18e20034210844f0982123c24d81f30fee07c40dc81b7193a2724624833d141a0a5c0c6877118021d9c39087e10abd00ae25084ad0bd90036005800700f6029c06683bf073e34742278ce8800f02e4066800d000e00ac0778b6b01da03bc1c985dd0572) (ReplayFast.packedGroup 6 0x41874127800216b2092c0010e1904860008516823f0004480411d8002240a08dc00103fd04660008d98822f00047fa41158002400a088c001051504360009018821700045c1410780023d22082c0010f3903fe0008f9881fb00047cf40fb80023e82077c0011f4503b60008e8481d3000479740dd80023ef206dc00102a10366000814a819b00045e940cb80020412063c0010215030e00083bc818300041d540bf80020f1a041c0010105026e000809a813b000404e40b9800205e205bc001174502d600084f68167000461240ad800225e2054c00116f1029e0008aee814b00041d840a380020f2a04ac0011021024e00083b8810f00041e2408580022932040c001076901f6000815280f700040a740758002301a039c001165901c6000814880db00040a3406b800205da030c00101f9017600080fa80b7000459a40518002060201bc001020d00be0008824804f0004577833507560e6c1828824803701dc0378b36800b0004013800500620a1401b810b00a20f142fc805d098601842f486d10fd21bfc5328a6314ce2e1c5c580a11576274402d8cb31c3e38844238867071a006c1c28cc11dbe1df40c18b79014a2d2462a401b8da23884433838d168a1bdc142849f111600bc79483a500363b7a030c4c3050a386a02ec0010062001401b80510bf2009c1e2810b050a053c0c085e90da21bfc5318b8b00ba3bf428782850dfe299c55d8a631716113c53b849f00c101760008031004e01441e28285000a00dc085814f0bd21b4437f8a6f14a6060403384b30102113c0f881f3036a060c08f40518062009402887d9103a017455040558002178a028c001000a00dc0858031004e0eac0a7818100a20a143bb805480c3124c01740558002386c04d405180020eac01b810b000a053c0c08067006200941428027096612fc25c8081089e148c5328a6f14d22e1c5298c8503e207cc0da8ba102ea2d9c4e1822b1292255c0e78084806f009c01882850e1229bc5dc8fe7000200c40138285000a129401b870914de2ee40288a770a0e10dc2268b79184a366417180c280a30004002803700920f1425980510002053c3be870d184901460188027006e011c36884a51d1d011e00085e8806f1ddc0008031004a06a42f140058002009c2628031050a1b543848a6514de298c5c38bb91716015401b805b000a0e14283844500a217a443480eb13a100160008027098a00c436a8285008e1c245318b8b006e016c02a8a67157629bc4908c8f093e124c017844f087a17a44e881431ff62114002402f8ee203ac017405b8fbe3ada01bc05b006e00c41428027008e1c245378c8f098a1df4000810b1706240c0a68b5704221f1202dc031050a009c2628e1a80ab00c40138777008f011c024c0010bf1011e00086d5050a1314012876d14ca298c5c38b8b0bc6336c71083d5093e131a01bc02700621b54142870514de2ee44854035889e2e72014c0010ea1009e00080350062009c02388f30091009e01a8031050a009c0be876d0daa00944798a6514c600a45c38b8b09a61f641c2889b1056330201ac00100aa00c41428027001200dc01a85f90e1229945c3838514c62e2c5348c7714de294c59587670bd21b443f48e1f00b6086c23d892912be25d4030806b108e133c610406b993a21440c3901a80c31fa45c58e1f0c1602847b080ad099e06fc0c2818708fd016e48784c703823d8202ac001006e00d42fc800109c6053c1e0877d0e1a0c4201bc001006205f40128027050a1db45328b8711362d04434886710ca299c55d8a6317161b547058385195a00dc3eb83d0806f33043b0885f09a23eea013c001006200dc013817d009317e43be80010782042c5878c2b1b1e150a013c0370062009c47980478002042c1e0851d12c221541fe8b0e804f0004013803703fe0f4201bc001006a17e43be8001006200d40be85f90a46298c5c58a65168a12642558285004e17a4368803d01ae1fa43b38771006e044c4458d6e807b00041e08d8f1942215415b84d8806f000406b8d990076109a01ac031004e1f64019c025186900c600080a2805700042f340298002042c1e0851d12c2351c26b83ff07fa09744128236804f000401383c109c6144c014896103f223cc37c40298002053c59788ad05c60c2c6cc8c18804f0a8c0138bfd02f9009e2da88f1002f1ddc009c0010bed003614b80be801702fc14b83271d35001e2ac8872800b270c1ed8957134600140e64003893a124448f89291346327419781b9042609e2000c033005611340018033002600ac22784370002002c01480ef001a001c6db82bb0d0a05cc5e08a69008a1c1c4fb833f1a5a148c0668035002e00dc27e8c0f072a290c20b86390ff209847c28027023608b43358b65006206bc1644037805600cc00980070002000c066800b0a0214aa015c001001600a4077800d000e00cc6db82bb02e62f0453480450e0e27dc19f8d2d0a46250455d855d091e00ac607403380161df4000800d005203bc0b98bc114d2148c00180cd17d900a6005877d000e00040068003019a002c01a84f301ae36da009c001001a03b4086400d800e000400180cd001601ec03e8009006a003408e8013178227dc014852b0a1100a6005807b001200a421e800d00ea01b403e80070a020cf2009c007001601ec0048029087a)))) (q (q (ReplayFast.packedGroup 6 0x107c02681cd1c3a06ca009c013004e005c0ee87d90daa3f7a009c777018600ac05580a9018e0014013805f09a6004c47c839d1ffa0e245878375086e11a458b831a81571ddc02f802709a60f84009402b81561b54371802a8157017c01387d909a6005c12d876d0676298c42e8ae080eb04dc70b405f800a02fc02f811f0169017e013805f0236052202fc0270fb2005c36a853b00bd01c609e8ea080bf005c36a80270fb200243838a6317163a9c5348c7714de248464780051086052c0a183f50f2235f2013c005014a00c40138117023e015c055807b18b6017c054807500e204340ba8eeb17a901c601380a5015601ec02f80a9000a00c408f805700e2103462d81170da2096c250870514ca2cac12982110205017e0028027014a00c408f8057015601c462d807b022e1b443838a631716017c068839b015a0d843e588d3103e23045eb8863053605d4329822e815b029408f805718b601ec068839b00e202b44698bd702070a6c0ba865311e9034662d807b18220f8c116829480bf00c400280a5004e047c08b8057015601c412d84a114ee1b443838a651656096c0178103155612fc25c89c9168a03dc2ac84a11c46299c55d8005089e017c30585470a520924075886080e3316c03d80a51d1a01c411880a707360d740d640ab8062009c05580d1000a029408f8477086e037e05281051b5e02e408e40d1822e00c46e08a6f177200140528027023e13145f840bb83e203440f740ab817600140528031004e047c26281170da2096c07b84a10e0a29945378a63165616ac5a28bb91716125406f8507094203dc12b83eb0ab2388421e8c49193a1c844d28249066202ac1ac40bb800a02940188027023e04e406380ba80e302940308071066a30c46c48815199104e600280270062029408f84c504b604e419d8437024f241c03081268273096c70d411f82fa397a08bc027008d02be0028929197e2b3417e40278062009c057814a821306dc0f740af83ba1cca017c0f7094d009e01380c705d2009c05280c71a722c4c39482e5005e031c054811d056e041a017c02f098a025e1f08030804f00bc01880970296009c12d86d10e0a298c5c58a6f17721f5c2628c2110ba141a04bc097004f03bc0134097805e1274248803104b6001436a84c50eda29945348a63168a31dc5c5814b0fae04cc6108e2110a6230442387851892283c568807d0b8e1cdc2a68b37052e03cc0e5407d861a06ca017c0a5005e031c170402f80fa0014017803102121b54004870714c62e2c5348c7714de323c5328b2b04b602bc42988c1029604cc08b8777012d045e10a886d04fa364c12840978062001408486d5005e00243838a65165601f45318b8b015e230c0a588c110c6096c399821d03ea025c0758121030e2cbc12883330a8902be018825b00fa001408486d500121c1c5348ba914de294c5328b2b099613440a580af0e661d8410e803e815f11240c381ef04da094203ec005005e00c408486d500121c1c5318b8b14d231dc5378a53014a02bc42988c3118204e4421884708e2031c1ee84af162634e41f2844907e227943948d4703de07cc50582e5036e019c3bb81170aa201440918d7c805f02943eb811f00fa351c6e5845b005e0e2c0538312827300c4057800502121b543838a631716029446088630eee025c0908b2f0666362424680610465047e05287cb0fae047c00f815f00fa2da405381191b962c4c7b18728815f00c4002810909a2132c36a80090e0e29a45d48c7714de294c0a587330ec202bc3bb821d007e283c22483f103de06ec13981b70aa235f2020c48f0936001446188c1108e303c02082a910d6171c521854d064e101c0d54041908e312456880eb10e20aac339804082670ab409c40ef856a02940428cea8107067408e4039814a031c68985dd012a020c028402780f6316c0138038813f048c206402387ee0d6c0ca873b0c36008c0a7400581de05340a986d1050a0544002813309461eec37f8a6514c62d145c38b8b1132226c3e08efd1c4220ac2638b3d013e3d840e48407084d03be09984b301de131425f814d02a61b441428151000a04cc25187bb0dfe29945318b87173e18e47b081b504cd040e25f810282a7054c05a4151809205340a8801282ab2e142aa413382aa01243be813282ab1de4099c14d00620a1436886ff14ca29a45318b45170e31dc5c58153009204cc0ad80050f760a1444c8865113625140a687e90da21f044168159105603d46b08cc102aa173a0adc1330062054c0248771029a1fa400287bb0da20a1437f8a6314ca2d145348c77171612a40ac834b082a387c07588bb1842133c3b38e6e82b305343f486d1050a00143dd857f0a320a5c1938cc108560556267814108fd04ce0a680310da20a1400486ff02a605f40248a65170e2d145958a67000a1eec03d84e302aa251444c889b10ca21a407887c1105632b46b0815901ae04ca0acc14d000a1eec3b384c7074a109c0de89dc81e303dc078825704a6059c1fc8211055a2e4c114840b12de16c40f2415589c602fc25685fb026602e440f8e4e82a7053401881518da20a1437f8a69175200143dd8742829f0ac467d852c827304e42e6414d808e052e3bb8054829300ac0a3c40300a900060008c18826b000467c413380020a42098c00118a904be000899e8253) (q (ReplayFast.packedGroup 6 0x16e00f80390eee00140bd4039813a030c07780ac803f00c400f803900b6046c0a3405b803e0404024801f0202011c0188005089e0a143848a6715761dc45348c7714de323c2608a77093e124c0a186d30a8237447fd81b913863124556872110961f9c04f40398062007c01c817d00b61f6c0a5405b800a00c40be8b2514d231dc5378c8f14ca2e1c01282850ed61ddc3b0805502861b4c2a081d91e4624a459e8acd058e21cc5218b411ba212ac2668c9c807300c414284a5098229da00fc0390062016c0be8103000a00c427280e9018602141208b2f063a04840538405003d040e002803101d2030c4068809080a04a4042829e80b700c4252844f1732016a080c031000a0a143848a69175229bc5dc8a65170e2d1401284c1103a2fa4297856f12b21f542218c9d189224a4568859310e618d206fcb4901bd02be07480c1024e2d2422f8333015e01ac5b640f9811a03d4203819b021103ae0028805074503a600282b705720ad404a88090e21037605c8b4a81a714b40eb40b580c203f2000c00500f613d405380010172031c1718e4f073620141a2405d80ba02540358e0480bb0014085805d01720b8c1cd8361100a2af41a240af800a2d8c028811905c62dd2056c00516c602ac04a82b7063a0c5c60884648157049402840a191362264415854e813f07645884097800a02fc6fb407585ea0c340b34041864a07f41ab402d82460142013c0c701f5005e62287f50349004e0638087114a31ac0698b0e801b07d40874005800a1df40248779000b009c00280170146004c72f84c3005a003401a80470fd21b4403a80a9021a012403980410a0a27cc4f889f90b562ec460b8b8b01422e5c4e88e2119661bfc2bc80ad108e0aec4cd8acf012e21c438e8541013e382204bc7e9012d01060168013002e028c00680470da2001401a8e5f0936123c0558847108a27240568a6317160102056c38f0dfd01060028013002e003401a80a31cbe126c24780ab015a2114024802d008e1b4401387e9098629945348b4518ee0102056c1fd049203aa055c013002e028c0028e5f005a0034013804700ea043402480730da21fa44e88ae715d22bac3b38771157631dc5cb88610dfe15e459082bb154a0bdc4f08549042d01ce054843700e608340ce8e63019a191c097825901d101d62278ce6806b028c72f8057018e344c066812f00a2029c1158dbd01fd003600280170146004c72f802d04b6015c01384c3006a037402380490fd21c245328a6f14d2298c5958b45177231dc5c589d11966211c03a8507088a0034234847d07c609440e9807d830601ca006cc49139232745688c1d00fa1734091813b028204bc5ec80d7001901d6248849d18923274568807d0b9a048c09d8141025e2f6406b8297039500d600280170146004c72f802d04b6009c261844f00ea1fa436880350e06124424e8a6514de29a45318b4514a631dc5c589d11c4232cc42388450f0a31244ae8a0f15a2406c03e82450e6e171c2b181ca80eb005c023402d802e02d2015c56f0ec5005e0a580270fb200ac0ee881d15322a8c54b8aa10b562ee460b8b8b172e00b400b87770e92211442386d10af2130c65380750a0a111437f82bb139e18345048c490e6e0c841a4835680eb123c24d84c3000a329c65988c3108e21146078c49141e2b4403e8736805b00b401387d90056052c0ee881d15422e5c54b8b8b154624840098005017e03e436885790dfe1a1415d80750966215461083e5108e210c4228a431336272404bc32112aa0dfc0a082dc80eb02fc0048513165e116c22a822d190e183c47a80b6805b009c3ec802b03ba20745518bb90026001401684c313b500b605f85fb005a23ba015c013018600ac03a80c70097012c0974075804e00ac00484c30296005c368825b17ca1c145dd8445087a29a4248876b0ec22ea401f402b804e00ac26180968057030c0a58013000a03e4202809d0056017e063804d80a2012e68980cc8057030c009800501f2052c36880270fb22c245378a6914c6294c5d48b8b005612cc26784c90a2615bc0f1876b0ec210dc4ae803f030e040480d88310c1602ba015c0c30026001407c814b1612298c5c58a6918ee299459586d1080a009c3ec88c11842210c422802b043a07d40d8891f141e2b2c39b830d03660ce418a84711c4500ae0a580c30026001407c86d11612298c5c580270fb223045328b2b04b6101404e802b08d211c423e8b2f04a6035c098402b82962c2453480270fb21dac5318b8b1842210c4238c7714de2484202809d0da2030c0158051024617342a085cf07421c82015cb0914c62e2c5328b4501ae0464126854700760aa436881950ed61d842168289015d004e02f80270056004c269804d01561fa437181431dea02d43838a6514de29a45318b4512422ee463b8b8b070624241a680408057004c051805f004e134c0268075016a1b543838a6f14d2298c647892118ee2e2c0158029063e011c3f481431dea3e5c7fd813303b21d24659838708fa089c20f804b05a900ae0098075016a1b5402f802701561fa401540ab8026011a03ac05f0156009c26986d50e0e3f04537407180e2383c03a823d0922127454240ab802602d2026c013009100ae0a184d3000a096c3828a6f14d2298c6478c7717163fec791843507ea173c4298ea71182) (ReplayFast.packedGroup 6 0x5e00181a10c1e04346818016802b21240184013800600140ce8f03019a0bea004c0030011001e0aa80308007000c00387790091003600288df0025001e3be8003800a000c00a80bf003e052c00280310006005404b8285017e139c006801915422e5c37f86c30036036405c8006803b00c4002828511360e1444c8053105a20ac5218acf13220ac41a983210f25006e00280bf09ce0a6c11682ec800f144c5978455045a001a00cc005002a025c210802515ae0062006c0050006005404b80bf003612b42fd88e70ed600f40188761164a29945a28b2b004a0a1400180d702320034126819500ea00ec07282ad085a307400e401b806200140018015012e0a1405f84e70036239c6fa851501ee1eec5978b2508d209345a08a65055a0aa41868b2b10e6094c5858ace803700c400c8015012e1f6c0194019800a005405f800309ce01ec00c800109b623341b0813508b6034200cc003002a00b404b8019095a006a016c005017e007e47385fa803700140188003002a025c2918a65170e2d14595807b050a139c0128b411136006407b825300ea11f40784019800a01ec273810314ad00560028003089e007c00c801b0dea036c0178047002a29bc5348bb91752142c259831902ae030c06380a700a100560028031003e006c001844f003200bc02380db0e0e148c38480450d0a0aec52e863f0c7a00b424d8035097634b44f889f513ee246c5c78ba905ae07c40f7877703c6101c00a8168806b126c2278c0f028a02345518a53017500b606180c701fe00b4028402f8062096c3848a6f14d22ee45d480470ade0244178401b8062001400c801f089e000c0178043009200d45328a6f14d2299c5a28a531772321455d804d0946123c24d8d2d181e312460e895d011a2aac55a81cf00de006c03b84071db604ec1568917044a182c30482bb0a52212a026c03514de294c0218003005e113c063804d00ce029c0f9822b1cd5013606380a3009900d601880050086028c017801900060e542918709006a237c02b8685181e102c0274043800600bc00c801f089e1ddc04e804314de29a45dc8ba90a160c64061805e808700c4002844f00060e543838045076e04ac365860d15462a6c4af8a5317722aec696850b096a0d1a017c031000a006400f844f0006096c25084a50e12030c5328a6f14d2299c5a28a53177231dc5d48abb004200ac46f80571cb6012406b811900d60b9c707803b1e5600bc20583e310ae21dc7c38b81113a18b4781402f8062001424e8491094a128412d80e70f0a32745b38aad166e2924552813b055a059c0e58327055620cc3e38861109618f42a040218ed634b43b0808880330014018801f089e000c00c802f008e3a3c28689f513ee27e45c78abb17522e5c0f18709008a023452582bb0dce18fc31e81f103de218400a837a803300c4002801f089e000c010804301463a3c28686c50d9627cc4fa89f9003216ac5c78abb172e01241ca85230e1201145548ab311be015c342860d12be254c027840b1096406c1fc8b21167203d40cd404f800a000c16683e2808700c4227801f0042000c01780351732148a017c02f006100e62e7854115250086018850d13ee27e45d48b97072a078a00fc005000613d403d80a5003e008425084a300021b0c78186f50c2600e4400805701a20d8201cc0310e0e299c55d8a69175229bc5dc848f0946113c0ee876b1fbe2fc406a8679154e013a017c25b19ca00c2016c22b014d0086018800319ca3a3c12d86c30001007e0188005014a000c03d84f501d600e400f8405101a393c1b0811905ca2c4c394401f800a029427a807b10023a340928e54803300c407b825b0e1229945378b2b177200bc711850d0a12290c21d8f4e800f098c1e480b680030014052807b09ea0a6c115822d0001000e00c801f0032011c018801902fa113c6e08a6f1772000c7fe8020800700c4002801902fa37045378bb914a629945c38b45089e000c14287bb09462d0444d812d14ee20b441584bd07b62724565802d0a8e001a016c031003205f4227800301ee03e2010c00515e20066001805b0032008408d814a804300c40ee825b0eee0d8c02a40198ef20014018805b00e2025c2918a6f14a629945c38b45050a000c0ee87770ed61d8402a809d005a039448f8a0515960b1c021824d0afe0e6429681bb003200840f640438062307450286d30a4629bc6478a65168a0a1400181dd01c603d4203852d027e06dc0eb8d6b013100b6018852314ca2d14142805b0102000c3e782a90ab2010c06b802c80e300c400180f704b607743848a65168a09343bb8055001a0ab4018800301ee096c0ee870914ca2d140ca8b2b092a00bc5378a530ed61d840728929140a327422081b91b7607bc00c8e2480b7000c3bb844f00b629bc5348bb9175214bc5f8850d096e035402a405b80621ddc6e080548007000c00f87790005007e3be80488007007c04b8031003e016c260844f0006031c0158e1b17e22f8c19182bb13ee1b3c52180788057001402c400380b6000c0158046800700c412d844f00b613043698dc1000629dc537804914a6323c038402b8062130412d853f0e1228ec02a8491093a29a421d8c9d175200aa001c03102861b4c12d870114d231dc2a08ba914de2ee44908c8f09821f6c63d82430e4a20743a6821d0005))) (q (ReplayFast.packedGroup 6 0x10400d80cd0819005600484bb048e140a007c031001200140018001000e028c054800b0dfe29bc5dc8c7b001e015c008c02f021a0b9c68181110866023a007c0090062003437f8a6f1772140c5348c7714ca2e1c3e0889b00420322000c009000a001c006800109462bc2000c0050062000c0058007014620040118001002e1bfc5348c7714ca2e1c008800f0c72152400a8027003a11a406f402785521e0c2e34023800a000c27a80b31c9e02e200ac0090006001400380a30016003446f80571a06005200ec0050c162264439801f1599003e01880090006000400b86ff14de323c5328b45002202a400580190166042c0418123001e11a425b8b49050206d45b240198016006200bc0310012000c00280070146002c0068685050a237c02b801596c60172007c0310022000400686ff001e2994534830d168a2e1c63b85c903ae17340b3854d0a960aac2038b3d0f060052008c005000e00343dd8af0800300c400586c30da60002007c0030062002437f8a6918ee29bc6478a65170e002c007803b0a9a02e42e480b3038619f400a400f8062000c37f8a6f191e29945a2800b001a10bc06b80e301ea02cc5f58bd91bfe2a5413d400b800e012401880090006003407b84a104b61c245328a6f16562ee412b8011001e353c69680631c72142460e84b5001500461d68008801f00c4004800d01ee128412d870914ca2cac1298b87001e11f429a8014801f00c4004800504b6003407b870914ca2d142ac84a11656095c1298a6918ee29bc5dc8007001e0f5422281930a0e1dc43b3801f147a2cf44f58a8d09aa1fb4137855e801f00c400480050006001c400809304b6003425080f70e122994595825304222d142ac825714de2ee400b85070966007403d80b31c9e320414d80c51e06003c309801f0022253c0cc401d8062002412d870914de2ee400684a10a0e03dc5328b450ab2007c76a401780620024002800d01ee096c5a28559170e10f46248ad1002a1eec29a807510e50056002800715e100360188007002a1a14142825b001900560028007010e005400b801d018e004c01188df00522c3c1bc825d019e34ea011c0310006005400e8013018e001c024808704ba31ac11583c9034a03f43118c44803b001c024877d00060014003801d002a012404380a91aaa396c173802b023200dc030806b03a23cac08a855b00ca08d43f9848706c900760048031002a1c245378bb9094a1434018800300121c245378bb9003a12945328b2b086e008c06b811904ae074403e4023800602a4098401d8e1e002200bc003000a021c40084f500f6320419a8333034a009c11a80ec802b00240028007002a29bc5dc8017018e007470180590012000c018801514de323c3698f970422088200ec017000e01243be80030152021c063805101d202f4083401780620024002801514ce2aec5348c7714de2ee464786d3000e005c0a184c11ff6380c7918541003a355446f8049004a141c011840b083e0f8c4308877104e2272011c009093a008a012c0090a82111421e8023803e3272010c5411e9600e200fc7711b29007601880090da600545378c8f002e130470c8a6918ee050c2a08f23177224845328b87094a0e142838445087a32744d28929065e1f9c1c387530b9d005e002801514de2ee4003817b00121c3c00180051002021c0748017169213ac1998b0f1d56046200bc003024d001e00180310eee026c003828504b6005c0188009003a0774369801f06be29bc5348bb917523f7c621833f0041007e004801d02562a8c5dc8c43067e27246078ca2803b000c0048031000e096c34287770136031c07f8c6b0422067400986d3003a3e5c4c38c151752298c1af812a803b030404a8050800f000c3bb809b004a00d400b8779001200c400f81dd094600cc3ed881d15322e1c44d87770b562d1401180f515422e5c00386cb003900d6004803100661f6c00f81dd103a2a845cb8aa3177212841ca8e38806700140018009004a1ddc04d84f500f600cc00980e100fe199c1078c4503a202e4085846307fa31ac12e862b04562d32019c009000a00c4012801f03ba03dc0ed824e804b002400f81dd002a29bc5348bb91752310c19f881d0043065c3b58c490cf2123c132401f80061ddc04d8025003e008400bc661002d008601880090006008400a81430982022c5378437089a24840618cd080431ddc3bc8032803f00c40048777003e00d40108aa315422ee45cb8d2d072a092a010c031001204ac3b583950ec229bc5dc80631a5a0084749803e806b1de401a401f80121ddc00a8a6f14d22ee45d4803d003e00ca01ec009089a1d94621876f01121432019c0030136000c0574025804a00cc3bc8003018e030c0254033801202c400a4025800600c400487770136129401980250e0a0e54361803d00d238e201ec005000613d403d80fb018203b405a829c804b0024012877714de29a45dc8ba90e1e2b5c01ac003000a030c04d84f500f602aa019c009094a009400a8a65170e226c41683851c16299c55d8a6f17722d143bb876110be2164283812d097a3b540898fbb140603cc15480d2805f000c00987f5034a04345b289c1169100b65a4822d0531004e00181a10025007e0108c7a802f000c08680170026311200dc2a9064a075c28f82a48033035c05c803b085d) (q (ReplayFast.packedGroup 3 0x3c3428285005e00463698af318f5003e01880090002005c00680070146002c00787bb00ae2494002c005000602a4008400f80620054365800e802f00140018007014602a40058123028604bc00980b90196074457d8b6505ce2d241168114802b00c400480050006001c05180a90016003c36186d3002a015c08682e7005a044200ac00300620024002800f0d8a1b4c0008007014602a400a801715be2b6c56c8bb914522aec28180191622006c425801f1561006e00480030062001c051812f00da002c009807318a60754141862304bd005e00280a0802b002c009800d0fc20c9400a8b1111362b7c56d89b51452) (ReplayFast.packedGroup 2 0x61ddc00080548007011c000c00700921df40048031001a0004002848f002200c4001800508d22d24054800b0026081c5b281d503a2074c31180dc800b00c40048001002e003400380a30016003c2518057000a1b4c260870717c629a463b8024801f002401880010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok699581 : (runProg 6 (evenMask 217) (s699581,get4 s699581 0) p699581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  intro h16 h24 h40 h44 h52 h60 h64 h80 h94 h104 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s699581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2822,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z606,Z3635,Z606,Z606⟩,(R u89 Z1318 89),(R u104 Z2079 104)⟩,⟨⟨Z172,Z3158,Z172,Z172⟩,⟨(R Z749 u16 16),Z3803,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u89 Z1484 89),(R u41 Z2295 41)⟩,⟨⟨Z282,Z3319,Z282,Z282⟩,⟨Z1016,Z3908,Z1016,Z1016⟩,Z1607,(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨(R Z400 u80 80),Z3458,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1171 u24 24),(R Z1897 u33 33),Z2681⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u104 Z2876 104),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z634,Z3670,Z634,Z634⟩,Z1366,(R Z2143 u44 44)⟩,⟨⟨Z189,(R (R Z3208 u94 94) u118 118),Z189,Z189⟩,⟨Z883,Z3831,Z883,Z883⟩,Z1514,Z2347⟩,⟨⟨Z299,Z3339,Z299,Z299⟩,Z1044,Z1723,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z498,Z3515,Z498,Z498⟩,Z1198,(R Z1946 u40 40),(R u113 Z2725 113)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2999,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z680,Z3703,Z680,Z680⟩,(R u60 Z1404 60),(R u41 Z2185 41)⟩,⟨⟨(R u65 Z221 65),(R Z3235 u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z926,Z3863,Z926,Z926⟩,Z1561,(R Z2379 u109 109)⟩,⟨⟨Z319,Z3394,Z319,Z319⟩,Z1083,(R Z1761 u97 97),(R u113 Z2557 113)⟩,⟨⟨Z522,Z3553,Z522,Z522⟩,Z1241,Z1995,Z2752⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z720 u80 80) u94 94),Z3756,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,Z1437,Z2258⟩,⟨⟨Z256,Z3293,Z256,Z256⟩,⟨Z967,Z3880,Z967,Z967⟩,Z1586,Z2401⟩,⟨⟨Z346,Z3432,Z346,Z346⟩,Z1133,Z1818,(R u60 (R u52 Z2633 52) 60)⟩,⟨⟨(R Z562 u73 73),Z3596,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1277 89),(R u104 Z2062 104),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z614 u80 80),Z3644,(R Z614 u80 80),(R Z614 u80 80)⟩,(R Z1340 u94 94),(R u41 Z2086 41)⟩,⟨⟨Z176,Z3166,Z176,Z176⟩,⟨Z764,Z3813,Z764,Z764⟩,(R u89 Z1491 89),Z2332⟩,⟨⟨Z286,Z3323,Z286,Z286⟩,⟨Z1021,Z3915,Z1021,Z1021⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z472,Z3465,Z472,Z472⟩,Z1180,(R (R Z1923 u97 97) u109 109),(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 Z2957 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z644 u9 9),Z3675,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u89 Z1371 89),(R u105 Z2147 105)⟩,⟨⟨Z194,Z3222,Z194,Z194⟩,⟨Z897,Z3848,Z897,Z897⟩,Z1518,Z2366⟩,⟨⟨Z304,Z3352,Z304,Z304⟩,Z1052,Z1730,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z502,Z3525,Z502,Z502⟩,Z1229,(R u104 Z1951 104),Z2737⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3018,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z690,Z3710,Z690,Z690⟩,(R u60 Z1410 60),(R u105 Z2198 105)⟩,⟨⟨(R u65 Z231 65),Z3240,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z932 u81 81),Z3868,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1568,Z2386⟩,⟨⟨Z329,Z3412,Z329,Z329⟩,Z1095,Z1770,(R u52 (R u49 Z2576 49) 52)⟩,⟨⟨Z532,Z3560,Z532,Z532⟩,Z1245,(R Z1999 u40 40),Z2759⟩⟩,⟨⟨⟨Z146,Z3109,Z146,Z146⟩,⟨Z724,Z3761,Z724,Z724⟩,Z1447,Z2267⟩,⟨⟨Z260,Z3300,Z260,Z260⟩,⟨Z971,Z3884,Z971,Z971⟩,Z1593,Z2414⟩,⟨⟨Z354,Z3437,Z354,Z354⟩,(R (R Z1145 u94 94) u118 118),(R u52 Z1834 52),(R u60 (R u52 Z2637 52) 60)⟩,⟨⟨Z568,Z3608,Z568,Z568⟩,(R u25 Z1290 25),(R u104 Z2066 104),Z2807⟩⟩⟩,⟨⟨⟨⟨Z35,Z2836,Z35,Z35⟩,⟨Z618,Z3651,Z618,Z618⟩,(R u25 Z1344 25),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z180,Z3178,Z180,Z180⟩,⟨Z768,Z3822,Z768,Z768⟩,Z1503,Z2339⟩,⟨⟨Z291,Z3327,Z291,Z291⟩,Z1029,Z1650,(R u104 Z2469 104)⟩,⟨⟨Z476,Z3495,Z476,Z476⟩,Z1189,Z1931,(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u60 Z2962 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z658,Z3682,Z658,Z658⟩,(R u89 Z1381 89),(R u105 Z2151 105)⟩,⟨⟨(R u1 Z201 1),Z3226,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z907 u17 17),Z3855,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1525,Z2370⟩,⟨⟨Z308,Z3370,Z308,Z308⟩,(R Z1068 u17 17),Z1749,(R u52 (R u49 Z2525 49) 52)⟩,⟨⟨(R Z509 u73 73),Z3531,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1233,Z1968,Z2744⟩⟩,⟨⟨⟨Z113,Z3044,Z113,Z113⟩,⟨(R Z694 u16 16),Z3722,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u60 Z1414 60),(R u105 Z2208 105)⟩,⟨⟨(R u65 Z238 65),Z3251,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z941,Z3872,Z941,Z941⟩,Z1572,Z2390⟩,⟨⟨Z335,Z3418,Z335,Z335⟩,(R Z1116 u24 24),(R Z1789 u33 33),(R u49 Z2588 49)⟩,⟨⟨Z543,Z3575,Z543,Z543⟩,Z1250,(R u104 Z2008 104),Z2791⟩⟩,⟨⟨⟨Z152,(R Z3130 u57 57),Z152,Z152⟩,⟨Z739,Z3765,Z739,Z739⟩,(R u25 Z1454 25),(R u41 Z2281 41)⟩,⟨⟨Z264,Z3310,Z264,Z264⟩,⟨(R Z986 u81 81),Z3896,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1597,Z2426⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3446,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1159,(R u104 Z1857 104),(R u60 (R u52 Z2642 52) 60)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3614,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u25 Z1294 25),(R u104 Z2070 104),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2840,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z627,Z3656,Z627,Z627⟩,(R u25 Z1354 25),(R u41 Z2124 41)⟩,⟨⟨Z184,(R Z3182 u64 64),Z184,Z184⟩,⟨(R Z773 u80 80),Z3827,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1510,Z2343⟩,⟨⟨Z295,Z3333,Z295,Z295⟩,(R Z1039 u116 116),(R (R Z1656 u80 80) u94 94),(R Z2484 u80 80)⟩,⟨⟨(R Z483 u9 9),Z3503,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1193,Z1941,(R u113 Z2718 113)⟩⟩,⟨⟨⟨Z87,Z2991,Z87,Z87⟩,⟨Z671,Z3688,Z671,Z671⟩,Z1399,Z2170⟩,⟨⟨(R u1 Z211 1),Z3231,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z922,Z3859,Z922,Z922⟩,Z1557,Z2374⟩,⟨⟨Z315,Z3385,Z315,Z315⟩,Z1076,Z1754,(R u49 Z2530 49)⟩,⟨⟨Z518,Z3538,Z518,Z518⟩,Z1237,Z1990,Z2748⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u60 (R u52 Z3054 52) 60),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z702,Z3745,Z702,Z702⟩,Z1428,(R u105 Z2212 105)⟩,⟨⟨Z249,Z3261,Z249,Z249⟩,⟨Z955,Z3876,Z955,Z955⟩,Z1582,Z2397⟩,⟨⟨Z342,Z3425,Z342,Z342⟩,Z1120,Z1810,(R u113 Z2614 113)⟩,⟨⟨Z548,Z3582,Z548,Z548⟩,(R u25 Z1261 25),(R u104 Z2058 104),Z2796⟩⟩,⟨⟨⟨Z158,Z3140,Z158,Z158⟩,⟨(R Z745 u16 16),Z3773,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u25 Z1464 25),(R u41 Z2288 41)⟩,⟨⟨Z272,(R Z3315 u124 124),Z272,Z272⟩,⟨(R u52 Z999 52),Z3902,(R u52 Z999 52),(R u52 Z999 52)⟩,Z1602,(R Z2430 u109 109)⟩,⟨⟨(R u104 Z386 104),Z3452,(R u104 Z386 104),(R u104 Z386 104)⟩,Z1167,Z1874,(R u60 (R u52 Z2646 52) 60)⟩,⟨⟨Z595,Z3618,Z595,Z595⟩,(R u25 Z1298 25),(R u104 Z2075 104),Z2818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z607,Z3637,Z607,Z607⟩,(R u89 Z1322 89),(R u104 Z2080 104)⟩,⟨⟨Z173,Z3163,Z173,Z173⟩,⟨Z761,Z3806,Z761,Z761⟩,(R u89 Z1485 89),Z2300⟩,⟨⟨Z283,Z3320,Z283,Z283⟩,⟨Z1017,Z3909,Z1017,Z1017⟩,(R (R Z1627 u16 16) u24 24),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z459,Z3460,Z459,Z459⟩,(R Z1172 u24 24),Z1901,(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u104 Z2886 104),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z640 u9 9),Z3671,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u89 Z1368 89),(R u105 Z2144 105)⟩,⟨⟨Z190,(R (R Z3209 u94 94) u118 118),Z190,Z190⟩,⟨Z894,Z3832,Z894,Z894⟩,Z1515,Z2348⟩,⟨⟨Z300,Z3341,Z300,Z300⟩,Z1045,Z1724,(R u113 Z2506 113)⟩,⟨⟨Z499,Z3521,Z499,Z499⟩,Z1199,(R Z1947 u40 40),(R u113 Z2726 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u60 Z3004 60),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z681,Z3704,Z681,Z681⟩,Z1406,(R u41 Z2186 41)⟩,⟨⟨(R u65 Z225 65),(R Z3236 u64 64),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z927,Z3864,Z927,Z927⟩,Z1562,Z2382⟩,⟨⟨Z320,Z3395,Z320,Z320⟩,Z1084,(R Z1762 u97 97),(R u113 Z2558 113)⟩,⟨⟨Z529,Z3555,Z529,Z529⟩,Z1242,Z1996,Z2753⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3105,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z721 u80 80) u94 94),Z3758,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R Z1442 u124 124),Z2260⟩,⟨⟨Z257,Z3294,Z257,Z257⟩,⟨Z968,Z3881,Z968,Z968⟩,Z1587,Z2402⟩,⟨⟨Z348,Z3433,Z348,Z348⟩,(R Z1142 u94 94),(R u52 Z1821 52),(R u52 Z2634 52)⟩,⟨⟨(R Z564 u73 73),Z3598,(R Z564 u73 73),(R Z564 u73 73)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u104 Z2063 104),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z615,Z3645,Z615,Z615⟩,Z1341,(R u41 Z2090 41)⟩,⟨⟨Z177,Z3167,Z177,Z177⟩,⟨Z765,Z3814,Z765,Z765⟩,(R u89 Z1492 89),Z2333⟩,⟨⟨Z287,Z3324,Z287,Z287⟩,⟨Z1023,Z3916,Z1023,Z1023⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u104 Z2463 104)⟩,⟨⟨Z473,Z3467,Z473,Z473⟩,Z1185,Z1924,(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z2958 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z646,Z3677,Z646,Z646⟩,(R u89 Z1378 89),(R u105 Z2148 105)⟩,⟨⟨(R u1 Z195 1),Z3223,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z901,Z3849,Z901,Z901⟩,Z1519,Z2367⟩,⟨⟨Z305,Z3355,Z305,Z305⟩,Z1056,Z1732,Z2522⟩,⟨⟨Z503,Z3527,Z503,Z503⟩,Z1230,(R u104 Z1961 104),Z2738⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3025 u57 57),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z691,Z3712,Z691,Z691⟩,Z1411,(R u105 Z2199 105)⟩,⟨⟨(R u65 Z232 65),Z3241,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z933 u81 81),Z3869,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1569,Z2387⟩,⟨⟨Z331,Z3413,Z331,Z331⟩,Z1103,Z1771,(R u52 (R u49 Z2578 49) 52)⟩,⟨⟨(R Z533 u9 9),Z3561,(R Z533 u9 9),(R Z533 u9 9)⟩,Z1246,(R Z2000 u40 40),Z2787⟩⟩,⟨⟨⟨Z147,Z3119,Z147,Z147⟩,⟨Z735,Z3762,Z735,Z735⟩,(R u25 Z1448 25),(R Z2270 u124 124)⟩,⟨⟨Z261,Z3304,Z261,Z261⟩,⟨Z972,Z3885,Z972,Z972⟩,Z1594,Z2415⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3439,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R (R Z1146 u94 94) u118 118),(R (R Z1840 u40 40) u44 44),(R u60 (R u52 Z2639 52) 60)⟩,⟨⟨Z579,Z3610,Z579,Z579⟩,(R u25 Z1291 25),(R u104 Z2067 104),Z2808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2837,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z620,Z3652,Z620,Z620⟩,(R u25 Z1345 25),Z2117⟩,⟨⟨Z181,(R Z3179 u64 64),Z181,Z181⟩,⟨Z769,Z3823,Z769,Z769⟩,Z1504,Z2340⟩,⟨⟨Z292,Z3328,Z292,Z292⟩,Z1036,(R (R Z1653 u80 80) u94 94),Z2473⟩,⟨⟨Z478,Z3496,Z478,Z478⟩,Z1190,Z1932,(R u49 Z2699 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2971 u57 57),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z666 u73 73) u109 109),Z3683,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u89 Z1383 89),(R u105 Z2152 105)⟩,⟨⟨(R u1 Z205 1),Z3227,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z908 u17 17),Z3856,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1553,Z2371⟩,⟨⟨Z309,Z3372,Z309,Z309⟩,Z1070,Z1750,(R u52 (R u49 Z2526 49) 52)⟩,⟨⟨(R Z510 u73 73),Z3533,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1234,(R Z1975 u118 118),Z2745⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3046 u121 121) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z695 u16 16),Z3733,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1415,(R u105 Z2209 105)⟩,⟨⟨(R u65 Z239 65),Z3252,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z942,Z3873,Z942,Z942⟩,Z1573,Z2391⟩,⟨⟨Z336,Z3420,Z336,Z336⟩,(R Z1117 u24 24),(R Z1791 u33 33),(R u49 Z2591 49)⟩,⟨⟨Z544,Z3577,Z544,Z544⟩,Z1251,(R u104 Z2011 104),Z2793⟩⟩,⟨⟨⟨Z153,(R Z3131 u57 57),Z153,Z153⟩,⟨Z741,Z3767,Z741,Z741⟩,(R u25 Z1458 25),(R u41 Z2282 41)⟩,⟨⟨Z265,(R Z3311 u124 124),Z265,Z265⟩,⟨(R Z988 u81 81),Z3897,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1598,Z2427⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3447,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1162,(R Z1868 u116 116),(R u60 (R u52 Z2643 52) 60)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3615,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u25 Z1295 25),(R u104 Z2072 104),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u52 Z2841 52),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z628,Z3660,Z628,Z628⟩,(R u25 Z1355 25),(R u41 Z2125 41)⟩,⟨⟨Z185,(R Z3184 u64 64),Z185,Z185⟩,⟨(R Z774 u80 80),Z3828,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1511,Z2344⟩,⟨⟨Z296,Z3334,Z296,Z296⟩,(R Z1040 u116 116),(R Z1657 u80 80),(R u49 Z2490 49)⟩,⟨⟨(R Z484 u9 9),Z3505,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1195,Z1942,(R u113 Z2719 113)⟩⟩,⟨⟨⟨Z88,(R (R Z2994 u121 121) u124 124),Z88,Z88⟩,⟨Z676,Z3697,Z676,Z676⟩,Z1400,(R u41 Z2181 41)⟩,⟨⟨(R u1 Z212 1),(R Z3232 u64 64),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z923,Z3860,Z923,Z923⟩,Z1558,Z2375⟩,⟨⟨Z316,Z3390,Z316,Z316⟩,Z1077,Z1757,(R u49 Z2531 49)⟩,⟨⟨Z519,Z3540,Z519,Z519⟩,Z1238,Z1991,Z2749⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u60 Z3056 60),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z704,Z3752,Z704,Z704⟩,Z1431,Z2221⟩,⟨⟨Z250,Z3262,Z250,Z250⟩,⟨(R Z959 u17 17),Z3877,(R Z959 u17 17),(R Z959 u17 17)⟩,Z1583,Z2398⟩,⟨⟨Z343,Z3427,Z343,Z343⟩,(R Z1121 u24 24),(R Z1812 u97 97),(R u113 Z2615 113)⟩,⟨⟨Z555,Z3587,Z555,Z555⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u104 Z2059 104),Z2797⟩⟩,⟨⟨⟨Z159,Z3146,Z159,Z159⟩,⟨(R Z746 u16 16),Z3774,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u25 Z1465 25),(R u41 Z2289 41)⟩,⟨⟨Z275,(R Z3316 u124 124),Z275,Z275⟩,⟨(R u52 Z1004 52),Z3903,(R u52 Z1004 52),(R u52 Z1004 52)⟩,Z1603,(R Z2434 u109 109)⟩,⟨⟨(R u104 Z389 104),Z3454,(R u104 Z389 104),(R u104 Z389 104)⟩,Z1168,Z1875,(R u52 Z2647 52)⟩,⟨⟨Z599,Z3619,Z599,Z599⟩,Z1314,(R u104 Z2076 104),Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2828,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z612 u80 80),Z3639,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u89 Z1323 89),(R u104 Z2081 104)⟩,⟨⟨Z174,Z3164,Z174,Z174⟩,⟨Z762,Z3808,Z762,Z762⟩,(R u89 Z1486 89),Z2329⟩,⟨⟨Z284,Z3321,Z284,Z284⟩,⟨Z1018,Z3910,Z1018,Z1018⟩,(R (R Z1628 u24 24) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z470,Z3463,Z470,Z470⟩,(R Z1173 u24 24),(R (R Z1918 u97 97) u109 109),(R u49 Z2686 49)⟩⟩,⟨⟨⟨Z61,(R (R Z2888 u116 116) u118 118),Z61,Z61⟩,⟨(R Z641 u9 9),Z3672,(R Z641 u9 9),(R Z641 u9 9)⟩,(R u89 Z1369 89),(R u105 Z2145 105)⟩,⟨⟨Z192,(R (R Z3210 u94 94) u118 118),Z192,Z192⟩,⟨Z895,Z3842,Z895,Z895⟩,Z1516,Z2349⟩,⟨⟨Z302,Z3343,Z302,Z302⟩,Z1046,Z1725,(R u113 Z2507 113)⟩,⟨⟨Z500,Z3522,Z500,Z500⟩,Z1200,(R Z1948 u40 40),(R Z2731 u118 118)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u60 Z3005 60),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z688,Z3706,Z688,Z688⟩,(R u60 Z1407 60),(R Z2195 u44 44)⟩,⟨⟨(R u65 Z226 65),Z3238,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z928,Z3866,Z928,Z928⟩,Z1563,Z2384⟩,⟨⟨Z326,Z3397,Z326,Z326⟩,(R Z1093 u81 81),(R Z1763 u97 97),(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z530,Z3557,Z530,Z530⟩,Z1243,Z1997,Z2754⟩⟩,⟨⟨⟨Z139,Z3107,Z139,Z139⟩,⟨(R Z722 u94 94),Z3759,(R Z722 u94 94),(R Z722 u94 94)⟩,(R Z1443 u124 124),Z2262⟩,⟨⟨Z258,Z3298,Z258,Z258⟩,⟨Z969,Z3882,Z969,Z969⟩,Z1588,Z2405⟩,⟨⟨Z349,Z3434,Z349,Z349⟩,(R (R Z1143 u94 94) u118 118),Z1822,(R u52 Z2635 52)⟩,⟨⟨Z565,Z3601,Z565,Z565⟩,Z1288,(R u104 Z2064 104),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z616 u80 80),Z3647,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u25 Z1342 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z178,Z3168,Z178,Z178⟩,⟨Z766,Z3820,Z766,Z766⟩,(R Z1497 u94 94),Z2337⟩,⟨⟨Z289,Z3325,Z289,Z289⟩,Z1026,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2464⟩,⟨⟨Z474,Z3488,Z474,Z474⟩,Z1186,Z1929,(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 Z2959 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z647,Z3679,Z647,Z647⟩,(R u89 Z1379 89),(R u105 Z2149 105)⟩,⟨⟨(R u1 Z199 1),Z3224,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z902,Z3852,Z902,Z902⟩,Z1520,Z2368⟩,⟨⟨Z306,Z3357,Z306,Z306⟩,(R Z1063 u17 17),(R Z1736 u33 33),(R u52 (R u49 Z2523 49) 52)⟩,⟨⟨Z504,Z3528,Z504,Z504⟩,Z1231,(R u104 Z1963 104),Z2742⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3042,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z692 u16 16),Z3716,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u60 Z1412 60),(R u105 Z2200 105)⟩,⟨⟨(R u65 Z233 65),Z3245,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z934 u81 81),Z3870,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1570,Z2388⟩,⟨⟨Z332,Z3415,Z332,Z332⟩,Z1104,Z1772,(R u52 (R u49 Z2579 49) 52)⟩,⟨⟨(R Z536 u9 9),Z3564,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1247,(R Z2001 u40 40),Z2789⟩⟩,⟨⟨⟨Z148,Z3121,Z148,Z148⟩,⟨Z736,Z3763,Z736,Z736⟩,(R u25 Z1452 25),(R Z2272 u124 124)⟩,⟨⟨Z262,Z3305,Z262,Z262⟩,⟨Z980,Z3886,Z980,Z980⟩,Z1595,Z2417⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3441,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R (R Z1147 u94 94) u118 118),(R u104 Z1845 104),(R u52 Z2640 52)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3611,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u25 Z1292 25),(R u104 Z2068 104),Z2809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2838,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z621,Z3653,Z621,Z621⟩,(R u25 Z1352 25),(R u41 Z2122 41)⟩,⟨⟨Z182,(R Z3180 u64 64),Z182,Z182⟩,⟨(R Z771 u80 80),Z3824,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1508,Z2341⟩,⟨⟨Z293,Z3331,Z293,Z293⟩,(R Z1037 u116 116),(R Z1654 u94 94),(R u104 Z2475 104)⟩,⟨⟨Z479,Z3498,Z479,Z479⟩,Z1191,Z1933,(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2989,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3684,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,Z1392,(R u105 Z2153 105)⟩,⟨⟨(R u1 Z206 1),Z3229,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z920,Z3857,Z920,Z920⟩,Z1555,Z2372⟩,⟨⟨Z310,Z3375,Z310,Z310⟩,Z1071,Z1751,(R u49 Z2527 49)⟩,⟨⟨Z512,Z3534,Z512,Z512⟩,Z1235,Z1977,Z2746⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3048 u121 121) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z696,Z3735,Z696,Z696⟩,Z1425,(R u105 Z2210 105)⟩,⟨⟨Z244,Z3259,Z244,Z244⟩,⟨Z943,Z3874,Z943,Z943⟩,Z1579,Z2392⟩,⟨⟨Z340,Z3422,Z340,Z340⟩,(R Z1118 u24 24),Z1796,(R u113 Z2612 113)⟩,⟨⟨Z545,Z3578,Z545,Z545⟩,(R u25 Z1256 25),Z2029,Z2794⟩⟩,⟨⟨⟨Z154,Z3133,Z154,Z154⟩,⟨Z743,Z3769,Z743,Z743⟩,(R u25 Z1459 25),(R u41 Z2283 41)⟩,⟨⟨Z266,(R Z3312 u124 124),Z266,Z266⟩,⟨Z989,Z3898,Z989,Z989⟩,Z1599,Z2428⟩,⟨⟨Z380,Z3449,Z380,Z380⟩,Z1163,Z1871,(R u52 Z2644 52)⟩,⟨⟨Z593,Z3616,Z593,Z593⟩,(R u25 Z1296 25),(R u104 Z2073 104),Z2816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z632,Z3665,Z632,Z632⟩,(R u25 Z1356 25),(R u41 Z2126 41)⟩,⟨⟨Z186,(R (R Z3206 u94 94) u118 118),Z186,Z186⟩,⟨(R Z775 u80 80),Z3829,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1512,Z2345⟩,⟨⟨Z297,Z3335,Z297,Z297⟩,(R Z1041 u116 116),(R (R Z1658 u80 80) u94 94),(R u49 Z2491 49)⟩,⟨⟨Z496,Z3506,Z496,Z496⟩,Z1196,Z1943,(R u113 Z2720 113)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z2995 u121 121) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z677,Z3699,Z677,Z677⟩,(R u60 Z1401 60),(R u41 Z2182 41)⟩,⟨⟨(R u1 Z213 1),(R Z3233 u64 64),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z924,Z3861,Z924,Z924⟩,Z1559,(R Z2376 u109 109)⟩,⟨⟨Z317,Z3392,Z317,Z317⟩,Z1078,(R Z1759 u97 97),(R u49 Z2532 49)⟩,⟨⟨Z520,Z3542,Z520,Z520⟩,Z1239,Z1992,Z2750⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u60 (R u52 Z3061 52) 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z718 u80 80) u94 94),Z3753,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,Z1432,Z2254⟩,⟨⟨Z251,Z3263,Z251,Z251⟩,⟨(R Z960 u17 17),Z3878,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1584,Z2399⟩,⟨⟨Z344,Z3428,Z344,Z344⟩,Z1124,(R Z1813 u97 97),(R u113 Z2616 113)⟩,⟨⟨Z556,Z3591,Z556,Z556⟩,(R u89 Z1272 89),(R u104 Z2060 104),Z2801⟩⟩,⟨⟨⟨Z160,(R (R Z3152 u109 109) u121 121),Z160,Z160⟩,⟨(R Z747 u16 16),Z3793,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u25 Z1466 25),(R u41 Z2293 41)⟩,⟨⟨Z276,Z3317,Z276,Z276⟩,⟨(R u52 Z1005 52),Z3904,(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z1605,Z2435⟩,⟨⟨(R u104 Z392 104),Z3455,(R u104 Z392 104),(R u104 Z392 104)⟩,(R Z1169 u24 24),Z1880,(R u60 (R u52 Z2648 52) 60)⟩,⟨⟨Z601,Z3620,Z601,Z601⟩,(R u89 Z1316 89),(R u104 Z2077 104),Z2820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2829,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z613 u80 80),Z3641,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u89 Z1324 89),(R u41 Z2085 41)⟩,⟨⟨Z175,Z3165,Z175,Z175⟩,⟨Z763,Z3810,Z763,Z763⟩,(R u89 Z1490 89),Z2331⟩,⟨⟨Z285,Z3322,Z285,Z285⟩,⟨Z1020,Z3911,Z1020,Z1020⟩,(R (R Z1629 u16 16) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z471,Z3464,Z471,Z471⟩,Z1174,(R (R Z1922 u97 97) u109 109),(R u49 Z2687 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2946,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z643 u9 9),Z3674,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u89 Z1370 89),(R u105 Z2146 105)⟩,⟨⟨Z193,Z3211,Z193,Z193⟩,⟨Z896,Z3847,Z896,Z896⟩,Z1517,Z2352⟩,⟨⟨Z303,Z3351,Z303,Z303⟩,Z1051,Z1729,(R u113 Z2511 113)⟩,⟨⟨Z501,Z3524,Z501,Z501⟩,Z1228,(R Z1950 u40 40),Z2736⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u60 Z3006 60),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z689,Z3708,Z689,Z689⟩,(R u60 Z1409 60),(R u105 Z2197 105)⟩,⟨⟨(R u65 Z227 65),Z3239,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z931 u81 81),Z3867,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1567,Z2385⟩,⟨⟨Z328,Z3399,Z328,Z328⟩,(R Z1094 u81 81),Z1765,Z2575⟩,⟨⟨Z531,Z3559,Z531,Z531⟩,Z1244,(R Z1998 u40 40),Z2756⟩⟩,⟨⟨⟨Z141,Z3108,Z141,Z141⟩,⟨(R (R Z723 u80 80) u94 94),Z3760,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R Z1444 u124 124),Z2264⟩,⟨⟨Z259,Z3299,Z259,Z259⟩,⟨Z970,Z3883,Z970,Z970⟩,Z1589,Z2408⟩,⟨⟨Z353,Z3436,Z353,Z353⟩,(R Z1144 u118 118),(R u52 Z1828 52),(R u60 (R u52 Z2636 52) 60)⟩,⟨⟨Z567,Z3603,Z567,Z567⟩,(R u25 Z1289 25),(R u104 Z2065 104),Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2834,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z617 u80 80),Z3649,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u25 Z1343 25),(R u105 Z2101 105)⟩,⟨⟨Z179,Z3176,Z179,Z179⟩,⟨Z767,Z3821,Z767,Z767⟩,Z1502,Z2338⟩,⟨⟨Z290,Z3326,Z290,Z290⟩,Z1027,Z1639,(R u104 Z2466 104)⟩,⟨⟨Z475,Z3493,Z475,Z475⟩,Z1187,Z1930,(R u49 Z2694 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u60 Z2960 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z652,Z3680,Z652,Z652⟩,(R u89 Z1380 89),(R u105 Z2150 105)⟩,⟨⟨(R u1 Z200 1),Z3225,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z905 u17 17),Z3854,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1524,Z2369⟩,⟨⟨Z307,Z3363,Z307,Z307⟩,(R Z1067 u17 17),(R Z1737 u33 33),(R u52 (R u49 Z2524 49) 52)⟩,⟨⟨Z505,Z3530,Z505,Z505⟩,Z1232,(R u104 Z1965 104),Z2743⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3043,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z693 u16 16),Z3719,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u60 Z1413 60),(R u105 Z2207 105)⟩,⟨⟨(R u65 Z237 65),Z3248,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z936,Z3871,Z936,Z936⟩,Z1571,Z2389⟩,⟨⟨Z334,Z3417,Z334,Z334⟩,Z1115,Z1784,(R u49 Z2586 49)⟩,⟨⟨(R Z538 u9 9),Z3572,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1248,(R Z2002 u40 40),Z2790⟩⟩,⟨⟨⟨Z150,(R Z3126 u57 57),Z150,Z150⟩,⟨Z738,Z3764,Z738,Z738⟩,(R u25 Z1453 25),(R u41 Z2277 41)⟩,⟨⟨Z263,Z3306,Z263,Z263⟩,⟨Z981,Z3893,Z981,Z981⟩,Z1596,Z2418⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3445,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1148,(R u104 Z1855 104),(R u52 Z2641 52)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3613,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u25 Z1293 25),(R u104 Z2069 104),Z2810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2839,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z622,Z3654,Z622,Z622⟩,(R u25 Z1353 25),(R u41 Z2123 41)⟩,⟨⟨Z183,(R Z3181 u64 64),Z183,Z183⟩,⟨(R Z772 u80 80),Z3826,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1509,Z2342⟩,⟨⟨Z294,Z3332,Z294,Z294⟩,(R Z1038 u116 116),(R (R Z1655 u80 80) u94 94),(R u104 Z2478 104)⟩,⟨⟨(R Z480 u9 9),Z3500,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1192,Z1934,Z2705⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2990,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3686,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,Z1394,Z2169⟩,⟨⟨(R u1 Z207 1),Z3230,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z921,Z3858,Z921,Z921⟩,Z1556,Z2373⟩,⟨⟨Z314,Z3384,Z314,Z314⟩,Z1072,Z1753,(R u49 Z2529 49)⟩,⟨⟨Z517,Z3536,Z517,Z517⟩,Z1236,Z1988,Z2747⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3049 u121 121) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z697 u16 16),Z3739,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1426,(R u105 Z2211 105)⟩,⟨⟨Z247,Z3260,Z247,Z247⟩,⟨Z953,Z3875,Z953,Z953⟩,Z1581,Z2396⟩,⟨⟨Z341,Z3424,Z341,Z341⟩,(R Z1119 u24 24),Z1800,(R u113 Z2613 113)⟩,⟨⟨Z547,Z3579,Z547,Z547⟩,(R u25 Z1257 25),(R u104 Z2057 104),Z2795⟩⟩,⟨⟨⟨Z156,Z3135,Z156,Z156⟩,⟨Z744,Z3771,Z744,Z744⟩,(R u25 Z1460 25),(R u41 Z2287 41)⟩,⟨⟨Z267,(R Z3313 u124 124),Z267,Z267⟩,⟨(R u52 Z993 52),Z3901,(R u52 Z993 52),(R u52 Z993 52)⟩,Z1601,(R Z2429 u109 109)⟩,⟨⟨(R u104 Z383 104),Z3451,(R u104 Z383 104),(R u104 Z383 104)⟩,Z1164,Z1873,(R u60 (R u52 Z2645 52) 60)⟩,⟨⟨Z594,Z3617,Z594,Z594⟩,(R u25 Z1297 25),(R u104 Z2074 104),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u104 Z2874 104),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z633,Z3668,Z633,Z633⟩,(R u25 Z1357 25),(R u41 Z2127 41)⟩,⟨⟨Z187,(R Z3207 u94 94),Z187,Z187⟩,⟨Z776,Z3830,Z776,Z776⟩,Z1513,Z2346⟩,⟨⟨Z298,Z3337,Z298,Z298⟩,Z1042,Z1712,(R u49 Z2495 49)⟩,⟨⟨Z497,Z3510,Z497,Z497⟩,Z1197,(R Z1945 u40 40),(R u113 Z2724 113)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z2996 u121 121) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z679,Z3701,Z679,Z679⟩,(R u60 Z1403 60),(R u41 Z2183 41)⟩,⟨⟨Z218,(R Z3234 u64 64),Z218,Z218⟩,⟨Z925,Z3862,Z925,Z925⟩,Z1560,(R Z2377 u109 109)⟩,⟨⟨Z318,Z3393,Z318,Z318⟩,Z1082,(R Z1760 u97 97),(R u113 Z2556 113)⟩,⟨⟨Z521,Z3543,Z521,Z521⟩,Z1240,Z1993,Z2751⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u60 (R u52 Z3067 52) 60),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z719 u80 80),Z3755,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1434,Z2256⟩,⟨⟨Z255,Z3292,Z255,Z255⟩,⟨(R Z962 u17 17),Z3879,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1585,Z2400⟩,⟨⟨Z345,Z3430,Z345,Z345⟩,Z1127,(R Z1817 u97 97),(R Z2626 u116 116)⟩,⟨⟨(R Z560 u73 73),Z3594,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u89 Z1273 89),(R u104 Z2061 104),Z2802⟩⟩,⟨⟨⟨Z165,(R (R Z3157 u109 109) u121 121),Z165,Z165⟩,⟨(R Z748 u16 16),Z3801,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1471,(R u41 Z2294 41)⟩,⟨⟨Z281,Z3318,Z281,Z281⟩,⟨(R Z1010 u24 24),Z3907,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1606,(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨(R u104 Z398 104),Z3456,(R u104 Z398 104),(R u104 Z398 104)⟩,(R Z1170 u24 24),(R Z1896 u33 33),(R u52 Z2651 52)⟩,⟨⟨Z605,Z3632,Z605,Z605⟩,(R u89 Z1317 89),(R u104 Z2078 104),Z2821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p699581 ok699581)
