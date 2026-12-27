import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s647461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389615675) (lf 57349) (lf 57349)) (node (lf 1269787) (lf 1294366) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 52232775720983)) (node (node (lf 40134926016521) (lf 3178761) (lf 40134926016521) (lf 40134926016521)) (lf 10551960982613777367054) (lf 106115557138589) (lf 8255135819)) (node (node (lf 86321394720907) (lf 3309867) (lf 86321394720907) (lf 86321394720907)) (lf 1400875) (lf 1026937276696404100) (lf 15101321375)) (node (node (lf 10182836931263069331460) (lf 3342681) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 3825639461) (lf 14027432077) (lf 16980467885))) (node (node (node (lf 4630814725) (lf 1711436585662906428) (lf 4630814725) (lf 4630814725)) (lf 120407194820747) (lf 1531963) (lf 9076798002144061472918)) (node (node (lf 110511187435657) (lf 3178773) (lf 110511187435657) (lf 110511187435657)) (lf 55528894308389) (lf 4362592315) (lf 53332555816989)) (node (node (lf 6346382602072256233604) (lf 3359035) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1351104630041640972) (lf 57729259986953) (lf 123709890961617)) (node (node (lf 1237015) (lf 3260771) (lf 1237015) (lf 1237015)) (lf 12148056213) (lf 122059750981774) (lf 13724918087123332661300))) (node (node (node (lf 1543626759) (lf 974943) (lf 1543626759) (lf 1543626759)) (lf 10478164980977407000588) (lf 16845889723) (lf 66526963769369)) (node (node (lf 5033517067) (lf 3162395) (lf 5033517067) (lf 5033517067)) (lf 1368103) (lf 1441187619047702584) (lf 139103322218715)) (node (node (lf 10671497359) (lf 3293509) (lf 10671497359) (lf 10671497359)) (lf 11879669927) (lf 972888033719779464) (lf 7852597349)) (node (node (lf 118208171532423) (lf 3342709) (lf 118208171532423) (lf 118208171532423)) (lf 12416639143) (lf 185823505596500) (lf 1684412239320891446))) (node (node (node (lf 13356032135) (lf 3227907) (lf 13356032135) (lf 13356032135)) (lf 990895282651873428) (lf 68723839311917) (lf 136904298930377)) (node (node (lf 42333143932939) (lf 3178789) (lf 42333143932939) (lf 42333143932939)) (lf 57727112224777) (lf 1613893) (lf 8265136760400524181660)) (node (node (lf 149534722326536) (lf 3490125) (lf 149534722326536) (lf 149534722326536)) (lf 11879653521) (lf 51132458639373) (lf 8121032805)) (node (node (lf 10330573028832560988168) (lf 3309947) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 66524279136281) (lf 14832836821) (lf 13872496543863466033208)))) (node (node (node (node (lf 1106053) (lf 139105067163835) (lf 1106053) (lf 1106053)) (node (lf 50031738740763) (lf 1638472) (lf 50031738740763) (lf 50031738740763)) (lf 106115288703129) (lf 7986667543)) (node (node (lf 92918464454791) (lf 3195149) (lf 92918464454791) (lf 92918464454791)) (lf 122606218043535) (lf 139101174472861) (lf 14967087323)) (node (node (lf 112710479093899) (lf 3506477) (lf 112710479093899) (lf 112710479093899)) (lf 12550774955) (lf 179225227747334) (lf 1843297)) (node (node (lf 86321931657349) (lf 3342685) (lf 86321931657349) (lf 86321931657349)) (lf 4094074901) (lf 14832738445) (lf 15369609389))) (node (node (node (lf 11074084997) (lf 17249050845) (lf 11074084997) (lf 11074084997)) (lf 981886983952621706) (lf 8254890043) (lf 53332287348761)) (node (node (lf 7379382255801213173892) (lf 3293461) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10773348927599102173188) (lf 4228341791) (lf 53332555767885)) (node (node (lf 7527046286980976582788) (lf 3178813) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 97318390292645) (lf 12101532535098123534404) (lf 9445746397716005191888)) (node (node (lf 30238650327047) (lf 3285391) (lf 30238650327047) (lf 30238650327047)) (lf 1499191) (lf 15101206733) (lf 139104933028021))) (node (node (node (lf 4764917767) (lf 1720442135784439870) (lf 4764917767) (lf 4764917767)) (lf 10478164998020038557708) (lf 9224227824150619963546) (lf 123709622509769)) (node (node (lf 13624254603) (lf 3375389) (lf 13624254603) (lf 13624254603)) (lf 11342766215) (lf 175926223011896) (lf 139103053766813)) (node (node (lf 10671480971) (lf 3293511) (lf 10671480971) (lf 10671480971)) (lf 12819194023) (lf 50032947060747) (lf 7852564517)) (node (node (lf 1253401) (lf 3277175) (lf 1253401) (lf 1253401)) (lf 12819292311) (lf 14631485652) (lf 136356019618006))) (node (node (node (lf 22541129293831) (lf 3293443) (lf 22541129293831) (lf 22541129293831)) (lf 1302559) (lf 68723570810909) (lf 9150593986187843240136)) (node (node (lf 42332338626565) (lf 3162407) (lf 42332338626565) (lf 42332338626565)) (lf 10920940888539839889416) (lf 55531042054213) (lf 1826911)) (node (node (lf 114910844559497) (lf 3227987) (lf 114910844559497) (lf 114910844559497)) (lf 106114751766673) (lf 1495245658989871116) (lf 66527500738601)) (node (node (lf 119307280507029) (lf 3441021) (lf 119307280507029) (lf 119307280507029)) (lf 31339638497305) (lf 14832804037) (lf 141303956299993)))) (node (node (node (node (lf 1089541) (lf 2072701) (lf 1089541) (lf 1089541)) (node (lf 10404369013426501148682) (lf 2064508) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 136901614280857) (lf 16577667287)) (node (node (lf 110512261111943) (lf 3293455) (lf 110512261111943) (lf 110512261111943)) (lf 999903581552459926) (lf 139100905906333) (lf 16846151899)) (node (node (lf 112709673787525) (lf 3227955) (lf 112709673787525) (lf 112709673787525)) (lf 12550758539) (lf 13490512007) (lf 1585320401457348696)) (node (node (lf 117108257235077) (lf 3440993) (lf 117108257235077) (lf 117108257235077)) (lf 7852171285) (lf 14966988943) (lf 128658162942124))) (node (node (node (lf 13221601413) (lf 16980549821) (lf 13221601413) (lf 13221601413)) (lf 51129237069845) (lf 3959775259) (lf 53332287332425)) (node (node (lf 1006739467) (lf 3277079) (lf 1006739467) (lf 1006739467)) (lf 125905692598437) (lf 12953575607) (lf 53332555702301)) (node (node (lf 1215980696489771014) (lf 3408193) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 11611234469) (lf 12101532535098123517960) (lf 1153045214564909264)) (node (node (lf 10256777044239291965446) (lf 3457393) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 7986421815) (lf 15101206673) (lf 139104664461493))) (node (node (node (lf 10134560903) (lf 141303956119745) (lf 10134560903) (lf 10134560903)) (lf 103914386186381) (lf 68723839311931) (lf 119311441666201)) (node (node (lf 13624369291) (lf 3490077) (lf 13624369291) (lf 13624369291)) (lf 15503646887) (lf 141300197728433) (lf 139103322218701)) (node (node (lf 1302671) (lf 3457353) (lf 1302671) (lf 1302671)) (lf 96768433111182) (lf 15772262603) (lf 1876133)) (node (node (lf 31337759285257) (lf 3449251) (lf 31337759285257) (lf 31337759285257)) (lf 16577388695) (lf 7852466261) (lf 66528440295513))) (node (node (node (lf 13745036271621) (lf 3391749) (lf 13745036271621) (lf 13745036271621)) (lf 52231030431771) (lf 95509714816837451367415836) (lf 1794139)) (node (node (lf 24740957888517) (lf 3326247) (lf 24740957888517) (lf 24740957888517)) (lf 101716705222823) (lf 117111747322053) (lf 53332690001951)) (node (node (lf 936845489248256140) (lf 3359063) (lf 936845489248256140) (lf 936845489248256140)) (lf 483383) (lf 121509793849541) (lf 7047028777)) (node (node (lf 101715094446217) (lf 3359103) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023593) (lf 14295802005) (lf 136905641107641)))) (node (node (node (node (lf 1409392645) (lf 1711436586065756252) (lf 1409392645) (lf 1409392645)) (lf 102814874558603) (lf 136901614182553) (lf 14967038103)) (node (node (lf 92919001325701) (lf 3440913) (lf 92919001325701) (lf 92919001325701)) (lf 1351717) (lf 9298010295745849426076) (lf 9224371956933029609626)) (node (node (lf 95118293049477) (lf 3506487) (lf 95118293049477) (lf 95118293049477)) (lf 1417261) (lf 14430036103) (lf 123710025212113)) (node (node (lf 117110136283269) (lf 3539297) (lf 117110136283269) (lf 117110136283269)) (lf 16443187381) (lf 14966907023) (lf 2007157))) (node (node (node (lf 1105927) (lf 8255365183) (lf 1105927) (lf 1105927)) (lf 33537050976269) (lf 12685107371) (lf 48933972287513)) (node (node (lf 2885804043) (lf 3424537) (lf 2885804043) (lf 2885804043)) (lf 1026919682631073957) (lf 12819292319) (lf 68725718556701)) (node (node (lf 9731956875) (lf 3522881) (lf 9731956875) (lf 9731956875)) (lf 11879686309) (lf 119310502125705) (lf 1925349)) (node (node (lf 100615582834823) (lf 3178869) (lf 100615582834823) (lf 100615582834823)) (lf 3691307031) (lf 1008921229187940496) (lf 1135041811574325428))) (node (node (node (lf 11208351879) (lf 3162371) (lf 11208351879) (lf 11208351879)) (lf 121506572181645) (lf 35738221977645) (lf 123709622493337)) (node (node (lf 15944059559947) (lf 3440927) (lf 15944059559947) (lf 15944059559947)) (lf 57727112241189) (lf 1153027620231151800) (lf 121510330736797)) (node (node (lf 1224988445433233416) (lf 3293515) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 11879686313) (lf 1053962173263995018) (lf 16577781959)) (node (node (lf 10330428896601853558792) (lf 3162491) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35737953558553) (lf 6241820693) (lf 66528305946681))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 40133852209157) (lf 40133852209157)) (lf 10551816850382935736334) (lf 103916399599773) (lf 6241869851)) (node (node (lf 81000833945388945089052676) (lf 3506473) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 792726454291169416) (lf 125908377247941) (lf 15101321435)) (node (node (lf 15944596496389) (lf 3539287) (lf 15944596496389) (lf 15944596496389)) (lf 1532087) (lf 121509793849485) (lf 1925323)) (node (node (lf 972878684850667668) (lf 3539327) (lf 972878684850667668) (lf 972878684850667668)) (lf 94300641405253634983526424) (lf 6376071255) (lf 1121531563521802424))))) (node (node (node (node (node (lf 90117) (lf 68727731871803) (lf 90117) (lf 90117)) (node (lf 17044376608779) (lf 1376296) (lf 17044376608779) (lf 17044376608779)) (lf 136901614297257) (lf 6376054855)) (node (node (lf 40134926082057) (lf 3211529) (lf 40134926082057) (lf 40134926082057)) (lf 87421577519247) (lf 139101174472885) (lf 6107521051)) (node (node (lf 95117487743115) (lf 3326251) (lf 95117487743115) (lf 95117487743115)) (lf 32438613270539) (lf 1026937276964839556) (lf 14967070879)) (node (node (lf 10182981046451145187332) (lf 3391835) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 3825639445) (lf 14832738501) (lf 15772262573))) (node (node (node (lf 78582687194285503361908741) (lf 141304224768245) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 120409073901723) (lf 4228358203) (lf 1777753)) (node (node (lf 110512261177481) (lf 3195157) (lf 110512261177481) (lf 110512261177481)) (lf 55528894341157) (lf 35738356211743) (lf 68725718605901)) (node (node (lf 7526974222789667537028) (lf 3391803) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1351112876580225036) (lf 57730333745221) (lf 141302345474265)) (node (node (lf 17044108140551) (lf 3309923) (lf 17044108140551) (lf 17044108140551)) (lf 16443154597) (lf 122059750949006) (lf 13724936101521842143284))) (node (node (node (lf 2617368583) (lf 974911) (lf 2617368583) (lf 2617368583)) (lf 10478164998020038606868) (lf 12550758555) (lf 66526426767385)) (node (node (lf 9597722763) (lf 3244315) (lf 9597722763) (lf 9597722763)) (lf 30239321546759) (lf 1441187619047702584) (lf 123709890977949)) (node (node (lf 10671497359) (lf 3342661) (lf 10671497359) (lf 10671497359)) (lf 12819243175) (lf 972891882211819656) (lf 7047258181)) (node (node (lf 118209782210711) (lf 3162487) (lf 118209782210711) (lf 118209782210711)) (lf 12416639127) (lf 1761493) (lf 136905775440087))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 990895282651873420) (lf 68723839311901) (lf 123709622395033)) (node (node (lf 42334217674763) (lf 3260709) (lf 42334217674763) (lf 42334217674763)) (lf 57728185999369) (lf 46734412161093) (lf 9298167940976811344028)) (node (node (lf 114908697059465) (lf 3539277) (lf 114908697059465) (lf 114908697059465)) (lf 12953460881) (lf 1495245658989871172) (lf 7047258185)) (node (node (lf 10330573028832560971784) (lf 3375485) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 35737953542185) (lf 14564368581) (lf 13872496543862660726840)))) (node (node (node (node (lf 1138821) (lf 139105067032763) (lf 1138821) (lf 1138821)) (node (lf 10404224882845128286218) (lf 1671244) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 136902151184565) (lf 103367511432038939215052822)) (node (node (lf 110510650499207) (lf 3244301) (lf 110510650499207) (lf 110510650499207)) (lf 122608365592727) (lf 103915996946589) (lf 14832853195)) (node (node (lf 112711552835723) (lf 3522861) (lf 112711552835723) (lf 112711552835723)) (lf 11611234443) (lf 179226167271430) (lf 53332690051161)) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (lf 7852236853) (lf 8117504253868195217548) (lf 16980222125))) (node (node (node (lf 13221568645) (lf 17249050813) (lf 13221568645) (lf 13221568645)) (lf 1286173) (lf 4228341803) (lf 66526426882121)) (node (node (lf 7379454313395251101828) (lf 3326229) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10773348927599370608644) (lf 4228309023) (lf 68725987057749)) (node (node (lf 1171471) (lf 3244349) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 12101460469257547055112) (lf 1013431976714764496)) (node (node (lf 47830836371463) (lf 3375473) (lf 47830836371463) (lf 47830836371463)) (lf 4228325431) (lf 14027432081) (lf 136905641205973))) (node (node (node (lf 4765048839) (lf 141304224751841) (lf 4765048839) (lf 4765048839)) (lf 86322065875085) (lf 1548349) (lf 136904298930391)) (node (node (lf 10403045515) (lf 3391773) (lf 10403045515) (lf 10403045515)) (lf 15503532199) (lf 141300197744829) (lf 123709890928845)) (node (node (lf 1171595) (lf 3342663) (lf 1171595) (lf 1171595)) (lf 11476983951) (lf 181424519471114) (lf 6778560549)) (node (node (lf 13745439023113) (lf 3342711) (lf 13745439023113) (lf 13745439023113)) (lf 16577454263) (lf 1744981) (lf 136356019486902))) (node (node (node (lf 40133315338247) (lf 3318163) (lf 40133315338247) (lf 40133315338247)) (lf 17044242358287) (lf 68723570745373) (lf 8265118743802991411352)) (node (node (lf 24740957921293) (lf 3211559) (lf 24740957921293) (lf 24740957921293)) (lf 10920940896786378440712) (lf 11953940565911115726917) (lf 6510338139)) (node (node (lf 792713258540826760) (lf 3277139) (lf 792713258540826760) (lf 792713258540826760)) (lf 106114751733905) (lf 12249052438445024641036) (lf 57731139051561)) (node (node (lf 101715094462601) (lf 3473789) (lf 101715094462601) (lf 101715094462601)) (lf 66524279119913) (lf 16443482325) (lf 141303956299961)))) (node (node (node (node (lf 1409359877) (lf 68727732084829) (lf 1409359877) (lf 1409359877)) (lf 87421711769739) (lf 106115288604825) (lf 14564384919)) (node (node (lf 84122371432581) (lf 3326223) (lf 84122371432581) (lf 84122371432581)) (lf 999903581552459918) (lf 9298023808194401697964) (lf 14967070875)) (node (node (lf 95118293082253) (lf 3277107) (lf 95118293082253) (lf 95118293082253)) (lf 15772115115) (lf 118210990497927) (lf 193520556818524)) (node (node (lf 117110136316053) (lf 3473761) (lf 117110136316053) (lf 117110136316053)) (lf 12685090997) (lf 14966939847) (lf 138554170245292))) (node (node (node (lf 13221666949) (lf 139104664395965) (lf 13221666949) (lf 13221666949)) (lf 33537051025421) (lf 8254873627) (lf 66526963769429)) (node (node (lf 1812045835) (lf 3293463) (lf 1812045835) (lf 1812045835)) (lf 99517145063557) (lf 106115691372703) (lf 68725987057693)) (node (node (lf 1215988393071165446) (lf 3440961) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 103915460059277) (lf 119310502125765) (lf 1153045214430691536)) (node (node (lf 87421443301511) (lf 3482023) (lf 87421443301511) (lf 87421443301511)) (lf 4228309031) (lf 123709085556937) (lf 139104664330421))) (node (node (node (lf 11208302727) (lf 141304157634784) (lf 11208302727) (lf 11208302727)) (lf 121506572230797) (lf 33539064438813) (lf 136903762043033)) (node (node (lf 13624500363) (lf 3522845) (lf 13624500363) (lf 13624500363)) (lf 15503515783) (lf 141300197695665) (lf 123709890863261)) (node (node (lf 1187857) (lf 3539273) (lf 1187857) (lf 1187857)) (lf 104465417191566) (lf 13758980235) (lf 16443547845)) (node (node (lf 48929945329673) (lf 3473785) (lf 48929945329673) (lf 48929945329673)) (lf 9076653869361651826838) (lf 5973385237) (lf 66528440164409))) (node (node (node (lf 22541129293829) (lf 3416479) (lf 22541129293829) (lf 22541129293829)) (lf 34636696838159) (lf 106115557187757) (lf 6376104027)) (node (node (lf 42334217674757) (lf 3408169) (lf 42334217674757) (lf 42334217674757)) (lf 97318121808009) (lf 125907840344261) (lf 6510338079)) (node (node (lf 936845489248256136) (lf 3424599) (lf 936845489248256136) (lf 936845489248256136)) (lf 168229171806260) (lf 13758980293) (lf 66527500509225)) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023577) (lf 16443416725) (lf 1153058410315284696)))) (node (node (node (node (lf 2483134469) (lf 1711436586065756220) (lf 2483134469) (lf 2483134469)) (lf 120407060603019) (lf 7084382990303170461848) (lf 16577650887)) (node (node (lf 110511187370117) (lf 3457297) (lf 110511187370117) (lf 110511187370117)) (lf 29140078370853) (lf 9298023808193998979228) (lf 1810525)) (node (node (lf 112710479093893) (lf 3178809) (lf 112710479093893) (lf 112710479093893)) (lf 33538124849165) (lf 15503777927) (lf 141302345490653)) (node (node (lf 954848893111279748) (lf 3162467) (lf 954848893111279748) (lf 954848893111279748)) (lf 12685058213) (lf 122059750981830) (lf 68727597867109))) (node (node (node (lf 1006706695) (lf 1007711) (lf 1006706695) (lf 1006706695)) (lf 51129237020685) (lf 12685107355) (lf 66526426865689)) (node (node (lf 5033287691) (lf 3473689) (lf 5033287691) (lf 5033287691)) (lf 1026915284316102788) (lf 864796144299327646) (lf 68725718491165)) (node (node (lf 87420906365063) (lf 3547567) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 972891882211819716) (lf 1925351)) (node (node (lf 118207768879239) (lf 3228021) (lf 118207768879239) (lf 118207768879239)) (lf 7986405399) (lf 712789) (lf 2023543))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (lf 121508719730837) (lf 35738221977629) (lf 136903762026697)) (node (node (lf 24740152582155) (lf 3473695) (lf 24740152582155) (lf 24740152582155)) (lf 57728185999399) (lf 1153027620231151792) (lf 139103053717661)) (node (node (lf 1224988445433233416) (lf 3342667) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 12953460909) (lf 1679437) (lf 16577781927)) (node (node (lf 10330573011789929414664) (lf 3187075) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 66524816023607) (lf 7852433477) (lf 66527500640313))) (node (node (node (lf 40134925950981) (lf 3547567) (lf 40134925950981) (lf 40134925950981)) (lf 10551960965571011592206) (lf 139100906021037) (lf 6376087627)) (node (node (lf 81000834017446539126980612) (lf 3522857) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 828755251310133384) (lf 117111747289221) (lf 123710025195679)) (node (node (lf 29139004497941) (lf 3178841) (lf 29139004497941) (lf 29139004497941)) (lf 12483739828) (lf 13758980237) (lf 1925291)) (node (node (lf 7969822186296669536392) (lf 1179664) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719529) (lf 5973401671) (lf 1153058410315055288))))) (node (node (node (node (node (lf 90119) (lf 1702428837122097210) (lf 90119) (lf 90119)) (node (lf 32437673631771) (lf 1409068) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297241) (lf 6376054807)) (node (node (lf 79791760605869319544422404) (lf 3260681) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 105014032031895) (lf 106115557073053) (lf 8255135771)) (node (node (lf 112709673787531) (lf 3391789) (lf 112709673787531) (lf 112709673787531)) (lf 163830185680906) (lf 1630279) (lf 14967038111)) (node (node (lf 10182981059645284720644) (lf 3244381) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 7852204085) (lf 121509793800333) (lf 16980418765))) (node (node (node (lf 9463472261) (lf 17249050875) (lf 9463472261) (lf 9463472261)) (lf 981871590655615114) (lf 4094124075) (lf 53332287348809)) (node (node (lf 110512261243017) (lf 3227925) (lf 110512261243017) (lf 110512261243017)) (lf 55528357404677) (lf 4362592311) (lf 51133398229021)) (node (node (lf 7527046280383705464964) (lf 3473723) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 11068316684945203691532) (lf 57729259970569) (lf 141302345474257)) (node (node (lf 30238650343447) (lf 3342691) (lf 30238650343447) (lf 30238650343447)) (lf 16443154581) (lf 122059348295822) (lf 139104933028069))) (node (node (node (lf 4764852231) (lf 7986733119) (lf 4764852231) (lf 4764852231)) (lf 10478164998020038606860) (lf 16845856939) (lf 103971162662587912732344344)) (node (node (lf 10403029131) (lf 3277083) (lf 10403029131) (lf 10403029131)) (lf 161631833481222) (lf 175926223028284) (lf 139103053766861)) (node (node (lf 1187983) (lf 3211591) (lf 1187983) (lf 1187983)) (lf 11879637135) (lf 972891882211803272) (lf 7047258149)) (node (node (lf 963870386017198214) (lf 3211639) (lf 963870386017198214) (lf 963870386017198214)) (lf 16577405111) (lf 1794261) (lf 136905775440055))) (node (node (node (lf 1122313) (lf 3260675) (lf 1122313) (lf 1122313)) (lf 8117414155484147122316) (lf 33538661785629) (lf 136904298930329)) (node (node (lf 15944059559941) (lf 3309861) (lf 15944059559941) (lf 15944059559941)) (lf 10920724715757726105608) (lf 55530505183301) (lf 9298167940976811278492)) (node (node (lf 114908697043081) (lf 3162451) (lf 114908697043081) (lf 114908697043081)) (lf 106114751766697) (lf 12249052438445024641036) (lf 7047258153)) (node (node (lf 84122774184073) (lf 3391869) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542169) (lf 16443449557) (lf 13872496542763149099064)))) (node (node (node (node (lf 1138823) (lf 138555311341786) (lf 1138823) (lf 1138823)) (node (lf 10404368998033204142090) (lf 1835104) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 101716973658265) (lf 14967054551)) (node (node (lf 92919001325703) (lf 3211535) (lf 92919001325703) (lf 92919001325703)) (lf 855771350710796430) (lf 139100905971885) (lf 14832853147)) (node (node (lf 86321394720901) (lf 3162419) (lf 86321394720901) (lf 86321394720901)) (lf 15772000427) (lf 14430052551) (lf 1585320401457348696)) (node (node (lf 117108525703317) (lf 3375457) (lf 117108525703317) (lf 117108525703317)) (lf 3557072917) (lf 14966989003) (lf 138554170441932))) (node (node (node (lf 10000375941) (lf 141304224522429) (lf 10000375941) (lf 10000375941)) (lf 15944730714125) (lf 4228341787) (lf 48934106505241)) (node (node (lf 7379454317793297612932) (lf 3162391) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 99517413531813) (lf 12953575611) (lf 53332555767837)) (node (node (lf 17043571204107) (lf 3350935) (lf 17043571204107) (lf 17043571204107)) (lf 103915460059301) (lf 12101532526851584983048) (lf 1153045214564942040)) (node (node (lf 47832447049751) (lf 3408241) (lf 47832447049751) (lf 47832447049751)) (lf 3825655847) (lf 15101206729) (lf 136905641205941))) (node (node (node (lf 79187223900077411688054791) (lf 141304224751809) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 103914386186389) (lf 35738222026797) (lf 123709622509721)) (node (node (lf 11476787339) (lf 3440925) (lf 11476787339) (lf 11476787339)) (lf 127004935774343) (lf 141300197744825) (lf 139103322218709)) (node (node (lf 10671480967) (lf 3408201) (lf 10671480967) (lf 10671480967)) (lf 855780697633505422) (lf 181425458995210) (lf 2007269)) (node (node (lf 31337759301653) (lf 3408249) (lf 31337759301653) (lf 31337759301653)) (lf 12282290327) (lf 6241853525) (lf 135805122822326))) (node (node (node (lf 40133852209159) (lf 3326211) (lf 40133852209159) (lf 40133852209159)) (lf 34636696870927) (lf 95507501207548606221221916) (lf 9150593986187843240088)) (node (node (lf 42333143965709) (lf 3260711) (lf 42333143965709) (lf 42333143965709)) (lf 10920940896786378424328) (lf 11953940565910847266820) (lf 53332690034719)) (node (node (lf 936828446616682632) (lf 3293523) (lf 936828446616682632) (lf 936828446616682632)) (lf 864788446778294416) (lf 1495245658989821964) (lf 8121032777)) (node (node (lf 119307280507017) (lf 3506557) (lf 119307280507017) (lf 119307280507017)) (lf 66524279119897) (lf 14832803989) (lf 136905775325369)))) (node (node (node (node (lf 2483101701) (lf 68727732084797) (lf 2483101701) (lf 2483101701)) (lf 102815008792731) (lf 136902151184553) (lf 14967038151)) (node (node (lf 92918464454789) (lf 3375377) (lf 92918464454789) (lf 92918464454789)) (lf 999903581552427150) (lf 9298023808194401697948) (lf 14698504347)) (node (node (lf 112710479126669) (lf 3309875) (lf 112710479126669) (lf 112710479126669)) (lf 15771984011) (lf 127007083520135) (lf 193520556818520)) (node (node (lf 117108525670533) (lf 3490145) (lf 117108525670533) (lf 117108525670533)) (lf 12416622757) (lf 13624729743) (lf 138553767592108))) (node (node (node (lf 13221798021) (lf 9445872513900345000124) (lf 13221798021) (lf 13221798021)) (lf 51129237069837) (lf 94905178124558541550600218) (lf 53332287332377)) (node (node (lf 2885787659) (lf 3375385) (lf 2885787659) (lf 2885787659)) (lf 125906229469349) (lf 12953575583) (lf 68725718556749)) (node (node (lf 87420906365067) (lf 3473729) (lf 87420906365067) (lf 87420906365067)) (lf 12684992683) (lf 110514274869385) (lf 2900068)) (node (node (lf 100615985504407) (lf 3506545) (lf 100615985504407) (lf 100615985504407)) (lf 4228309015) (lf 114912724066449) (lf 1135043461982748884))) (node (node (node (lf 13355786375) (lf 141304157634752) (lf 13355786375) (lf 13355786375)) (lf 121508719730843) (lf 68723570860077) (lf 123709622493385)) (node (node (lf 7453250302387237781643) (lf 3359007) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1035927981128999046) (lf 869299194305118384) (lf 139103322218653)) (node (node (lf 9346855575561) (lf 3244363) (lf 9346855575561) (lf 9346855575561)) (lf 104465417158798) (lf 14698504331) (lf 16443547813)) (node (node (lf 48932092846101) (lf 3506553) (lf 48932092846101) (lf 48932092846101)) (lf 1515577) (lf 6241820741) (lf 66528306077785))) (node (node (node (lf 40133315338245) (lf 3449251) (lf 40133315338245) (lf 40133315338245)) (lf 52228882882575) (lf 106115557187741) (lf 6241869899)) (node (node (lf 42334217805837) (lf 3424553) (lf 42334217805837) (lf 42334217805837)) (lf 6789194545579406164104) (lf 112713432342661) (lf 6376087583)) (node (node (lf 936845489248239752) (lf 3473751) (lf 936845489248239752) (lf 936845489248239752)) (lf 1499317) (lf 112713566560397) (lf 13282196222757233557544)) (node (node (lf 828746454143238280) (lf 3473791) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279021593) (lf 9003002018649834291348) (lf 1153058410315284664)))) (node (node (node (node (lf 4630618117) (lf 14020088513050675216444) (lf 4630618117) (lf 4630618117)) (lf 120409073885339) (lf 9150449853405433594024) (lf 14430036119)) (node (node (lf 110512261111941) (lf 3490065) (lf 110512261111941) (lf 110512261111941)) (lf 24741763391493) (lf 1564735) (lf 53332555817037)) (node (node (lf 112711552835717) (lf 3211577) (lf 112711552835717) (lf 112711552835717)) (lf 11068316684945203691532) (lf 1035945575462789254) (lf 141302345490649)) (node (node (lf 954862087250813060) (lf 3195235) (lf 954862087250813060) (lf 954862087250813060)) (lf 12685058197) (lf 999913480043151502) (lf 68727597867093))) (node (node (node (lf 1543577607) (lf 1007679) (lf 1543577607) (lf 1543577607)) (lf 51131384569877) (lf 12819325099) (lf 66526963769417)) (node (node (lf 2885902347) (lf 3490073) (lf 2885902347) (lf 2885902347)) (lf 1026919682362613892) (lf 1581121) (lf 105181121517887267174711324)) (node (node (lf 9731956871) (lf 3178821) (lf 9731956871) (lf 9731956871)) (lf 12684992677) (lf 7969930299079227113608) (lf 15705358564)) (node (node (lf 118209782161559) (lf 3277173) (lf 118209782161559) (lf 118209782161559)) (lf 93696104730989123407757334) (lf 745557) (lf 8121147479))) (node (node (node (lf 11208417415) (lf 3195139) (lf 11208417415) (lf 11208417415)) (lf 846763051944411276) (lf 68723839311925) (lf 119311307448473)) (node (node (lf 42332338626571) (lf 3490079) (lf 42332338626571) (lf 42332338626571)) (lf 31338833158153) (lf 1153027620231119024) (lf 139103053652125)) (node (node (lf 149534722342924) (lf 3391821) (lf 149534722342924) (lf 149534722342924)) (lf 11879686289) (lf 42336231399437) (lf 15503777959)) (node (node (lf 10330573028832560988180) (lf 3219847) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 31339772715033) (lf 5704818709) (lf 13872496543863466164312))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (lf 10551960982613777399830) (lf 139100906021021) (lf 8255168603)) (node (node (lf 81000834017453136196747268) (lf 3244331) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 828759099802173576) (lf 125907840311429) (lf 15101321431)) (node (node (lf 46731190542357) (lf 3211609) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 14832771277) (lf 15772246187)) (node (node (lf 972878684850667656) (lf 1245208) (lf 972878684850667656) (lf 972878684850667656)) (lf 106115288719513) (lf 7986683991) (lf 1153058410180837560))))) (node (node (node (node (node (lf 141837671120900) (lf 139105067163867) (lf 141837671120900) (lf 141837671120900)) (node (lf 50029859676187) (lf 1572928) (lf 50029859676187) (lf 50029859676187)) (lf 106115288703145) (lf 5839052823)) (node (node (lf 84122371432583) (lf 3178765) (lf 84122371432583) (lf 84122371432583)) (lf 122606218076311) (lf 139101174472877) (lf 104576584825608357357895706)) (node (node (lf 95118293049483) (lf 3457325) (lf 95118293049483) (lf 95118293049483)) (lf 163831125205002) (lf 47833655336967) (lf 1008928926708973726)) (node (node (lf 10182981059645553156100) (lf 3277149) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 4094074917) (lf 13758931085) (lf 16980418733))) (node (node (node (lf 10000343173) (lf 141304224719037) (lf 10000343173) (lf 10000343173)) (lf 981886983818403978) (lf 4094124059) (lf 66526963769431)) (node (node (lf 6198790635083801870468) (lf 3277077) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10773348927599370633253) (lf 4362592287) (lf 68725718605853)) (node (node (lf 7527046286980976582794) (lf 3506491) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1351112876580175884) (lf 57730333745161) (lf 141302345441489)) (node (node (lf 47830836387863) (lf 3211625) (lf 47830836387863) (lf 47830836387863)) (lf 9002857885867424645268) (lf 14027432137) (lf 139104933028053))) (node (node (node (lf 2617434119) (lf 778303) (lf 2617434119) (lf 2617434119)) (lf 85837127663780156267462668) (lf 16845856923) (lf 103972048106303450790821912)) (node (node (lf 11476770955) (lf 3293467) (lf 11476770955) (lf 11476770955)) (lf 12282306727) (lf 175926223028280) (lf 121510733389981)) (node (node (lf 10671480971) (lf 3260743) (lf 10671480971) (lf 10671480971)) (lf 12819243151) (lf 1663051) (lf 7852564549)) (node (node (lf 963870386419851398) (lf 3252619) (lf 963870386419851398) (lf 963870386419851398)) (lf 12819292327) (lf 1794263) (lf 136905775308983))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 13745036271623) (lf 13745036271623)) (lf 990895282651824268) (lf 68723570810925) (lf 136903761928345)) (node (node (lf 24740152582149) (lf 3326245) (lf 24740152582149) (lf 24740152582149)) (lf 10920940896786378440740) (lf 42336097181701) (lf 9298167940976408625308)) (node (node (lf 114910844559501) (lf 3195219) (lf 114910844559501) (lf 114910844559501)) (lf 97318390276241) (lf 1495237412451287052) (lf 66527500738633)) (node (node (lf 101715094462613) (lf 3416479) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023605) (lf 14564368533) (lf 136905775554745)))) (node (node (node (node (lf 9262121092) (lf 138004414546106) (lf 9262121092) (lf 9262121092)) (node (lf 10404369013426366930954) (lf 2031736) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 136901614280873) (lf 14564384967)) (node (node (lf 110511187370119) (lf 3244303) (lf 110511187370119) (lf 110511187370119)) (lf 999886538786652302) (lf 139100905971869) (lf 14967070923)) (node (node (lf 95117487743109) (lf 3195187) (lf 95117487743109) (lf 95117487743109)) (lf 102815948431499) (lf 15503794375) (lf 1585320401457348696)) (node (node (lf 99516071190661) (lf 3408225) (lf 99516071190661) (lf 99516071190661)) (lf 7852171301) (lf 14027382927) (lf 138554170441900))) (node (node (node (lf 11074117765) (lf 16980549853) (lf 11074117765) (lf 11074117765)) (lf 33537051025429) (lf 8254906427) (lf 66526426882073)) (node (node (lf 1138699) (lf 3211543) (lf 1138699) (lf 1138699)) (lf 95119098552453) (lf 106115691405471) (lf 68725987057741)) (node (node (lf 17043571204103) (lf 3375425) (lf 17043571204103) (lf 17043571204103)) (lf 95119232770189) (lf 12101532535098123534344) (lf 1153045214564942032)) (node (node (lf 10256777044238889312262) (lf 3441009) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 3825655831) (lf 14027399313) (lf 136905641074869))) (node (node (node (lf 9597689991) (lf 141304224555201) (lf 9597689991) (lf 9597689991)) (lf 121506572230805) (lf 35738222026781) (lf 136903762043081)) (node (node (lf 11476885643) (lf 3473693) (lf 11476885643) (lf 11476885643)) (lf 12282290311) (lf 141300197728441) (lf 123709890928797)) (node (node (lf 1171591) (lf 3424585) (lf 1171591) (lf 1171591)) (lf 104465417191590) (lf 14698520779) (lf 1876165)) (node (node (lf 31337759301641) (lf 3424633) (lf 31337759301641) (lf 31337759301641)) (lf 16577388711) (lf 5973385285) (lf 2039929))) (node (node (node (lf 40134925950983) (lf 3350935) (lf 40134925950983) (lf 40134925950983)) (lf 52228882915343) (lf 95509714830349899919687708) (lf 9150562459341049888920)) (node (node (lf 42334217707533) (lf 3309863) (lf 42334217707533) (lf 42334217707533)) (lf 92919941079177) (lf 11953940565911115702276) (lf 6510338135)) (node (node (lf 7674638247921714299016) (lf 3342675) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 483381) (lf 14027432139) (lf 8121032745)) (node (node (lf 119309428007063) (lf 3539325) (lf 119309428007063) (lf 119309428007063)) (lf 35737953443865) (lf 16443416773) (lf 141303956283609)))) (node (node (node (node (lf 4630585349) (lf 68727329235005) (lf 4630585349) (lf 4630585349)) (lf 120407194837147) (lf 136902151184537) (lf 16577716439)) (node (node (lf 110510650499205) (lf 3408145) (lf 110510650499205) (lf 110510650499205)) (lf 8191210140077751713934) (lf 9298023808194401632412) (lf 16846119067)) (node (node (lf 112711552868493) (lf 3326259) (lf 112711552868493) (lf 112711552868493)) (lf 1053944578930204810) (lf 15503909063) (lf 193520556802136)) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (lf 12416622741) (lf 14966939791) (lf 3014760))) (node (node (node (lf 7231862348606289805445) (lf 1007735) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 51131384569883) (lf 12819341499) (lf 66526426865737)) (node (node (lf 1812062219) (lf 3408153) (lf 1812062219) (lf 1812062219)) (lf 125905424130181) (lf 12819325087) (lf 51132995575837)) (node (node (lf 9731956875) (lf 3506497) (lf 9731956875) (lf 9731956875)) (lf 11611234445) (lf 114912455614601) (lf 1892581)) (node (node (lf 118208171548823) (lf 3539313) (lf 118208171548823) (lf 118208171548823)) (lf 7986470967) (lf 123709085524113) (lf 1117027413064843444))) (node (node (node (lf 10134610055) (lf 141304157438144) (lf 10134610055) (lf 10134610055)) (lf 103914386137229) (lf 68723570860061) (lf 136904298930389)) (node (node (lf 1155085) (lf 3408159) (lf 1155085) (lf 1155085)) (lf 1384489) (lf 9445602264933595545776) (lf 139103053717709)) (node (node (lf 1224988445433233416) (lf 3260747) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 104465014505614) (lf 15772246155) (lf 15369543845)) (node (node (lf 48932092846089) (lf 3539321) (lf 48932092846089) (lf 48932092846089)) (lf 35737953558569) (lf 7852499029) (lf 66528306077753))) (node (node (node (lf 22541666164741) (lf 3482023) (lf 22541666164741) (lf 22541666164741)) (lf 52231030431759) (lf 139101174472891) (lf 8255152219)) (node (node (lf 80999653353768227677749252) (lf 3457321) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 828759099802173604) (lf 117111478853765) (lf 6376054815)) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (lf 1532085) (lf 14832738507) (lf 2056427)) (node (node (lf 972861642219094152) (lf 3506559) (lf 972861642219094152) (lf 972861642219094152)) (lf 94300641436780481776877608) (lf 1761367) (lf 9445854497302812229816)))) (node (node (node (node (lf 4630683653) (lf 1711436586065559612) (lf 4630683653) (lf 4630683653)) (lf 102815008776331) (lf 9150418326558640242840) (lf 16577650839)) (node (node (lf 92919001391241) (lf 3522833) (lf 92919001391241) (lf 92919001391241)) (lf 55528357437477) (lf 35738356244511) (lf 68725987057755)) (node (node (lf 112711552966797) (lf 3277113) (lf 112711552966797) (lf 112711552966797)) (lf 1351112876580225060) (lf 1646665) (lf 141302345490641)) (node (node (lf 954862087519248516) (lf 3228003) (lf 954862087519248516) (lf 954862087519248516)) (lf 16443220149) (lf 114362766901390) (lf 68727597867061))) (node (node (node (lf 4764803079) (lf 8255168575) (lf 4764803079) (lf 4764803079)) (lf 10478020865789331144716) (lf 12819325083) (lf 53332287234073)) (node (node (lf 5033385995) (lf 3522841) (lf 5033385995) (lf 5033385995)) (lf 1026919682631049348) (lf 35738356260921) (lf 123709890977997)) (node (node (lf 9731956871) (lf 3260741) (lf 9731956871) (lf 9731956871)) (lf 6936768500368374268044) (lf 936859236700815496) (lf 1876069)) (node (node (lf 100615985488007) (lf 3309941) (lf 100615985488007) (lf 100615985488007)) (lf 12819308727) (lf 745559) (lf 8121147447))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (lf 990878240020267148) (lf 35738221912093) (lf 136903762026649)) (node (node (lf 24740957888523) (lf 3522847) (lf 24740957888523) (lf 24740957888523)) (lf 57728185999397) (lf 1153027620096901296) (lf 9298167940976811344076)) (node (node (lf 149534722342920) (lf 3457357) (lf 149534722342920) (lf 149534722342920)) (lf 12953460905) (lf 51132458688525) (lf 135255433986214)) (node (node (lf 84628054252196339615170568) (lf 3277179) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279136297) (lf 7852433429) (lf 13872496543863466164280))) (node (node (node (lf 40133852274697) (lf 3424519) (lf 40133852274697) (lf 40133852274697)) (lf 10551960982613777399822) (lf 106115557138605) (lf 6376087579)) (node (node (lf 81000834017453136398098436) (lf 3260715) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 828759099802157192) (lf 1026932878649892996) (lf 123710025162911)) (node (node (lf 46732801155093) (lf 3277145) (lf 46732801155093) (lf 46732801155093)) (lf 4094107701) (lf 121510062301325) (lf 16980467917)) (node (node (lf 972878684850651272) (lf 1277980) (lf 972878684850651272) (lf 972878684850651272)) (lf 136902151184567) (lf 5973401623) (lf 8389615707))))))
set_option maxRecDepth 524288 in
private def p647461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c1643c89950e252c0e0a1828e95fb080450081c309721c141484a8b940e05dc06b822d13fe080412e844b04be1a6c05980191022124c18c80f7110e222c5558a9d10b6218c460890d114a2a2a560cac109852b26564881c95f702540074a8b951610b4138820f06e61c4c3428391132a291c40e4a8b95160dcc0c384330c6a177c40e8a330e2d2a2e1b78383041e130c37689390e2629ee43d89989387281c0bb80d7045a27fc100825d141a298c5798a7b0726124c21b8a8b13852b0649c8ac110392a2e0bb80d7045a27fc100825d14c62bcc1c9849308420f545088a070896097c34d80b3003229f42518271151621cc4f2881f10421a141c8820f15eb0dcc574c8c3151b271c4884a8b931e1c4a53ec4c3151624c443989e5103e29f441049c382ee035c11689ff040209745318a1113f6097c0598019153a03e4546855b0392270c56cc5c30b8e1b7a53dca0702ee035c11689ff040209745318a110896097c34d80b300322ba453d85c30b8e1b7c2ad80f9110e216c460890d153a2b6421684a3041e0dcc342838307222bd440e4ad98166006411689ff02ee035c57d4a9d9116218c452888710b62304105820d06de16f40c34a7b845a27fc0bb80d7040209745068a63142227ec225825f0d3602cc00c8ad90392270c57e842d094609c453d85c90ce2083c4618863122225a41b9839102fe20842e089e50c522a7253dc69b0b961c4c4c7887313ca207c4108685072229ea580c71315432a843cb4aff936626c257ec17713fe2bee100825f0d3609742258a6314222be65458ae695e310cc40f49c393fe2bcc5028a631422112c34d820114022bc434485c90b96270c216820b1182216c450818707060e4457bc82115eb2794439893109912bce245847906f52bc61488293027607124e1c44b0d362a2c4e14ad9941a05dc06b822d13fe080412e8a631422112c12f869b016600644fe8aab151a09a457586230bc217243388ad9085a09c410787111182263c42d887311422794577c18115db0e444104ad995b22a2e1c1839109862a2c4104aeb83f207fc02881c695d30064059822d02ee035c4ff820104be1a6c12e844b140e298c508849d086e0dec1be8ae7898a24c443989e5103e20842198a7d8d0a29f2572c99510f224dc2624ae389862b8649b8879132a1c5a56fc71115bb24dc56dc99713292b660c088a110b6230410784331592207a56bc685041d2b563cb84c515a726c4568c9b312692b3e0f08acd92662b2e4e888b8959327944398ac7926213124e1ca0d08961a6c4ff81770b961b640c38a0b1142216c46089c304160834219867f103e27944398931131e130c0ea8710958b283c561c657157d23ee43d88fa958321ec4f74abf8f8e1fea55ec17713fe080412e825f0e4a134455dc14502e12ae61fe81bd15652ade4ff848108ea12c41bd49f193e627c255ac8010d0a083c4618863122225a41b9817f0b812ace32681f8956321dc4d88a74955f02845044aad93ce2792555c8871116216c43188c1114a06040c1836f155316f41074aa78d861b3c2e481c30dfe0a4253cca790415025e04b8a08954b1e5c551c70d154326c44d98992946728cc4f24a9f87a2050c1464a9d90e6263c3864a9b8dd22a0254cc4b3036a0ff414881f9152f1a242f0860d0b912a4e0da8a93010e04ec0fb860d051d2a4e0da8a930c1a0a4414783bf026a07d454ac093001d2a4e0da81f903ee0efc049828d026a003a548c3d507e22a0c0fa4a8f8f8e101432987f6951b27ec5008811097a05dc06b822d13fe080412e825f0166006407c80f70ab60c644e1885b114206040c1837d0b96124c36f84370d122a024e1c3190ab627f45068811097a112c34d88c11386082c1068371084210cc21685bf0ce219fc249881f0dbe0e4c4f189e50bc207fc43e8873014227c44c78a090e1a18f43e0c7c110912a2e4f289e712612a26498887313ca207a543c3bf06f52a161ea83d703fe2a0e04f8a02950305041494a7f903e208440087ff072229f62ef8a7b841e29e60c38a779182276c4504a758ee21e5a539c49d094e28040a0829494e313d42a24a6f88c61312536c6570ff529ae1bb8379083529a653487310e5e1b0432b4a698df61bfc32b86cd0e65299e19f8a0494cb05141a946cd8d9a1b042e447878f0e2812531c48f08fa0dea530c1f513f9195e325865694bf05e40be8a3b800e28ec2e046578cae172209ec45b089e0dca09bc13d026e003a52ec015064d296e3cd87e494b3233c483c9b3120d14562a2854309e613d439e8515001d295e2d986550a8a150c39484f10c2a172252ac70f14a715b4528c98f149f279c4ae4a4d828a05ba525c29f064129264688a47932e27b2522c3010645290e4d1873494831afc2e44a3f800e21ac4344a3d8e2e1ac42d58a0a9447288c0038a3b92d628e64d488648eff282c3bf8a10946f0fec203837a946b28c438b4a3393ce263a518c98f1197279c4654a2f8e2a28b646a89f3131928ae3fe87fb0f521f141bd4a29881e100c1bd4a278eda1f92512c76f0fc9195632486550b91288e35086ad0b81288635987168c13182450fc5c112d6287643389a10e69286e2eb87a29433127c376820904fa09fc02081ae942f17cc1d287b685970b2c5014a158b4e13d42cd8553001d0bee17d8a02942714c4294803f0a15) (ReplayFast.packedGroup 6 0x1b5436986cf089617245088a0b0bee03bc5028af3037a2acc1ea83bf154e28042538a7c8417281c106822d13fe02cc100801902ee035c12f825d0d361b0c36a86cf0896172450885f714ee230410584a716a60f641048ab515912d4e11689ff041a05dc06b820104be1b3c36185c90bee1b54508825d08961a6c059801914f92a4e1048af6841708b44ff820d02ee035c100825f0daa284412e844b0d3602cc00c8a7913ca21cc498820a94f3208440f83910bbe10cc53c48c182ee035c11689ff040208344fd825f0e361b3c36185c90daa284412e844b0d3627f45498a01003202cc11688c095272a4c0db8ab305220e4c21b837a94ef08b44ff820d02ee035c100825f0daa284412e844b0d36281c059801914ee29fc4f2887312622d4c5aac4a709892b161f98ac496a708b4059820a968b188c32187310b6e2822543c393086e2a1a53ec4c3126221cc4f28b4514f92b9e4978aab93e6235253bc22d13fe08340bb80d7040227ec12f86d514221b3c36185c904ba112c34d8a07016600644fe8aab0c9a03dc18c8b530e622d5450088c194ee24c443989e510420e444608ae696ab06dc0fb8163051d2d4e508844b140e05dc37f861914022acc25383d5072629f4210849296a30f4c5a7c2c714052d26387898d132221f443a88d511722d22430c861000d2d36285852a968b0dc45a24b2196421c525a5c47509020dea5a4c1a505020eac0f04b47925211c2594c9850d792bbe4e38968918310b425188c110b6228457748c1918224341078b2906e52d16219820910390cb619682f68307060c37887129583129c55a8ac0968721e449b84c693b3276c4ec4b4195c2131a59fc713166b2b742634b25905e2c9a586c85b08422c164868372955310b41b9890d1222216c43188a111862aa40c34a8f8c6a23762ef882d8e2e28cc410420d941a20b446e820c84130e442ef81871142216c486896506e608242e048dd803202cc116817701ae27fc100825f04ba2c9446e8a0108961a6c5868a1091bb08b44ff817701ae080412f825d090a28140778a0b0db21b1c2e4847509020dec5928a1108961a6c05980190966070c14886e9151d09c6453826f9472001a136c87911b90836506817701ae08b44ff820104be09744168a07041a2cd4225869b04de1c5c4ca8879126e132426281d104da09c2137c1d503a61324138893704de2c1259ac20d141a281c11689ff02ee035c100825f04ba112c34d80b300322cd450586d90d8e172453b85f7126e21e44ca81838e2e1c4c2e986ed03062cf62e088a113b6259259ac20d141a281c11689ff02ee035c100825f04ba20b4225869b016600640778a0515e627f40bb8a77126e21e44ca87170e26188c1378b35167707dc1e181fe94ef29dc26484c50b7a08241c183ab03060dcc59cc8a1166f276c4864b3580ca09c253bc4c9098a0e0c2168a7695eb0294501427182be226c43b8935132613141388712841b2834503822d13fe05dc06b820104be09744168b251422083400c80b308961a6c59a8ae10417132426283d907ca10b457a820a966b18d40ea84c9126221cc4f28b3706de0e44105881d11861a14431896916692cde0c388a110b62304578820a966b18a431a85c096672b442624b3189922cae5698796964b124436e8a0501de282a58cc1a103c12a7638b899510f224dc264420d803202cc1168a9d1402281c416817701ae27fc100825d0896097c34d8a0d13fa083459583d507262c9450580fd0d8e0c642e48493099206dc58c4b258ab603bc36f8a050d122bcc0da8b2496572834416820d13fa08b4500817701ae27fc100825d0896097c5958a0b0d8e17240db81f903ea18340328291051e12740958b2f898a2cb6568815e96572834416820d13fa28040bb80d7045a27fc100825f04ba156c07786df140a1a2457981b509720a42106c9fd140205dc06b822d13fe080412e844b04be1a6c05980190b96178436c818314162284077885b140a2304579820b041a06d4216867f03f21c4c1ea8999161e130a594c68507222072593c7f50c221ff2592c3bf05212c8e38b8b2182be2c7e4c98b1d9366226a58dc4c915a32b4444d4b19926e10dc43c8291132a2c5e3748712953f035c12f825d153e112c34d8a0d0ab603bc36f8a050d122bcc20281b5052207e424e8623162b2b9438b4b0f90f624e254fc5e10db2282c0778a0515e610140da81f8905b08b406b882d016600645878a9e962722ec47bc9b311ed29de1078a7703012a2e3798a8a96231fec5074b0f93fe05dc100825d09122844225825f0d362834586c6f3151d2c2e320876f160f2a8438b4afd90b625942e04a9f81ae08b441689fb016600640bb89ff040209742448a1104be11d4240837b140212cc225869b141a080454d8a8f94fe2a2e5198712948f2654523881e93872a7c3fd482d93f605dc06b822d13fe080412e825f141a006450389c306ea0de41d48a8b14221b6c41686c91066172457e84a702ee27fc100825f0d3609742258a0715fa2a3c58383d5078a130c49b8879132a1c5c31186410fe71fcc5074b07960e24dc43c89950e2e188c3208b098ffa283a583c4c307e6283c557c7c70fe92a3e2fb817713fa06f45478a0f1522130c49b8879132a2c1c0c188a110b625942e086ed0e22188c31e8aaf03ed2c1e2e986f30e21)) (q (ReplayFast.packedGroup 6 0xdcc24f86e7958a09e2372c6e70b8a1b925abca11140208e4115869b07062834104801901be2d5c371867116b22b242ef882113ca279c4988b5496b30e0c25183af098a24bc498887d10e623544f2827d10421bc42ef8b4496af27f404f8a0107060f54104801902ee170c2e585e1030a07ec450885b10b2001c01c81c707522b22592cb2514012d4e2e98625168b2cf40c24b0384722c0a592c3d704721a6c1c18a0d094e2c0e2628ae104721314497887d11aa082400c85d3030a2b2445080050162216c456860095f7001c4438af993b62162564c1851142216c42c88ad121a25940038373093e2a44562cae709892a4624f8a911432170255cc605035d180613c827f0c0206ba548c6f1035609f2516c6f3094e28b43894a818ee22c1a105c9fd13f60dac11583d5140e05dc06b820b141e0fc455c8a91140617142e381b3013e07fc3348a810d8a282c55ec0f5140a0d9c0b5813510660bfa540c6e70b6a0d8424d420b841627ec1b582390d36283455e86890d1a281c38b899510f224dc262849d1501230643b89b10f2d126e460808702e9125e24d8377092d2af60bb83d5157a27f2105c17707aa27f44fd8a930706283400c86230ba607fc0c280a11142282442d862512ca1704338820b0b912b0e3648ac1964a172255dc9db13352ade24e84c4956b11845938aaf8f322082491c5df104120b63fe879910590dae503836b124628340e681d504121a6c3884a858bba1c5c4c6899110fa21d446a894f04f2011429547118de6129c3888a2d945a09f2491c3830032060445288631116228442d890d10b227ec4ff89fd141a281c1b582690d360f54104817701ae2adc37984a7150a171c36386c90d1a282c508825d08962abc1ba83790752124c1b98319100203dc05880b504fe10d446b89e712452abe1348209003205dc5758af30c46281438880e3131a001c43e88d504fe010413e4a8593fa0f540bb8a85156a178455d83d103f12a161c1801903022294431888b1142216c48689fb13fa0f540bb8aa70ca607e40ff8a850376187c0498373155e1fda55bca0704d20f5450783f107b62a445018373013e10840ff85e10c26172433486c90d1a09742d7817502da0d9c02b849306ea071a55ac5c90ca606f40fc4aaf801e1084057837b01f21ea42ad8ad8952b021c54a4aa7956e2baa283ca9313f90dae4fd89ff14020f54503817701ae0dac12e82130d1a2ae45078ab513fa0fbc2838a0294f3050406b8ac08a0f09741098506938704ec00745078a0e1fee0448afa86d7281c06b836b07e60fc44fe8a030a53027c283c14115810dae4ff825507aa283450380d7141e0dac0e483ef1406141c2e285c70d121b243fd837506f214a4249866b06ce028c0b582ff026a04ec419c2af001d1fee0a08361051e05ac02881c48a0f095428387fb0db620cc55785c88ff70de41ba849306ce14a42f085c903861834148828f078e04d409d800f055e025417a45298ff60f2c4e1450784aa298c55385070ff6184c3068b028a0f187c30b8b0286d7283c4ff82550d360e0c1ea801902ee27f40c088a11152216c4358859121a25944df8abd0ce21a2434586c70d92282c5088507036a07d4147808706d5141e4fe8a0f08960e0c5038209003205dc06b8af3140a038c003803914f2188c3338a090e2e263c4c8887310ea27944a788210bbe1e842e087410e8e141c2944a79950a29e4250837295830d840b54a7987aa07fc542809306e6003c4008a79026a0c0406a4abd952608b42e44abb8bc21fea55cc3d507e60fc44fe8a031522027c0db81ff156f17842e44ab5952617242f081f903fe06cc54a4aa7954e172436c8a0a954f156c11686de9527194c53fc1b703f129e640f843513c627cc49048c182e205d41b5c135152908b62f0820b8bd61ff2104c01902ee035c100822d13fe0834105825f04ba1b0c36986cf090a2d2c2e48a0b140a0ea42fb80ef13f62304500820906d62af40bb89ff0402097c36186d504ba2d2c36785c914f2283c55c89fd1422112c34d882113ca21cc4e6836315761c642db8b45144e282253cc65707fe2afa1b5cabd07aa08044ff817704be09745a586cf0d86172455c89fd1586283c1fa8a0306d62adc26e48c189662a9a415c82b1421082e0bb8201045a27fc1068a070416230453f8a0f156a006406b825f04ba1a6c36186d50da61b3c2258a111416172407785f7140a2bcc1d48a93045a27fc0bb80d704020974105820d04be1b4c50580ef140a2bcc36a8a110896230434d8a0714fe283c55a80b300322804553849d098624c443989e514f12ad606b83d507e627f412f825d0d861b4c3678723141617240fc80ef037a2aa65798a0494ff082c503820d1182212c508822d13fe02cc100801902ee035c12f825d0d361b4c2258a0b01de281453f8af313ca0ea44398931099213141c18aa89567275445ec9971179278610789e114fb262c4634a7790de2702460ca77140223041058a07041a08b44ff80b3040200640bb80d704be097434d86c30daa1b4c367844b0b92284450585f701de281457983a904122b041ea8ac494ef082c503820d045a27fc0598201003205dc06b825f04ba1a6c36a86d30896284450580ef140a2bcc553849d15f123061058a07041a08b44ff80b3040200640bb80d713fa097c12e869b0d86) (q (ReplayFast.packedGroup 6 0xf5449189fe84db283450380e101f607440ea869b0e2e264c43b889b02be04ac4ca8879126e263c439895d07e6283c1ec838307aa284451e882f04da08ac537849d045a1b8c344868d0526129c500426d816200640c38aaf04d920be4178886955f17742de8a8f0ac611441b9854d1222271c4aa4923845a2b0a1b5caaf0ff909b607e8461151d03ee5068a0701c21a6c1ea817713fa03ec1b5826d141e248c0768a0b0dae1b142e48b25141229fe3b68a7e964b029432881fe94ff18f4583492387b627f434d838307aa082400c817701ae27fc0c086db0dba1b244508a0b0b92216c06e80ef14fe21644868a05131a264c003837310fa21dc01c88d5136212844168a09014a19440fd8b5d034228040978278905b1db43cb426d8dca27f434d838307aa082400c817713fe060436d86dd0d92228450585c910b603745498a7f10b228044c680070de6129c097887d04d91b9607580ed16490dae506869b07060064508882d045608e45b183db0dca1c5c4c7899510e621e44f2893714de0dac1b9890d10b62284491436b94221a6c1b546e58dca28344fe83830c4618f44448a090ce2029437185e90b4e15125b1ca0d14220b5c34d83830dc20eac5378b37926224dc439887913ca265448ec7170e26174c0c288a110b617e44b2881f0cfa1702370c38307f2246c48e885b10be24344518373030a1b842e9871694f70fe41b98b37123520b65068a110d3627fc41686d90d8e17241c180190302228442d890d07aa082453d8a0f07b60dcc3708a7f93fa05dc38b81830c4629fc5004b6180d614bc022815e94f70e0c0c088a310be247416b89fd07aa05dc3e78a9307f228041d783ab0de609f446f8a7b030520b61c180190302228442d890d10b227fc5068a1113fa1a6c1ea817701ae282c06e80ef000e281401c882d141e2d841ed8a0106e6127c0c1845115c92d8656c8b5d0bc21b7c334868d014a09740fa8b5f836a2bca5aec1ff03f202640da800f15e6084c12e4b59879a071a416c3830302228c42f891d13fe0b5c1ea81770f9e0fe411683a90dbe2bcc346825c81f703845038019140603ec11580eb01da08e44168b2594162c0e3c58a049583057c55acb1f0e2520b650183d7141a1a6c1c18a11105a1c5c4c7887313ca2a7e51e89239246061251ec8a1105f216c486882e943314c4297815f0bba0114138c2710309278e57c88a0905f1b841b9482d941a284450183f1141e0f5c34d838307aa174c0c288a110b624344b283730dc21c4c2fc85c10ce208b437140fb87e2283c1eb89fd141a0e0c1ea8209003205dc4ff81811142216c42c890d06e603ec36d86dd0d92282c2e480dd000e01a45498a01093e04bc379815f1606200e555889481f70e0c1eb80190302228442d890d06e6283434d8a1101f61c5c370c451131e2654439887913ca24dc262836b885e207a07dc38307ae00640c088a110b624341b98a1108a228344b288ad13fe0fc450789fd0d360f540bb85d301f61b6436385c90bee1704401881f13c621f446a8a191526280207dc5d30c460e0c1eb80190302228442d890d06e628442288a0d084221644ff83f1141e27f41ea820902ee282c06e8007159200e450081ff03f22a7c0da82130d1a09541bd800f0dbe00a42f583a681c31a6c1ea8a0d140e08244fd836b047203840e483f3039a0fbc0ea8a0f140603ec3888a0084171314497893710fa21e446a899504f228f4095817081f7281c07d820b0dae1b14560420b84561a6c5068a0b01ea28141b38717132a21e449b822d0dc2171c344868d098a1274105866b01460bf40a082c705922ad2105c82f0ff903ee115869b141a281c06b8a110dca08b437185c701f628141b3820b0cd620b2562c37310de245a07dc0d701f60d841054ab5838a0a5a105c5b50146050c0b740fb8d36283438b898f10e6279455a88210f321ff42f0866a81c30dac503820b13f62c94500869b01f603842e386c51416129c50180f5140a0d9c4fe809f04722b145064b0384fa09fc020800710b2217442d885f114222bc0c285bb035d2b165018b150dcf27f41ea81770c461b9c5ac81fa84db235413f40e181f627ec4fe8b251406027c50082390d360f54506820902ee038436b85c904da283c25383db07062c0a070ca03141a28045628a0506ce27f404f822b07060f5400c817714161b8407085c30b9617840c281fb1142216c42c80070072071c5acc3cd05f92b164fe809f04720e0c1ea8209003205dc07a80df14161b5c2e4826d141e0f6c56485d3158a2d5e4ca8879126e2d52136c6530de6129c0fd84c5034224dc136827c958b1a6c38b40fb93f627f45928a03013e280411c822b0d36283410480d714222d5c50283670dca2b1437185c70ce203ec1d484a3075e1b9c38b898d10fa235413c812b16b11b9e4fe83d502ee188c0fd81c700ba0bf207dca0d0ab608e41c18019094e1b9c1fc88890e2e26344c7887d10e623544f28923041200640c288a1114a216c43189651116170407d8b5b8de202c413f48898ba6189c5a246e78412006448d891d10b6217c4568889114603ec0c28005016216ec0d786e6958b156c4fd8a03140a0d9c4fe809f14020e0c1ea8209003205dc06b85c30b9617840c281fb114222940d0885b10c6243444580fb01622b141d481c700ae2d662d5816e958b) (ReplayFast.packedGroup 6 0x2c5207cc361149903de07c85530aa2193c28a40d1940e283407089fb013e03dc07f83ef140607440ea81cd07b2035c53c80d1140a0d9c0a2816a84db1c5c38a85d90d3a1bc459e818681a30d8406840e3800e278c0c340d181c603d4500838307aa082400c80d7028a05bc2d78a0901a2113425f8373121a244c42d8867114221940c380070bb22a12068c0f513fe28042ad820902ee035c17e82c714c60994253826d01a21a542ac82290efa10fc1a94135826a270a436c2fd05fe0ab41638923096e0dea3fecb39030d1c4643d88de867f001c437886c81ff27ec503809f07de280c3fd8095014603dc1f98a0f01c20f5406b80ff067e282a280c52b0a5e1d0c277433f8b56154c2c587850a02178c2f787fc81ff281c50680e113f6027c07b83ef140607440ea81cd041203fc500871113f61fec09c80a3141208240bb80d713fe097c13380d10896129c136c4c5125e24cc49b887d10ea21e446a894f132a09f438b86e90ac21694282852a81ff0fbc50187fb02ee035c0c1813513fe03d45028367061603fa105c4b906f504ee1b98735122626a44d040ff86a60d4425b84b905de0dec246833e81f3154c2a8854f0a2a196c2e440f781ee283404f81d501c203e407f8a07142208ec38b899510f224dc4c7887313ca08e440f883d14dd03fe5038a1103aa0e0c00c813b140203fc355869f030e2284452885b10c624344b2888b01f61704105826c81ff07541ec80190e2e03fc2308ac881ff0e0c00c882f01fd04ee50389ff07de280c4fd83d502ee035c1b0813a84171bc451740f981ee28345038a11013e0fbc50183f303aa07341ec81c913f603841c183d50412035c05187fb141202bc07c823b047205f438b898f132621cc43b89e5136220845478a0106c2082c3cb80fb0ec6245c53b87a0951f27ec3fd8a0d0e2e265443c8937131e21cc4f280a30112283c41087990ffa1fd459385b50cd6178c4fd81351416035c5478169098a162c24e80d105192a3e4fd81351416035c2d5817081f3006407c8a39910e222c42d8863121a22941b9818708a21764547495190ee254207bca0d140e284404f83ef140607541f989fb01c2006406b86af0e2e263c43989e501ee28e450783d5047203d44108a050f320d9c3fa8b2705fa0f3c3ad87cc9473281c50881d50e2e0f641c1817713fe099c2258abc827704ec17f40f7941a281c508809f03aa1abc1f78a0307e607341ec89fb01c2082406b87fb015e28e450080f7047203d450283670272082c24e8b5986160d4a07bc1d50e2e0f641c180191592118441780f69593075438b83d907062af65478a3d030d28e63fd80af141a07543578717131e21cc4f2895d070605dc06b818313fe08e40be88211472207a55dc7a115031cd455d89b89473283435788010ffe0dcc486891110b6218c4dc89550f4215343a385629067001c51c89128277097c133816b030608541cd813b1066124a2dac3d10389060e109825e813f0384503818313f628345408a03157a282c5648a0113fa027c1c183d5041200640bb80d703fe07d4311861316b208ec11c8b77075603ec2da890d0f9e2d8e42d891b07f12d660bb89ff16de099c1d48a62959327f4501809f16e92af60bb83d513fa2af4500809f01ae07fc0fa8613159203d4502836702d60bf402b8b5895930e0c104801902ee035c4ff818104ce298c24888a108960ea4502885b01c6243456480fb0bb22daa55ec09f01ae2d8c0fa89ff03662af25bbc01916d516d64fe817707aa027c0ff81f50c260e0c07d890d10b60d844508175030a16d42e5866896df28040bb89ff16ee097c133847d0b92112c11485cb015e2b22540c3f1141e27f44fd83d516d22dbc5408a0b07e2283c4fe838307aa082400c817703fe07d43118653034217245ba8a0116ee1c4611d871096ef19c40d088110302229443189850e22176435e4b7581ae2d9e2d58b5c95030fc450783d713fa0f54104801902ee035c0ff81f50c46199c0d08a09150227fc1338b630922112c5008a0501c62d9a540c23b1501268e434898b13452dbe4fd89fd014228243b88a95015e01941f88a0f07ae0e0c00c817701ae2dbc5008b7113fe060413388a10896216c56a890d01f52dbe4fe80a114120e0c1ea801902ee035c5b18a9313fe172411d8b6e96e722944e3888a96e3082400c823b04722d6c56489910ba6177443a894f0a612dbe3388b5315012ac6558899296db197c3d385f496d72b945ad4b698cbe1e9c3fe4b678c460e0c38885d915912d962ee852a96c7097c3728266830703840c18a0c96bb050c0b64b5b8e261c5c2fc86ed0ba62d120a0c14102d524762f1803691bb1e5c4d689b110e621dc4f289931239060e5088a0711ba060a561ca9106e5237611c823b0706006456184c5075608e411d8019094223741b94b37870603ec46ec90d10b622840c285d311b92c964e8894e95870e0c59b4183940e28444fe89fb07060f5400c817701ae27fc0c088a1114a097c133885b10c6112c486896511161b9450080fb098a0064497893710fa21e446a899504da060a372c43b0426085c54a81ff03ea1b8e0d981b7036a003c2e4837b0bc60e6c01b426d8412006435586af0d3e03e45ad85c081f70eac24f837281c3281c07080fb04da1b94371492386b20d541a982c706120dea371c3f3141e)))) (q (q (ReplayFast.packedGroup 6 0x1372238c2c10ebd0dae23b84af09b106063cb88210e822aea07fc6d70d8a172207dc6f3094e09fa052c08f0136003a04fca0d140e027c1c18209003203fc0c083d9039a07540e880a51402221c0af8895113621f443b88d5132609e438b80fb0bb208ec3fe40e190d622a2052ca0703020fbc50181d103aa029407f8a0d013e03841ea836b01d608ec5028717132621dc44d815f02560d64436436b87e6283c0e881d514160e0c00c836b02be2c8444c889b0dd221d443b894f13261c5c2ec8673030e2284453885b10ce259449f85c10c06140450485a701ee05442d0436b83aa0f641c1801901ae02c41b585d9030e2294431888b0dce03f21b5c0b103aa0f64505838300321c5c1b58a0501fa20bc370436b81ae02c41c180190dcd07d62858007128a277442e418181fe2834503809f01c20e0c00c81f51402060411d8239094e2daa0c0ca010706082400c817701ae27fc0c088a11146229442d885f10c622b44868965110624ac4c280fb0f160dac00280af01b6245c46a88d910fa21d444a892f131a26ac4b9815f098a2d6c22585d904ca26841b98471075e0ec41eb869f010a17043cb8b530a421bc4305436b8f160e0c00c81811142216c48680fb114a218c4c288a310be25f442c820906d6180400388df00d600f42ec827911aa21f4497898d098a118422686bd06e616fc37683db0c8e1c523c5c0b102aa18020fac09f01ae05dc1ea80e1014a27f40fa89ff01d6281411c823b140e283407f8a0b0706006443c84c5075626544c7887313ca1e2c54f8a10932b0e0c38b87130ba617e43758b4490f30e0c498893710e621e44f289950e2e1c4c2e985f9168a19f440f86e09343108422882290ce21af248bc27904fe0ebc55c48df870603ec5ad8b6b131a113443e837311aa0ebc13c46e38102057a0fac18304be099c0ff81f5042a085c37148dd922e1704437896e910f0e0c00c80b1025e001c42c886510b6219c44388a1122603ec1b988dd11be03f246ec01901d611340c384c50bb22b82052ca07141a038404f80ff014a0fbc50181d507b201941c1801911ba03ac11d823901b205f450287171322264c4ca887510ee21e44a7889b126e057c262812b093a0d642508373121a244c42d8867127a21940038039008a1404504809d16b2003a46eca0d03aa0f640328a0b070600644d08a050f16284451c80fd0162057c590889b10ee264c38b85d90ce6061c450885b12ca23724d0ca0d03aa0f641c1801901ae036c373c9ff02ee1b9c2ec81871142216c486896506e6128422684c5126e21e44ca87150ce6237637785c08dcf1c5c4c78993132a21cc43b8879120a26c449b87970dce131425083731222244c431886711fa268418387350e8a0c7a373c44b04cd09b6489837281a3001c099885d13ba2232052c0651416281c1c1801913fa0344500826d1406023405280991412003c0578601047608e45b583ab01f62dc4486876d16c518061c18209003206041b588a10c02216c1d783ab10b2001c097815f100609e2136c0650706082400c83d704da1b9c00280d9016206040af8b2111422254378885b10fa22b448688d5035e03ec13c46e780ca0f5c505838300321804502836b047608e45b58b370dc31e2c50846018706006407581811142216c42c890d000e03ec1b9812f089a2cba1b5c01901fa2dcc0c0426d87ae0e0c10480190ba60614450885b10b222b4486896501f60dcc1368007025e07ec548426d800a02c430081fb9006057a068c9fd140e0e0c00c817701ae034416b808d014a0264504800f030627fc075823b047228143c58a1111ba1db437083ab098a24c449b887310f227944ca881f0e2e1c4c33e8b5281a327f40328a0707060f5400c817701ae280c1f883d7141e07ec50280d113fe08ec11c80d904da1c5c4c78991132621cc43a887713ca253c44d86e71412199c3c5836b142109b61368a028dcf1dc450c426d8ba60614451885f12fa1e2c5088a3d11ba1c4c3b885f90c8d07ee4fe838307aa00640bb80d701d6036c4ff818103062a4c450825f04ce216c10a821710b21724003865f007207e400781b500560dec1cf85f481ff2834503809f01c20e0c104801902ee035c07680dd01de27fc50280ff03f60f640ea89e283f728144ff838307aa05dc4fe81811142216c42c890d000e28bc50080fb025e270c034803d140609e446a887d131a0d64500838304da28044fe838307aa05dc31185d303f6068413c88d510fa26345ad869d168a17dc3734a2f83ea2d7c13349e393c62844248826693c71abc38b898f147a21cc0c3895d155d270e1c181811142216c48680fb025e057c44a889b10fa21dc46a899304fe09b43858b5a81ff027c0778a0501da27fc06e80e1141a281c104801902ee035c07f82670896124450886af159120ce419837281ff01944ff838302ee27f40c088a110b621644868965000e00e407f8a03014a0264504800f0306280407d812f138609b45ad869d16a5270e4c6899110fa21d446a894f04fe09e437886ed009217045a98b6481ff0e0c0c088a110b6259448688ad13fa27fc1ea817707e20f5c50780d1140204bc0af8895113621f443b88d513262b0c2e9826c81a32a4c12f8267042e2bcc2e481b50cbe07e204fc0ff140e027c1f78a0313f6035c0688a0b0b5603e246fc23b0472) (ReplayFast.packedGroup 6 0x7fc4fe41fd83fa27f226ac4d5140d137626e8a068ff31fe450747f58fea283a2a0c541141128ae5078a2b142114fe29f8a088a8b151450445438a86282229dc53b14111e1e3c38a1089bf137c50344d989b2281a26bc4d7140d16e6384851f0ab6054c2dc45358a6a2822048ca090122280a051ca0913f6028c501416582ca27ea0b1c16313f5026e504809b13f907c60f889fc83db07b44fe40a1941227ec05089fc812f025c4fd409393f6024c4fe409d941202745014099940602644fe42f385e6280a574cae914110256501809513f502264fd8089140505a60b489fa814f0b5c0e48153014d02a60a981c90a3e02a215ec2d705790aee16b8319057515c62b88a0a8aeb15d450545598ab615622b9c573141515ee2bd8a0a8aa7154c505456f8ade282a090c22b0632054c09041258632156c0a9812482d705ac4fd42938526280214bc29714010a5614a8a0082db05b44fd417382e627ea281c55b0a05067e115819e833b07240ce419b845607240cd464f9412193c507464b941a192c50741c1838228020e1c1c3140106de50081b713f92c0e5058b0314210cd619a8a04890b281c502848513fd122e4ff848b140912464ff8a0509222842243ca11140e121c5024119940a04644ff4113822627fa08bca0b13f6045c5024333866628121b3ca0514060d9c4fd4359940a0d645014369940e27ec1b48a0486b728141ad8a06823b281408e8a0a821f27ec0878a0486bb28141ae89fa82e305c44fd416f82de27ea0bac17513f515f62be8a0a8237282c08d89fe8b57282c2d589fa8b53282c2d48a0c8b031604505410b9416042c5024105941604144fd4111941604444fd4657941e195c50645898b12282a36ec6dd13fd15de2bb8a0a8af315e450545858b0a282a2c1c58314151b6e50886db13fd1b564ff8a110daa2832366ca110d9a2832390c72114191afe50586bf14191b6650586d913fd1b2e50586cb14191c6e38d8a0c905320a450847258e4a28322bfc57f14151b465058a0d0da22842364ca110d9227fa363ca0b0d8e27fa369ca0b13fe1b4c50646df90221c242ad86de8dfb1bf450647198e322832383c70904d21c1a381c70314011c163828a0085130a245004701941a1c0450046ff94021bfc50646fb94021bec50647338e662832395c72b14191ca63948a0c8e631cc45064493897a204418c849290af204438484bd10ad215640887cf097a2152534ca01141e28445348a0c86bf0d7c5034363940e0d8c4fd4851940e283c4288a0c89ff1d3c27f411393f6044c5024ba590020dca5d1c64107e61c5c5d0c7e31322273e4e889ce8dbb284436e8a0a973f1bcc38a435f86be280a32cc6590c9a17225cec08100fa2824331c66313f92e6e03f8160973316b43308730972f16b43318b958e621ccc37e86cc972719843328a0900fe27f25c8c691101d2e3e20583ff06f5228e2e088a312890b1e0da82c708020f4a5c6c40d031607fa5c5c79d0f3621e25c4c12b0a9e16725c3c79d02fa18ec5c2c1e315661f925c1c5530b39144e2c28111020a003c04585130a792e060be82488f071e0c5024b7f8aa216725bec50d0b392dee0bb81f783ee27f25bcc15d16ef26d444ec99711392dd640f882110021ffc5b9c79d0f3e2372433c0c310cd29063658a40906b16cc39787310d7e1952146c8b900ba0a323dbc8350f0a1eda46ec8dd06e52356320871491730a341498619038921f6357871290eb0c24256834e841b26344c8887d10ea235445c827b041a076a5b8c2c706ea248c1a78b6f809e03340074b6b85fa0bdc01482be96cb13c427985c90e7a185c3af4b6387e2131a5afcab502c118061fe86008937126c5004b5b851a2802116c22d141d2d6624e8ab896a70ab41d34147828e087c25b829289372a54081849a94ef137c53b84dc917f078c43dc87b117d2d0e1ff86e6967308141018832966f069c517496b92d6170257ac39505790a3e1478a0085230a445004af3894e29ba574caf513f92b260d3862f03c12b0e547881e957b126c5004abb9636058248bc05300aa245a55ccb3302c12abe4a78160953f1a9c1038244952704ac0ab4a39801628e2548c95f136627aa547c7ff143d2a163eb87d90a6129e61b98ae904211b8628086e70dc114061fd850094ef12cc37347ab8f56283a526c4e50ad928f61f987fc947300340544a2f8b8225ac4d481a310ca001a50cc4e5110e15b44f2ca4f12990a2e144828b06a9278e41a8a1093870fc426449b18192003a4d1c49d06a9216642c8006815b002c00680ac8157002c00680aa934301944cfc49d0ff9082e25b820a89b7136c5034995880a10441bd496582b6253e43d889e922f0d442cf830d0ab1243604e8091001d23c632181e3159a131a46fc1a3106522b63cd88209153200c13f48a58362170445788a393ba259a445c7351346001a443c6430ece14c2435c3a3057921a6435852b10d2139c003486f90de23c2441c3730362243c4ee88ae90f31ef450f487786120d323fec7fd02c121ce4a889d290db0b141b988eb13ba243a0fcc1f903fe0144433c025001d218e0468099001d217e0fc89fc90b71c04395482f88c613223fecb4311391e2e23383268dcf11cc23f837a8dc3137c26d84af146d1b5e25983ff09b91b164cf87348c0310241bd4521895e085414845018966)) (q (ReplayFast.packedGroup 6 0x7242da40f9940603e44fd452993fa280c4fd852914012d2e4fd8b5d140105064fd814114012cee50589fb16ce2802283ca0f0a0e280207fca0b01fe284209ac9fb026a2802575c9fd04d22baa54cca0113fa2a64503432d940a0cb45014a71941629c45044b2793fe2d2c5034ad9967627f255fcabf141d29b65078a6d14192aa655489fe95372c9c5074a6b85ae072425e8a6a94e729cc4fd4a8393f62a6c50048118e12156c4088ad8900f201c508480990122842126c24d13fd096e12d89fe849f093c4ff4197832e27fa0cac19513fd1f0e3e18a0e8f8b1f14507421593fe0854500421793fe085c50047e78fce283a3d6c7ad141d1ec63d88a108f4b283c3d28a109047208c508428385062802143c28714010a161428a008f8f1f1c50741bf837e2802247c9ff091e28423d4ca0f0f5228423d9c7b314211ebe3d78a0e8903281c24089fe845309a41144191832227f20c4c9fd031227fa0c6c9fd031a27fa0c5c9ff031627f20c9c19313f9063e0c789fc837b06f44fe41b393fa06cc50041e583ca27f20dac9fd036a2802200ca03080227f2287c50f14111fc63f88a0e8fdb1fb450743fd940e0ff44fe441393fa281c2098a028807283c2018a02880b283c20289fc881f283c2078a02881327f42048a06881b27f42068a028823283c20889fc8833283c501841913f907ae0f589fc8817283c2058a0687ff283c1ff8a0683cf079c4fe41ef83de27f220bca0f13fa105c503448d94221234502447f940a11fc50344839422120c5034a6393fe298c5084489942227fc2448a0684ab09544ff447993fe11e4502447d942211f44ff447593fe11d450346679412283c33389fc856328141588a02856f0adc50142b5856a280a29ec53d14110bde17b8a0285f30be450142f585ea280a156ca03055a2812157ca05055e280a17ec2fd14050ace1598a02880f280c2038a0687f7281c1fd8a02946f280c51b8a069453283c5148a0294af27f454189fa882b283c5018415140d06e60dc89fc837706ec4fe408b9412022c4fd408f9412023c4fe408d93fa0234501408793fa021c4fd4219843227fa10fc21f140108861108a00842727fc1098a00827f04fc4fd4139827227ea0a6c14d140105260a48a008d9f283436789fe8f4f283c3d38a108cbb282432e89fc8cbf283c32f89fc8f971f3c3e5450d8a1a28222a8c551141514462888a08828b05144fd415182a228020a1c9fb028628021b0ca0306c227ea1b2ca05140e0d9450144d389a6281a268c4d1140d1b0e50686c313fd153e2a78a0a8df31be4506421b843627fa2c5c58b1415285e5058a0d14ae2822396c72d14191cbe3978a0c83e707cc4fe46639412198c50641e983d227f2328c9fd0ca22822329c9fd0ca6283a326ca0d0c9a27f2324ca0d0c92282232aca090caa283229cc539141119965078a0d0cca27f232dca0f0cb62822299c533141119865048a0d0cc2283a335c7090392147c335466d83921c243e7866c8cd31c2428f87cf0cd11fbe3f78a0e8fd31fa4507478594161e145084789940a1e2450547838f06282a19dc33b140920c64188a108f0328143c08a1086630cc4502433d867a281219cc3391409047e4ff8a0b023e281208ac9ff141604544fd4337866e2812197c32f1409095e12b89fe84a309444ff4107940a041c4ff4103940a040c4fd425984b227fa129c25313fd059e0b389fa8497092c4ff410d93fe04344fd410193fe04044fd4109941604244ff46c194221b0450645af941216bc4fd45ad941a16b450445378a6e28222d3ca0b0b4e28222d9ca0b141a16cc50445b7941a28242db89fa8b6328342d889fa8e3b1c745064825904a2842265c4cb140d209e4138a108e3f1c7c50647278e4e2832391c7231419133e2678a069097283c508884b141921365078a11109a281a3f5c7eb141d213e5038a11109e28323e4c7cf142d1ed63e787c88cdf20443e787b4857f1f3c28f81c90cdd08ae18c82be82530c6411581530ab604a2091c22b0ab6054c0914137826e27ea1b6c31905ae054c25e836c824f08ac18c855b02a6049a28ec51f0a391e5618c88110ab61e523c6c8110ab61e323c7c81106321e3a3dcc8110f710ae616b83190571099e13389fe8a2b282428a8a0a8f230c642ad8790901b204440647939022156c18c8792844f08ac1134495902208ac25e8494844b09a4115822484cb09944ff426184c227fa12ec25d13fd097e12f89fe84c7098c4ff431786320c5a186c30d14090ca61948a0486570cac502430b86162812187c30f14090bbe1778a0285930b2450142d585ae0b52166c2cd14050bc61788a02838f09a40e341c58392071224cc22b10220c6424c4497902212f41158319092d106e0e484bd05ae106a20fc7cf05ae072420f441d8f9e0b5c25e841c88f7284423d8a0488e728142398a0686130c245024477942211dc503480b9016284210ec21d13fd088e1118a00897712f413484ba895b12b450344b18962281a266c4cd140d12e625c8a00896f12dc50044b5940e12d450044b3940e12cc50044af940e12bc50044fd89fa282a279ca0b09e628222c3c587141528565058a15141113e627c8a0a89e3282c2788a0889f713ec50544f789ee282227aca0b09ea2822429c8110f9e1c244294a6594ca27ea17fc2ff14051fde3fb8a0e83ff) (q (ReplayFast.packedGroup 6 0x283264bcc590c0212b423a84da992b12c4256860106f6120c26f4c9388720c5a648cc49189a1962647c63d0e2d2c7e58f8b9e991b052c0074c8b811a0b2417e4c898b8a19a25dac6af176a1c4a643c6af1569316626f8c5909b932163578716990704ac282859e927f26a449f4c3f825e30fc2a6489f913e2662238c7bb08e13206306866c98ff11d4114449b893631f2627c6fb189d31f60b98175021e04d263bcc79097a05cc63b817498f7043c0074c79820604e40b8496d92da170263bc10f027e003a63ac17302e2040c3fd4c73834a078253bca770c0211cc25784da974b244c3008473174931c620982fc98df121426d4c6d8e0205342d14c6b81a6167a634c76914b5319e03e816081c717740714c65946e0b2c43a4c6385962fca60cc74b18312ed65da899898c3121426f4c5f87aa1eec5884709922628043848ba5895a136a489c4df09ba12c43734865834a068c0d3800710ba21944ee89a9138a244c5d287c098bb12d426e4c5b9196225a463c211060e231c4c5890098b312c459347f78c3e1fda62bc4e30ad9242e49d890a98ab2f3444b4c47988e12b42588a01164e137a629c29f0ed623ca5e0c39f178123ce479832698a31bec3974c4f8dfe1722626c6c318971be43974c498e661cc436786c30dfa1722623c4dd09b60ffc5934c458cc21512621c5dd003e061a620c6830cf609ea3c5c29b0f15245648a8372987f0cfc4ad4ab5956a30c25f7c06517dd30f610b829098772c9c26c4c398d121a4c1304c378316217a61ac74d0f7130ce286853a986303bc0b04c2f84c60984016819c920b05ec0be87a091e70bb448289e711e52c164ed8b0490b3276c42c489f9276019444f8160985b13c429d4c2b8ae6153c614ca110a752bbe2a685c115de2552613caaf1331309642f819f184707f4013885e984319943994c1f8df2172260dc4af18352a361b98a8d1255307624484de983712cc1bd4c198e860bb23f8c7f10cae1b0440589e2982f0a6c1934c158712078a609c26304c200b42f948f593a223d2608c06500fe100417e4c0f8d5e1acc08f4c0386620c246014c0d8d1e167a115c3a30eaa08aa604c4ad1811302e2d1859f0d1e1562604c4b106f5301e48682f8887b0d441aa843d062d301634b8228980728dc17b4c01804e2d4a5ffc1070232003a197c309065e28dc17a4bfd8f7a2372433c04f10cd2fee18c875505ed2fe651b84b109ad0b5e3aa82d697ef06845c64b6f869e2dbc1aa4bf580a20f4a5f9c2f717e321d4156833106f612c41a74bef810201f433381fc97db199c2a14beb8026174c1384bbd88161ea44268b0892bb279c2a2895d17792fa622f8b3097cf0fbc5984be58a2203dc2a1859d0e0628425f1c5110a852a761f78a9c927324ec49c84c897c314442cf4bdf8a7e150c2f1850297bb190451482fe97b715d429f4bd98ffe207a5ebc3d509912f564c78bd393ce241414c832697a3188c38b4bcf8aa2146e28d873c979b279c4824bcb9262279c48283269793188c31e8544978f1bec32c4bc58c321b325e1c6930b912f063328b08977f084c12e4bbd89c215b25ddc11b001d2ee62a8859a976f019451e8ae8976b24ec44f815c976703bc5a94bb18c7a19045744baf84ce03141304bad842609824d9c261042e196244dc0ef00ca26cc44d816097571b6c36485c897530e641d182f6974f1ba437981430b412e760bb83a6973315442cf4b978dd2168a5cac101021a003a5c9c39b05fd2e3e2068b8d8316298259acb350e292e26109829295c70fcc5714b8385f20e5417e4b7f821e04da5bec30b0206299a5b8c90d05fd2db628885a295f31e8c0038af91371257e4d9895e827b244c09e4b6b8d26089a5b4c0af001d2d9625084a5094e220a487c9dd121e0dca5a1c2b505fd2bd61568a3985960bda508c64f0cb61722506c16113fb226c4d989930e2d17ce1d285f30339156e06b80ef01d61b74131451f89b6137c2568a3689ff156c28f84fe8cb327f432c8a0c941f2e745064a09941a283c5cc8a08941727f45088a09172e2832503ca11172a2832501ca0f17262832500ca0f171e281a163c9fd14060b1c50049ff93fe27f45c68a0293f72e24505486b9706282a289c9fb1416144c50442d785ae21aa502c2d715e91c265038a051686283a106c709041926564fe8995141d1b5e5078a010dae281a486ca09121a280a290c9ff140e148450047cf96fa28220e4ca0b16ca28220a9c1c902a6147c51c47b794161f3c3db8a1083f307e44fe48b9839222e4500428d83920a34500420b841628025a9ca0316a6281243aca0710ea281243bc87714092d9e5018b7114091b9e50386e71409126e4fd89fd09362812370ca05140e28043708a02922f28142ad891685170a2c5004147828e280253bca05140e29dc5004501940e28042808a02814b282405289fc86330c645b58a0286d7281c508836b140118064fe8601140d218e4fe88631405216e506885b14012a9e5bf8a0a9483282c5208a0c815b0b5c28f81c9015902ae16b851f02a602aa41aca0b141a20d450446e593fa28044fd86e513fd09a64fe8269154d2a5650789fd16da2842491ca051246280a3fdc9fb0ff6280a25ec9fb152a27f20c1ca01030627fa04fc709097a027a5aeca0f14222da44fe4abd93fa2af44fd40f7941e282c07b8a088b6b) (ReplayFast.packedGroup 6 0xbd207ecafb01f935fe00788631afb0abc17f4d7b87b635e625184c69aef132426283e707b635d624f826c9ae71164226826c9ae3172c2e44d6f83fe298430981c69adb1e7c1f587e49ad7089c5ad4d69836e1c1414a44fd89fa003a6b3c1b3001d359638187050b91358e30084d49ac31e7c400813a9abf2e3c1bd4d5d8426218a6adc6ab0d3e1702677c6ab0d3e1bbc2e047478e8e33ba6acc9510a5d355e49f896a863723ec58782ed063613226aac2c9029a0d526a9c6ef0dd623726a8c4c50992128425283e704d9353e10a837a9a9b0a5421f828e9a97036c51f4d4984da238c1544d4783160dea6a2c6890e0d350e645800e9a8304b469fc0db02b92d5e5ab8b9e9a7b154c2d04d3b920e24d256fcadf099134e669b8a410c961bfc3984d378e661cbc37d8656995703c46554d3588860c5a699c17d0d5a0922698c6a112d925f64be864697b31a7c5ec4d2f9a020922696c6d318921cbc695c6f90cad23c60bb88f09a531a9c5ec4d278fca2e2c3f14d258f3a1ae44104a5f8406297a691c4a70de61acc3898d2193322c3c5374d1f87da34760bd81e29a3710cc1074d1987de131a68bc4bd02e911c617584710fc53456100828e9a27118422f86dc979319040508bc89a2319343984d0f92b22402686c4ad10ed342e489851f07f61b9a684c07f0c86341a5fac05317e9341e3b6853093e7013c4f94d058a1a1f3c306853c9a072d3c65784d69a031ab435085c097fb1f943ee83e117f9262e0a7808f0b4e14444c54cff80fa309c6594cfd80ca2ba4676cced02c133ee004800d024133e6004800d024216ac09f808902e533de0888105001d33d60a782c906a933ce13f8281040608140d2883299e31bcc3894cef8bb613ba676c76d19d722744da87968c23169c2cd85a30aa624343084ce98ec62872673c0810eda18f43cb89b7136a253c56d8cc9191e1c54355869f0de225aa664c16102be036c073812f04dd32de593826704c6062c64ac21906f531fe1338c7f04bd2fe65d48b0897cb214432b8996942b1be42a7859c932f1ccc4cb873093e700ac00749e782e205d409f813913bb025c00749db82e205d409c87fa93a319844288728938f15c461449bb8eda1dc44d4c41505fd10d62548434934b20b44284435840a115c4008434933b18bc4cdc7bd0fc5265e37e8a409317167c2a785751307194429e411d8216047400746118b2a165c3088a150a7d194632e86510b91184602c85110c2213cc29f46118a9e154439e85430a7e1d7c27886110b9125e6278865d0a7925de2ef818092eb25d435980eb08d6058444b8b1d113a2ab44c989b510421c5c3ea879692eb1acc075846b02c2225c58e889d11962ab44c989b50492208438b85d3072206024b9c2b50f5a0e9a4b8c65b1859245e027891692df169c5f246e584a21b92496c35f17f1224e4968892915724b445548e7925a239a481c92d120525b64c5896c92b3262c4ac4949931625224a0c98b128122464c588909167262c45949579352255a4a3c9a9128d238e4d488e2910b26a444248ff935223fa476c9a911d91b164e386c49223271c4884373938e0dca430c9c710c125a64e389ba92cf27744b4487f93ba21fa003c9dd000d24ee4ed896691d3276c47448d39276234a305c9970c1525864cb896091a3265c468492193a22482026c9d100991a1e4f386868047279c011491993e6246242ec9f310b91cd64d2873492d3267439a496793361cd2343c9830d0d182e4bb860a924f25d4305492592f2182a490c9730c1524664b8860a8b8325bc2e0491192d2170243fc9670b8110d6493843490e3249421a485d924210d21dec91907790dce4888372809b21fc026402390e2008a003c85d000d245e006891691e30fcc4784be5829a2f92571c64115c5300e1958c0297e30d645f84b6786b22d9a372c24d0dc931962c08cc8987f325465b4c11817630fa5fdc35918c92bd61ac8af48fe3212c3f84a838102304207bc5a701ed15fe3798a828a2715fc2894ba997522fea5fcc37917f133961b08a38911319044444a2587e22892660c84f198132fe2d48cbe989b16b46264c5986be316228fc35f0a3d31d61b38c74974b0d6c5d2470986b61c22489c35b1225311e1b18c4699c721446234beb83a62faa534c84b14d1282e4278a0a858f12e416346e186ca1b82670c115167521d61ad887496fb0d745be4cdf8202060a2dac61f0b69337625a835287a70ff425983d299b7136c26f84af0c013366052851499af05340074bbb82122eea66ac18d0b910f4e0da83d299a71b6436385c899a3062412f4ccf896a05441aa4ccd84ce098c0c48213001d332e0a4800e999315ec433859e9027204c4244cc78af61682662c5530b3d330e2258b2707522dd2660ccad140e1b0432c4cbf995a290432686fd0e6131366248c4d0ca928be5648a2f03c132f61aa80cd062d32ee14d82ec997306ac1404cb789b6137423b8600996b0efc1318267087e0e5c1bd4cb38c822e7a62ccc590a3e0fec5934cb18c1e14fa657c48308ee0dea656c7330e5e1be432c47c993c61f24130407780ee0a744794cab82f209224f2c56d13ca14c2654c1e103c606940d1817b02f220ca653c7bf0fc532966508111020a04dc651c4bd02e532860ba8171027212f264fca410b1532762c3853e99370c041904c998c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x226251cc0d701d603bc10a86dd06f60e5c13348bf8afe054414584b509b6213426a83d508e23a7c16982871d56035c07580ef042a1b746b18a3904ce01f4320899902ee22fa755c6e91d522a8e55186008aff054414584b509b6213474f847105a60a4c2ad86e90afe358c754c07d1d4f19046fe457f896a05441498b5b09aa0f0c23882d30ab60a2c26d884d1d3e0ddc20f81b303de07ac6b286e9109a12d466e835506220b54007875d1c3a13dc2a0428b82a212d426a841307f615fc1458aa3146d15fe51b84b51d4d11c625a814309aa11c451b857f1d4f2d6c551c44319b915fe1fd8413146e12d42bf844314c915fe0a1828b85260a341454471896a050c1aa8471096a136c426876f05a613540a18e9f07823a9c16a873b0eba34d445c8b5b0afe18040f781eb062205ac007810d022200c435885410f2e18f45514d35819e34d2753c00d00ba2d6c22187b18ef60c5a238c14319b90b4e1ad815105a63372197c8f505320b92169c32f02a20d6c24384b50612358c3d882d308e2136a74ec0ed160511c603e848706b63a741fa876f109e19041aa875d08e23a6e4d7879685a71ec424384b506b60c246b1830b02a2135426d835505a60b44007837b051a043c1cb882904ce089c2e38703038a0a523d8c30d0f6128e66b18e9d09b60a5442786e911a923e61fa807d11f20baa197c15106b612d41978a39061635540074a3986b63372197c35b065e33723d8c7870e790cbe25a82af147200941978b4f1d4600b42438309061a0dec39e87b11d350cbe1ad832f069928e61ad848714ce1e1c3c083090e7a28dc51c4ea58f0e1e0439e8bfb09a93a8e165835b05f12dc63b68b709d4301f40af4e9f909e136a74eca01109a135a74dcdab146e2d4a74ccceb18cd23e647c889d02c13a5e2538b629d2b129c2634e938d161562641c159190614ba748c773010214c2747c6eb0dde25b2746c5e10cd13a2e24e835293bb05244ee4e898c820fcc5a04a998012049212dcb2704b62a62743c8f713a53a160348a3e9d07144404885429d0313842a24e7f8bc219b273ecbff04b939ee59384d49cf30a1442f4e7790ca0a0273ac3ef05d939ce33087329c4f1ca471385a09a571cbc695873294db192c398861714d939c606f82030489015e02b800e9cdf085c32a4d9b947e12946cd4e6d9c12266c735ce3b12d5344637f8d109cd315dc2d04ccb829a332a1a3c291068e0a3a71dc6a70dea38ea5a2c5df07222d12733c01f04e139960bc826e9cc7026417d4e6188b209b272fc99510bd397606d833e9cb706dc1474e598c6225b272bc0a10cce1512658ccb10a893956050816c9ca713c42a24e519b4e09b2727c3d707c61f04250826c9c9b1f1c2e44c2781d6309a725c16101ce28fa724c0a117d9391e22689149c8b062c24082669c871ee45844e41842a112271fc29f05d92776109828e8a37022c4ee44fd8a1e166c54b853a89f313f42e484fb09f2146c0074e3d829e003a6accd59132538ee3ff82070d0d344e0d9825f10be099c21d899495bf1a6c6898ade9c731bcc0a88b96998b052c6624b3b80ca2cea71bc45f01d637c227ec5170a3213f439e4e35826a06cc1474e338a1e1cf2718c8010ffe2372717c65119b138b63df82c49c57265c32b8c4b148215e437e860f0b3538a650e89c89c4f153c32b4e2580ea28fa711c79b103511c647a89cf08e1388614d83eb05d9387e311863f03660a3c14a81fd087e265262fc4c718be21226dfc6251b7d3876040863d1bf9386e32f85c89c3301543af4e17811a06cc5304cf38502068c6794db39b6606d465784d89c2b197c3298d650b92085c1474e13811e2fb2708c1f715b2071a707c9cf0fc5383601280a69c172a7c0968a3a933718ac4cd4e098f3a18dc3f24e0784162d6a702c3cf05a9380e0d981f69b87168414782950a9e370a700c07504dd37fe39f873c9bfb309c38a4dfb853e0c9a6fcc66315d2150a6fbcb05058621626f9c3f101022aea38ec71d1be53146628885a9beb1b4c32c8df5042e05240a6800f177633426fac6d30e3a196410b828f03d206cc5dd825e9be71684628c54f0cb1296e62886588ecf1d9c52d4df1966605726f7c00f10c60adc17f4ded851e0a5421f828f10d6089a6f5c08f014a37a65dd81829bcf14144bc4de58f7a19126f1cacb1631378627885731bbf166c60fc6fd183d377629d858b1bb7153c32a4dd98c661c5a6ebc98b023937561a883531ba70f1c16a405986a601641a74dd1801600340534dcf829e32326e6c3ef1271372e1f7807d15753726240840903160e9a6e3c8790fbd371614782951b8710fc1134dc195d231c26dfcac51ab536f650e8a8f04da1efc4244dbb8f3e04ea6dccb05114206126dbc63312d536d638987150c4e356a6d9c1ef03d615126d8c7050f9d36be3208a0c9b5b105426b4dab8416248a6d4cd9508ba114448a8da787ae369625284c69b27364c1334da38832322a6d0c6e90b41367e5dd8ccc9b3b132426283e307ae366e25089149b3303ac22f8aba9b2f2ab45878bd90b82365626284c9094a12841f18ac49a3b0fa468e4d938a0e334a6c8c20b02920d4a6c7c623161136162508d849b1b129c5974d8b90c6003c0c481fe9b13084c06a4d8799a633326c2c3e5122933be38a8cef0e2d360e18588629b03007407e4afb855a) (ReplayFast.packedGroup 6 0x7f4611885f0fe201940bb80eb02c2225c465823f04020b3a143c2870382122416982b906be34c41b142b9850e07042448caf05a62a640758a99096a0ae426e86d7078628e254cc4b502861fc41e0835486830a1c0e08caf0682171c2e28a9906c630fc33686d695330a1c0e0848905a60d046578bd102a22a625e8c5c5038232bc25a83cd078231741a28d6505292a6625a835506be2f443498a9905292f465ad8a999a6206d2549cbcd06450d0614381c1091232bc1698341078606d43f88d3105711fc625a841f86c613721a0c1c1091232bc23b84b5068207042448477096a107c280c29505220524113441f838232bc15c828709120b4c07586230dd2107c03e8dfc883f18342e486e90ca2387432f42878e020a1a1a0c14306c62d6c26e82270782033c1a6428785a60704657884f0572122425a828703420f0c0e181b509ba1b341b1872d01d601f43118c6711322b2c59281e107ea198432b87710a5e14140a882930d2a169215cc35f0a01070615c870103820a1e25a87f083830a2c14382b9096a213c26c835f06820f0c0e0800900161c041cc841f038a0ddc2e385f3844e11160a88292873306dc0f786cd0e59070615c8701057212d442784d9050e0a2c1af83410ede0d8c16981c10292051c1498601019e11141ab41c18786003c0a681b303820a4c20f86cd06ee0e64113869713c50a1e15c84b5109e13641a0828b06c60d7c16986d515262f4410985f304ce36cc1e182870e5a1cbc30981c5153216026d9c2b9096a326638087f08be72f4410b82150daa0e5c20f83c30be6065462787f08be717cc609c9e30eee203a5e8c6d51826098c13089e3072e00b43bb841f033a0de42e2880e952712d43008919842a24623dbc18903ce0b3e6658b5a85730b4c145835f06c60d0475584b5059e136430082b9042a1edc48cc26103ce1ed23dbc2150db61b242e481b70f6b05445ad42b985a60a2c1af836306823aac25a82cf09b210243008ebd05721a6c35881511ad21ed4223880b16b60a4c2e486e91c3a169c2788db28f6b1dbc4f187b70e9a1dfc3cb873d136e1ed44a781610102169c287897885730b4c145835f06c60d0475584b5059e13641fe84090c023af40a88d6912321ba414a8293028e06cc0f581e70886088c00785c91932220c27b8ecb05aa049c39b82b9006d2466145835f06821dbc58042cf85a60a2c1b1835f06823aac75e84b509a60b3c0a88a9316b60a4c0d086e91aca387432e89190e26263c4cc89930f6a232c4a78aff03fe05840ae8ec302ee01a40398a43048202dc51f49199c3a1a8435885a717a2189c3de87151bfa26340328de712312f462e5896d1d9213c432e80650a892a4e54981b503660a1c100876f02a21ed464c8ecb0d623b143cb8177136a07fc56d8bd09d97169c2d085a30aa2143c69a82d5110532660408c991d930584763ca43113a26d47614ec58d621e5c12088d3136d3b06062802d001d32660408e1d19321ab474747b58ede1ed2549c76f02a20a543748d651c3a19740fe87b580ca0f4e6758160868f01940fe42cf8516134c169836306be0d047558ebd0ede12d416786db0d9217243cb81b7136e253c1a3824f10be2984306806515260a521a3c1b7068e2d6c306814d0292308c00742cf896a0b3c1e987b504c200b40c681250292359414947b5842a084c10b824b024a00940178a61036e06d42e4866983320dea1e9c2cf096a04245dd811b029a06cc14a8b5b042a092c53081f91bd6014c30686690bca1ed41e9837b074e1d4415d47b58f6a1cec69a8356859f12d416782629d7b12d406b80eb01de156c36e82cf842a085c66682671c8a05340d9818d06f60a542e482cf0c2e0f4a755c76f00fa0fd475580eb1d793aae1fa864100fa319c47c8daf1d523aac44c86050ce60ee402388a515963afe2ec81e29d7b190406b80ef0dba099c0bb81e3118222ea51cc4b51d521ba43f8c1510529111616088f90ab613641e08a3886830a2c25a884d088a0d141a087e709b228041ff844705190d06145844506820d141af8363096a21343f382d31d7a3afc69884d905260a5450083ff0fe2087c02e872d038a0b54368861d0e763a4c2d24d3181d6319c58e889d132626d47608ec314863a3c6984ec38eca1e5a760c6ad0c6a1c5a698c0eb18ce2c744c9807d1bfa1c4c31486351a613afe25a884d0fce0a2c1b182d306be01f437487051d7e278c3d38d649d7f1a6c07f8ab50d993af626c8e4114013ac61e7875b0c2e1f32222c84d096a3ac422284b51d7a110c4414ebd85160d7c1b184b5109a1f9c169855b18ce3aee44e89b514e93ae638082929d671c04396488382a20d5a436c3b9008e220a3f6c1e10772011c43647e7882e1362222c84d096a3ac40a884b50fce11141ab47e786f20544426828b06c60d7c16984b51d66136420b87e70fda01f44f1869b1d6e03fc0778c31112e293c2b684e106ae110c45c8b5b00be01442a04eb78c2e187c14a4eb58cb61e9c5844eb3909a3abc0a884b51aca0a4c22183569d63280426c4eaf8cb61e9c3f94ead82ba058401d813300e2223e430888e95470fd475548bf8a22003a3d9c8e7055106663d98199074d15fe0338071147d0a2e1698471096a3a7c26a84db07aa213414581510afe22fc14a81a1078628e45518eab80fa19040b081e11596)) (q (ReplayFast.packedGroup 6 0x1dbc5b987de91b70d6c26b8875140107ee033812f03f51e0e06b80ed01d6112c1b283410596300c5f88a6685cb112c17283650772299c1a0830b1efd0b9665f812f10a21dbc0348f64835b08cc22580ed01ca03ac06c80d710b228fc470897b0f062c0c2348f7b05ca0d6c5d28a6705323bc40d683b986b6104c1568c0909a906b60d488510f7e039407583df1f021dbc0d688c111b6274c13e87e30fbe1bdc7be41ad87be0ee40d682e711ee274c3f187df1efb1e7432242e581ae03b4075844b0f060d6c533834105ca0b2c5f842e588961e0c06b80eb06b6299c14c80ed068203640728a3f16063dec0d2823904660f7403e81d9117622d457f88f715560b941d98f848f0703b407581a901b2039451f8f7d10b2238411c8233160611a47bd83410f060694184837b1f060f7403e81d9117622d457f8aab09563e1607681a904f209f409586e90b52168c53a850e9f0728dc57a478386620d043c1830b174a21443df8f7f07be3e042d9866319b13e0604088510eda26944db89af11f6273c17687df0e920aaa7bfc8631d453df61d48b031ef7115c2348914835303ac07681a916053de6227845b12293dde07d827d153217fc4b54e9d98122dba0d4ce9d0de603b407581a90d661c4c4c98aff131e2ab43cb87610e8220842318c63882a0d6463183409c5f0b2c1a044358a9e154c2a88e2e83531bcc359871313322c3c56d80e501d6036439a8a1d12060cfc182843515e604bc01c80ed0de61acc38989990e22263c5568e9d01d606a47bb81a3050209ec41e8233103d3dde2098f751246052c431800f055e3a8c1a04f7595ea0d020d4c49d18120a041be81a904d93a7637980e501b23a743598f738e26264c57f8ec31ece222a7b8c76f0f2d3dbe17582e907020aaa7b6c3e309913dae38a87130c4a34027b4c59f198a38f27b3c12f00d22b0274ec0eb1d393d96675815e9ec7012c0fa456f8b4a15bc2d14f6193221c5a7afc46316053d762d3859b1eb7143c1a049838b4e1e0c3c4873d0a1e166c2a7857313053d661f883ef0cc930861498295042e30827abc2851756098245fc5a10b46155c45f4f558a1a17227a9cf4d1ac9302e006851118153d4628782d49e9f1abc2b64f4d8a86178c29f4f4b81423bba7a4cb9502e136be03e8dae9e8f316c1224f45801e3d0e0528be29e8303b42318ab8971305245c44ecb83ca3b2a79fc6f90d861caa398c7010e613cf61f784c89c8f11647234f3b87e6131a79cc54d01820c82570cae116c50a0e141825c987730f40f781b5187527f64fe8c669e6f2f4c4984f2f9e5e1cac36185c89e6b029433185449e671fcc5848f31878a1f32797c6cf0e553cb634a8264981b30342d14f2b8922099a794c543005614ea793c1e104ea057a792c45f09893c8e1f1845b0985396672c891499a300245ca8cd09e431a744b54f1f82ba057c06e806904dd3c760c4800b001212f45ca8d6f04ce09741bc8f1b8d1a08a278ccb9502d93c5e168835306120dea78ac13702d93c4e05b81309e23117448a4f0f81ba28fa786c07301d205825fbc201014a2fdc13e4f0b80ca01fc2098c8b05fa2d3c5938d6f09aa062c6044f09969e0bf2783cef105013c1625884d498e70f746394f0385d60b943a2829b02753c0638785cf0ad93bc62558ef0953304bc54c497d90fe25f260bc465182d3bfe1228241071209c277ec4e70a613bee097806b02b13bd603282fe8fe303043f84ca9840a3bd2036c06d19513be60b9805783fe07f4061802d00ad3bde6458d6e9dbb05cc0b8808b172904fe4f38b95011604fc0b94ca382e204046514d61915a207c6b08820974319045d088d48fef170c3e643c9882e137c42f81ff00a23b741e481c7073e1fda77ac45304893bce20b84dc9de312a448a4eef828605ca776c6e7021e040c77081b9001d3bae5588cf09dd304dc09f818f1add3b9e2a380d49dcb0e141bf88209dc71abc3864ee194c207f42f3839d005a067c12b4edf86c630fa76ec4df09ba10dc1e4837a9db71b9c26a4ed986c6137a76bc0d702d908960078225036530860db85c892c325844da4bc58cca212c6108bc50e613b5642586d118412b9e13c8ae714dd387610d821d1c393b4e5e689ad0f2d3b461ae81409d9f23044674c7b820631ea766ca6103fa179c32985c89d9709740da8aa89d933b2412f82630312298c09a81b5051d3b265ca810d1c693b163cb8ebd936a2b6c5cf4eab831a197c0ff4e1d801e06e41bd4833886202f44194de7822612441314db3920e27aa687caa10e292f460588a3a958f090c4658ac6954b1a6c55247f18a9a343c18346d78de62e7c31387130d3a17021e1cbad03f1094606b844b14c6095c244849107861b5c1288ad910be019451c81b484a3112c531825104ae122424883c30dae123c06b86230fe206d45ab86650cc62c6c4db882c9637253c587816102ba35dc0358075153304b413747f18896035c530806510ce1fc451c8a93978e0a3a51cc4a715711fc6433862308962d5c70346d781ae0f541e08401077e1b5c0958b1b02b91b5e1b683548787298c248825708fa04040868b95097a06e45308995078210041df844b01ae1dbc09b83570f2e0c0454989ac86831e0c3c4873c85a704ac15cc0ed050f2de43cb41c1838220ac0e08489195e11dc22582d3096a0d041438601036a) (q (ReplayFast.packedGroup 6 0x13842a3853d1a0a14447088e6b02ee11ac1244f8b8d361aec3958f3f0dfa307c735818d001200340928c7e9f13282c4268cf10d521b5a7c3cec314853e1658e889d132626d43cb876f10a221347c1c6f310f9315e2b385690baa13b2107c0ef094e27a462b8459089a1184425820f098e0f5c1368ac519721e5c4db894f02ba3c3454c4cb98eca1cd262bc4a701de131451c8931126a2f3457f832705c21e5a4f4c76f16562d8a107c6f301de24bc49a893715562c7456d815d1e1a1c4c38a812d15321aa4358869d118a083c4f44869970a32e462b86f704fe0a0410185ff0c0e21a265ccb8518ae1bdc65c42a187d20a841764f818d6e05f41204c5792da1adc62b4f7f89ca159a151c2a3071e371a7bec29905ed3dde51f89009413105c656822d183e28227bac6bb103d3dbe35d82488bb7176c2e787dc9e6b150c0068f349bf3198c5748df90a223cd62868e6a9e631a6c2b486d29e5707f40ff818d031217240dd800e875b1efc1d687e29d5f307c3954e6d909e3132735cf3f1c9b33547084e3b831a07fa41ac5b3106a265c37c86549c671d945214e1989da159246ec17d02f623726f0c7290dfa1be460f84f118523ad4757850f1e61377e4b389a70ee9370627884f509e615cc6e08c1f0f1e150c3bb85110a1a168400785c901961a626e0c4f10ae614d46ef4d8d986a1fe26c1c37503262baa6b8c0d701de3caa5fdc6f90dfa2d742e44bf38efe1e147194bf19776098a5c2c2070dea09fa454c0b5017a22a40ae4b758bfe06ba401c803050127a637984a71eed06ae0d58b10916b110c0678228900f06742e48659100d20261f9807f0c862e12403c1bd03f908ce34a8228835706ac39e8809100e39341bd41ab8f8627a4515413d81da06ac075813d116a2c0a0d4c40f1ee904f609e80ed035203ac1198b398cc2237e2d983410a1e378429d423381da03ac1a08b390ee204f4075823302560d641658351061228a457a884185fa0bdc1bd82af0f8a38640544233967221040d584a70356057c58e8935112a2aac07280d9165e131c119844f08b60f6446f8278967303b43b88841027a06ac075841916722dcc7af8d8c96e704ac1ac82cb06a2360c17e4b3981da03ac1a04841827a03b4075806510821dc403f8ac3883223da4f4c80b0b9123de1a082cb06730bf419c82fa908306a409e8a0300ca03b407585b3138d04f607681ab0352039407580d911ee04f4420488190b2220404249c79eb6150a09ec1ab01ca03641f989c7136e21ec587813d099209bc11c8067034607624e3c1ab01da06a406c80eb01ca23dc4e3806513d129b639a89fb8ec21e5a4f4cf5b0b66378429f49c78356036407289c693ab127c251826c938f1e5c3b08a43143a28fc09e812f165925ee4db879691ef23dc581413d9af604f46bb48f78eda118c47b806b04de2cac6bb48f78eda118c47b89351aee25e654c8f6491ef1db446048b596562bca35cc76d1b811a9e35386b912d906ae07680eb160606ac717836506822fec5f9485d87c20fb448a454b920617021f5cd2515850c162fb8b7485cb2ba46e08663079a07f211ac4f50b1506b646089ea835706ac4d789cf136e21ec4a789ad135603b417281ad0352039407580d911ee08d211dc861067e255411d85c0846b1dbc0af812b025e2a644308a3f11fa2554182854b1c7622d411a8e6d07be0fac59c89151de2200442e423592f208d405248b587ea2e1c45a49798b523d6c3c18a150ca923de07681a901d6020403e88408f0716cc2a141ab835601f43c141ab81ca03640d588d9867e235e7618734916b2b244b5487191ea273c1758e2d0fbd1e0e07680d901d60394172876f0f0606a4420c5a90cc608d479a84f51e8906ae07680d901d60394172876f0f0606a40d6812f03550b0e27a809b0a7908ee2a58e3a835700e42d4876f03561e6c11a800f09ea3cd41fa81a305861f7c4e689d7155a21ec410823b03b10b0e42188371082206c140871113dd08d62d48f5b198906ae3b787351486239c4ac854b035616ec2de8d2513de27a438888fb139e3dbc161804710e20a0413c8841040a08d2438c4a9108608d656283eb11ed06ae521887111b227a4694896d0dee06ac140827b107a08d440f48718e6a239c3b788f51ede012c02388710dea081c71d88d704f521c652185a912da21e42fb86f712422904311862f0e561be42e483410a1e25e466280a48f0702047618735067e04bc7b242e581da06b40d480e501d6036442882e50ee232fc2d487830f2e29043b880810b5226b44db89af15fe253c43d8b250dc604bc54c88b510e21be46b8487190c2255447e8a3f060a152c438862d1cd521c66398d1d04da2ce4778880110e122d639486230cae14bc28289fa8f070b943b886fd19d61b8c095812f147e16842d18a430aa2145c6ff42e58b661984172878313a2290435f850d116a14ec2a18dd113e522d64e3859c8f071bf42d986f90b920d04287897085cb19842d98851082e1ccc52086bf14d907ee1ad830914cd06b60d480ed01d6035c1198239035a0b943c181a300ce04bc0fd885107ea076445a88db955622f613c884704f507ee2258b0306b6068c033812f03f609e413d849d095212ac37b88450dea135c1ea81d9117622f458e89d50dc63dec4b685cb11ee198420588db186a0d043ad87f291ef) (ReplayFast.packedGroup 6 0x10340a8806b00ea02bc11080070526223424e84b502663edc156839b0b421c8471b82609eff10340a881ff07423eda181c07f036e02042068065060607fc0c781930aaa1722181c54700fe06cc040840d06fa054438080650cca19640f485550a9e1a5400782930566127425a830306b20bfa181c151010201ac03f807500ca20b407789ad136e2f345278b0f0ace3dfc2708037024e3ed423084c106460c9c1ed82a911c221641818b04831f07fc0fe818f1acd3eee0a887011f760e944f187270b413eee206815114c206cc7dcc00f05663ede2d2851d05960bea7dac70113671b5467f8d4f13fe123c4d94d4f84160a5414981b51a9d3ece1ed8da49f633804073826e9c0305740b0803b1c013eae31e845f1f56323c38a86ad1d1e211c52184c515a627ea7d5c99913262c3c57f8d519aa23ea64fd8a1c99ff062c0c6820b192f359461047d18de626644c9894f15fe27ec52187d119fe03ac09789f502be1274253806900ce104c1af84d5192e214c2444cff8fa2039c6a549f58e22253c097815f007a0a023e8ccff0fa205740b083b9007604b40398a3e8fa3129c7d587d1131e26645e6894f161e05746bd84c5025a113422c826d11fe2a64183801506411f4625386f3173e33c45e0863313ea2bfc7d484c7125e27c43e88faf92da3eb64fd8a428fa31bcc33b88490fa21e5a7d4c9f515fe1f6c3cb49f5894e27d449a8d7b098a131c22684590fa63ea448a4fab894e1bcc0b087fd1572225458e83db07ce11344f88993122a2e7c6788bc10c661f4c7d4c96d1e4319dc42444259e4205841e98b1d0ede264c2128b9f094e1f6c3fe4f219f521dbc0398797136e26d44a78adb02ba2e7c6788bc1153218cc7904fa999fe10947d48999136e2e7c6788bc10f2e18cc34e8761143d3ea6253894f12162c3c0ae8d7b098a00ec096844d08b22204136801511fe3e9e183832099ff1bcc67f88d5084a26642538b0f1e7536ee3f187e10ec236ea5a9c6750d06090232dc12f00ce05620cdcb530336170c32d8fa58f9a1fe2659c35f00b20d3c00782cb169e032c39e86e706f61ddc22448a9855a302449144258772109465989650de633c45cf86ab0c5224444b5896d11fa3e8c44b889d179a26d43cb8a1d0e8a0c9c190845508ce0c1c778812d11513e8e0ae816100e22a622cac5a70296165411a800e8f630d5406687b09f431db403f83d299673e8465984149f4332cc5cf8f9b8c46340a212c999129e0574097812d07720584038886111fa0cfc4c98aff131e2f343cb87350e8a0c9c1908425060d3bfe1908323070e0aa252cca59064d244e44b889d155a26d448987969deb3024641c7870f02320a70dc7350f7e2b12481c30712061cd2091c009001a048a681c84d06be2ef45fc8c091a05320e57a873c987f04ac1a6497792ee2082607c6b30e25194e3298e1a9783189c378871492cb1a7c3768712922711ac3598a210faa20821dcc41306be2f044898ef51f3601945748863015e0c2c6418c3f12ca0ee45338c0f020e042c678898f1332232c527894f0ada15a477d84e709c60cfc77f895b040e15324b2c35f090a1b9c26586b3169e33c41a6899902562592641c4131782244c77a8c8310a6121a641cf9b15d22f043b68ef50c7a218c185806506be0ee45338b9f021603244cc89930b72253c4a88c829deb3bd47cdcbc11def104c1af8c71169e1b9c1dc82fe98e30d7c6384ef588262f04489835f1dea026477b84d516ce1b9a77bc863061602bc574876d00ca213c1af849d1812132c1568a67020e042c43380c91dee225c4a68efb0c56290c272852d0a0a167c38f85a48c571db44a48a3f09ce14b4683862b0a153bde35d88cb149e29342b6856909ce138c77b812f1dfe081c6084ef782b2225444c8aab164a21a45214ef590a2199426f84dd07920e746044bc19782242444e835f082605740b0812b00ca3bd417e4c3f909a30fa77acc8b169e3bdc604837b09aa10e41a94bc186be104c5e084d509ba112c77a8851064e0a6467e82fe9deb0d7c2098bc109ba135422586f31dea214c5d88f9b195d3bd61af84dd09aa112c426832705323bd45938b4f05ed3bd677a89749f3f322c77b4bb180ca2ec46fe4bc1981212c41af8413178230fc4268c8b19fa3bde17f83a11add2f061af84131dee11ac19382991dea30241af841312ea2f047cecae905fd2f060b0889d136a26943cb84df0eda2f0277bcc0909623164593818b1dee01945748863175e058434d8b1d113a264c4da8cf113493bde604818b09620d7c2098ef69f372d3c193829905e93e6636985a91f32188c32c8d070a9e13842c54f999c8a302479f872b183e063463f825f019e052c1a64f97983e3e562d4872a9f2704ac2ce466f86b6121420983b909aa30246e4874d0cdd3e3e1ad84851f1d3e461ad84850da6047c7c7ce4504ce30240c484d5082618040fd875114090b96331835f082627fc60482e51cf53d0e074807302b53cd63318e6b8b5a3cd47828f431cd53c162d68f049e6b16b43318f349e0b14342a143fd81ae03bc65b848506b60ff47824f8d890a3e2e1ad84d49d5f16b47574f898b5a3cfa7c1c6c30d9e1722107c20f01de3e140ae8f0d1862319c095812d025e020451f833f1f0e26b44da88cb149e2b6c7c48f831a0b020403280ef141e16b47c5856d0ad2)))) (q (q (ReplayFast.packedGroup 6 0x27164df87a08bc31d9409d45718e2209f207fc9c50b56327c0a280ff0aa2154c2b885e10a36168c28a8f4d190103fe07f81450b56167c288850d19ee162c27a84f315bf13c464e85c88bc3144467b850f0a1a16ac2a785510aa6172439e84f90a36003c3a885450bce00da2b8c5530a3603da07fc145193e27142d58be10bc21ba434485711c26151429d80a30a1a143c07f85c90bd60d0456f8bc910ae3cca5e4cbe10b56395a56fc9c50b562f241fa8adf1caf0d8c4f34e5585aa0d5a709c6890c1a39fc50845e1828a16ac2d185a10a1a153c2a885530b92146c2f08514993f16ac7098e571caa04dc08884f51962327a72ac5ab1c26395c2cf85110a1a33dc5208e549caf153c2b986550a8939562d0858b09e2307a709c5ab012e022c28d813719ee154c2cf850d0a6a327a5f0c5ab022233dc2bc813717c101de07880769b470a740788a59195508be13e822f03b935be10386a10489327660685a10a22143c349800f0e7a1dec06a49c58b5627140a28e54938b02842d58cf70a2232722b8c4f10ae21724286859e90ff10d42cf470794c235bc1e682f483730d740a2816a82cf131c76c84c482cb05940b38ca106ba0d843798b5d094e05140b680a10ee2343c3cb86310c4a26dc4d589b5161e27c456d84c5098e33c41bf844d07ae2454562896d139619dc3e0416782ca1c1c3798b5d094e04040868113172a12f409b803902e60d840b389b7136a1c445878adb098a131c38a837f089a0f541eb8623122a07f444881a105023c4c13e416794ea144470941658e0e2d742d785ab10fe059c0b28b95037224d457f8a751b4506e65ca8113094e1314263837f089a0f540dc899315fe29d464541b987aa2e5408086f319e21c542e6869d0c4618944b68f2b03fa24540dc83d71f9121fe3798b5d094e05142d78d450ee229d468789b7135626d43128631161e27c456d84c5098e33c41bf83d70d3a21fc4b689c5122a10a43e04d4586c2295c0b547078de62d7425387070b5e16ac3588d4519e210641b08a5713322c3c2628af308be392617f82fd05620b2c721c7810e791c1e5ae81450de6129c7218ee11a8a05c4383835d01ea395a6a2c7710f2e26dc4da8b0f15b632947b547078cce028472480f70b3e16842868d450e0e162c349877b09ea03547a24ee19c862d7406b84a71cae33dc08b898b08be1dc456a4e57894e1ac4678898f1332264c5278b0f15fe15b465282e09c872d74253841906c2295c07c8e430d6233c44cc8b0f098a117c6a1c103021e350a721c36101ae33dc08b82c908be0bd479b84c487a3106475589ff03fa2c4430f83d10f9a1cdc7214ca59b2a131c791844f194939267248e570a1e13cc39e4ed988a21174652c3d715892d761b1805c8793105c5ae8bbd14e2067a134c5ab1e2902d620b8667014207fa02ec417016a3b64134805d1de6137c1cd839d09020f2431186650cce1acc4dd8b0680bb09a405a8375082e3ba40b588510de63b6402e8c0f13262bfc3cb8ef90ee23c0a02ec8510de609a405a8ed9082e062c5c68b95022a07fc02e86af0c46199c17e8ab10e1909a605a8ed906ea105c52b80a1097a1dc477088510de61e5c4da8adb181e2c9c0c58101196e097410d826910223292770c0a114ae1dc420b80b51db23bcc26f839d09020f24311866506671acc58340b5882e30247e388510de6213405a8a5709aa112c0a28ca502d61abc06b8eed1dc20ccc6078499131e0de421c88cb069a092416481771add0cce73d81b9172902d67e388511df2105c60484d508961bcc4268771028a329435783330f2e26b44da8bcd155a2b6c5ec881f181e1c344008e7b0c4a18c41d4896d1c62240414d878b063e02d4183433394ca0ccc18584bd02d532962d58ca49df3105c33380a10b5e3be44f34fc98b8e071c02e82fc9f8f30247794f0386ea295c7cf4ed986ea105c657884d1db135263d1896d137d0b7e16f83811a910b6607a82d90492233c465895f120e24c42b6832706461314264874b070210ac251813a85b303d416c83710946131449888cb179a293c12283230ad2081c3f842d981ea0b644b18a4f11a6242c4d68ca9064e1e5c1c6874502750b6607a856d0bba007c16c84c50992127c1c18ac51b720fbc7808327179a26b4170c7970e861cd216cc931126624d44658bcd11ea2bfc65483270f2e3c0416c82e105be3c0a780c01f071a1d2c6a44a558d62295412488cf1196257c4c78f0094ab174c2ee8a549f8b33a41364b158d622c527e1cfbf098d32f665e834e9f8318fc6874b1385360fa468e8b1305d93efe3b88b2a8cd7171c2e2866a85470e041514fbd9f762b1c32c85c903fe07f40c881b5044a087c1bd4fbb958e085c5694fb98a4a1e5a7dac6bb0ad13dfe2d4858a85f70adc17d4e3b8292155414984410d31335e53089dd051e062466b4ad38cb238ec2e4436b909e0daa563c1b70c9a07f2390cf8304c11a5e56984c686071c0403f808100ca0544181820b1ad20a5414981b503660dec0a384430446003c32c85c9032207fc178c35305e20d5a181c1510e0201fc0408065081a0c0c5308b8d051e0a540fe8177073a080424e84b50c9a196434a868d0d2e08842d08fbb0b521aec2318ac686071c040a8807f00ca02040db81b3060610347dc807f00ca020438081b703660c0c7bf81e90cb2) (ReplayFast.packedGroup 6 0x3c4119c4a70de608cc59a863d0c7e0592119c3f107de0592078c07b001616ac07883631a2d04e65e481e281e303fc4ed85ab047605140b840878c7a18fc5ae407b80f604dc078407b846604dc2d5807b0e3a2f3c2d085a3010e1cfc2a785190b92172c09c878500ee276c07f87710b561acc2318c8f0e2e18945a5896512da26fc3cb89ad136e2ab4587882109920f8c3d0471d80f6003403b813701fe16ac37481390e2a18fc25e816c8bc7329439a413993b62ac407f407b80ee08cc4ed813701fe1dc42d5800f015e154c09c859f0dd2141474d8b250bae1384296807b00de0cfc5508f6a8baf162c34d8b00867718fc04182a19ab21c52134c2a10a5d08ce09b80ff13b61dc42d5826900ca021c11985530b3e141430a8cd30b16138429682a1964a3a6a119c269010e03fc03b89db046612f211dc36307de129c7e142338c7e1ba40d7c7711a1d021e09b85ab02720c6c007407780ee1b4c08a80870542307c38081af0016065427d833a835f021c1508c1f00ee1b4c08a89db01fe16ac13481af015a32440c68232835f01dc08a826900ca04dc0438c4905421c042538c1f1a5a1b4c07f85ab097a06bc478823a854301dc08a85ab02720a8409b800f04d20c6e02a85a285430a840a2831a867708ec7bf431b827201dc36981150b5605b42d0802704750a862d580770da61cac39781391a5a045407f814319c2168c38e80550c1e0afc0078195046720ac133408780ee1b4c08a85ab010e050c3808ce11e2605c409c85a30e5e1cac02a8657001e215401384d104cd021e0a280770da604542d5816d010e04e42d085a3047601540cbc027001d021e2d58077022a05b40b88f130da6307c04381af0aa208ec0ca85e7032e003c4cb80530542098c11988b5087e0d5a150c33b09a2324c249843706ad08ee133825f087608ca0d7c59f1efe015427d800e810f1bf460f85ab00ee04540b681710da6276c07f800d015a154c0c6859f1efe099c28e874f0bc60cea03bc0ff0b5606bc03b8145047605c40b684bd010e154c09c859f0dfa147439d87370f1e0d7211dc5ab028a08ec3658c1f1cd108ee07f831b13b60fbc041807708c63cf44998acb0e921dc447a82eb05da24bc55589311196175c43784a705422a7c5c2801b0162010c11d42a180ee0c6c23189db1e7a03fc43783ef010624cc565874911ea24c455685d7028a0a823a4c63902fa078a150c0ff13b61dc4041896d07de0bac16082ed14860a8414f874906ba206c1aa83511c620c241d484ba90df01dc18d846313b63cf44998acb01fe020c1f785ab028a3c4c38081390e5637143118b188baf16ac0a28f1300ee0c6c23181af13b617dc52085d70e022cec0b681390e5612f46e286231eb23cf40d08ace8baf0c6c2fb8a41028a01dc23181af13b603fc2d585d7194205b41ae84bd010e154c6628f7f0a3a1d3c2f1c73b0f1d175e1f780831e7a18b40d38ace863706bc0a280f18b56037a03bc1af0b561b4403b8ee1109e307c4cb85e31efe165c06fc36302e101de4ed80ff0bae020c1f780770ee22c0c22f80df01e20c6c26489d712662b2c47a82ed05d60a6c14f886f0c86078c0f08a2502fa011c57c486f9606276c07f85d701061dc41f7845f0da216ac0a284c9126623d4176829f05360bac4978aab00ee03c406f884b1a72389c37484a719e6290c02188910261175e0a289db0b563b541f886d1195a01dc0d780ff0ee21c740b6885b0e56019425e84a7183e02bc5b185cb160624bc49980f1155623d44e782ed05d6266c14f8a4312da28fc0218b8480ef01dc1ddc45f160501de581814513b61b440d780ff0ee216ac78980771daa19640b683f110b61cac03284c9183e24c449985cb119623d44e78c5311e638844cd8a43053a03844b68185040e08fa03bc5ab1e26276c07f83ef010601dc32183bb1e7a1c0449981391bc6370a03bc9db01fe020c1f786d10ee216ac32b884b1a721ca425386e900ee314c4798f3d053624c44978933179a2aac47a832319e60bac05c804311150eee04183ef0ee2190c79e8b1317c224c4499817d179a2b2c47a89cf1bf6078463982eb144a068c3d189b911d20b120d7c11718ca117c4ed8cf70072044409b810501ae16ac63681af1c56129c4258a6f126224bc4658bcd155637ec191832714860a7451f82031ce202e457386a70c0a09fa0d7cc650b5633dc0888137020a31b408b845f13b600e406b80ff0ee20fc42648931125e24cc4658bcd155627c447a89cf0bae37ec253899b14861cd4459896d10de1bd41038e5704fa21241dd81af1c5a020c1754c6586c616ac67b8111026e05cc02a8c6480bf017c2d14f23828a05b267cc14506c205ca4edc9db022a045c67b836119f131b6636870100bf017c6e149db8b560d844ed4f158c86349a789c54f0df216825e7c5ab027216842d18bcf001d34f63b18a42878f0f1c17e41398b5604e469e4f03882a0bf277cce8f14853bce74787149ddb0da463b4c498da604542d5884f09123b8462482670bce307a696c5ab109634b25f2cbe510a21be435f872e9dc31b44427872e9db3105c76646378c7a18fc20b81b31d99175e31b8a250bae177c1244e57840e19dc122416f828a0d740b74e13858a21bc39a4dcd9b9a26da64fc8570fe532060d081dc97c30fbc79e8acd959a078a5e4c87b136d)) (q (ReplayFast.packedGroup 6 0x345e2e181b71849343655789b699ff0f0c1334cf79eee0c1a670c3651db5064e2e486590325331e1bd821f0446218c7de4cb5836a06cc5938d9e995b0d6c63748dd89121362103cca9048a092410388dc992b307c2d68728861f09845d7830e807b07740f1803d0361324e0db81b503662eac5318b95199931b63d28b08876b22ac5628c4307ba0ed40ec446588ca0f8c2648d3b182d319656581e2957f1c140db8d4d06f6265455f4c539f06313c3964c5188f208540c681f704ba06cc5ff4c49969e0dea615c72d0526085c32b4c059e2e0d525fdc4191f392f96184833114520bda3cac45d06fa127410586f310fa263c4cc8aad161e3b9426141299f32338a093c127001604a23c9c7950e721e4a5e7c13d1c152f161f88e4e96ff212c5fd4b7b9e863c7a5b8c35f1e1516562d48ddc80b7016c2ca4a098b5a28225b2c5a718552d2e2358f7495db170c6c14ae781de3b5a53bc0ed1ae11ae63b786b888e30d8c2384a358ede2dc250ac5a918a126fe23089c285bf1d1416f499782a233fa4b9c5a91e2507ee23981fa80af219c02b413f8b5e04fa418c5af1e95096e2d88cac84ab095412d476b881e25ca347c5a9132d19f61ad8d0c8c0b16a450a44ff8b522f9223fc5af13cd10be5438cb4861f111c602416988ba2bb20b1c4e50ed614c208bc2131d962d6a067c30b06a5017602e84ff15ce045c4df816302d20c3c25e81030126181402f842f10ae033c1d084b509a90e8637384cb036a2d6a067c0cf043e088432983a108fe36421d0c8f114ce358c1d08e78885f2b9c27f8117146a181202ec117097a26fc0b4805d061610ba24ac49d14dd017602e8a76885f181408b830f137e2b9c27f842f02c6028425e81030cfa1254554868f146a017a347c1b5042620ac14780d507961a3c3298b10905706d41098b5a892b13fc08b89bf02c605a424a843706a519f63b8839f09161acc6c78b06885f05a40508771097a040c049806511e2299c26f837d05320e843cb89ad136e26d455688fb161e2b6c17683d710561acc2318a6f181e207c583842f0cfa17e472c482b897a040c12e8267042628d42be44ff89fe2d2c5738117137e05a4187860502c612f408180931062194c0f6816504420354347828e89ff2d2c5738117137e05a41878605014212f4081809302ca20ac27f4a95858216aa27fc8f114ce2c0c27f882510520e8454a85070b92359411085550d312d2e08b830b09792cee3588b0690632be44188b0895f31ea45844ae78b6226fa418c83111e12b3e42f825d04be2aa40de8f82956306346274a9b90ae2c4251ac0a10d5e3baa4dfc117097a040c4df49db840e09f24dfc35d19410c3e08b84bd012618144ca8411061d24e64258a0691d304d45ad430f861e0d7409b8353150e23a45be4117822e16c443748f194ce23a63a882bc90df0d746508b7f02e51a5e25382118d2e1e5a08bc211082e26541ea886f01ae045c089810f18f61ac40b28135036635343748b3f0e2612744c78b5b1196080411182410ca62dea437c1651da1201e2d78b4a850720ec40f4211842205941414791866e0d42141c66503fe05dc0fe821116ba0a0c2d88bc508c62bcc49888cb02de035c7b781168f1f0dd40e34211842219940fe81b318f63b4231bc6530b92064e0c981fe84230a0c10887910c6e06cc3c7800e8f230a0c02f86b104221e3c007818f0366188c3298a610e0605dc71a82011da2035c51a82408f1f040c7684211821e3b42059c249048602cc108428386ba0a0a3a4c2171d991a2e0ff81fd0316093c0d981b7036a003c2e4837b0d160c3c06a471d83fe062c70e8f2b100e3252141c11302d604dc089816b0c0a06240ff8a610c461994333828309221dc402f86af160d0a0e0c48f1d050518de53081fd0cbe067a302c41914ae0d9c302816b1afa04da302c41906ce350a2d5cdcf06a114663c38e4285b334ac50386c10cad0a8642687f515360f2c3e6873b0e6e1e4203bc9e30eee1e42030cc090382213402f8b5d0de6051462382a10d6203d4678898f149e15a42a385a50b421d7403085af00ee147420a860f1a050a860a2836306a904565d58a6313c50446358845f05b104166d18dfb09d903fe232817b049103c660c84ec80f72b1413685c116a615247324077810e020c3b886b101ea2c4c38789e5131e266427288cb10f632a4639813a80bf01ec37480ff00ee017c0788087035e276a03dc07b022204dc2d58cc681e301dc02f89db046603fa06fc7711661017e03d8111026e01dc4ed80ff0b56037c078805f01060a8202fc0f100f6045c08a80df08be01dc0888137020a33dc07f85ab097a06cc02f86e90e061c547d58ecd13320f5449c40f180f6045c08a80df08be01dc0888137020a33dc06b80ff0c4618f431f84bd0366387c0fb81fd1aca05dc0c983d5041613245ad89310402232c11f40df80f6044409b8115020a33dc03b80ff0b56017c38180df0c7e12f431b40df80ee16ac03d8cf7020a0454088813700be1ba44ed81af01fd01ee07f807713b616ac03d80f102862cec28c863f0542037a28cc09316950a863b883ef1f8614641508715133221ec47d8b0f03c607841758f3d0712181c0238b648a330fbc37485a30a0a14bc4a9887b11f62c3c0f181e105d63cf41c48605084621b211dc60510d903c607f89db00ee) (q (ReplayFast.packedGroup 6 0x1fa41634101838219940f286b30c4602d4080866688e7070433281e50d66188c05a86670c9a0406075897502020194239464d80561804257c6e71f15079605a81c10056180447481e50c4612d4326872714a61abc52d8653042e1ed40da81e906f62c9c61c825d14aa136409287ef095d1ed610b87b494b71db43cb89ad136a2ab456d88530e1a13643778cc294a712d40f289bb051206d45934727838212d40f286630cce1944429870318751c8605c83228577008415d464d83ca12d465a82890c4605445ad82951c2a085c37486510bd71db468742f390c6298215dc0e7064d0a265e38c3d0cb1093632c864d042e1c820f2c4b50056180426988e9016a09340db81b5036632d40f2837b164e39ec52987270016084c5d78a5504ba17ac14480c71b920bcc15d87371ca91c9e47480b5004a003c66680290e4d2956109825d01860a4a529c5c9042e30e412e8c2101860092126c02b0c02134c42f818d1aca217c14a829100ae013c126824f19991bfe0db81b30dfd26ee5e386590c9a30f410b81e90e4123a601586010fcf12d47c643998732085c5ad47278bd637222f4c1b3050a39f227dc8cb149e2ab4124856d1a4a20841c88e6689a707fc0fe818b04ab06d41bd41358b8e3222080c6230cca199c0408a0c816b12d409a805d03820404235802b0c02050c1b184d509320e741cd80b504aa33743cb8301135a2f3419180f500bd09563b88a5713750406015860104aa306c0c5848109a62e3425e8101177d134e0d98285172a097212ac1350056180412a84d3036e06d40d9837b172a062c12e8217042612f431b44d3826a00ac30084d314c213ec76c42558056180412a413586c604d212ac255164d04d60158601038212d409a885309b904d625a802b0c0204d41b184dd09aa17a424d86e70e4e06d40fe45e9838212d41b185e90056180426e84d5026a12641ce81ff0e4e3bba09ac36302691bfe7c18ccc826b16c40498135097a2af40638cdc89a7024c26984bc8dcb296c39945e98056180426a8e7b04ab095437281b519a223a227dc189042e23a2269c21311d112be0178dc88237332c0a6811b19990e6642f81fd184606340c5800f0b920dec75b8bf486d704ac1008f4702b90a2e42f81fd02ee0194124822598b60582111c21703161b24130421f836e3d5a012c025024907be0c58b8d03fe06dc14286530ca23a34130419190c607b4110828e830b062c27d402b895e0a2c0a8802b109e0dac3808399052900ae62e835b18ba0614269828b14a6054437f84af08420ddc075846b0e023ae46b48295028e088c7de82250322009401589a5135a2f345278aad064634a43f88fb5148228547bf418582a20a2c257818514aa1f9a0c2c151051612bc52a828b0e0212bc26c841314a6054437f828b052a0a4c0f781b703d6079c100821f04461a6c5208ba5044a1724076812708d600442e585e9006e0a641938909179a241c46889ad13d6091c410879f030a03847c34cd590a2137262ec28b02a212bc75c844306a52f564e788710fbe1f940408de494ab10ec75c4a5385161c042578151052610ec529836319b5294e257815105260a2c1118377043e12f47de84431287134c53241ef89b207bc39646ff851612bc1bc8b27042a165c2908293036e3e0c390826303ce07a402b4597989e1bfc0c6872088e304d4007821f052510e614d831c871f1f943f1838f0f7a21145628d010e190a2e257843905160d8c23884d509b6214c20b443988720a2c0a1836319b913ee12e886714c111ce0e0835f08d61acc199871717aa26ea145c28b082611ca0cfc1ff0a8a29c4278819e88e712bc0a8835f09aa10e466e428b895e345c23984fb051605441498d65038225d403280810b4e1646278865d0a8913ee65a829116b61c146b285970b2205346658cd309f622265dd858a88e7345c2578473088920366d988208d23293c556856d10321e6c27646898826214c26c447386f21a245938d17095e0a2c0e084730e0a1a441308a97187205445ad81b31112105c26a81f906be031c224880d0e763952444c28b0dd207042578d1702a22d6c0d9868906f22c9c38284730d2230e42e485cb04c21abc07788890ede1e5c55289ad0c7a2f34527856d14a60b544a1830106ad294e39d880d08920c044a1c32114960a74276893b12791a460c681890b92049434880c708911a260e0828b01de345c2578689071a244e3748444871b11ac358871314aa263c4c988cb179a2ab457f8249064e0e340c046898516345c25786891113104c1af885318b9204658e899312251a2623586b101de1a243c58327053a204444b8b1d11962ab44c982491a522224510481188d603bc193829f053a0c8c358816102ba01a4040812b01720a4c19f86e9128636d452a84ed14a51a263588909120e22744688adb13d63c341248a211a5220841c8888888e7098c12e868910223352145c4af08e60d6c26d84d5082e214c239835b051532d60db8cd3196934b62a2858f0a81345e69c835b042a345c35981c09a2f08540758201043e088c69683770322104c20b876f038211ac7678244832319440528d2b1a2e07f42e48191044934e6257843b09aa105c26d8853051534b610a843b095e34b426a8413082e1dcc31e8b070d660a2a696c35f042a02041ad8975038134ae052865103fd) (ReplayFast.packedGroup 6 0x62c2408409020200ac6788b9f0d36188c7228baf03f104a6429818b025208a4695826104ba2eac36e81f90c26183430785b9030a168a094c829175d00b6080802b0b8e04a4379802d093a302425884090902062c5758623026a2e7c4cc87d10e222e9442986c9175e2fdc130402d805604040948671005a18047c687d119e22e7c5e085cd0c7a1704488896b130a06bc42986bd03e303bc21241af9f1a136462c84890ede06bc3cb8a99136e253c0af822702b900b601581010de604a423a821d005a214c5d287d119e221f434d826304c21a2426c8ce7177607c40f982558a22169c2a141af8ede06bc3cb8633136e25ac039894f199100b610e86710d92202c13182610892031c0168309024a1f446788b9f178217344888b28844f01a472e41af8ede1e5c6878b07136e1bc4355894f0b8225ac664807300d22a6469f833e825304a420b86710b8e040401586f3035e1abc43e898f1332293c4a782271f1a03bc6188bb5077215a40398c10844f040401586f3035e21f44c98aff082e12c46048b2703162bac33382270fde29d45d983b8844f29d462c41af8056040437984170912213426c81af18b104a620b85c700561b1c0948489109a13642588c0903161ea41878114825300ac0808129082e171c3798227035f12c4604818b035e2baa113c02b02021bcc09484170b8a06bc11384d9090230d458441af8c4606bc3334227882e171c015822706ea062c5754227882e04a4363822709a20954131826704361a543498189001e38740fe8055009f013c2d2425580ae2eec06b8255136e253c0b080811315095636387970ee2153c2d3859f0b4214443498bf0844f105c2e28e7b044e0f3c6c642279cf60de41138f8c819b0d54066834e844f1ec41a7412980561b1c20b83b901ae39141af8c59181239ec5a781290442064e04c8b6e82532d3c3f48b5103da0bf2080c193005604041dc813d01ae316411387231c8a30245b88128844f00ac08083b9027a3164427835f19c6035c209822100ca218c09484b1181232dc57686d301de19ba094c02b02020ee409e8c5906be064c06b84131cf63e345a780ef134a26bc592812884430d7c20989ff18123c2473d4193805604041dc813d15d20b92080c02b0202064c428876f0cc616b41108f3500ca023c052814b044e0f4c1fe871b1f06091e28685a2844f16b43698bbb0aa63abc278858a844304040158193109e214409e876f0cc60f4c3cb806500e601a44d689b7135626bc4658bcd155a253c4f889cf02ba04b454c8007147e25fc47582210f063d6c286851108d6305c70883271a4a2f3c778817705ba2f5437b87bd10260922110c859127a28fc52786bb09f615b47bd83df0f7e1f7c2ed88150d21064e0158101174a064c09e82211416089c3cb83d305a626b44658a4f1a09089e3b78a088443040441a4193989a040604087710202064c5d281e581de0f4a0c9c02b0202079409587710326020410789a507a60d6c4db80d711f63e3c391822107aa133430082eb058221da110c19300563e3c3618f8d181212b40c58acf03fe02ac114410180560794096812f0ee2064c0408f91197e13fc42783d30f2e039c4d689b7135e216451f8aad11f62c944e7893d1c4204041ef891508aa200440d8747150904064cd82eb05da38247b1829f02010796371889d136a07944d28cbe83cb064401586e301de3e145d24193805604f40c8c0811d760582080c4ef0a5902d64ad854c80570e84080802b0c0212d4113818f00ca029405a830b02920d6c1a9418f83fa2b1c0c781b502920dec0c982210df60a4a05ac227016a0e840c887970ede214450440b5816a07940758d0c844f12d40e083a1016a064408081e500561804040877104aa0dec257846b01d61e5c4d689b711962f34556894f064e0c8c0ad8299060204ac24c82930402091c66e839d09a207fc39680ab0d1a089a123c2c71042091c3cc8b9c89330e8438042558322040405a802b0c0206d412a80ab03f90e860f280b5093203ac1d0425580561804080818f03ca0dd425981b51846309400785c5009e35aa0c7c1fd031e095224cc1c103ca02d424c89750741126605a819100d201cc0328101005618040fe81b506f6063c05781ff02ee07940e086b309320924467864d95fe236224cc1e5038211ac1d0c02b0c02054425a835b09aa0d4c373830b036a0e82163c69b0d763e520c8c10103ca02d40e0802b0c0212d41af84dd09aa112c0c880eb09320e740ff806510c62ba44ba8149134a26b45e68323060233720c8c35f096a0404015860119c206d45a782c703f904060e081010c4607940c8876f0c9a0ccc331464d820206443b781c1016a188c0f2808106661934393c0eb07a519360a88bc70056180425a835b052a13540da86e688e7180c4b543a1896a00ac300835b09aa2e940f2829516d60e820c8c02b0c0212d41af819119c22d3c63882c790c60524185834c83230404163876d096a00ac300835f09aa070431181e509321e5c4da8adb14422f1c32c8b9303da218c0c880cb05210b1e25a802b0c020d7c26a844b0382040405a862303ca198c57486b314423bdc4c780eb12ea204424c88cb155a34940ae824504920df401d80b7002609c2010c075004214c2080c4b5038219940f286b30c461c5c4c98aff0cce29d408084730dc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb760a587ad06f6302416e414782961264161873d0d5e1eb455a837b0de6051a259c63f0c82188c3fc85b51d621f3430d814b05861abc55a86f3096a0a5224cc14b0aae1692115c6230c8218fc1af82ff05fa0b2c5a7822b0ff21f342e1861b0a8615043ab80350a06169a115c22b07461d5401a837b18121cf41898d2d06a511be3a684498f721cf42f785a712e215442888888888319047cd44399e52332a212c06b1c49105e25283e71c0209b21b9c3b9061e00ac209805f01ea1aec2358373082e26b44658bcd149e2ab454f8ca91ce20c8c69287f10ad60c1c082894112010dce1dc841300be03d41b986f307190dce1b1830f10a20dca20bcf71061d104e1b1813e8813290c1fec6350c5225b21efc85118990f260bc8b52861f028c18743b986d208721d0c77b14cd0dce23f85af028a05cc28d80970116032406383a106e616aa1d0c4b1069a0f0426e43739ea2167a10ec47f0b5e03ce63c810f0a3604dc0b940f18ad2158c07980f083772144739409387d232ea043c9cf1a4d00b63408a1e8057024c015802d16ba021c52b8cf90b5e16c43b6885304b23162043c02b005a2d743b781bb1dda2a8404341bb805600b45ae876f0f2e26b44da8bcd149e2ab456d81bb010f00b402f8093005616bc2d880870de63b8a0ddc02d028a0d8c02f80931942328c06b8b4b08d61aec40087ff06461fc42b441358c661aa4386409386e6024c015802d1dbe0d8c0dd8135043a213c379802b005a021c6874373805a04d452b830f8b5e33e210ec02d14ae0d8c0158b5d0d722d3c7cf837a826b00ac01683630126087426a8c09096204d40508ee90b5e05ca098c27d0502080c0984135805a3b7c427802b010e024c1b1821d09aa30245ae876f03761bcc09a8b3b00bd04d6016802b010e2d74552818b1c8a09845d78229026a07e210ec02b005a3b7c5ae876f109e1bcc10e8488837711dc25684d4812700b430081bb012612f41b184ad026e0b761888352837706ec209802b005a2d743b782590b62330212cc6f3043b0b9402f41bb882600ac0168b5d043a1b545d586f30ede2a9431182dd172a09640dd81f685bb00ac10e86d5005a2d74209876f0de62a94043836308fd0876015830f043a0b7445a802d0c0210fc4a1430f805a3b7a16ec60108ee00ac0168b5d061e133422082dc861f00b418788251dbd0c3e016860108ee098c06b8de70842104c1ea802b16ba0b74224884f06021dbc3cb89ad135e2f344e7832114960c8c14d846f125625a41b987bf0fc61f7c31987a2843b180423b8421082600ac0168b5d0ce2202c10e82631bce035c16e884f099a1dbc37984490f2e0c044d689ab179a27c41908323053611bc495892906e6276425587bf100a2122172c6b116010b764f1874d0f91061609e818485a706f452142c793262bfc09e8999129e05740b0808100ca04ac2d380f70b3e143c0f88340853b219c29e4237979a232c124832702ee0a641d342218a1e150a080cc0909ad023e0ae816100e62a62016c02b020200b409e83b9011e1dbc110815d02c204bc0968073067e08dc68086f10c4e343a11bc02b005a04f408083b9044205740b080731532023c3b78aa104632f0438987170dda36da110c02b005a04f41dc808f0ede33aa047c08f109a2e9420b802b020200b409e83b903e226dc4da894f15b605846788b9f00ca0204358862303fe169c1e441f18de604f476186c51276290c50e88fd127a07c409681bd00e60a740b08dfd112e225458e8bcd1556264c67886b10d421ab44b586250bfe13ac0118231047a09f418e84a9060d07c676186c511fa2874379813d02ba225c44a8b1d179a2aac4c98cf1173e1a84356896b0bfe0a0413d84a90956080c11b8307087209b20dec12f025a28fa047c02b005a04f41dc808f030b26644c9894f15fe05740b08ec3025e04b4039888a81972bfc7b8408f820200b43598cf1005500b6016808f0ca6105c065835f0442218c0c28e7b169e03320c2c02b0202023c20b80cb18b21bcc1dc80d7005a194c24e8c0909960612065c1bd01ae00b40478653082e040401580cb093a30243798481030b062c0c2885f04ba26640d082010ae1032e0de808f082e00b401581011f1a07c406d80e7019617242fb8227844e1aac6ad869f12da0cfc4b58f8700d22ddc66442278de63dca065c1bd011e105c7c680ef01ae00b4329802b0b86063436c885f15d631fc12f83cd116a032c1ab41bd80560404016808f0ca6105c37981bd163a22744c989b519e22e7c0c28ec30d3617346048a1d03e2259443e879712d61dc42fb85a70b9206344b88d2b0212089a0f8c489109a13620dec02b03e200b40478653082e05840ae806517de02040958eab1e5607fc2e4818b0a1a06f430c8c09164e136410782c38b4e21aa0f8c02d011e194c20b8f8d1812062c0c2889f03fd04a634d8b06811f0404015802d025207c43e88b9f0c7a188c678869b011e169c1138255858606ba113c5a70a1a14442e48e4d09e202940f9c5530b1507c63e88b9f0c7a07c20d7c5a7198a003c0a7887e811f1f445cf863d0c46035c2128bbb011e0952094c129005604047c684130ede1e5c4db89b5129e2b6c6788b9f0d3617347c780d717fe047c0ae80391e1a1b5c096833e825300ac080802d181212b42048481030a1f440948ba4830b) (ReplayFast.packedGroup 6 0x3b40b08b1d13261ac467881c0832b19040278415020a01f401980ed02c222744da8b1d1326225c52786b1181e3b0c0cd4105820a00cc320804f1402108420a863f0c6a18a41dc805f0d6203d467886f3131e26644c98259179a1c4457f8765182e3e1c50e826d12da069425589da820b190402784150c7e0ee402f8105038100ce31f8413009e06542668641109a0ffc5938a01081610541ea863f0c4601f41108215006630bc130826302ee17c406b816111322b2c0ec81a116b6219c69640338c82013c5008195109a088410a841500fa13341ff8b270d3600cc167825c8067190402784cd07fe102c31f86230bda06740138033001215142a0858f11710656320804f07fe2c9c500840b082a0f540e48c1b042a089c03e81950d36083c197825d02ee067400488b90256057c44c8b1d1596264c0ec81a1162e1482197c1950d3619040278415044e01f420581c91836280410a82cf81ae058458e899312261c4a107c1950c82013c20a82270db21b6c1078708832b19040278415044e01f420581c91836280410a83ff164e0f54617826104c605dc0ca80d702c2226456581d903420b3a113c641188d072631f84130de6190402784150c7e188c1108227065e1e142d3877f0e7a143c0e48542865f1904027841500fa13ba132c69b156a1b72113c641009e102c604841500fa0ffc5938a0107aa089a110c641009e102c604841500fa0ffc5938a0107aa0884113c35b00b10886320804f082a01f4314822102c22c7444e8993136a25941c6422181b6039c11341478b4e2eec288814f0b3e15d429d4059861221d41a98059058204ac5ff815f14ce0cbc44c41018de613aa030c6b101da2d7a027c1470c7e1904311804f020208844268bbd1d6a306c46e8d311aca0182110c04f0202051c31f8641020a017c03e89750442035c20f826488df017c286850f0a2214d466985c90e7a029c3a68449804e17d220fc5a71aca13c436c89710b26162a132c101009e051c082863f0b4e099434f86eb02a21ffc25a87130b420a4c4c7854704021a1a132c101009e051c082805f00fa25d431f85a70c820ff47c389b7129e057c09584b50b42099414a82930aa22c9c69a83cd06ad0886080804f028e041402f807d02c222744da82210d3e0e361fe8f868443051c0278101020a017c03e8161113a26d458e8993112e2ab45e689750c7e18d432087130dd20884225815104cb169c02f85a10b4603dc28685111c1a029c669802704cd041631f86350c521904357820f0826050c2d7846b01ea0e343748105135a16842a3856912c6257c48589eb04431e2c0c0410581ea232c5e68a4f048a15b433f8d570209083e357807d01de30c455a83d3112e1d94527819b8ad2042633d84088203066c080804f028e18fc320862306e6083c110807d12ea169c08487f904ca14342a1853b1ba213642798b990e7909962d38cd308de14445dd805b0e9a1cf42248551073e0e943d785a117860992084c5a7083e334c3e6837907960f3c23785111776016c26887390e9e042418b835689a31cf43bd835688df169c4b885430b92374426c8c0c883f169c30b861b0a86374426c85a28337040402781470c7e19043118b1116120dcc03e89750996169c0cd83750f5a08843e6873d0c2e186c5dc42218c7e01f426585a70c461344110419b8b4e107c0cd87b90b8625c428787cc83371cdc3a9819b0f99107e3e287c719a611ba080c04f0c7e1904311884d177a3ad46368b111812107c32086f3028e01f408085c90f861cf43bf84ef81de2ad41e9869d0eca1022080c07d0c6a18a433883fd12d63b1c664404f8c7e0ee431186410202051c31f86350c5201f4027849909de1f9c265c6f30d5e132c43e44ef8d5e03b40b083d3112e2c743b28aad13262a3c40c881f181e11a474789c489d7061460744d18c7e188c0e4c73b1ba2169c2878f290a7613640538c0d0b46014c0e4404f828e37443118641020218fc02784d10682143c26c85a716ca167a26cc9f30b4e14ea080c35b109a2ef4243810089a301f41ad86af0f1a0c3425986f319e2132e7b38ac11332264c096894f15fe3c3446c44b382a23372027c14700fa0d6c32086230e721cdc3a8874d0f121fe458484af009e0f2c1aa8ccf02563e140af404f828e188c32087f91ba21f342e386170c36156402786e7014e383401381fb074e0dea257c0531c09066e30d853a828f051c1b2819b05fe110417e44998b4e271a220c2b1055e0ab460488a9069632ca0cdc14706ca19040cd884d090e137a0cdc63f028e24341b2830b029633740a3863f0c820ee4486809d04560d940a588a905ee2d3c3738e2f01da0b2c35980af0c6a18a4678898f095e293c5568c090ad2066c3cc88190ffe2bba115c107090a0d94185814b1152299a0a3c63f0c82188c220835f061e08ac032890d012225d40a38ba905ee1fe414c85b5093212cc2d386af156a1ba437989dc8967052c63583508933052c03285370a1a143c29a87cd0932132c1e58897069a2f3464d41478c7e08ac486864108820c3c032897501220b2c5a784b30f32051c29b850d0a6a126444b8b1d155a264c08486af10fa0b7641d88188213042416e44cb81ae03bc16e449982c230c406b82dd8aa6334c2c54147969e0b2c187835f0296051c37482dd0e7a155c2cf8c870b4d)) (q (ReplayFast.packedGroup 6 0xaf43b283c906560ed21e4c6af093a3be459f43b586a60d5418682d5079e0f0439e874d0ff10e3608086af004e18fc29b858f006603c431186410c6a18a41ac82831b56248c24e879510ae1bcc6788b3f133226341ec8b0f13e238c462f428386ee0ab45ee402781e2009c141835885af143c28c42838c4618a431a863f020203c4045819d004e00cc15e807d07de143c28c832b0d5e0a0c228845d05ae004478680e9014e257444b42d78d5e1d942f083a914860b544b682d702a20d5c24e8e8f167d0b5e0de86ed15810af63cb8109811601f401983ef136e04244a788fb02be010c17541d581e21462013c63f0a1e03c40138518806b2ffc0648da100c1009e31f850f0c4600d42a2802703aa243401980f10c82040431a86290d5e0af437487131332263458789f105ae1314263845108ba0f6448a8ac512da272c3ff87c085af127406742bd82021abc31f850f0c4600d42a2802703aa027448680650a1a00cc04580f10c8218d42d088bf01921554069873d0b920ac43d58a6708960af42648abb126224d40768aad15fe2aa40c0879516cd0af601986410c460f5442b8b0883ab18fc0a5890c804f0194019808b033a03c4311864102020fbc0538dd11c1a009c01482bd0742146439e86af05061d3423182d7071a07542d086e913462cfa1c6c2d5095e0f043fc41d580660fbc045812b02be2b0458e893503a90b5e2ac8e931e590af6019808b01e204042258dcb050603b4248428382021abc0198f3d126224dc5568adb05061c4a01ac63f0a1e14343208623076a1d3c1c6803505ae0af450283751f490e3631f850f0e9e1cf428680330116067407881010c6a18a43bd85190d5e0e34007814b1ba90e36270803109ee299c2e4844b0ce2372c79e80dd12622bbc1c643b58c7e14d4287850d01e200cc32086230e9e14641da82ff081e100c42b87cd0fe617bc3dc43b58c7e143c3a780f10a3214d428681010c82188c15682af0a0617bc1da83790f9a00cc3208623193d0ed6514837b05fa0f3c3fc438d949e158a0cec63f01e219040ce82cf812209661ac814f05920bf4514822786120d420cec039033a022c080807d02123b0c11389990e261a7420442279d86253c0b08f0d01ba222a0cec1010c7e022c01c81091d8618d4314870b044e24c449a8a4f163a0674786888a844f00cc1f781d5908e131a0cecec30006037450e893b12d624f433d8e188213022c03e81010c6a18a44db89b5129e2b6c0af81611e1a02c4137800712d6223434e87130dda04ca045c6230c7e16bc045863f01e231ec2d7816f0c7e025c09b851b033a00cc07886230c8204242d7835d061607542258f3d126e2b6c38986e906a60d442d1875d1ba50756185835d026e31ec5be88f105ae0dd41ca835105aa1d6c3fc419d8c7e03c42d781010d62067404b813706ba3d220cec0f10c7e31ec2d7816e821331ec11340f18c4618fc01981010c6a18a407880d7021216bc0ce8b9508be1ac4088814303aa24c44c78f3d0e2611bc3748031136216820eac8cb179a293c1228cab064e15b42b4874b09da1a0c6ab419d8c7e04242d786230117022c5f1410983aa040407880d70c6a18a461881e502120f22078c259020200cc31f86350c52188c1c684e1021216bc23783ef059e25044b68e8f0d3a1c4c59f898f1332264c25088cb149e21ec47d8b0f15fe03c460c8f3d0f2e15740ce8459076a32e2237c0a30a89102e1ec8da4821318d43148c3101de079408487430d3a287a1c6c10104b218d4314838d186203bc0f283c9912e04245e68a4f0d3a159c1fe8911148625543a28f38871b0e3431f82278146089a1c6c101006618d431483ef059e25b4747869d0e262cfc4cc8993094212945878aff09921e5c22c85e0859f3e1c4db8b0f0992131c2268459094a245212cc1d50c7e16bc0328f22844f16bc07c41d583ae040401986350c5203bc03e806700e2089c226845904b20b3c0ae81d5065f258c5278b0f131e131c170c8470e2507560ea856d0ad2264c05d8aff067e0b82167c10102132c744c98713113a26d444b8a4f0f2e15b42b487430211096631f810101de00cc31a86290d3a0ff42e08afd11ca245419f893d04b2057458e89351b49096605d80b904b2258c527890b135a0c843cb8745055109662b38c570e961d0c7698320844f03bc2648931126a24dc5e68a4f163a2b6c0ae81d50d3a1704390833e83ab1c4c2b481c9817619ec51d4101806618fc31486410c46017c2d381010392144410782270442117c07581d500ca019c03881d303ae29c4264800f126202bc465833f1a5d089e31f81c90a22040402f85a70c46035c5dd81d500ca089a0eac03308be18a46cc816115720f941ec81d5112e232c124823f1a0210b456242278b0e1512110c50f0a1a14442d38cd30b1613cc27884f50e7a17240078777043632742cc8698841f017c07b854f0aa61544032890d07de366423741c98c7e169c311853b0ae6169c0ca419b8b4e14ec7948971199635942b9859c820318fc3118101068215cc2d3850f032b150c2cf814b09b1040631f85a70c463d6c29d404f8aea30a2019c195033619040278415020a00cc0808a0106120d6c259419583360654581419b8c82013c20a81051a6200ca0cac641009e1054082807d006606540cd419d928225b41e484ec8337) (q (ReplayFast.packedGroup 6 0x199c2d3805f0aee160c27e85450a761e143c480650a1a07cc11044fd8b0615dc2d3805f09fa151429d873d0682019428682210efe07ce4ba8a4080b7016c33385a70e7213cc0f98cd880b706bc333805a835f169c04d80a5035e154c29a858a80b7169c07b85430a8a29c4286805b15bd18d6013816102be076c06d8041026518a63b882cb0ebd06565b285a70b8e28440ca404f8b4e013c2cf461989160e82300c2ef06a117463b18b068b7f1324124838317d510b6747883f0ba22072121c84d1b59036635980d916450896523871681e302dc0ae40d98d6616fc112802b08c61c5c4c789991326232c5878aff0492090c09e80d9098a132421683ab0c020f9c2778a790e6a1a1407846018056118c121842d0756180453d8617958a235a300c463049203ac09e812b06fa0f8c6d545bf8d662b2c7b042258d66076c11282750c0228c4387422583b601040f183af0d66089407280d9147e21840038f7b11862884457898f0362232c55685bf04862bc4059422583b6078c1d786b3044a01041208249016e115c2348f7b14f222cc2df81b08c0304f413582408bbb310c2ee8b3c8bf301f409e81568beb115c10282448be3198442886d30b661cca1c3c4bf094a1284176838704d917b64cc8b0f11f621ec3b883ef1f86020c0f18f3d05d60e2421187ec88e70f4c3cb8b071a1e036c4db89af0d56253c5928b610a5e3ec423945e188c61aec5448a6e8bb710c405e8a788abb09741338217045a1b7a238c6530cbe38543818c2103d217a21f6c359191635fa0d6cd7d001d002e0d6800b0d5e2a2c772400b87da0f8c1f2800b14ae11c229bc1371a8914a61b08a6488e316c467c400b87da0f9c1f28665035a0f8c1c0838506fe0df41ea8471094e13144988bcd155a208434d800b01de0c9a005c3591916362c5ff800b061616ac5a7837b1552086610c826288e30dfc1c186bb0ab906b6294870106fa0fb41f281ad07ce14a433283d507c6295c0fe81b506f601740ff859907020dfc2388327120e27ac29b447181ae03d437f8189086e11c20d6c3ed07aa0f941f183e70a5219941be81ad01da176c2c741ad87da14a41f2837d035a225c55685378a6e3b922edc5290e0106b61f683e507c60f9c294838506fe0df40d64599811a06cc0fe458f9a9e14960a6858e835b14dc4108525035914de35d85208a4b20844f5895f0ada1d0c4b389a70eea14940b0452987da0f8c1f383e507020e141bf837d07aa1abc41089ef13d627b44a7890b161e257c57f8adb0a5214dc3cb84c50e2e16640ae81610ada15a405d85270076005c44045998c46127407683591aaa36ac2c7c1491b1514a602e832701ae14a22b5c2af001d14de35780ef101a0c9a1f6c02b07d20fb41be83d50a6e2144604835f09b91576076824911a227b4772453780560fb41f48537004e1c5c5198ee48ab303bc2abc32718aa057229bc6af0d76214462c452182a21c046a744ef9f66022c275c4c5099212841f38ac489b318e475f44d184162462259cd9d08a2117472844af87ae131a237c6af08c203bc0ae803b0836258c4cc8f4f0ad221f464285cf002e17e40e4441b8076242c5878327064613242628381002a02e46cd4409825605740a2440382ba058403881bc80f301e477e43fd8b7a2a043d143c986f628a478443b58816391c0d5432b81d23c3a194c2c901220bf216ec40f15e90b461f283d91589075e0d48daa833b2d3c554410187b235e206ac0d5001d022e228845d1589009e08080270d5e00cc32086350c52022c5218a8f143a25b474789bd10fa263c5568bd9103211743d0408b8202009c35780330c6a18a4045803112da3a3c3ff887d01e3263c4c98aad15fe20643a0879681171abc4988935126e2ab457f8adb0f2e21f43a082dc8063102c0d584511e21009e31186410c7e03c40ce808b06b2009c0eb847b06120b44007890d055e15040188a6685a30d6400585ab05070b2c28c41d786b228a4641837b169e0bf40eac90d013a0c2c2d541098f0204220d5c40b098a3614264410986b2112c7bc8bff0f0e1cf41658be514ce0d441578c8c811718a431a808b12d60ff471981091d862872045c64103aa040434e8671004e00cc045819d01e21bac3898999161e102c0eb806115821244095828307de3cf459f849d094206ac3af835506ae1f0c3e2830b06520c242e483b50cd2003a0d5c03302021a7404586eb0c4619040ea81d7158204ac14183ef167e12843898999161e3cf420581ab01e20b443ad83b50ff10a0e019819d01e218fc1ac82cb06aa0d4424e830b167e0cac00741d78066022c078806503ae01f459f8359093a129c141815118090f063828baa876b01f420d806106fa0e365828b4686570f541f78359121a35f20d5c0f10a3219c432087a70b921ea4080869d004e00cc04580f10c461f0c0d586eb06562c44413875f05960b441f7807d06f62cfc0308309093a129c720432b87aa2cfc24e84a702a21d7c49182d1083506ae32087a70e761ea43d281010d3a00cc0788623104606ac1ea86710dd6203c59f8a6b094e0b560a88daa804f03c431f850f004e146215ec30b1b11009e0ce8033071a0fbc013858f0c7e143c3118641020218d415e876507920cac1ab82d5079e0f0454d432b8c461904078819d0c7e143c013858f071a00cc31a810107de) (ReplayFast.packedGroup 6 0xe3c1dbc6d1142a1c042d48582871f006c31e8081008a0fc43b8838f126624d449b88f5164a2c7456d82ed05d614bc371816100431c54010860301623d8a1c7c01b0c7a112c040804516c60e3c25780d7108e37f21c7c77107e2020431e8b630436108c53a89b7135e26d447d89cf15b60e3c176421b87660edc1758e870fc508460a18ed1022e12f209cc05f008a006c1f880810bea084427e844b08c2118c228845d0b12047c58288a10436190c09c8c431a12254c4a7887b161e1b8c0f082731a31086e369826704c606340c486d30b52307c3958659043638f44b945f5808a006c27e80450036112c2308463023e1624369826702ee17cc09cc08107e2190c09c8f708be7099c666818d031605342f6cc4f1a9d16263b8863d1ee22c1c4d78817139e2892257c151132e099c34d8cd315c20b1624e8d688037017c00d809f936e29d200dc01b013e0b14022401b8036027c251c081008a1dc44bd82e9929e2c3c13b8b0308b21134664826c84ef128c257401b813e02043b8801b027a0f4a00dc0450ee209dc5f38045013e020410882770ee2114422e826d0f2e26dc4a788fb0dc6058473a801b153109de022809f04ee29d44db82c5961e2d5213bc2770da61994022844b08c2047c133818d1f2d09de022809f058a29d410889b7136a253c5878adb0dc63db42628277093e1c546df8712858b0b14108c77109460f5c10842c588ba1144040877104da23b453a89b7129e23ec3718161025e2a6400d82c505d1027e02f8045013e16242f6808307de366458145ed8ee2118c5f345898b121b7404f85e5109616a469b45e5808a0fbc01385771f86211c38a4589813e01143b88be7013e01142258461023e16243698263042e195c163458988ba114404183ef0ee2009c3cb89b710f623ec3f682ea8aef009c2f6409f80be15dc04087710e4e027c25cc6dd02a2265c2be8a6308fa10140da84b9073320ac70a83988afb099c1308bbb042e08540d986531cbd15de581809f813e017a2adcc211a9e104475540e5817202c4191409f813e199407286d3058f16a442d40e5813e19942d4870110b6054452086bf036e37146a68640813f011442b80810ee203941d282c701b228844cc894f161e058404f882e858f047c4cb82c7088e097c1b1c2170ca5039602287710c4a18c407284610f2e26b46cb89b6858f111c1b140e58c4a0114163869b01ca111e0a886d9132e334c6b285070822353a163c6250c4601141638363823e265c12f8d130306099c10a800f155226540da8c22858f1acc072404580be0b1c015804506c615f4581884f0da216a42c485770912111c347872f0c1a179415f44478056278c60984470ab63e822edc4ad096232bc60945898b8e171437c82bf0e5115f602281c086c713fc163c045038200ac0198ebd14e9032e07381bc808b017c015836307ea190c065804501061dc42bb82c71ee23e844db89af01ce253c43d88fb139e33240f180931c12229c0c34577827a3e82163c02b07ea190c04187710da6047c242826702ee078c45d8b1d12a205843718b61058e3422065c02b06c60fd432184b5008a020c06588bb03c2068464c436389fe0116015803306c6011402f83f501061dc419983a506762354239854b936e3dc2239c94f10f63c9a19dc9991326253c4a8815f02c22d8429882c7825a3602022c05f00560d8c019877101060e945cf86f31332264c163833b1642253c4a88045025a05846c0853087ff12d40158f8d14020ffc146c215051a21da1b1c02b01061dc41b1802b0066214c02f84b506660e946564363805600cc041877102a2017c1d2835b06c633721d2c4730d3e2c1a1b1c02b00660c2450083330fcd05d62c4841510a2290432586cb0da208dc1d18b0880530d8c0144137874a017a014c17102ea00a409b43a387461d543dc4517827a118c2f98af2874b1b4c09e86d108c61b2c520869b0aee307c57989350a2e166c58e83a4846f29042fb86cb0da21b4c34d857d0aee070c231805f046e04f460f8af3126224d42ed8517827a17dc498893511962f345568b1d0bea2a7c12282491042080c5a2854b00260d040ab85171f2517ce49889350bb7232c58e865b0c71160e0a885a08a03118c1f9882f12622ab4410879b07d508de3658c4f03861b4c02f86d10aee15f435f8a410d36118c0a8859d0a2e187411b834081cb118c3b880810f2e0f4c4d689b701ca232c5568b0f103e20846948f3d1b3a20045a28a7d016513f64e180cb1269070e0e1805e892f214438441c38aee15f436586bf0da21b4c520869b03860dae36986cb183e04f401585830aee15f4520836b113a26d43cb84fd0b361db44d287710c1e186c20a8b1086d72e6c20487ce8387313c25a836b06b607ec28081c30dce299c18585f286d712d423580eb06d618740a8859c86e3127410584c506fa24c44658bcd155a176c1228249064634a41b880bd0a9508de11b80eb06d612742628935163a16a40a88ded074b2e6c2864237892e03ac32c81b70c9208dc1b5c29106d60a5211bc49d04161314206893110be0e9411b4649836e19642d481510e6237b46e28d4d10aa1434320c99501562b1a2edc8cb179a2ab41228323103e1a142ed463f87e61db4598454b864620842ef854b060d18e61228249153e297a27ec5a71482192461941f380b6)))) (q (q (ReplayFast.packedGroup 6 0x57426484c501720eac25082df0639108e075879704ae26da078c717131e2664465894f01e20912200c07500d61894293879701d626b44db88cb179a253c587815d099213141d584a114f60e041c1831d049202e4511439d947e34f43cb439b816e222a148c2cb05210ade359897501d601ac15b85271442263c4c9833391962ab457f831784920bce0b48976856f03ac4ba86b306661e5c4d689b71196253c587824502ba02dc2df426982a609a43598a7e84d3006c0a9826912ea06a2134c1530042006c0d480eb04ae26644db8a210a4e1e5a12bc94f083605720a9c15304ae00ac03f801b096a0d7c62c8ce30eda1754321848508ea2c9c5a789a5135e2c94297850502a21c042d48b89154e0c5c1a6415384ae070412b802b006601fc00d80df0eda17541d2848481bf0d7c25a802b082a037c3f38e7b08ea12045a7831907920bdc39c8153056e0c5c054814d0699095e134802100360bcc12b863f05e615f2148c35905ed095e369829104ae37d42cc8d8b1776060c1ce818d189e163a148c6d3081a2a1c257843b0f6e097c5dd81b30271095e36981e91776095c70b41e983d2218c0c18149073a06342f641e99f762b1c12f8ad3073a063437d820b18a607a414842f385e609a400d85d90b010bce134801b02a2265c1cd848f14c6082c20081b510560bca1cdc01b04d2108c2c0899702a218f43b68021074a1e5c6878065136e1ba45878d4f098a0e6c5c789ff093a06cc6108b8917762474007458182a2122c6d5442384d2006c4cb8447084602346f488628847006c20c89970a0e05447558a611aca17240d98d4f0a9e0e6c7db42698bea09a436e80210036108c03f858107e6179455d817701ae099a2c0c01b0dba212c534877f0f0a160439e8263042e085432b8a29145517d613486dd003617d458185d9804e01fc010860f126224cc49a8937179a2b2c58e8aff15b6057c0b087970e2e1c5407280e71a7a3a3c2ec86028c1f1314264840b09420f94136884719d23f02301c02703b618d4020888e8beb367c164814d011a06cc0318b8f0272353c10b82150c2a12bc26985c90bce2982134c2690042006c211863f0afb1b4c0a882c712e6195a211c6d31b3e02340d98b8f084509a61348021003615f43b6863d0c7e0e94687812900ca1ba46cf814d03662e3c6a7457d84d215f4010802700fe0e943b180270e6a13f449b8adb0e2e1c5469e86ab1d1d15f64cb84470af909a6010801b023e09a4369826702ee128c03f81a90bcb190c1f98acd0991128e131821310c6128a134c02105aa18fc31e811f003609a44cb83d504ba099c1098cd310c606dc53042d5803606a60d482d489fb131426484a105a1008602f80210382008427e844b003611ac0fdc0df1c5e28dc33e814d0292047400782af03f513f6225802109fa175600d851f01be28dc10a8589896a07040a888531d7113f6010844b0036105406f411b8cd62ef206fc4b506be1352010c0df0236008436982c70c4613f43b683f3118224d44e98f3b10861f8a27ec6d3058e16a42258a690cae118410b811f04c5046e010844b0235128e13184d908023eea211c1b30be6082c09c89bb049607da1ddc4190cca166208dc6d3058e046c32c824d03d20b1610b8a928043037c01041d788460e32022c38907162022010c1d7058a011401083bb1606116422684a283af0b14022863d0eda00841dd81d689b3098c13382151a8d0b160228021058912be200840d06f50b1616286dd0c7a112c00d8b03132e09a422c844d175a09845dd84a310c608540d983a91abd0b1631e844b08c2047c134c151132e099c34d8cd3058a2d0209cc20b029a2d6a022c0df0042112c00d813904d20eec5818459089a2b141368915131233a4013807f008a1c5c38a86730d7a1e5c5e484d88777009c03f84a508161ff459a8b41126624d437586ef15962c740f081e309b2057c020801917a109a620c82688273117422884610042112c42b83bb00fe009c257808b04da33a409c44af804e129420587fd166a2d0449986ef0d562b2c6ad81e3115600640c343bb823e006c20c8d930316062466584710b322afc6c3402180420f6c1bf83bb01be12ba25cc359191512be251844d1605128e31e876d158a252c4c48a6d135e26d45928adb191e1c5433986bd0dde175450943bb80420f6c31e876d03af022c09ccaa119dd008600d802102721d8c0a883d906fe2874136844d03ad04e6013807f0f2e343c58389b7135e1bac377894f164a2d8429785310a1617544514021804204e21c7c4251a7909a636e82690afa046c0f48e1484d31b742cc8d9e827312e406fc45f1ebd02c6046825880430dfc225801b08c2118c228802100fe0f6401382d104da245467480450e2e1c546ad860304d101164cc8993129e25440af816116c214c4058801d147d008608f83d514f6364c1d4818d031606241bd8d65199608546a684711d96215c1e8401b8036017c010813909450086010805e8037011400d83f101bd0086022801b071e18fc1c780810272011400d83f10ee20edc31e8df3099224cc49a893711ea2c9458e8adb05da0bac29780210dc50e3e022801b13d2054425781390da201141c7801b0c86112c04083f1093a0eec38082c705260a5410b81a10c2617240f085e71176099c58e80d718cd12be2f2838f8272) (ReplayFast.packedGroup 6 0x169c33384a714721314032893515fe07c420c8bed03fa067c28685110f1d03de00d80f7023f262c5dd40f78036199c08f850d0442334c0d780f6823f006c2d3825481cf01c4073816081b3004c00a8a59049101661ad84b500561f9c24283d5082a280403e805880b7054402d8701003619842d389730b42168c2a880f70aa61434287851109f229042e4873d001e1eac224405b80b6070406c805f005612d40a8801b03ea25d40a3811b8036169c2c185a305260a542a8850d0a2234d40e283cd1105036602d835b0056046c01984b50382017c0a88353061228043f386b301b228840be817b131e26644c98aad129e2bfc0b082390301016e08f805b004e017c0a881f503361ba438a8c270036054402d811f0336051e3818a11028e107a0cdc01b0b4e160c1ce85a2823f2c0c02d805f0036066c06b811f023a042c231896f1b9624320cdc05b004e06a41f7819b105e2b74510419b82a2006c20f83410a1e15ba065cd951971016e00d86670336144402d802100be05440f98bbb08be032c0328ae9014a2ae41b680c71d15032e00d85a701950e962788d64873b153c508820e83eb006c2d3806501ee160c3818d651422394a08dc05f00fa06a202dc02100be006c06b80eb088e016a065c0f70b06394c6b240218036375c0f9401b80be07d408d80cb0056006c4278c59004204f47d0839d0237032c01580330042046c09e8229963e2e6a08dc0cb005600cc114802102360afe3e88b9e823707d436e80cb091200ac00d835f109a090c60487a90236176a0fac05f0452032c015807f00420afc1ce876d0c863e847b2879701ce036c09789af10b22c944e7893d1a1214bc3a381f50f7a1f721cec0cb09fd0afe015807f00662e7c37983a513322c843b1894f025a04bc7258a42845308a402f42799f4200aa114cb03073a008411482bf0036032c7178365005621d451b84e9039b190c3b6813d00fe056444b88951132232c5558acb139e2a7c68f8f15067612a41028279039a08fa114c01b019638bc0158021023e121411442bf80360084065836500560afc1ce845708d238bc43a8a37067613a609588a905ed0cee321876d027a01fc0ac833b113212ac42189cf04da1f743cd8a1c8677190c3b6813d00fe056444a889915562c944e78b851a123c541f0826d143a1e6c2748bfc857f047c225801b019638bc0158021045308ac1ce833b0b521b4c13182bf10ea08a215fc5c70b8a0afc79f448182563d9219dc39d019600ac019876d00fe008419d8b9e873b006c63180cb8196017a004c36707aa0fcc52b853700120abc0c4870681970e7406580210b0216fc4db894f161e2c6c6bb80e701b612022dfc82d019516061ce80cb0eda00844bd857d889a11644a78b0f1af609b448a8cc91a821092267c4a70ff90e761ce8b028973103457d422785920d640a784b9044e12ba1cec0cb004211d41ce448184de01ac66444758eda01fc321897b07e6253c43d8b0f02be07841398f3a873b0e74065876d0042129c56a439d88c6032c010885508ea0c763b686f30c7a343a065c021063a0e7403f80cb136e12041db40cb929e2c3c0af816101960ed2240c021094e1e5c226845900fe1d8c6748d3d0e6a09b416881010ffa24d40738b1d084706f40af439d863a00841db831d0846117c1ce884b08eb16a4648439d863a113422c845f0042129c21186f308ea0e744db89ab136a253c58789f115b633242638b9f19e2261c13683b10c623c8435e439d88ea0c7421180210036120444e815f02c204b409780e707391206379844d08b2129c4fb8937098e29ec1d883af10921e5c67489df100a19dc3428a2c88eb0084379831d089a1164253801b00ea11d44db89ab136a1c4458789f115b6131c5cf8cf114f60ec41d786250c6221241408677153225aa23ac07500d60084379831d089a116400d87970ec634f42938a3f173e036c56d843b894e24dc2638a7b075e290c0de880302b9108e010831d08c20ede25384c5126a2bfc3cb8d3d076e28e40658b2e876f01d421281bd01b637c2196c49f09890c7618e807f00360d6401084a706820b2c5f283510256053c0a58b2f023a003c22582af14cd007603f879707a626dc4d7894f161e2c940af8031025e06f44a4801d0a6214b4316850a856b103c5c182ff05960ad439e4291855e0a4218ec01b06b20c7400d8ac2863b218c0a5830b068209a61658350816723144de80b283f71e7c1f38a268043008402f4153865a0d32010c0210056006c13482d50eda0d7c25a815300fe1e5c4db894f1736057c075812b1c5e1b840fd834d099e0cb216ac35f096a105466a402185aa008431f8269076e0b54010863f05aa09a442a85a91a22290437242d582a6008418e82d501d636640b084019572225c44e8bcd136a0e061d5879706460c9c21583811f890c76134801b00ca01fc5018419158e29041634269803609a40a9802b00fe07044ba8e2f06be333a059c905016509a618e82691f56054a18ec15300420c7420080eb04d11006013807f17362aec55c8897163a0f641f284a11196264c48a8d331de509a61348b02863b09a40a9802100362c0c07582df1b32058455c83ab112e12844658bcd14f60e041c1831d047e092433c80bd118d0b7e20084231a7a01d4075842501e21ab47478715131e26645e6894f161e)) (q (ReplayFast.packedGroup 6 0x1b4c00d85b30e56042e00d805b0b6619542a7858b0a66166a06dc05b00361be432a809181fa067a02dc09100b600643b7805f01b60fd4085807d004e11cc687410b8032152c02d40db80be016c00c876f005625ec00c805b07e20244085894f161e09dc5b184c9137e127c22c82e9122a09b40398069147e036c047409180b6024402f807d021600643b7815104120db408f80d71d52372c55188f908b2113411d420980b6006404883f5004e1dbc25a8f711a1e26dc374887b16320a5208fc1510122016c02f807d021600643b7802702520fd40cf85510aa610f416082eb11ea3a6a048c01900b600ac1f8810b0ede2fa40a8801b00b6265c104811f01210826015805b0032334c6b4849d13d102460158019003637ac12f818304ce085c3288d2b15b20e4c20e405b80be0244085801900b6009c15f405b8056024402d810b00320afc25387d10c4e18cc7928cf1126a1a8457f8fae80b7016c048810b00320afc3e8862319e21a6c11c819f8036169c2c584f109ea13cc6e7859f193a3d52048c05f033e15ec085809101d6082400c82350dd223544c7899913262f344a78aff01ce3ab40ae8a6d13f602e44738efe833f042c04880eb0032006c12a86e91aca2ec4278819f0036169c2a24255803608d42a980fd121a067a11ac1510351067e00d85a7041200640cf8255196239fa0d4c01b0b4e1682048c2351776053400d80910b4e14440d48f530b39067e00d85a70412006427884f509e614cc6b2866d19962a9c435819e84ab006c2d3858b0aa2154c12a42358412006c11a85510aa603f4139890d04a909ce00d84f10a66359430842558036169c00c8cb10a7e19b428785110bce1cf40078751006d08d60a8801b0b4e36c46698235074a162a11ac01b0b4e18442d0850d1996334c11a42398036169c7418bba84433ecc275420f89422b12104c01b15d2016c00d85a702a216842c88d64832b35ec04581950387022c1968ac4832b0f9c264410b832a0474085801b0a22035c02f85a7029e167c5cb85750a7e006400d80651d4e02920cac019032a1dbc02f801b0b4e070c2a78553037615cc104853d0c461944687807d09022e5a104c0190f2e26d456d801b00ca02947b288d502562e5a0e1c019032a1dbc00d85a71eba1ba42eb84f51ed206ee00d8f5a8353006c2d38bda833f184c007873d059a018a0cac1950036169c00c819f0682143c3088cc50c1a24347a6866c833f006c2d38341033e04520cac01900362ba41a08983022a143c165860d0ebe0ce41e287ca822b006c24c40fd8036169c2a88553121a145202dc01b0b4e10d2027c1a11a2900a66908a2080433a0c08e401980420062011c17900450066027801b003219842d981bb1482144c01481c28043006400d8021148214340ca4021804203f4027802b022a006400d85f119f6383402d418593e22aac4e4826d040a200413e81a70f8105d6255826c822b006c00c85b3009e27444288661192a13c42c5859316c903f600c804f10a2006c33085b3082a0d7c0ba8b1117f23ac44e8404f80be006c00c86610b66013c368884b1bc1016e00c805a81ef218415286c480b7006c2d985871889013e02d84a700421184262893515fe2c743cb804f094e11842628931179a04f471b8a39064e04b409780150e8a222a027c01900361b4c07b80fd01ae2eec204851112e6013a07ec01b0cc216cc6e08595041e3dfa010c01b1672006602f80fd004200ac00c8115109a34c420a835f0a3e13742588cae822b03f402d8019027a008401580330d6625d4510846b13fa01944c7835f17a626a207ec05b004200ac00c813d0066006c1ad8709109a28840c28999082a38bc4a78f0305ee019448682ad02b20c2c6048c3e8033016c010802b00662e7c02d80210056006407e807d1332264c4a78aff01ce057c0de8f8681fb006c010835f082a0ca45dd801900b6169c0d480fd109a12246818243125a28443278c09095a153c3bf87a90442166c5c88114835300ac0198b9e81fb00644c98aff0f2e0084015805b1332253c073898f155a2f3401980fd041208e4379802b1332253c073898f179a0d7c0198b2102ba06a4032806701b60dbc4d48861053223f4183831e84131bcc4cc894f01ce1c4443d898f179a119c22a81a9025a2a640de826d1202290c77881a5060e1d140ee827d04120c820d4c6f31332253c073898d13e21c44590815d00ce036c51f8ef11ced03f64cc894f01ce263c5568bcd035203f411cc12d037a240452187410e8a206c18f8801060d03f63798711164203f40e78385050220f440d41a98de626644a780e7131a27c4388846708aa03f40968a99037a23141368ef1034a0ec413e8ad7109103f6379894f01ce1c44590815d00ce073c06d8a3f1e0d006602d8021005600cc5cf8021005606a403e8b0300b600cc4cc8993131a253c43d8aff13e205840af8c73025a04bc07e801903c6076c1f481a704ea09cc7618735158a200471487c08353318c010c05f0042016c0d481f5804e129c3798b57173e06bc22c844d13320f641368915129e27d47d180e71a9506a6010802700b606a40f9c3ef035d06a6010802700b606a40f8c3d5035f129c3798b348353006c2d3834111ee067e2878cc51219066e13b84c51eda35d20a3c5fb0b9a25f2010c05b01ee008422f813d0036) (q (ReplayFast.packedGroup 6 0x1e5c4d78b25136e21ec4a783d5081a01fc7d086431a12037407480ed03c62d84071409186b236ac0958ccb055e299c184834b06f62a0c7b2405f80320d64225833d066a017c048837d081e122c17f80ed0d7601940b08897113a232c55689b512ee3dba048c01908960d641058dab069e04ac5a78aa901da1aec0ae8897113a232c55689b505e63dba02fc44b06b21db431f8797136e2c3c02f82f707da2d3c0a48aa9092a0d4a02fc44b17ad016e00c864309ca1d9c4398886807b1f843de803c809f0774027823e80431dbc74c401b90ea28dc1ac82fd05ee02741568e9c8033030c02d80190da2024442780210056017c08f801b01b61be40758cfb1c1a285a075c01900b61b4400d823901b7016c3688091109e006c2d987290caa153c5f9859a80330244015805f004201f400c83f5023e1dbc5c380c301d611ac479829f01b6031c09e8a1e81b7030c02d870102a2024425a811b0055030e061801b00b61be432a88de818f2b24559899c8187030c02f809100b6031c1b5810b00b6006c46f40c7818e006c02d85b3023a219c5b640c78036016c2d98f5b022a376c2cd40c382a2016c380801b0b6606ec2d14021818e030c010805b0036195437c8136818f008402d801b0caa1be435f810b121a14e443382c28187008402d801b0caa1be406d809106be153c2d980f70b4200643b0811f0042016c00d86550df21afc08580c7053a11ac02f80d70ce2188c048802b0256030c0ab8121112e2264008802f11962f345568acb146a0c9c6928d1f07aa0aa45178ac911ca1a9c73840f781b602441af805f0042016c00d86550df21afc085829d01ae153c3388623023e16cc00c85a10256030c0ab8121113200bc4e782ff07aa349a06dc02100b6006c32a86f9026e006406d8761023e008402d801b0caa1be435f810b018e0a74235854f00be0244015806700e2035c2d985a10e6a04ac20488e7067e155c44b82a90406232c0bd823e81b7047c010805b0036195437c86bf0216031c14e846b0a9e019402f80910056019c038801906be035c33886230b66168409580c3024200bc17f83d51a4e053c4e640c78042016c00d823a8043006c02d802114821bf428686108043006c02d85b30412307c13a80fd0036016c1048c1f01221c041af85cb01b61ba401081cb00ca243443380af018e073c02f812f023e03ac00c846b027a006c02d85b30b3e0d4c282849d033e232446788d1155627c448389ed064603dc19341cf823e017c048802b01d6016c3808019183e172c3748157112a2aac4f881d10ec20d4c24e8c09050209fc1be81ce83a3017c08f80eb08d6055c44b8bcd064e22644e78019027a0a8c1a9849d03a1072e02d8209003616cc7298c1e81ef03dc47e8307040a200413e8e230c1221220cfc05f025a047c048802b01d60064235813d033e05e411f820504d6074c45b8bcd0395074e0ec81db10ba18bc4b641cb86460c9c1528902833f017c096812f023e024401580eb003211ac09e81cb179e2cdc483862f0f7a0c8c492819f0ae1074608f846b0032017c07580910056055c44b8895179a2aac4f8832719e60a0413f82a5039f069c1028dbc829f2f34191819f029d072e02f812f023e02440158019179e2cdc31786f70f7a249a0a7c11f00be024401580eb08d604f400c8323064e072c11f88cd11a2273c4f68d250546073c0a741cb80be047c075846b064e0244015801903a205ec0e581cf8f3608da0a7c05f012200ac033811f0032053c0cf81cb047e233446889cf13da1f7c41b881a8397074c0e587e5139a275c5568711103620ec13d419f840a080c67b414f80be02440158067023e00641f081d1039e20cc11f88db119104f654f8a491a51008601080db04a9024602f811f0122067c11a8cfb04e63834048801907e2017c3b7811f029e129c5b1893311ea09cc03282eb058208d41b6845f12622f3400d813d013629142d5427380b609cc00d8c1f09e21be432a85b30a8908d60cf827300b6006c60f86f90caa16cc08e85111859067e00d805b04e6307c37e8a410df219542d98235033d09ce00c809107e2053c02f811f00b6006c13986230cc6195450786710d7e042c14e845f1e7a2f84499893502fa05e45658b1d145e04b42fc429d8a9e016c00d85b3023a14442cd42738122047c02f814f027a006400d805b04121a6c52086d10bee143423189c30a2e1e0c49a8065014a2c740ab812b0585024602d801b0122195435f85b30df209cc39740918036016c2d9801901221bf460f8a410e66215413ac77f0f0a1cf42878c2c8123024407e801b00b616cc1048a410b0a143414e87ce8413006c02d820884e7006400d8855026f2fcc30840218036016c2d980208123053c00d805b0b6604dc04840db80b61bf452080da84ab03f400d805b0b66162c08a85350c21053e00d805b029e08ee38086550a9e16cc2c1423780e20aa40d4c93b11c1053e00d805b0b66053c0d48a410af214346d888670f05053e02d811f0032006c0a7876f07e206a452086d10a1a118c3c189c300ca24cc47a82ed053208da0d4c05b058d053e07e805b0e02006c2d981a90292332c4868a70823f047c5dd805b0da6006c2d98511029e181432a8c2d1d5d047e08f805b0da6006c11cc5b30df2307c0cf8655046b13c42c9853a841316cc395411f80b6) (ReplayFast.packedGroup 6 0xcb62f0801886570cac00c4035806a006209ac135003101e603c801883cb079400c431f8996006218acb3b0031058e0b18018804b009400c43138d22006203dc07b00310c4627d801885cb0b9400c41238246006203bc0770031049e093801885430a8400c43078f260062088c11100310c167c0801885ff2f7c00c42f3962a0062174c86900310b7e62b801885ab18ac00c42cd98160062163cf0d00310b0e642801885832b9c00c42b994ee006215bca4d00310ad65bd801885673d0400c42a590fa0062151cc3100310a7e55a8018853b279400c42938b720062145c78d0031049609280188513245c00c427b94320062076c0ed003103be077801884eb157c00c42738ac20062138c6b7003109ae35a801884cb138c00c42558d520062129c6a5003109463518018849f1a7400c423b8a92006206ec0dd003108e6272801881d303a400c423789ce006207ac0f5003108d63578018845b1ac400c42098ac60062102c565003107be2b3801883d31aec00c41dd8ad200620e9c5030031072e3e98848837f1b546278bc704a206342cb8129078506ee380885b1e5e094c72d41b1866e0d320c9c44b195e0c9c12483a91e01060e546846c830301fc01381e282af15b400c4049804e078c0f08157188606c4024852a82af078c0f08c430c0e14aa0a9ca631756136209bc01900fe0fcc32181211e7629dc499817718c904a610a84ae824301fc51e410b803213942718a1e81ef06d455486fe81cb1c044ee88631f76335a02fc2ad0c31004e00c805f01de004c015807f038203944ba8fa101bd039600c802b01de3e8416a4091844607ba009c0f70216054c02f8013012203940c981210252082c24782230316194c10f885e8243332c0a681210312112c2838bab199904a60a48157025204da0abc6e917562a5c13281b7068d04de66684d904c606fc04687488253298c23e81b507310486090801881cb0064077882d0eda18f407289b70252343c4a786e902ba04ac6a78375091e1362048c0130216054c02f809101ca067c0dd820a81cb006422f80ef105a26b44db8bcd129e2c3c0ae84c509920c8c072842b082d024636a84a3091e298c10581b50512166409b40138032042c0a9805f01de118400986af14fe0adc048849d15721314568846e82930a4c6ae855a824304ac0ab82990ab1024600c885702a2265c6b4855d012208b464b409184be060c10a821710c618dc24940138032017c230810b02a603bc0a4849d04160df400980910d763d041b882570b7626dc4f7818081230eec332818b1b16141c04840138292127402f84610216054c416876d10aa26b44db88cb179a2ab45878013098204841ed869b060a3e0a0a4c0190216017c2308153039619941dd81370d7605240c7c7010889052600c80ef051606d41008cc7048a0ddc467889b031d04de09b8d8b0292084c0c18ab10525072e02f810b02a620b43b689ad11962f3455681cb0027006423080ef0d760ae47b78d2503ca00ec072801302d209c20e5c13710aa04820abcccb068a398a09bc6cf0d86313c61086590a4904860f484a282370064077825703c9042e00c805f013a22744da882d163a264c49a8897179a046c03f812081ef04dc0a980f700be055c0e5810b0416064c0c5848f04ce07462838baa8217017c07b813702a6055c0e5810b0327006422f80ef05be01844238ab88217322c0c98ccd0d922eac32981b70a0e362c127810a8327123c531847d07922d3c0c941cb8032322c02f80ef0eda18f467e8b3b02520bf46668b4f14c5055e09b8153191603dc0e58157033d073e1938b4f1ef9055e0a9815700bd072e09b8153191603dc02f820b02ae06ee332884b15f1067e332884b1d661b340a88d6882af0064077882d0eda33f44db81e5158e095c366844b08be33320a9c05f095e106425b882d136e2c3c5eb844b08be053e10a87b704b904de00c805f013a22744da882d163a264c49a8897179a01fc07b8121823a112c22f80fd004e1c5c38a86a9023d03f642580fd0daa085c32b8eb2823f3a3c1da411d803203bc55c8381099103f636a826281ef006402f811b08c203bc07b80fd023a0bfc14c8327179a24c408f8ab706a5047e00c829908c204ac2ac411d80ca218c0a48b5906a5046e00c846101de01fc04e8401022903f600c805f08c203bc1ea811b022a12dc20c8353105a04ac5bc40f78032017c23080ef06020c8c4848bcd113a24c44d6809d105a1064645811f023a2d3c16582ef01ee0dec15980fd0569047600c811d05f9047e00c841905fe04760328c3082370f54257811580fe2aea085c14916b503f618a800e81ef0c4c188873d17ae37ba04ec01900fe30c2048cf830305017e02f8519059603ac0e0835901220272075c2ad01d5027653382f7089611ec514863f095d024602f851905960d6419a833117ca0bdc3b6809d012103ae1578ccb1b55017e02f80e3896a0d646aa80db19ba0d3c6658b4f055e1b9c53340db80320d64185830d06120cd46018331001e1e3451b8b4f0e9a0bfc600837a81870d643738b4f07f6054a02fc01906b2017c06180db1b560ab42078a6707420bfc17b830b0f1a0b240cb876a81b70d6466582af14ce0d2c5f240c38032017c1ac876d01220ab453383a106161e343a6809d05fe0bdc1d382c9032d027600c837d0eda))))) (q (q (q (ReplayFast.packedGroup 6 0x9c03e81e281d7009c0f040e7938217043de87e305f61f82048c1330e29021659a80e7168100861108f3a80330084042849103960e1400c822b01d602444db8b0f1f66131c5b184c507aa0f9c574838d0842134c32e86511aca088c1a7c1511a9d0246075802100320e140e58085045612447d6809107e22d8c4cb893715b60ce434d8717167e18cc7474339975a098413380a5042e2ffc3288e028123124457483390416103404840eb8042072c00c8385010a08ac24e80eb126a2bfc1a740eb803212942508021070a072c042822b073626bc4e780eb07e21dbc264838d0716210c3ef40eb95d203aa1cdc019093a00840e58385010a08ac1a7cf71067108ae1f982211f663cec26484a10079088649a893715fe2b6c1108fac807b009c1c68389071600f47d689af136a273c56d87e1108a235201ec027116608844cc899110f6273c01e4221804e2354099c71701cf09547474085839603bc0428931126a293c58e8aff02ba058401d89fb14da3eb444981331282000c05d82de810b03bc00c80e71e7627a426384c507b60f9c226826d158a221453689b7129e05740b0803b069e0212073c0ef0032039c115815d02c200ec7d984a1044226b44db8bcd149e106c22c826d122a221449f834f010a28fc05c80bb14960b7a1a7c003074d08ae44e89b504433ecc2508a6d0442116456240e783960e1400c822b01cd08c638b8a5103b9039e07380ef18ce05741f984c9089a11647d98ead158a2c1405c80bb14da23844d68bcd149e0c8477f874b03dd08ae58e8993108e23520e5c385046203a40e58a99069e24dc56d8bc104550d3e1a78021046203bc1cd8019098e2d8c1e283d515d20f1a0e5c3850396057c1e68065069e08c40778019098e2d8c1ea836a84630e6c1c280190042072c0ae816100ca0d3c1d88231098e2d8c1e283d5078f10841ac8339078e12ea118c3cd070908ae118824f04550f3649b8adb178224d457f86f319e23eb409ac135049e25b21e2cd7b098e13141f3838c876304b409789e91102005c00a83b1077f11345e584c487630ec41df8931179a293c19081ef02ae093c3f843bf9af639846bb43b1825a2a641d3c01511fe3ea44d68bcd1f4d072e1c280190042225458e889d13e224d44c989b51af60d3c26384c507ce0e9c1c684290de6072c5cf43a793f6113409d434f894e006219ccae906b214641658339069e0c24257439b870a006401383f3035d0e661098baf0b2e062c6a74385870a006401086d506ae0aec0108019070a0d5c1cd438580421b5400c839901ae03bc248838509460e6e0a8839a870b008407480dd0daa00641d28663070a0ae21d2c4a71e7624d458e8aff1f5a0e762bf84228733008436a839905760e6401086d500320e740ae812b07370fcc36a85ad0e020e6c395849d0416188c32a8f3b091e085c4998261051e2b2c0bb8c80873b2c7449a8f3b093a0e6e2d68701031e39bc395439980421b5400c84a7176e0e0433185ad1f123abc2e18e831c990e160c68eae8703129c1f98f3b0ffa24d40388b1d15fe05740de8fac85e31da471f422b84aa25aa00cc01904560afe0e0802b00661dbc762422b804239b200cc021003203bc1af822b121a31641788cf5001e14641578ea2803300ac170803303820afc5cf86f313322ec44a7840911520062170c84f18b105f652781dc81a705f431d81e28043034c1708020867b1bcc2538b3e85c308b40768daf00560fc41708161058e0574034833d099224c449a88cb15fe0914761839a867b03b41168daf00560b840b0806902ba0b1c22d844f067a3de41368a3f01762874761896103b90cf625289e885c32c7449a899305c22d8a010c0d3067a0d5c010866301a60fc4076815105761b3478289a11ad100860768020857716b415d437188be1e5c08d89b686af129c4f4433d8ede03b474c802a85f71d043d141938326055a17ac761148503ae1ac828301d60be2069c2fb01a608b4076834706b20bd40a882fb01a60cf46d58ae906dd0d1e22f834711962f3452782450646077421886830fe10d1e49889ad1aa10bd617a82fa819b0d6467a8283019a003c1578340867b0d6411680ed004e3a2438b849d1332253c1a342fb81a600ac01981c1057e0b5e68582d705e330242668c8285af121c1af8ea48577198c42d42978b5a198c39840d3867a16b438080d302a20b5c2d140d38632117c19e870102a216b407685a10b46151c28686cd01a612741058e371e4a2ae41be841b1262258c4db8bcd03de27ec536832705761eca069c5ad0e0205442d185110a1e14342d082f1052e0d5c069877d121a003c17d873c852f1c040a885ad169e216c3318655038a1a5414b436f850612e219ec31905eb0cf417a434d855a0a0c17c42f581da129c5db84a705ea03b41a6836b85060ce21a6c4a706b20f541df84c7097624d41848b1d08120a0c1a842f586b203b467a834d050603342b582f4869b0d641ea84c7126a2c741a3c40905060d5219ec45f01da129c51c82571c6e3c944db812f025a24c45368bcd14ba0cfa178c3d5099224c449a8bcd163a0c8c204830105e10c661af833d068e32bc23b848309622d3c1fd8cbd0e720c621a3c84f0a3d0d16286862086830334603433d909e342a00ccea30a31002e005801880c3018400c43379ede006219ac46f0031) (ReplayFast.packedGroup 6 0x2c3c19b824503ba34a440f882f14de05a405f8433075629e201bc01b03d200dc52781dd02ae151c053807d02c22c744c981510136009c51040a78002029c44e89b5016b019c3cb40a7832a057201bc01b03d2000444b89ad02ba05843cb812b00fa3ab46ef8067017202dc3a2815712c6234c48582450642118c1b280b4805b1e8440c401b83d2000400d802b08c62bcc49883331269006e0f4802d149e055c27088cb000200dc03e83d302c20c7c3a18e33112a19842d68941155614ec2a2801b0a22029c00881bd03bd00de270800100ce1e5c1e989b500ca2b6c678803680cf1d0c6ef40378b5a3112016c00103d2263c67886611262225c2d6816115e6019403e841510a20d7c4d48545161217bc1d1401b8006006a00fca1d02ea36f200dc0f709d900660a580ce800300dc00c81c90002001e07780ed00350006033802d0032000432d8fa302ba058409680710afe001c43088591f5a25144aa893d135a26d45278509003e15340ee826b12d62cdc31787bd0dee182a00fc5bd04a21ffc189400180ce072401680370032225c44a8899113a232c5e68a4f155a2aac4da87971f5a1d8450e89410e6a239c0008003025a0b7c05f80c1047622f477f81a700360c144b64001805a15fc000401b86be121400d82c908822ffc06d4001929225643b08acb00ce00b400c8001025e06f4284820903ba055c2a6801f0ffe20643ea87d703c5000639a894912b2077c000850903ce0826128826b10f225ac0d3862f0dee24820f3c1dd0a9a1bd43ff8c410d0620640d2827f0f3e12a456241df9282256451f82df034631042a640db81b6299a0e4c067005a07161c080dd01d20e92071c359169e0d2c5548a6680cf019c07680ef005a00dc00c80e300ce03b4016801910aa313411a802704422c1c27787610e6902d625a835519ba0b2c185890d096a3374491830d080e2d0c39e4067805a02d400c81e9006e019c0ef815d039204ac38085ad0b460d7c25a8c990a1a14441aa8b4f0389077e44b8b1d149e264c0ee80e10a8e16b43808582839305740138231032b02ec756406783d20fcc23184c9157624c403880671196293c556824503ba22b405f888a816b006405a8235189a00dc42a8194816b00dc05a819582a20d7c25a8c59199e33742c48b4f088628dc73d40b5805a00640ca88550ec2313401380b4832b00b400c8797135a26dc4da8a4f129e2b6c0ee815d01c2151c095809a81ef080c18240e381ee05345ff80e281ef12d41af87e7146e0fec14640e1804e0b0a016c019005600b411a81e910aa3132016c0e1005600dc00c802d01ee03b423184a715e637c4498812f025a0c4207bc5ad1bf1038600c80e10d3608d415d40e18056006414b802d805a00ac00c8b070ec202d61618999161e13bc39a404797fe03da016c02b003200b411a81e90b5a2154648402d805a00ac01b801901c216f431985cf008e1e5c4d689b7149e2c3c0ab8209032a037405a40e18c462ba401580e1008e1e5c4d689b7135e2ab458789cf032a260432285f70bfa07243ec8e94839300ac41087df08c60f547c48ad2808f16b401587db0faa011c6fc40e18c4e03843cb89b7136a2c3c56d819512ca1702070c6270ec2287c4b28999161e065439a402d8c4600dc574802d01ae03bc07681cb06f2085423c8c5109b209740c48d65199635340f3868a805b188c015803715d2006401685ad05761a6c0708797135a293c1d840e18b5a188c3ea8545074e1384231815700d32a44410404788c62bda016c02b003208d4319802d0f2e26b44db89b5149e2c3c56d81c903b900b611a802b0ec21f6c3ea802d065e0772016c6330c4e08d4016881913de27b45878adb039100de00c876f0f2e26dc4d7887b11f6273c01b83f500fa0bb417580691ada31a43f2879d07a6037407480ef01da0aac47088e510b20384023818703bd026e38085ad0b4101a600c876f0f2e26dc47d803707ea01f41768299129e26bc03482c703ca05840af82b501ae03b409781bd090a0d6c47788e507420a2c438873f0f3e0aaa034c037004e16b4311807d0ede1c041e980ed1e5e143421c85a2806f00643b78797135e273c01583f100d2035c07480ef01da0ad401b87e30f76026c13ac235160d026e2d686630e0203dc1a28f2e806f01a40768019005603a415a80ef01ae188c1cd8019005601a407482b501ae03bc07682fb04ea188c3b78797136a2b6c4db8b0f135a293c11a871316c60824374849d09c20a5404d818915b207fc01b839508390bee31185cb0c66313c75780f705f63e0a15ac76f0f2e26dc587894f13d2270c22e89d515320ad213ac06904ea188c07680ef01ae00ac00c876f0f2e26d456d89b7161e07241cdc5ad0e0203dc79782fb93ba029478241c98e26189c33d84ef0b8101a6015801900d2072414bc855052d07263b78797136e2c3c4a7808f13d20e6c4e140698ede1e5c4da8adb136e253c4d68a4f046a2c1c17d8713058e05840ae81dd0c4e01a40e443b38656114422e83b312290f163ff854c840b1c043958f2f0d3614346d8853b0a8e138410243b19d02055a1d3c7010a8614347974335866a0a8a1cdc45d13a9045e04d80a51996045a1c5c5e910bd0ce624886db031a0ce21c2ca6304c10bee12a8dd8852b332c14a8b891acd08ae24e84a71aa9072e25784d28267)) (q (ReplayFast.packedGroup 6 0x1c400680010cc203b42d68e8300e602d60a88701048e3cba039c007001a03bc1ac800101da035c01889b70f2e377c39f8073012212ec1ba8b4f03aa0f22048c0ef06b203b406b8479061210fc533828b055e1de46e780d480e70d6400c890d001e0334157840f0682038c49140598b5a3a0c486800f0a8a150c27b850d1f063252018c0e901ba253c587839d0061001e015800d01da03bc000835b19c6001c03e831f00b1001e003800c80cf01cc742403b882213444ca401b9b3a369c7234015804e02441da400d80ce02fc00a800d0036000401d808f016a02963338151132e02dc05282130172217c28381b517560e1205cc41103d6381a05bc99703fe07dc56c8411132a06dc5318bab09a102d61168204811f2c744c9893511322b2c03e83ef1b96009c20580f70ffa078c38a825509420e246a9403b80ce02fc00a800d003600040ae8161058e01f433380650076034405a808f132e07fa047c22d017602dc0ee8963149e234c4d682450f2e113c171808e816b04ac1ea840508222654210808f14c6353c1e084d0811f08b405b80bb011e05f4498408f898e1324252845b045a08c40ee896311a609042e98db880cf023c05f8015001a006c0008067163a24d44c980b90cce106457480b481730004013840b0e2e1c5412a8e8f023e06ac167810880cf023c006801b0002058403280670cce106405ac1cb0b3207f46c58eab042a06dc6b285c9175638ea033c0b9017e009c00a816100ca0574000800d1d5a02bc05d80cd016a08c41da82551d1e1c54687898f149e019c0f740cd84b20d640d640b9800228a4210840f07aa02fc013801502ba04ac006801b1d5a02e405d80cd0462095405a84c908b2033a05ac931126a293c57f80b503dd033e013840b023e09b438a8d0f131e28745e68745064103361058359050621da047c0bf045a00040478897163a293c4c987170e26009c37786eb01b5023e00d800102ba0584032808f08320dac01d80bf045a005422f80d904ae22044b180bb03b9023e05f8015045a003400d80270e2e2664587808f004e0584032822d00363ab4078845f06d5023e1ea84c70992127422f80cc806f304c5358eb4802f131c26484a51ef10056006801b0381003600080bf0de6033c253800d0022005444a8b1d113a2aac49a8993136a131c262827719e22e7c76183e304aa093c4be85ff04fa109c09d4015817e033c006801103ce00040ae8161011e04b4462897f002a0b8c1eb83e304da272425386f30f2e343c4db89ab0e2200dc4f88427085209f42ff8bc4802b129c379833d035e131c12a824f125e191c55589f10bfe17f413e8d1b1091004601381f2801b079c06784a7017e1bcc000801b03ea003444a8b1d155627c44c98cf1173e0954127897d0bfe17f4140827d109204b421989e11009003600080bf019e07d420c81e7094e1bcc00d815d02c204bc0968881002e0054104800d12c626644fc81ef02ae2e7c12a867515de15342fe89571092277c1df8804801b006c0008419041204bc096888100222ba42538711161e106c263844b08b2113453d83a9075e09f410080010cce3aac0fe81d31756071c131800d0249074e286861f0a821fe43d281d284132dcc28c41f58002006c01381f5173e06bc5ab835913320f541ec8329129e100c08441e7819e129c05f86f3003608b4088806119e20cf4032899907aa253c58784c5089e116c1b5808f04ee09b2067c0bf0002006c0158033173e263c4cc88cb179a293c4a780cf18ce07264268c5883271ea415040cf909a00ac1168709195234c40c9851e817f000400d80698cc216b449c401b817e006c0008069019e08d407b8667039208d407b81e7040b225c58e889d149e264c4da81570e2e1c4c3cb85cf1d1e38ca0f3c99702a20cd40b0806503fe10444ca8d4f03bf31446b241c9817e01a4067823501ee00040e489631332055c38b871312ca173c378897c8393253c5878037011e09dc228845d04d9066e11a831f19e20cf44c982e3118103de01389fc819f01a405f801b000219842d680cf19223cfc07b87011e5e14340db89dd0c4202943f58f2a832b14844cb84110a0d03de000801b017e01a4067866101ee05d60328e6a81ef129c51c83d30ffa114422e876507ae04ea067c0010cc20fbc03e81610ffa225c52784a70b5a05441024069819e01a206dc1570b9e25f2067c0bf0036000442b80cf0cce2ba41e840cf846a009c38b82311332253c587815d02c200c405d857e80d3006c000866100d201c62d68ae91bf20e9a034c5ad0002198400d806902a20e9c1028065155e258a034c5ad017e01a423080da80d302fc2538001098a2ae46f88931126a01940388a4f15fe31143cb84e1019e01a206dc01b000219842d68e8317fe0d6405f844b08a2117406d8897163a22745278935136a102c018879704da256450e80670e7e055c0f7828b04a20e842a682af16d1036e05f800102ba05847d1806500e209b4622810109c224c45278157019f07bc1288c10817f006c05f802b00fa032c00083de819700ac11a8033141902fe000802b00360d7c671823500661c5c4c78a4f02ae019c5834037929e2c3c047819a803707a4000801b006e00ac23180a70f2e01a4065893111962ab418b406980ce377c0ab874100d1029e23181e9135a26dc4658a4f155a) (q (ReplayFast.packedGroup 6 0xd3a023c1b3008d012e6278c20808b102c3df8e0f1265010624f8451098500be020802f01ae03bc076849100b2012c36a80450be5012e026802f00021db431e8a75160e26bc1398b251d21011602580010c8601341f88081005e03b407780410eda1b5409b82b9043605dc5f0804503ad01660258357009b00bc06b800100260164020802f01da1b5406b80010096004c0e282b9031200bc06b80010096004c0e280ef06b201041138dcf001e02fc28c404b805e03b402080ef0922035c1ad804b057e213c36a8c61085e136a025c041038200040158643005e03b43b68ec505c100be0178001010233b2017c02f00e20004026801300961db40f2835917fe355424e8121044d00be0388001009a01043b68797000201fc0328013136e26d44a78adb02ba04ac05d863d0e2a1c5c374869b1a9e123c0c5840d171e088c5d781b3036e003c2e4802f033102ee0df89b280e300043b683d3000201c403ec22d14fd01c602683030001019e4b5894f0171016618e8000809b00043b683d300021db4143800100ea06f4020804d0096129c7d689b7161e2c6c263857d07aa0822026c381009709e4000404180b22154015804b000201f4000805910aa00ac03f876d03ca013402c88550056012c1af8041090a3e3460482ad00e20df405d806680e3035c03840bb80b2215401580410002190c03f876d11322b2c5928d0900f214bc11c8265143a259c4538945030e076c0d181a70a15019e000805910aa00ac321807f0eda3bec0ac812d00ce08e43cd827b110e0944135894d12a2293c4e981ef0fba1ef45774067825a0004321807f0eda1b145218955037a0b5411b894d053a293c128854d03dd0166033802b01b20fc400080db01761db402c804d01a2265c0a880e51d66217c0db8f8281cb19640f682c481b3019c01580bb0002004c3b6805901b61e5c4db804d01ca06cc5ff846102350346000876d00ce00ac3cb89af139e02ec02c80db009a2b1c7c18ad31d6619c43118d26817700043b68797136e2c3c4a784a70d2e35ec262800b08a209b448a80b901ba03a42128978817300040ae812d1c01019e025800100ce01f2025c3f50095019e020800108ea3162020c04107c2002c000876d00fe190c07681e9053a08dc13d8a1d148609b40de845703990106000876d00fe190c07681e9053a08dc13d80c71486042c0de813d08ae0102026c00107aa013403380b910aa214c266802b00fe012c51b8013042a035c4d289b7129e056c0958eb88173019c02683d500021db405c8797135e273c4cd80db01b200ac0008797136e23ec04083d505da0bac4d78b25161e253c4d68a4f0a420df40c58393049a3acc7c181511ad21274260845108c202ec06e80e91ec637dc29688e104720aaa05dc69b0002056c7988157008602ec11b80d081b700043b6863d04e9036602680b9081a019c29040b9809a0f54000804b00fb004c06b8fa08097000403f805b0c861db453a89b7135e23ec59289cf05d614bc1d6804b1c25019e02680010eda03b413c805981da029c3cb404d80021db41ea8697005601fc02d8a43000201fc3b68fa11eca04bc1954041867611a40e6403784923c040ab400d86461fc40ee400780820702000c00d01da03bc003849101ae000401b8667009a0ce401880b90312062c665820b022e07f434581b31999013603e802b00b2001c00680ed01de03a406e80010de6129c06c83d707c6036c0718999136e33c47618255049e051c521897d0f2e0cac03381bd0bfe0b6c0af804d1131038e0158711161e27d4262826f071a22c42138b7504f9036e07680ef01d2037403980d516ae0554388838d084e03ea06cc02b094e01f43798059001a03a400081af067a131c12a824f125e24d44be8aab15fe17fc76182d3050101f6000800d01da001c4258c4c806f0164003800d01da03bc07480dd00fa00dc013807303820fbc06a887b161e04cc2058d191e7a0e24250838c81ab26644db87170e2a3b0c12a8ef880830fbc03e894f10f63a84075804101a101ce3798b9f1642264c097864c806f016400680ed01de001c24880011096198436a8073192a17143d3803680b3035400680ef0002001c02c81510a320b746d540d5801a03bc1ac8001000e10645748e4880b30004003800d01de0d6407681c9094e0164379802716ae2e7c0d781f113320f6419489f50656042202cc00d01de0d640008661000e212c0768059019f14640a580bf861609a205cc25d042e084c10a89951a5501ce1ad8ce280e3299c1a482f68063101420889951552082c0a7400780e2001c018819b001a03b407780e901ba035c000805f0cce265c03984b704162654245838a80e7265c3338151022e07fc2ad81df1329017e11a83ef00fa009c59182c301a201044cc887b01d500c6003807110ae0034077800106b200c4333841915d22fec5848b1105fa0e8c1e7875b0fed00c600680ef06b20004038800701da035c01382c304ea266401881511b56377c2078af500be37fa038c0710002198400680ed0b5a01cc05c8701032a3cba05cc00d01da0004330800701d205d405ac4a7016a26dc3cb8e33197206f45968166816b253c587815f037a2a6425940738b5a01c40008661000e003407680b500fa03a425380311a3226dc49a8797163a057c0de8e3280e30004330800d01da) (ReplayFast.packedGroup 6 0x15c03980750e4a1c7c1cc858f032a0e7c2d2808b805e000428e87590ff101d6021801900ce00bc33280010026106402b8127037501ce01780670cca0064759804b832a3e0a016c0ef009600b2033c04301de00b4021804b80e211642268001013a2c7449a807f01de019a023c02f0cca006442586d51d65010e01780430cca006403980750116011c04f820b0096332c61181190061027e2088c36809700bc332801900962d6c0c682151cbd022e03880010102006401780ed02c2225c44e88cb155a26d40458b59033d01d6021801900e601d40238091805e199400c89970a42104442f4075805e199400c800100e20204076846302c2212c0cf8897163a3acc24e8a4f126a1a6c15b85e2808701cc03a804300e237340114043803201c41f78001010200bc225804310961b5407e80d70e0205444cf8c2a808701c41f780010ee202040118f6507a626dc47d8b0f05d6346402183b280eb01cc076802d00021dc4038808101da2e6c44c88f51cea0fbc1758acb112e293c00c845b089e1fb4316886d03b205e411e82b703520aaa039c0010032004c048802f07762ffc20c866500ae01cc03a809980e2000400c801301ae00bc053879719d2037c6d5891f05662aec1be83ab07f1024600080730032004c06b802d80e2000403f8161163a24d455c811500d612841f2802c811701c401781e9062d01ce03880010032004c01780730cca10641dd8bff08c601d64258eb3003200bc534866500ae1b3438c8507036e3b04147407380020064009835900e62ffc164814d0f2101ce038845b089e000400c801301ae01fc0b08b1d126a019e035802d80e2102c09d40198032000401680810ee20792016c091005a00640778001015201d403986250c62149c3cb80b5136e093c0334073800200b400c80ef015201d403883b708b21134379802f173e343c56d8763087500b600c802d0122022c03880190132117c00c807300e10266017884b0daa1994396841916fd00b6077802c81230244000801900e2027444e89b5163a24d444b8bcd00fe0472048c07100321164226809107b209b4000807f01de01ac50e4091800201fc038801901de133a045c07100321184039c3b70001008e53a8000803b055c2918796803301c400084a700461bcc04c80dd01d203b400c808100221dc418f8073003a0f5c1f180e3013d007634b8070803300bc1ac801d0832022c00c8098803b026400e809081632a841524099804600040548081013102a6000816100d62c744c98cf1173e09541278625143d026601186f30152032c000806500ea02d41168491005e10641ac80b117fe026428c8af5079102d60008cf1131e2664527894f056e0b4c0ae40a9800208d4152898f1332264c527894f15fe055c7dc8160804701c401780010046020401680e901da02d436a884b0152199439682b9031a307a054c0010ee201c41f78696805b06440004023805e00b4425802301ae03b424886d50f0e1e0439e80910cca10641f68219145502461ac80d701da12443c387810e7a0b2c017800100fe024404c8c83108102661ac830914ce146415782cb0b5502461ac8071094e00bc1ea8a29098e1464184893505962c741a8812b02bd008e011802d005e10641ac808b819e0fb2011c02d00e2129c000807f02c228e43fe8897112a226444e837f07aa0f645558b25136a01ac011838d0f0e10843cb8359005e000464183c906f62d3c17b82af1b9e02a45b3835100aa0f2c18686290e79008e527800100fe01c4253844f1ef209b417488e3037a0a9c11b802280d700043b183d2805b00b400cc02f003a106406b80d106b2322c1f6830b029601ac15882ad00320d440488c4880d70d6417b819d14cd00760748071094e000403f801d0ec634f439a81bd02be2cbc58e808b126a0402016c0d1005e036c3328419013227fc75581ff03fa062438e802d0d3610641ac8c8b07922ffc23c8262805b00bc06d841901a20d640168161112e373c5278c8b07da07745ff830b1dcd00b606d8071005e0004035807501be1a5c3cb800b135a26dc5278aad129e055c0ee80b902ba09944de812d067e256c1e282b70059037e017841900020fb4057838e8133036c068835900e2019443180991472041c185844b14ce0bbc2d540db80e2129c000807f003a28e43fe876308a211741ec813a81a301c4253800101da07a4537832d08c60acc49887ff1be201d45278c1103b901c60008071005601fc151889d136a29d40008071005601fc1518897179a0344077802f06be105406c82430896073c65740d983263022068c30700e102ee1c1818680e300bc06c8001005602ec01382c313262bfc53a80d100e2000401780de80e301c406d8485017600ac013800100fe00bc1ad80e501ba03a403984151dea090a072c0bb0056032e0138229000101c605d802b004e000411a80cb01d201c40de85d1148501c607480dd01ca002c3798001005601fc18f8235004e1c5c4c689f1005e08345a48865095201c2072c02b000201fc11a80270e2e266443d81e1034e068c0c0898d13e2263c556802f0de6032c06e80e9065609bc0728ef110c903960bf838917b225aa06dc02f01a20366426870881a303b405d80cb8056000403f80ca817700bc24b4071960a246c1fb405983661664530824b0bce3594147404d8dd2)))) (q (q (ReplayFast.packedGroup 6 0x9c5108225132220e44e78dba8027004c00d401f80a229ca009c00106ba002400985b10935004e00584630c7e0062004c001002608d400580230062323c4c889cf131a27c44cc8b0f0c7a044c37982330eda07ec0048e09133601043b3801e80630004089835d08fd008e0058d230027004c00dc00102260d74017401980020d7401140138002002c2538013003216c463b89e906cd00663b6846307e6130c4988933155a273c6948f14802700042db8013014221ba009c00b08c6129c1f984c3126224bc4998b0f155a2aac56580130016118c0f484a707e6130c49989cf133a1402009c00103d234a44568d2510f2208417a87d507d6224437b81a7124a2b2401f813080170064018800b00020da40a183fe80170004018802b005a041411a801319e226644c9822510f625443ff880100720ee400d808318e6058c2988a1d021609b40d3800b01d500e60188047008500c600c802d0062214c0008369096a31ba018c019090a00b4429803a80330004015802d020a08d400980310072089451087ff1002263c4c988cb155a254441083b90036020c00c81630165012e00083b880730004018802d0056041411a801310a6288411286e113221ffc1fa876f010d00c60008043007200ac0168105046a004c1128cf1133221ec41e801b0062020c68e40478ee2006e000801b028a1b9c25880c2808700041b94039800200b40098235005633c44c78aad1042041411288010ffe26444e7898d13e22b6c3798d25115a1e7c5c5801f107a0ee46b081a70eda0f841d683bc804700042db80f3004500d61f08ca6802f000405182f905620bfa009c00106d2004c00b8143096a0ffc637885300020da401a40178002004c225802b002e00ec01c8235020a33c4429898f1332264c556887b12a20ee4041877118e614c40b18a1d04ca26f4021800b1829010e0c187a11002206201dc00102260da426f84db181212b42178397072a09745be8f1a807300041b48013006b044c017c001028a16c40b84023800216dc4f340138002112c1b48013096a13540118a0106122992011c0010026112c1b484b509b6214c25a80228027000422b84690056004c00b802f092e04141b9803183d233c44c98951133221ec4c686f3010600646398184805f000401581e907ea00b40828cf10de61dbc4c98ba112a21efc1dc801904d900b60008369028a16c40b8817318f601546068288804b26b44db88cb149e21ec0ee8c7300f5008e0008369028a16c40b8817318f6014c0d840178896005c00dc001082a05144548b7d0ff6033200bc00710a6342a009c0010056115c23481e9089612ac1368013002e125c0828cf1132625441b980198106058c50e4017800200ac1b983f508d2115c255826d0106016c50e4013800212741b484d5146e0c242944007800205142d88c748003000400980810032001c00b8071004603bc0178151132e00c400d87fd15720f542838034803700640a88017000e265c01880710046004c000808105462c7449a801b01de00bc24e8d69006a2aec1ea802502a6298c5d58038804b2c744c98897155a009411a82a5085a00b201ac019000e008c038802f089611840a98bab007600e2009c02f000e106400080190026005c0128151132e00c401a869b046a298c01cc26106c60f0a01ac019000e005c0178419132e141c0a880310002004c01a86e90292127401c8a631756087c70a83c2807301c4011802508c22ccc19a40358032054400b8007132e00c40388023004a00bc14f871300ca26647558a61129e3594610833514c6087a00bc023000200640938017002500c600c8007005e06d42028e1510bd008e00380190072265c0a88071006a00040408025005e0a4c011849108e202dc018816100d62c7449a8735008e010c6ca40478032001c012802f009a38e420887a900aa141c04540318032001c01780d7057200c40e8404380021dc400c800700e20204012816100d6226458e8a1d11ea24d44c983870e26131c34d83d519fd008e000877100e200940118275016226dc31286310dd62c3c7478da90b8100e601a8017804a00041168071010203b40b08b1d13261c5c3188625126a01843758e8f0b82005c6ce84bf194900d601780070832000400c801302a200d45ff808d00b100d60128001052600e400c81510026001c0918099006900e6225802f000e106400080190026054401c810708e2265c0fc40398032054403880010026001c0128463024600d601c8065006a218a01cc01902a20d64003836f1b5500b61618024800f00b40238039008603a406e8025004e006400380d480870094038800100fe023c0b04039804a01c40258027000201fc00c801300862ffc44c8b1d00722b2c59289351326102c38b871504aa093c377896b114a251c07581db169a0f942ee404b804a009c000807f01da08b45064047804a01c4013800100fe006411a82c31332253c02180f7058e037402f40438032000400980d702c10096038804300ce000402b877106e20064017804b00e2000402b877100860dc40398067008e118453a89ad179a03bc04089b7129e056c095832306020db40178665003201d438f8d4f132e02441bb841109a60d4c0558285004a097a03ac02f00ce199400c885a80af000400c801300ce00bc20c86650086049c1dd8d8b0192) (q (ReplayFast.packedGroup 6 0x24427802d8b5a281c32a86c118950046000876f005626bc4e7803507ea1f944ce802301ea26b45e68c170012094c1388d490022114c6fd40238012008c0e0401f84ca007a011c02b0012008c016803300021dbc1fa86f311aa2e844cc899313221ef443d8951139e1f94025808302c6078c1c885df003d00b6043848706b6213c74f86d5085e3072011c0010ede00ac1fa802d006608b438b8991139e1f944ce899312a2266443d80090096020c0b18d1d01a6007e1fe8d48803b04d4386401780e229a2007c2170131001e01381ae800b02e45c08878800700140364001800e002400081c1001e000c02d80a3002e00543cb80270ec6006c52188470e6a3a3c042825505a21c5c2268ae4802b26dc4da8b0f15b6005200dc0270e2a266450e8b0f0e6a102c6b984fc802f054402d8061008e02cc039801f171e04a409c401180122b14073400180061bcc007800700b6000425380110152009c38a81af1a1e26641ea83d907ca2c3c262844d04da33a403580750035004637980a30c7a17aa000c0030de6003c004802b0066000462c8715109a26644c9876d10f6254403c801100ca017c68380af04ca08e449d8a43114228fc0d181db017603aa008c04900b600e403982c919ea2e0c604400f800608b400380f500b6002400781c108be0d1c0088623004e0274030841903fe05dc12488cf12be2bfc00e401188be08b407a871705e6263c25284a111962f345278037064d003e001822d000e03d402d8009022233c401580330002263c4c8823111962f3452789cf1952055c15b800b001e1054426801109ae112c6578d6f04920ea43f88f0106490046088802b006608b46788991139e03d44c788cb1952293c15b800b001e002406c400f8eda00d409d400b81ea03fa003c00700460124004805b013e02c2003c009000e016c04387810f0e1cf4165804906a20c2c02f80b0800f003c0018007001618f41798003000e08b4005876d002e210c0088ba300c1005e024800f000608b4003805b0012129c6788999161e130c1ea8519059601341988350801f003c0a8800900a636aa008c05b045602dc023400f800e116c2278003045a33c4003800300b60024024800b0eda004411387870f021cf4165835106160c2400784af0521004631e8991139e264c4a883f3006a2e8c4ce80be801701ac00b400780120b5a001c00700120c6403f805b00920044038845f01ea1314498893511962f345278aff064e0c8c3cb8745060203241a88b4f0016212c534873511ce004407a845f06460c9c25d8421120600a400182030d360aa411f817b0129002e00380090632004422f807f098a24d457f882d0015014e24682ad00a6017c02d834c802f01d405580b70062005a05fc9151c36252411c8a128173113c22d8e1a802f0b2402d8016813f1e1c3c0805f017e1cf200bc511002d01fe24e800900b601fc253805b005e01c40c780b9018a017a03fc84f09ba3a7c1fd8cae80cf12941074063804e2a7202cc15100d6028c4cb807b013e14440d981f700c619741a18c9680ab373c038805700e600ee28882cd0e720bfa014c32303ba0304481401f80b201ca00dc05b00ce0bf41648072802301c402d802f017201fc039400b80e201d405c4009860e002c00d800900ba009c1618081003e021c4c78aad10ae08d4024801100aa030c01c857700fe017c01d82bd104216343cc8dab13ba103c2da87f48023006c004805d00160044004805d0036009c00582c313322c3c25384c50016006c024801f010e002402e802705862664587823508ba00ec055806b0816070c2e88734803f002402e800b003608d40138463044a20f4014401b803e006a000c001061d032e00084128193000429440c38002087205cc00119f102de0008c7a80bb000402e40b5800208ca059c001192502c600081b8815700040b740a980020592053c0011db9028e000813e8143000428d409f80023c6204ec001106102660008ec8812f000476840958002096a048c001188d023e0008c7c811b00045d3408b80020432044c0010979021e0008112810300041ae407f8002022203dc001014101d600080a280e700045ca4071800216c2035c0010b5d019e00080f880c3000452b405f80021fea02dc00106c1015e000816c80ab00040b8405380022df2026c00119c901260008144808f00040a04043800229ca020c00119bd00fe0008096807300040b540318002043a00fc0390012002c231800100320d7402e85b10e0200bc0118c7d18f6007c01840398072006a01dc0010ff60c2c1ae844b0c02299a01cc001003200e4005800900ba129c231803106ba16c40b787fb012a0c2c2d58529169e0bbc25d843716f900e6000800b001201742538463004600c61f787711656130a011c00118f6040c3fd82588027000405088068013000400480230226004c005835d028605ac018823514fe000474480a0806300041ae8023022600240a1816b00ca004c11a800b093a1294250821107e6009c070898f1332264c556887b12a207840f181a102d22d6c582890f0426228445780490a35008e009800b08c608d4011863d191e1db4112898f13221ffc4008aad139e349c45681fb07b604ea011c0010026002c231823500120d740118ae31061008e000800906ba004c005883109421294231823507e6) (ReplayFast.packedGroup 5 0x1ac025802d006600ac116800101ea002418a82310e2e1d942a3898f1332287404681c111962f34527887b0e2232a4005826d00520f7425581a5045d000e00080130ee6001431e801100060fc40048019003e29d44db89af136a2c3c59289cf15b61f8c4cd87bf0042008c2608e471292007474782651425008e00480050022004c00c801f004200043b9800307e218f453a89af139e1f8c3df899b136a2b6c4db88fb0942211400e88ef122a0a6c71082e700de38b2010c087092200840448997177d007e03e80048033006400f40138022004c00f80588043021c04b401f800a00043b7800300220fc40048027044200840228f3d094200f400a8796802700140018011045a0064009809d01ae0d1c0404019800a08b45858000801f07dc0208088800b00440a8801900021dbc00480050daa1c04038882d0e5626bc3118b25003e003c32c401f80e2020c29785050b45006600280090daa00440a885ad0e02026c39586550032155405040198b5a015c0458054800b000400183f100120014008801f003203d422f882d135a26dc4d78bcd149e2c3c4e78c170982019c24e84a1138237ec0a8870100e235a4366872b0c46196451286711436003200cc0110031007e00880050006006422f863e803302040a8870100e200bc047831b016d00460008357000500160048005002201ec33185ad10b63c14366401180021dbc00183f10012129c26389311266232c5e689cf003203d422f8c171bf60c8c50e89bd0022094c1388a1b1b8d004607a8ca91ce2240a002c5ad0002000c1f880090022006407a845f09921194498893311962f3456589cf1bf628740a88701137a168c28686cd0e56188c5128a1b000600043b783f1001228943f18005017224ec2de804f137205ec3d14011800600043b783f100123a5c498893311962f344e7899d002203d422f8c171bf628744de801f0c761e8c4b587df04a632a470d401f8002000c74b876f01ea24c45e6845f1bf628744de8c1707e224cc4e7899d119600240228a251436081a008c00100063a5c49988f50ede0fc4040801100ca028401f82eb06162a52008c049015602dc018803a800700ac0018033004600041fa80090ede1e5c4db89af11f62c944e7899d0fca004404181630126007c68340118056000c01980010ede0c5406540038012070401180010ede0024427802b07ea000c24486d51cda020c3218a75136e26bc47d8b25139e024c1788d07133a1f9401a82650f3235243d1807713c619c44dc8739161a203a001c02300021dbc01583f501ea00dc041864314ea2c4c06389ad136e0044465887b1952034c0018024806f))) (q (ReplayFast.packedGroup 3 0x240248013015201ec05282c1045a117c00a84c51262232c5e682451bf60c8c05e8431120500560018009001600040028007002602a4052804900d601ec1608465094a12841368015108e0b9200ac0010eca2872009c00b000200141f78027002a3b0c7c3801b108e0212003c06b00160014001800100ba0fbc003815100220204053401180160004002802707de08b438b80631682264c227845b094a2bfc30b400b800a000c0008009002e129c00580111f7e3462008c07110961994503400b8012000c034400580060004004802b109a00143b8800b00660c54048400b909a01c416c40058012000c426802b0196) (q (ReplayFast.packedGroup 2 0x2c00480030022129c24e80491ad2003c02e80f508be08b42508001000e1dc453a89ad179a293c17286eb0019003e02480b3132e2eac70a800e8023004c024800b000a009c00083ef000e002404080111f8615dc04384910e2a1c5c01c86e90d3602b4021826700a2065a003c001000a001c035800b0006) (ReplayFast.packedGroup 1 0x1000a000c00880070016002453a80b5001a26dc587805d098e13141ea845f132e141c007400d800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok647461 : (runProg 6 (evenMask 217) (s647461,get4 s647461 0) p647461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  intro h16 h24 h40 h55 h56 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u119 := (R u55 Z2787 55)
  have u53 := (R u63 (R u56 (R u55 Z2789 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2792 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2795 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2796 55) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u127 := (R u63 Z3211 63)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u87 := (R Z3903 u23 23)
  have u33 := Z3905
  have u97 := Z3906
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s647461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3109 63),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z618,Z3898,Z618,Z618⟩,Z1428,Z2177⟩,⟨⟨Z160,Z3351,Z160,Z160⟩,(R Z749 u16 16),Z1538,(R u41 Z2293 41)⟩,⟨⟨Z275,Z3524,Z275,Z275⟩,Z1042,(R Z1762 u97 97),(R u103 Z2417 103)⟩,⟨⟨(R Z480 u9 9),Z3732,(R Z480 u9 9),(R Z480 u9 9)⟩,(R u25 Z1290 25),(R u118 Z1966 118),(R u118 Z2769 118)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3184 u54 54) u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,Z659,Z1447,Z2221⟩,⟨⟨Z185,Z3412,Z185,Z185⟩,Z898,(R u63 Z1557 63),Z2333⟩,⟨⟨Z294,Z3589,Z294,Z294⟩,(R (R Z1118 u24 24) u54 54),Z1828,Z2472⟩,⟨⟨Z512,Z3771,Z512,Z512⟩,(R u89 Z1322 89),(R (R u103 Z2027 103) u119 119),(R Z2970 u57 57)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u63 (R u55 Z3228 55) 63),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z693 u16 16),(R u89 Z1486 89),Z2242⟩,⟨⟨(R u1 Z213 1),Z3441,(R u1 Z213 1),(R u1 Z213 1)⟩,Z936,(R (R Z1628 u24 24) u64 64),Z2358⟩,⟨⟨(R u87 Z334 87),Z3639,(R u87 Z334 87),(R u87 Z334 87)⟩,(R u87 Z1175 87),(R Z1868 u116 116),(R u49 Z2524 49)⟩,⟨⟨Z556,Z3849,Z556,Z556⟩,(R u89 Z1369 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3321,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z720 u80 80),Z1515,Z2266⟩,⟨⟨Z256,Z3488,Z256,Z256⟩,Z1005,Z1712,Z2377⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3677,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R u87 Z1233 87),Z1942,(R u56 Z2639 56)⟩,⟨⟨(R Z590 u16 16),Z3871,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1404,(R u105 Z2144 105),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3140,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z634,Z3907,Z634,Z634⟩,Z1432,(R u41 Z2186 41)⟩,⟨⟨Z173,Z3373,Z173,Z173⟩,Z768,Z1542,(R u105 Z2303 105)⟩,⟨⟨Z282,Z3533,Z282,Z282⟩,(R u87 Z1070 87),(R (R (R Z1788 u33 33) u39 39) u51 51),Z2435⟩,⟨⟨Z496,Z3749,Z496,Z496⟩,(R u25 Z1294 25),(R u118 Z1970 118),(R u118 Z2779 118)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u118 Z3198 118),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z670 u73 73),(R u25 Z1454 25),Z2230⟩,⟨⟨Z189,Z3418,Z189,Z189⟩,(R Z907 u17 17),(R u63 Z1569 63),Z2340⟩,⟨⟨Z299,Z3598,Z299,Z299⟩,Z1122,(R Z1839 u40 40),Z2482⟩,⟨⟨Z529,Z3823,Z529,Z529⟩,Z1341,(R u103 Z2058 103),Z2985⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u63 Z3234 63) u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z697 u16 16),Z1497,Z2254⟩,⟨⟨(R u65 Z227 65),Z3451,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u87 Z968 87),(R (R (R Z1632 u16 16) u24 24) u64 64),Z2365⟩,⟨⟨(R u103 Z341 103),Z3649,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u87 Z1185 87),Z1880,(R u49 Z2531 49)⟩,⟨⟨Z565,Z3855,Z565,Z565⟩,(R u89 Z1379 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),(R (R Z3046 u121 121) u127 127)⟩⟩,⟨⟨⟨Z147,Z3325,Z147,Z147⟩,Z724,Z1519,Z2270⟩,⟨⟨Z260,Z3498,Z260,Z260⟩,(R Z1012 u24 24),Z1726,Z2382⟩,⟨⟨Z398,Z3701,Z398,Z398⟩,Z1241,(R (R Z1948 u40 40) u54 54),Z2643⟩,⟨⟨Z595,Z3876,Z595,Z595⟩,Z1408,(R u105 Z2148 105),Z3084⟩⟩⟩,⟨⟨⟨⟨Z35,Z3158,Z35,Z35⟩,⟨(R Z644 u9 9),Z3915,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1436,(R u105 Z2199 105)⟩,⟨⟨Z177,Z3388,Z177,Z177⟩,(R Z773 u80 80),Z1546,(R u105 Z2314 105)⟩,⟨⟨Z286,Z3557,Z286,Z286⟩,(R u87 Z1082 87),(R u103 Z1798 103),(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z500,Z3760,Z500,Z500⟩,(R u25 Z1298 25),(R u103 Z2012 103),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u118 Z3202 118),(R u65 Z68 65),(R u65 Z68 65)⟩,Z678,(R u25 Z1464 25),Z2234⟩,⟨⟨(R u1 Z195 1),Z3427,(R u1 Z195 1),(R u1 Z195 1)⟩,Z922,(R u87 Z1584 87),Z2344⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z3615,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R u118 Z1128 118),(R Z1844 u40 40),(R Z2486 u80 80)⟩,⟨⟨(R Z538 u9 9),Z3829,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u25 Z1345 25),(R u103 Z2065 103),Z2990⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3309,(R u65 Z116 65),(R u65 Z116 65)⟩,Z705,Z1504,Z2258⟩,⟨⟨(R u65 Z238 65),Z3456,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u87 Z980 87),Z1647,Z2369⟩,⟨⟨(R u103 (R u87 Z346 87) 103),Z3656,(R u103 (R u87 Z346 87) 103),(R u103 (R u87 Z346 87) 103)⟩,(R (R u87 Z1197 87) u119 119),(R u103 Z1900 103),(R u118 (R u113 Z2555 113) 118)⟩,⟨⟨Z579,Z3861,Z579,Z579⟩,(R u89 Z1383 89),(R u41 Z2120 41),Z3060⟩⟩,⟨⟨⟨Z152,Z3330,Z152,Z152⟩,Z740,Z1525,Z2276⟩,⟨⟨Z264,Z3506,Z264,Z264⟩,Z1020,Z1749,Z2389⟩,⟨⟨(R Z403 u80 80),Z3716,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u25 Z1261 25),Z1955,(R u56 Z2647 56)⟩,⟨⟨Z605,Z3880,Z605,Z605⟩,Z1412,(R u105 Z2152 105),Z3094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z3179 u54 54) u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,Z652,Z1440,(R u105 Z2209 105)⟩,⟨⟨Z181,Z3394,Z181,Z181⟩,Z883,Z1551,Z2326⟩,⟨⟨Z290,Z3578,Z290,Z290⟩,Z1095,(R u103 Z1809 103),Z2463⟩,⟨⟨Z505,Z3764,Z505,Z505⟩,(R u89 Z1318 89),(R u103 Z2021 103),Z2946⟩⟩,⟨⟨⟨Z88,(R u63 Z3224 63),Z88,Z88⟩,Z688,(R u89 Z1478 89),Z2238⟩,⟨⟨(R u1 Z206 1),Z3434,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z931 u81 81),(R u87 Z1596 87),Z2348⟩,⟨⟨(R u103 Z330 103),Z3619,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u118 Z1134 118),Z1853,(R u113 Z2507 113)⟩,⟨⟨Z546,Z3842,Z546,Z546⟩,(R u25 Z1355 25),(R Z2082 u120 120),(R Z2997 u121 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3317,(R u65 Z126 65),(R u65 Z126 65)⟩,Z715,Z1511,Z2262⟩,⟨⟨Z249,Z3463,Z249,Z249⟩,Z993,(R Z1655 u80 80),Z2373⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3668,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u87 Z1228 87),(R Z1922 u97 97),(R u113 Z2615 113)⟩,⟨⟨(R Z586 u16 16),Z3865,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1400,(R u41 Z2124 41),Z3068⟩⟩,⟨⟨⟨Z156,Z3337,Z156,Z156⟩,(R Z745 u16 16),Z1534,(R u41 Z2283 41)⟩,⟨⟨Z269,Z3514,Z269,Z269⟩,(R Z1038 u116 116),Z1755,(R u103 Z2410 103)⟩,⟨⟨Z470,Z3724,Z470,Z470⟩,(R u89 Z1277 89),Z1959,(R u118 (R u113 Z2713 113) 118)⟩,⟨⟨(R Z614 u80 80),Z3886,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1418,(R u41 Z2171 41),(R Z3102 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3115,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z620,Z3901,Z620,Z620⟩,Z1429,(R u41 Z2181 41)⟩,⟨⟨Z161,Z3352,Z161,Z161⟩,Z761,Z1539,(R u41 Z2294 41)⟩,⟨⟨Z276,Z3525,Z276,Z276⟩,Z1050,(R Z1763 u97 97),(R u103 Z2423 103)⟩,⟨⟨(R Z481 u9 9),Z3735,(R Z481 u9 9),(R Z481 u9 9)⟩,(R u25 Z1291 25),(R u118 Z1967 118),(R u118 Z2770 118)⟩⟩,⟨⟨⟨Z61,Z3185,Z61,Z61⟩,Z660,(R u25 Z1448 25),Z2223⟩,⟨⟨Z186,Z3413,Z186,Z186⟩,Z901,Z1559,Z2337⟩,⟨⟨Z295,Z3591,Z295,Z295⟩,(R (R Z1119 u24 24) u54 54),Z1832,Z2473⟩,⟨⟨Z517,Z3773,Z517,Z517⟩,(R u89 Z1323 89),(R (R u103 Z2028 103) u119 119),(R Z2971 u57 57)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u63 (R u55 Z3229 55) 63),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z694 u16 16),(R u89 Z1490 89),Z2243⟩,⟨⟨(R u65 Z221 65),Z3445,(R u65 Z221 65),(R u65 Z221 65)⟩,Z944,(R (R Z1629 u16 16) u64 64),Z2359⟩,⟨⟨(R u103 Z335 103),Z3641,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u87 Z1179 87),(R Z1869 u116 116),(R u49 Z2525 49)⟩,⟨⟨Z557,Z3850,Z557,Z557⟩,(R u89 Z1370 89),(R u105 Z2101 105),Z3033⟩⟩,⟨⟨⟨Z139,Z3322,Z139,Z139⟩,(R Z721 u80 80),Z1516,Z2267⟩,⟨⟨Z257,Z3493,Z257,Z257⟩,Z1009,Z1723,Z2378⟩,⟨⟨Z386,Z3679,Z386,Z386⟩,(R u87 Z1235 87),(R (R Z1945 u40 40) u54 54),(R u56 Z2640 56)⟩,⟨⟨(R Z591 u16 16),Z3873,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1405,(R u105 Z2145 105),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3141,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z639 u9 9),Z3908,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1433,Z2195⟩,⟨⟨Z174,Z3375,Z174,Z174⟩,Z769,Z1543,(R u105 Z2307 105)⟩,⟨⟨Z283,Z3534,Z283,Z283⟩,(R u87 Z1071 87),(R (R (R Z1791 u33 33) u39 39) u51 51),Z2436⟩,⟨⟨Z497,Z3756,Z497,Z497⟩,(R u25 Z1295 25),Z1972,(R u118 Z2780 118)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u118 Z3199 118),(R u65 Z65 65),(R u65 Z65 65)⟩,Z671,(R u25 Z1458 25),Z2231⟩,⟨⟨Z190,Z3420,Z190,Z190⟩,(R Z908 u17 17),(R u63 Z1572 63),Z2341⟩,⟨⟨Z300,Z3601,Z300,Z300⟩,(R u118 Z1125 118),(R Z1840 u40 40),(R Z2483 u80 80)⟩,⟨⟨Z530,Z3826,Z530,Z530⟩,(R u25 Z1342 25),(R u103 Z2060 103),Z2986⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3302,(R u1 Z104 1),(R u1 Z104 1)⟩,Z702,Z1500,Z2255⟩,⟨⟨(R u65 Z231 65),Z3452,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u87 Z969 87),Z1636,Z2366⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z3651,(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,(R u87 Z1186 87),(R (R (R Z1894 u33 33) u39 39) u53 53),(R u49 Z2532 49)⟩,⟨⟨Z567,Z3857,Z567,Z567⟩,(R u89 Z1380 89),Z2117,(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨⟨Z148,Z3326,Z148,Z148⟩,Z735,Z1520,Z2271⟩,⟨⟨Z261,Z3500,Z261,Z261⟩,(R Z1014 u24 24),(R Z1733 u33 33),(R u63 Z2385 63)⟩,⟨⟨(R Z400 u80 80),Z3703,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1244,(R Z1949 u54 54),Z2644⟩,⟨⟨Z599,Z3877,Z599,Z599⟩,Z1409,(R u105 Z2149 105),Z3085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3164,(R u1 Z37 1),(R u1 Z37 1)⟩,Z646,Z1437,(R u105 Z2200 105)⟩,⟨⟨Z178,Z3390,Z178,Z178⟩,(R Z774 u80 80),Z1548,(R u105 Z2315 105)⟩,⟨⟨Z287,Z3559,Z287,Z287⟩,(R u87 Z1083 87),Z1800,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z501,Z3761,Z501,Z501⟩,(R u89 Z1315 89),(R u103 Z2014 103),(R (R u118 Z2784 118) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3203,(R u65 Z70 65),(R u65 Z70 65)⟩,Z679,(R u25 Z1466 25),Z2235⟩,⟨⟨(R u1 Z199 1),Z3428,(R u1 Z199 1),(R u1 Z199 1)⟩,Z923,Z1585,Z2345⟩,⟨⟨(R (R Z326 u23 23) u39 39),Z3616,(R (R Z326 u23 23) u39 39),(R (R Z326 u23 23) u39 39)⟩,Z1129,Z1846,(R Z2487 u80 80)⟩,⟨⟨Z543,Z3830,Z543,Z543⟩,(R u25 Z1352 25),Z2067,Z2991⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3311 u120 120) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,Z706,Z1508,Z2259⟩,⟨⟨(R u65 Z239 65),Z3458,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u87 Z981 87),Z1650,Z2370⟩,⟨⟨Z353,Z3660,Z353,Z353⟩,(R (R u87 Z1198 87) u119 119),(R u103 Z1901 103),(R u113 Z2556 113)⟩,⟨⟨Z580,Z3862,Z580,Z580⟩,Z1392,(R u41 Z2121 41),Z3062⟩⟩,⟨⟨⟨Z153,Z3331,Z153,Z153⟩,Z741,Z1528,(R u41 Z2277 41)⟩,⟨⟨Z266,Z3509,Z266,Z266⟩,Z1027,Z1750,(R u63 Z2392 63)⟩,⟨⟨(R Z404 u80 80),Z3719,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u118 Z1956 118),Z2648⟩,⟨⟨Z607,Z3881,Z607,Z607⟩,Z1413,(R u105 Z2153 105),(R Z3099 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z3180 u54 54) u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,Z653,Z1441,(R u105 Z2210 105)⟩,⟨⟨Z182,Z3395,Z182,Z182⟩,Z894,Z1552,Z2329⟩,⟨⟨Z291,Z3581,Z291,Z291⟩,Z1112,(R u103 Z1810 103),Z2464⟩,⟨⟨(R Z507 u73 73),Z3765,(R Z507 u73 73),(R Z507 u73 73)⟩,(R u89 Z1319 89),(R (R u103 Z2024 103) u119 119),Z2957⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 (R u55 Z3225 55) 63),(R u1 Z89 1),(R u1 Z89 1)⟩,Z689,(R u89 Z1479 89),Z2239⟩,⟨⟨(R u1 Z207 1),Z3436,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z932 u81 81),(R Z1602 u127 127),Z2349⟩,⟨⟨Z331,Z3620,Z331,Z331⟩,(R u118 Z1136 118),(R Z1865 u116 116),(R u113 Z2511 113)⟩,⟨⟨Z547,Z3845,Z547,Z547⟩,(R u25 Z1357 25),(R u41 Z2085 41),Z2999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3318,(R u65 Z127 65),(R u65 Z127 65)⟩,Z716,Z1512,Z2263⟩,⟨⟨Z250,Z3464,Z250,Z250⟩,Z998,(R Z1656 u80 80),Z2374⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3670,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u87 Z1229 87),Z1924,(R u113 Z2616 113)⟩,⟨⟨(R Z587 u16 16),Z3866,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1401,(R u41 Z2125 41),Z3072⟩⟩,⟨⟨⟨Z157,Z3339,Z157,Z157⟩,(R Z746 u16 16),Z1535,(R u41 Z2287 41)⟩,⟨⟨Z270,Z3515,Z270,Z270⟩,(R Z1039 u116 116),Z1756,Z2412⟩,⟨⟨Z471,Z3725,Z471,Z471⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u118 Z1960 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨⟨Z615,Z3893,Z615,Z615⟩,Z1425,(R u41 Z2172 41),(R Z3103 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3130 u53 53) u57 57),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z621,Z3902,Z621,Z621⟩,Z1430,(R u41 Z2183 41)⟩,⟨⟨Z165,Z3355,Z165,Z165⟩,Z762,Z1540,(R u41 Z2295 41)⟩,⟨⟨Z277,Z3528,Z277,Z277⟩,(R (R (R Z1065 u17 17) u23 23) u53 53),Z1765,(R u103 Z2426 103)⟩,⟨⟨(R Z483 u9 9),Z3745,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u25 Z1292 25),Z1968,(R u118 Z2777 118)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u118 Z3186 118),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z666 u73 73),(R u25 Z1452 25),Z2228⟩,⟨⟨Z187,Z3415,Z187,Z187⟩,Z902,(R u63 Z1560 63),Z2338⟩,⟨⟨Z296,Z3594,Z296,Z296⟩,(R Z1120 u54 54),Z1834,Z2475⟩,⟨⟨Z518,Z3774,Z518,Z518⟩,(R u89 Z1324 89),(R (R u103 Z2029 103) u119 119),Z2983⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z3230 63),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z695 u16 16),(R u89 Z1491 89),Z2245⟩,⟨⟨(R u65 Z225 65),Z3446,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z962 u17 17) u23 23) u51 51),(R (R (R Z1630 u16 16) u24 24) u64 64),Z2363⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z3644,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,(R u87 Z1180 87),(R Z1870 u116 116),(R u49 Z2526 49)⟩,⟨⟨(R Z562 u73 73),Z3852,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1371 89),(R u105 Z2102 105),Z3034⟩⟩,⟨⟨⟨Z141,Z3323,Z141,Z141⟩,Z722,Z1517,Z2268⟩,⟨⟨Z258,Z3495,Z258,Z258⟩,(R Z1010 u24 24),Z1724,Z2379⟩,⟨⟨Z392,Z3697,Z392,Z392⟩,Z1238,(R Z1946 u40 40),(R u56 Z2641 56)⟩,⟨⟨Z593,Z3874,Z593,Z593⟩,Z1406,(R u105 Z2146 105),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3152 u121 121) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z640 u9 9),Z3910,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1434,(R u105 Z2197 105)⟩,⟨⟨Z175,Z3384,Z175,Z175⟩,(R Z771 u80 80),Z1544,(R u105 Z2309 105)⟩,⟨⟨Z284,Z3553,Z284,Z284⟩,(R u87 Z1072 87),(R u103 Z1796 103),(R (R Z2456 u40 40) u64 64)⟩,⟨⟨Z498,Z3758,Z498,Z498⟩,(R u25 Z1296 25),(R u103 Z2005 103),(R (R u118 Z2781 118) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3200,(R u65 Z66 65),(R u65 Z66 65)⟩,Z676,(R u25 Z1459 25),Z2232⟩,⟨⟨Z191,Z3422,Z191,Z191⟩,Z920,(R u87 Z1581 87),Z2342⟩,⟨⟨Z302,Z3613,Z302,Z302⟩,Z1126,(R Z1841 u40 40),(R Z2484 u80 80)⟩,⟨⟨Z531,Z3827,Z531,Z531⟩,(R u25 Z1343 25),(R u103 Z2061 103),Z2987⟩⟩,⟨⟨⟨Z113,Z3303,Z113,Z113⟩,Z703,Z1502,Z2256⟩,⟨⟨(R u65 Z232 65),Z3454,(R u65 Z232 65),(R u65 Z232 65)⟩,Z972,Z1639,Z2367⟩,⟨⟨(R u103 Z344 103),Z3653,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u87 Z1195 87),(R (R (R Z1897 u33 33) u39 39) u53 53),(R u118 (R u113 Z2553 113) 118)⟩,⟨⟨Z568,Z3859,Z568,Z568⟩,(R u89 Z1381 89),(R u41 Z2118 41),(R (R Z3051 u121 121) u127 127)⟩⟩,⟨⟨⟨Z150,Z3327,Z150,Z150⟩,Z738,Z1521,Z2272⟩,⟨⟨Z262,Z3503,Z262,Z262⟩,(R Z1015 u24 24),(R Z1736 u33 33),Z2386⟩,⟨⟨(R Z401 u80 80),Z3704,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1253 u120 120),(R (R Z1950 u40 40) u54 54),(R u56 Z2645 56)⟩,⟨⟨Z600,Z3878,Z600,Z600⟩,Z1410,(R u105 Z2150 105),Z3088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3165,(R u1 Z38 1),(R u1 Z38 1)⟩,Z647,Z1438,(R u105 Z2207 105)⟩,⟨⟨Z179,Z3392,Z179,Z179⟩,(R Z775 u80 80),Z1549,(R u105 Z2320 105)⟩,⟨⟨Z288,Z3560,Z288,Z288⟩,(R u87 Z1084 87),Z1801,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z503,Z3762,Z503,Z503⟩,(R u89 Z1316 89),(R u103 Z2016 103),(R (R u118 Z2786 118) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3207,(R u65 Z71 65),(R u65 Z71 65)⟩,Z680,Z1471,Z2236⟩,⟨⟨(R u1 Z200 1),Z3432,(R u1 Z200 1),(R u1 Z200 1)⟩,Z924,(R u87 Z1587 87),Z2346⟩,⟨⟨Z328,Z3617,Z328,Z328⟩,(R u118 Z1130 118),Z1848,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u51 51) u53 53) u57 57)⟩,⟨⟨Z544,Z3831,Z544,Z544⟩,(R u25 Z1353 25),Z2069,(R Z2993 u121 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3312 u120 120) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,Z707,Z1509,Z2260⟩,⟨⟨Z244,Z3460,Z244,Z244⟩,(R Z986 u81 81),(R Z1653 u80 80),Z2371⟩,⟨⟨Z354,Z3665,Z354,Z354⟩,(R (R u87 Z1199 87) u119 119),(R u103 Z1912 103),(R u113 Z2557 113)⟩,⟨⟨Z581,Z3863,Z581,Z581⟩,Z1394,(R u41 Z2122 41),Z3066⟩⟩,⟨⟨⟨Z154,Z3333,Z154,Z154⟩,Z742,Z1529,(R u41 Z2281 41)⟩,⟨⟨Z267,Z3510,Z267,Z267⟩,Z1036,Z1751,(R u63 Z2398 63)⟩,⟨⟨(R Z405 u80 80),Z3721,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u89 Z1272 89),Z1957,(R Z2652 u51 51)⟩,⟨⟨(R Z612 u80 80),Z3884,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1414,Z2169,(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3181 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,Z654,Z1442,(R u105 Z2211 105)⟩,⟨⟨Z183,Z3397,Z183,Z183⟩,Z895,Z1553,Z2331⟩,⟨⟨Z292,Z3582,Z292,Z292⟩,(R Z1116 u24 24),(R Z1815 u97 97),Z2467⟩,⟨⟨(R Z509 u73 73),Z3767,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u89 Z1320 89),(R u103 Z2025 103),Z2958⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u63 (R u55 Z3226 55) 63),(R u1 Z90 1),(R u1 Z90 1)⟩,Z690,(R u89 Z1484 89),Z2240⟩,⟨⟨(R u1 Z211 1),Z3437,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z933 u81 81),Z1606,Z2354⟩,⟨⟨(R u87 Z332 87),Z3632,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u118 Z1139 118),Z1866,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z548,Z3847,Z548,Z548⟩,Z1366,(R u41 Z2086 41),(R u63 Z3005 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3319,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z718 u80 80),Z1513,Z2264⟩,⟨⟨Z251,Z3465,Z251,Z251⟩,Z1003,(R Z1657 u80 80),Z2375⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3672,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R u87 Z1230 87),Z1931,(R u113 Z2617 113)⟩,⟨⟨(R Z588 u16 16),Z3868,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1402,(R u41 Z2126 41),(R Z3073 u64 64)⟩⟩,⟨⟨⟨Z158,Z3341,Z158,Z158⟩,(R Z747 u16 16),Z1536,(R u41 Z2288 41)⟩,⟨⟨Z272,Z3521,Z272,Z272⟩,(R Z1040 u116 116),Z1757,(R u103 Z2413 103)⟩,⟨⟨Z472,Z3726,Z472,Z472⟩,Z1288,(R u118 Z1964 118),(R u113 Z2726 113)⟩,⟨⟨(R Z616 u80 80),Z3896,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1426,(R u41 Z2173 41),(R Z3104 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3139,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z622,Z3904,Z622,Z622⟩,Z1431,(R u41 Z2185 41)⟩,⟨⟨Z172,Z3372,Z172,Z172⟩,Z763,Z1541,Z2300⟩,⟨⟨Z281,Z3531,Z281,Z281⟩,(R (R (R Z1068 u17 17) u23 23) u53 53),Z1774,(R Z2431 u127 127)⟩,⟨⟨(R Z484 u9 9),Z3746,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u25 Z1293 25),(R u118 Z1969 118),(R u118 Z2778 118)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3197,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z669 u73 73),(R u25 Z1453 25),Z2229⟩,⟨⟨Z188,Z3417,Z188,Z188⟩,(R Z905 u17 17),(R u63 Z1563 63),Z2339⟩,⟨⟨Z297,Z3595,Z297,Z297⟩,(R (R Z1121 u24 24) u54 54),Z1838,Z2478⟩,⟨⟨Z519,Z3794,Z519,Z519⟩,Z1340,(R u103 Z2057 103),Z2984⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 (R u55 Z3231 55) 63),(R u1 Z102 1),(R u1 Z102 1)⟩,Z696,(R u89 Z1492 89),Z2247⟩,⟨⟨(R u65 Z226 65),Z3447,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u87 Z967 87),(R (R (R Z1631 u16 16) u24 24) u64 64),Z2364⟩,⟨⟨(R u87 Z340 87),Z3647,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u87 Z1182 87),Z1871,(R u49 Z2530 49)⟩,⟨⟨(R Z564 u73 73),Z3854,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1378 89),(R u105 Z2106 105),Z3035⟩⟩,⟨⟨⟨Z146,Z3324,Z146,Z146⟩,(R Z723 u80 80),Z1518,Z2269⟩,⟨⟨Z259,Z3496,Z259,Z259⟩,(R Z1011 u24 24),Z1725,Z2381⟩,⟨⟨Z395,Z3699,Z395,Z395⟩,Z1239,(R (R Z1947 u40 40) u54 54),Z2642⟩,⟨⟨Z594,Z3875,Z594,Z594⟩,Z1407,(R u105 Z2147 105),Z3082⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R Z3157 u121 121) u127 127),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z643 u9 9),Z3914,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1435,(R u105 Z2198 105)⟩,⟨⟨Z176,Z3385,Z176,Z176⟩,(R Z772 u80 80),Z1545,(R u105 Z2313 105)⟩,⟨⟨Z285,Z3555,Z285,Z285⟩,Z1076,(R u103 Z1797 103),(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z499,Z3759,Z499,Z499⟩,(R u25 Z1297 25),(R u103 Z2010 103),(R (R u118 Z2782 118) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u118 Z3201 118),(R u65 Z67 65),(R u65 Z67 65)⟩,Z677,(R u25 Z1460 25),Z2233⟩,⟨⟨Z194,Z3424,Z194,Z194⟩,Z921,Z1582,Z2343⟩,⟨⟨Z305,Z3614,Z305,Z305⟩,Z1127,(R Z1843 u40 40),(R Z2485 u80 80)⟩,⟨⟨(R Z536 u9 9),Z3828,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u25 Z1344 25),(R u103 Z2063 103),Z2988⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3306,(R u65 Z115 65),(R u65 Z115 65)⟩,Z704,Z1503,Z2257⟩,⟨⟨(R u65 Z237 65),Z3455,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u87 Z979 87),Z1645,Z2368⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z3654,(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,(R (R u87 Z1196 87) u119 119),(R u103 Z1899 103),(R u118 (R u113 Z2554 113) 118)⟩,⟨⟨Z573,Z3860,Z573,Z573⟩,(R u89 Z1382 89),(R u41 Z2119 41),Z3052⟩⟩,⟨⟨⟨Z151,Z3328,Z151,Z151⟩,Z739,Z1523,Z2273⟩,⟨⟨Z263,Z3505,Z263,Z263⟩,Z1018,(R Z1737 u33 33),(R u63 Z2388 63)⟩,⟨⟨Z402,Z3706,Z402,Z402⟩,(R u25 Z1257 25),(R u118 Z1953 118),(R u56 Z2646 56)⟩,⟨⟨Z601,Z3879,Z601,Z601⟩,Z1411,(R u105 Z2151 105),Z3090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3177,(R u1 Z39 1),(R u1 Z39 1)⟩,Z648,Z1439,(R u105 Z2208 105)⟩,⟨⟨Z180,Z3393,Z180,Z180⟩,Z776,Z1550,(R u105 Z2321 105)⟩,⟨⟨Z289,Z3561,Z289,Z289⟩,(R Z1093 u81 81),(R u103 Z1808 103),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨Z504,Z3763,Z504,Z504⟩,(R u89 Z1317 89),(R u103 Z2018 103),(R (R u56 (R (R (R Z2866 u24 24) u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨⟨Z87,(R u63 (R u55 Z3222 55) 63),Z87,Z87⟩,Z681,(R u89 Z1474 89),Z2237⟩,⟨⟨(R u1 Z205 1),Z3433,(R u1 Z205 1),(R u1 Z205 1)⟩,Z925,(R u87 Z1593 87),Z2347⟩,⟨⟨(R u87 Z329 87),Z3618,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u118 Z1131 118),Z1851,(R u113 Z2506 113)⟩,⟨⟨Z545,Z3832,Z545,Z545⟩,(R u25 Z1354 25),Z2074,(R Z2996 u121 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3314 u120 120) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,Z714,Z1510,Z2261⟩,⟨⟨Z247,Z3462,Z247,Z247⟩,Z989,Z1654,Z2372⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3666,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R (R u87 Z1200 87) u119 119),(R u103 Z1913 103),(R u113 Z2558 113)⟩,⟨⟨Z585,Z3864,Z585,Z585⟩,Z1399,(R u41 Z2123 41),Z3067⟩⟩,⟨⟨⟨Z155,Z3335,Z155,Z155⟩,Z744,Z1530,(R u41 Z2282 41)⟩,⟨⟨Z268,Z3512,Z268,Z268⟩,(R Z1037 u116 116),Z1753,(R u63 Z2401 63)⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,(R u89 Z1273 89),(R u118 Z1958 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨⟨(R Z613 u80 80),Z3885,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1416,Z2170,Z3101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3182 u54 54) u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,Z658,Z1444,(R u105 Z2212 105)⟩,⟨⟨Z184,Z3399,Z184,Z184⟩,Z896,Z1556,Z2332⟩,⟨⟨Z293,Z3585,Z293,Z293⟩,(R (R Z1117 u24 24) u54 54),Z1818,Z2469⟩,⟨⟨(R Z510 u73 73),Z3769,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u89 Z1321 89),(R (R u103 Z2026 103) u119 119),Z2959⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3227 63),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z692 u16 16),(R u89 Z1485 89),Z2241⟩,⟨⟨(R u1 Z212 1),Z3439,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z934 u81 81),Z1607,Z2357⟩,⟨⟨(R u103 Z333 103),Z3637,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1142,(R Z1867 u116 116),Z2522⟩,⟨⟨Z555,Z3848,Z555,Z555⟩,(R u89 Z1368 89),(R u41 Z2090 41),(R u63 Z3006 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3320,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z719 u80 80),Z1514,Z2265⟩,⟨⟨Z255,Z3467,Z255,Z255⟩,Z1004,(R Z1658 u80 80),Z2376⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3675,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R u87 Z1232 87),Z1933,(R (R Z2626 u116 116) u119 119)⟩,⟨⟨Z589,Z3870,Z589,Z589⟩,Z1403,(R u41 Z2127 41),(R Z3074 u64 64)⟩⟩,⟨⟨⟨Z159,Z3343,Z159,Z159⟩,(R Z748 u16 16),Z1537,(R u41 Z2289 41)⟩,⟨⟨Z273,Z3522,Z273,Z273⟩,(R Z1041 u116 116),(R Z1761 u97 97),Z2415⟩,⟨⟨Z475,Z3729,Z475,Z475⟩,(R u25 Z1289 25),Z1965,(R u118 Z2768 118)⟩,⟨⟨(R Z617 u80 80),Z3897,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1427,(R u41 Z2174 41),(R u63 Z3108 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p647461 ok647461)
