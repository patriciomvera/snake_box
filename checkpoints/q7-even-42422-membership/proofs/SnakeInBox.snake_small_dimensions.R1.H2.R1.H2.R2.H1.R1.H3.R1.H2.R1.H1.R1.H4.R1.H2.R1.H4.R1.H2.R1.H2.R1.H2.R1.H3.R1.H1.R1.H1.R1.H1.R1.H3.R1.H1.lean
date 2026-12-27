import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s700168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123709890928797) (lf 57349) (lf 57349)) (node (lf 31337759301641) (lf 8389566557) (lf 31337759301641) (lf 31337759301641)) (node (lf 97318524493969) (lf 3506535) (lf 97318524493969) (lf 97318524493969)) (lf 1477229061188648968)) (node (node (lf 92918464454791) (lf 15705358564) (lf 92918464454791) (lf 92918464454791)) (node (lf 10478164998020038606860) (lf 3547567) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 16577454263) (lf 990904631520952460)) (node (node (lf 112710479093899) (lf 109412288176133265261412394) (lf 112710479093899) (lf 112710479093899)) (node (lf 125906229502117) (lf 3457321) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311931) (lf 14631485652)) (node (node (lf 114910844559503) (lf 13724936103172250566708) (lf 114910844559503) (lf 114910844559503)) (node (lf 129205167055019) (lf 3408201) (lf 129205167055019) (lf 129205167055019)) (lf 1581121) (lf 136903762043081))) (node (node (node (lf 9463472261) (lf 53332690034719) (lf 9463472261) (lf 9463472261)) (node (lf 119307280507017) (lf 16846348527) (lf 119307280507017) (lf 119307280507017)) (node (lf 8855234388183685070992) (lf 3539313) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979623499)) (node (node (lf 7379454317793297612932) (lf 7986864231) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8117414155484147122316) (lf 3457297) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 66524279119913) (lf 122609573945547)) (node (node (lf 7527046286980775231620) (lf 62129722662957) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10847144912193109417990) (lf 3440943) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 106115557187757) (lf 14832804037)) (node (node (lf 46732801155093) (lf 2023543) (lf 46732801155093) (lf 46732801155093)) (node (lf 11068532865973856059428) (lf 3408207) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 42336097181701) (lf 9150562459341049888920))) (node (node (node (lf 2617434119) (lf 123710025097375) (lf 2617434119) (lf 2617434119)) (node (lf 50031738724379) (lf 8389599297) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074917) (lf 3187075) (lf 4094074917) (lf 4094074917)) (lf 129206509461643)) (node (node (lf 11476770955) (lf 16712081639) (lf 11476770955) (lf 11476770955)) (node (lf 10551960982613777399822) (lf 3424537) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 136902151184565) (lf 114912858317001)) (node (node (lf 43432789794823) (lf 61030076637231) (lf 43432789794823) (lf 43432789794823)) (node (lf 1333088032240467976) (lf 3473719) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 7084401006900703232156) (lf 14967054551)) (node (node (lf 954848893111279748) (lf 66528440164409) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 846773498580074636) (lf 3178841) (lf 846773498580074636) (lf 846773498580074636)) (lf 1026937276696404100) (lf 16846151899))) (node (node (node (lf 22541129293831) (lf 123710025212113) (lf 22541129293831) (lf 22541129293831)) (node (lf 981886983818403978) (lf 3219847) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1499191) (lf 3342721) (lf 1499191) (lf 1499191)) (lf 12249124504285601153092)) (node (node (lf 15944059559941) (lf 1117024664420122792) (lf 15944059559941) (lf 15944059559941)) (node (lf 999903581552427150) (lf 3408159) (lf 999903581552427150) (lf 999903581552427150)) (lf 3959775259) (lf 132506252353737)) (node (node (lf 113810124955783) (lf 131407411798191) (lf 113810124955783) (lf 113810124955783)) (node (lf 58827026571307) (lf 3440961) (lf 58827026571307) (lf 58827026571307)) (lf 106115691405471) (lf 66526426882073)) (node (node (lf 87421443301511) (lf 1702428837122228314) (lf 87421443301511) (lf 87421443301511)) (node (lf 97318524510351) (lf 3490145) (lf 97318524510351) (lf 97318524510351)) (lf 127007486189767) (lf 68725987057741)))) (node (node (node (node (lf 1106053) (lf 139103053717709) (lf 1106053) (lf 1106053)) (node (lf 48929945329673) (lf 68727329366077) (lf 48929945329673) (lf 48929945329673)) (node (lf 132503030849681) (lf 3244397) (lf 132503030849681) (lf 132503030849681)) (lf 13490512009)) (node (node (lf 84122371432581) (lf 7315693605) (lf 84122371432581) (lf 84122371432581)) (node (lf 103914386186389) (lf 3490055) (lf 103914386186389) (lf 103914386186389)) (lf 9076653869361651826838) (lf 61028197556295)) (node (node (lf 112709673787525) (lf 16846250187) (lf 112709673787525) (lf 112709673787525)) (node (lf 1026919682362613892) (lf 3244331) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 35738221977645) (lf 7852466261)) (node (node (lf 114910844559497) (lf 139104933028069) (lf 114910844559497) (lf 114910844559497)) (node (lf 1053944579064422538) (lf 3539273) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1441187619047702584) (lf 136904298930389))) (node (node (node (lf 10000375941) (lf 52232909873183) (lf 10000375941) (lf 10000375941)) (node (lf 828746454143238280) (lf 16846282943) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 483381) (lf 3277173) (lf 483381) (lf 483381)) (lf 58829174300683)) (node (node (lf 1006739467) (lf 7986798631) (lf 1006739467) (lf 1006739467)) (node (lf 34636696870935) (lf 3195157) (lf 34636696870935) (lf 34636696870935)) (lf 66524816023577) (lf 131405666967695)) (node (node (lf 25839664226315) (lf 68726792429645) (lf 25839664226315) (lf 25839664226315)) (node (lf 100617059360903) (lf 3162419) (lf 100617059360903) (lf 100617059360903)) (lf 139100906021037) (lf 14295802005)) (node (node (lf 10182836931263069331460) (lf 1684412239321022518) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11068532865973856010252) (lf 3539279) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 46734412128261) (lf 6241869851))) (node (node (node (lf 9597689991) (lf 14967070879) (lf 9597689991) (lf 9597689991)) (node (lf 10404369013426366930954) (lf 8121098337) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 93091568025198314593222676) (lf 3277179) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1053962173398212746)) (node (node (lf 13624270987) (lf 16711999657) (lf 13624270987) (lf 13624270987)) (node (lf 105014032031895) (lf 3162395) (lf 105014032031895) (lf 105014032031895)) (lf 106115288604825) (lf 123709085573321)) (node (node (lf 87420906365067) (lf 13503516619794991923246) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716705222823) (lf 3359035) (lf 101716705222823) (lf 101716705222823)) (lf 9298023808193998979228) (lf 14967038151)) (node (node (lf 17044108140551) (lf 16712130805) (lf 17044108140551) (lf 17044108140551)) (node (lf 34637770743823) (lf 3440987) (lf 34637770743823) (lf 34637770743823)) (lf 56630151028807) (lf 16846119067))) (node (node (node (lf 40134925950983) (lf 1013431976714764496) (lf 40134925950983) (lf 40134925950983)) (node (lf 33537051025429) (lf 3285391) (lf 33537051025429) (lf 33537051025429)) (node (lf 7986421815) (lf 1294366) (lf 7986421815) (lf 7986421815)) (lf 12249124504285601103884)) (node (node (lf 42333143965709) (lf 1117024664285675688) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741763391493) (lf 3522847) (lf 24741763391493) (lf 24741763391493)) (lf 12685107355) (lf 8855446076609906966728)) (node (node (lf 7600842263877932630150) (lf 16040714415) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32438747488267) (lf 3547567) (lf 32438747488267) (lf 32438747488267)) (lf 12953575607) (lf 66526426865737)) (node (node (lf 118207768879239) (lf 16980599003) (lf 118207768879239) (lf 118207768879239)) (node (lf 131403384971407) (lf 3195235) (lf 131403384971407) (lf 131403384971407)) (lf 1035941177416278150) (lf 51132995575837)))) (node (node (node (node (lf 1089541) (lf 9298167940976811344076) (lf 1089541) (lf 1089541)) (node (lf 10330573011789929414664) (lf 139105067245757) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106114751766673) (lf 3285391) (lf 106114751766673) (lf 106114751766673)) (lf 13490495625)) (node (node (lf 110511187370117) (lf 13134604257418382180388) (lf 110511187370117) (lf 110511187370117)) (node (lf 103914386137229) (lf 3457291) (lf 103914386137229) (lf 103914386137229)) (lf 66524816023607) (lf 61029271330887)) (node (node (lf 95118293049477) (lf 68727060930667) (lf 95118293049477) (lf 95118293049477)) (node (lf 56628003282983) (lf 3375405) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311917) (lf 7852433477)) (node (node (lf 936845489248256136) (lf 136905641074869) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 59926403964965) (lf 3293515) (lf 59926403964965) (lf 59926403964965)) (lf 869299194305118384) (lf 136903762026649))) (node (node (node (lf 13221666949) (lf 12913148743045081579550) (lf 13221666949) (lf 13221666949)) (node (lf 972878684850667656) (lf 16040845503) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1532085) (lf 3228023) (lf 1532085) (lf 1532085)) (lf 120410416455883)) (node (node (lf 2885804043) (lf 2023655) (lf 2885804043) (lf 2885804043)) (node (lf 52231030431771) (lf 3326229) (lf 52231030431771) (lf 52231030431771)) (lf 106115288719529) (lf 131405532717199)) (node (node (lf 43431850270727) (lf 110016824881924623630630956) (lf 43431850270727) (lf 43431850270727)) (node (lf 1035927981531652230) (lf 3309875) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 139101174472885) (lf 6376071255)) (node (node (lf 86321931657349) (lf 16712130775) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915460059277) (lf 3277139) (lf 103915460059277) (lf 103915460059277)) (lf 11953940565911115702276) (lf 8255135819))) (node (node (node (lf 11208351879) (lf 14966972575) (lf 11208351879) (lf 11208351879)) (node (lf 120407194837147) (lf 1729450434685173856) (lf 120407194837147) (lf 120407194837147)) (node (lf 16443187381) (lf 3416479) (lf 16443187381) (lf 16443187381)) (lf 42336231399437)) (node (node (lf 7453250302387237781643) (lf 16175112361) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105014031999119) (lf 3326235) (lf 105014031999119) (lf 105014031999119)) (lf 7084382990303170461848) (lf 123709085573265)) (node (node (lf 96216999387271) (lf 16175194343) (lf 96216999387271) (lf 96216999387271)) (node (lf 11342749833) (lf 3178813) (lf 11342749833) (lf 11342749833)) (lf 35738356211759) (lf 16577650839)) (node (node (lf 47830433718279) (lf 16712130745) (lf 47830433718279) (lf 47830433718279)) (node (lf 61027123585063) (lf 3244383) (lf 61027123585063) (lf 61027123585063)) (lf 56629748359175) (lf 68725987057755))) (node (node (node (lf 22541666164741) (lf 123709823844560) (lf 22541666164741) (lf 22541666164741)) (node (lf 51131384569883) (lf 3350935) (lf 51131384569883) (lf 51131384569883)) (node (lf 7986405399) (lf 1572928) (lf 7986405399) (lf 7986405399)) (lf 121509793849485)) (node (node (lf 42334217674757) (lf 7315742795) (lf 42334217674757) (lf 42334217674757)) (node (lf 55528088969221) (lf 3326245) (lf 55528088969221) (lf 55528088969221)) (lf 16845889723) (lf 8855446076609772716176)) (node (node (lf 1224988445433233416) (lf 202317723713644) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 10994736881380318601226) (lf 3293509) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 105015911243935) (lf 53332287234073)) (node (node (lf 118209782210711) (lf 139105067032763) (lf 118209782210711) (lf 118209782210711)) (node (lf 8781505959783715651726) (lf 3342691) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 40136939708425) (lf 123709890977997)))) (node (node (node (node (lf 2483200005) (lf 9298154428528259072156) (lf 2483200005) (lf 2483200005)) (node (lf 84122774184073) (lf 139105000128700) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607913) (lf 3441009) (lf 132504104607913) (lf 132504104607913)) (lf 1663051)) (node (node (lf 110512261243017) (lf 16443547845) (lf 110512261243017) (lf 110512261243017)) (node (lf 846763051944411276) (lf 3211535) (lf 846763051944411276) (lf 846763051944411276)) (lf 35737953542185) (lf 12322848423038629232654)) (node (node (lf 6346382602072256233604) (lf 68726792478765) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 56628540203047) (lf 3506477) (lf 56628540203047) (lf 56628540203047)) (lf 68723570810909) (lf 14832836821)) (node (node (lf 29139004497941) (lf 1135043461982748884) (lf 29139004497941) (lf 29139004497941)) (node (lf 59927477723173) (lf 3457357) (lf 59927477723173) (lf 59927477723173)) (lf 106115490054320) (lf 136903761928345))) (node (node (node (lf 1543577607) (lf 123710025162959) (lf 1543577607) (lf 1543577607)) (node (lf 32437673631771) (lf 137454927200446) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094107701) (lf 3342711) (lf 4094107701) (lf 4094107701)) (lf 120410282221707)) (node (node (lf 5033517067) (lf 16040911047) (lf 5033517067) (lf 5033517067)) (node (lf 52231030431759) (lf 3293463) (lf 52231030431759) (lf 52231030431759)) (lf 136901614297257) (lf 8781587041621250719886)) (node (node (lf 25840603750411) (lf 62129856929839) (lf 25840603750411) (lf 25840603750411)) (node (lf 31338833174537) (lf 3506485) (lf 31338833174537) (lf 31338833174537)) (lf 103915996946589) (lf 7986733143)) (node (node (lf 117108257235077) (lf 16577781943) (lf 117108257235077) (lf 117108257235077)) (node (lf 846773498580123812) (lf 3473749) (lf 846773498580123812) (lf 846773498580123812)) (lf 117111478853765) (lf 14832853195))) (node (node (node (lf 13356032135) (lf 6510338137) (lf 13356032135) (lf 13356032135)) (node (lf 102815008776331) (lf 1729448235124916288) (lf 102815008776331) (lf 102815008776331)) (node (lf 12148056213) (lf 3211649) (lf 12148056213) (lf 12148056213)) (lf 59929625468997)) (node (node (lf 42332338626571) (lf 16712081609) (lf 42332338626571) (lf 42332338626571)) (node (lf 855771350710796430) (lf 3473693) (lf 855771350710796430) (lf 855771350710796430)) (lf 4094124075) (lf 114912724066449)) (node (node (lf 113811198713999) (lf 16175194287) (lf 113811198713999) (lf 113811198713999)) (node (lf 6789194545579406164104) (lf 3309887) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 34638307647519) (lf 66526963769431)) (node (node (lf 47832447049751) (lf 16711884985) (lf 47832447049751) (lf 47832447049751)) (node (lf 11142328850567594852366) (lf 3375457) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 12027736550504854519879) (lf 68725718605853))) (node (node (node (lf 40133852274697) (lf 194620672491620) (lf 40133852274697) (lf 40133852274697)) (node (lf 51131384569869) (lf 3449251) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416639127) (lf 1835104) (lf 12416639127) (lf 12416639127)) (lf 990906280989769924)) (node (node (lf 86321394720907) (lf 7449960491) (lf 86321394720907) (lf 86321394720907)) (node (lf 99517413531813) (lf 3326247) (lf 99517413531813) (lf 99517413531813)) (lf 9224227824150619963546) (lf 185823505596500)) (node (node (lf 149534722326536) (lf 16174948529) (lf 149534722326536) (lf 149534722326536)) (node (lf 102815948431499) (lf 3260743) (lf 102815948431499) (lf 102815948431499)) (lf 12819292335) (lf 103972048137830297584173080)) (node (node (lf 1253401) (lf 1135045110511911098) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 3506533) (lf 106114751783085) (lf 106114751783085)) (lf 12101460469257547055112) (lf 121510733389981))))) (node (node (node (node (node (lf 90117) (lf 139103322218701) (lf 90117) (lf 90117)) (node (lf 48929945346057) (lf 8389501021) (lf 48929945346057) (lf 48929945346057)) (node (lf 132503030849705) (lf 3359083) (lf 132503030849705) (lf 132503030849705)) (lf 13490512069)) (node (node (lf 110510650499207) (lf 1876069) (lf 110510650499207) (lf 110510650499207)) (node (lf 85837127663780156267462668) (lf 3358983) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12282290327) (lf 990906280989720716)) (node (node (lf 112711552835723) (lf 16846282987) (lf 112711552835723) (lf 112711552835723)) (node (lf 125905692565637) (lf 3506473) (lf 125905692565637) (lf 125905692565637)) (lf 33539064438813) (lf 1744981)) (node (node (lf 97316510998665) (lf 13724936103172250435636) (lf 97316510998665) (lf 97316510998665)) (node (lf 129204361715851) (lf 3424585) (lf 129204361715851) (lf 129204361715851)) (lf 4362592317) (lf 119311441666201))) (node (node (node (lf 10000343173) (lf 53332690001999) (lf 10000343173) (lf 10000343173)) (node (lf 119309428007063) (lf 16846348511) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855301943827497287824) (lf 3178869) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 50032947060747)) (node (node (lf 7379454317793767399558) (lf 7449927751) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 990895282651824268) (lf 3490065) (lf 990895282651824268) (lf 990895282651824268)) (lf 66524279119897) (lf 131405666967755)) (node (node (lf 7527046286980976582788) (lf 68727060930637) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 100617059377319) (lf 3457327) (lf 100617059377319) (lf 100617059377319)) (lf 106115557187741) (lf 16443482325)) (node (node (lf 29139004465157) (lf 66528440279127) (lf 29139004465157) (lf 29139004465157)) (node (lf 11068532857727317475340) (lf 3440975) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 55531042054213) (lf 1794139))) (node (node (node (lf 4764917767) (lf 15101321375) (lf 4764917767) (lf 4764917767)) (node (lf 32437673615371) (lf 8389533793) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094074901) (lf 3195259) (lf 4094074901) (lf 4094074901)) (lf 1053962173398221003)) (node (node (lf 13624254603) (lf 16175128777) (lf 13624254603) (lf 13624254603)) (node (lf 10551960982613777367054) (lf 3473689) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 101716973658265) (lf 123709085573325)) (node (node (lf 43433863536647) (lf 61029808201775) (lf 43433863536647) (lf 43433863536647)) (node (lf 1333096278779019272) (lf 3178809) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 9298023808194401697948) (lf 14564384967)) (node (node (lf 954862087250813060) (lf 8121131097) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1433647) (lf 3211609) (lf 1433647) (lf 1433647)) (lf 1026937276964839556) (lf 14967070875))) (node (node (node (lf 40133315338247) (lf 123710025179345) (lf 40133315338247) (lf 40133315338247)) (node (lf 981886983952621706) (lf 3227907) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228325431) (lf 1179664) (lf 4228325431) (lf 4228325431)) (lf 12249052438445024641036)) (node (node (lf 24740152582149) (lf 1080990369708572840) (lf 24740152582149) (lf 24740152582149)) (node (lf 8191210140077751713934) (lf 3440927) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 94905178124558541550600218) (lf 123709085524113)) (node (node (lf 113811198828687) (lf 16040911055) (lf 113811198828687) (lf 113811198828687)) (node (lf 32438613270539) (lf 3473729) (lf 32438613270539) (lf 32438613270539)) (lf 12953575611) (lf 53332287332425)) (node (node (lf 100615985504407) (lf 1702428837122228282) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015240155279) (lf 3514795) (lf 105015240155279) (lf 105015240155279)) (lf 113812943986823) (lf 53332555702301)))) (node (node (node (node (lf 1138821) (lf 121510330736797) (lf 1138821) (lf 1138821)) (node (lf 48932092846101) (lf 68727329235005) (lf 48932092846101) (lf 48932092846101)) (node (lf 106114751766697) (lf 3342701) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013061)) (node (node (lf 92918464454789) (lf 7852564549) (lf 92918464454789) (lf 92918464454789)) (node (lf 121506572230805) (lf 3522823) (lf 121506572230805) (lf 121506572230805)) (lf 1515577) (lf 61029271330891)) (node (node (lf 95118293082253) (lf 16846250155) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368103) (lf 3260715) (lf 1368103) (lf 1368103)) (lf 35738221977629) (lf 5973385237)) (node (node (lf 792713258540826760) (lf 139104933028053) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1417261) (lf 3162443) (lf 1417261) (lf 1417261)) (lf 106115691421873) (lf 123709622493337))) (node (node (node (lf 11074117765) (lf 52232641437727) (lf 11074117765) (lf 11074117765)) (node (lf 972861642219094152) (lf 16846151871) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 483383) (lf 3309941) (lf 483383) (lf 483383)) (lf 12175328519692063703115)) (node (node (lf 1812045835) (lf 6912794663) (lf 1812045835) (lf 1812045835)) (node (lf 52228882915351) (lf 3227925) (lf 52228882915351) (lf 52228882915351)) (lf 66524279021593) (lf 131405532717255)) (node (node (lf 43431850270731) (lf 68726792429613) (lf 43431850270731) (lf 43431850270731)) (node (lf 127005875364007) (lf 3195187) (lf 127005875364007) (lf 127005875364007)) (lf 139100906021021) (lf 16443416725)) (node (node (lf 10182981059645553180693) (lf 1684412239320891446) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 97318390292645) (lf 3162451) (lf 97318390292645) (lf 97318390292645)) (lf 55530505150469) (lf 6376087627))) (node (node (node (lf 10134560903) (lf 14967038159) (lf 10134560903) (lf 10134560903)) (node (lf 10404369013426501148682) (lf 8121098305) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685090997) (lf 3309947) (lf 12685090997) (lf 12685090997)) (lf 1679437)) (node (node (lf 11476885643) (lf 15503794345) (lf 11476885643) (lf 11476885643)) (node (lf 122606218076311) (lf 3244315) (lf 122606218076311) (lf 122606218076311)) (lf 136902151184553) (lf 132505178595529)) (node (node (lf 96216999387275) (lf 16175194347) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416524455) (lf 3391803) (lf 12416524455) (lf 12416524455)) (lf 1564735) (lf 16577716439)) (node (node (lf 30238650343447) (lf 136905775554777) (lf 30238650343447) (lf 30238650343447)) (node (lf 61027123585067) (lf 3539291) (lf 61027123585067) (lf 61027123585067)) (lf 43435608825863) (lf 9224371956933029609626))) (node (node (node (lf 13745036271621) (lf 123709958095064) (lf 13745036271621) (lf 13745036271621)) (node (lf 51129237069845) (lf 3293443) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309031) (lf 1376296) (lf 4228309031) (lf 4228309031)) (lf 121510062301387)) (node (node (lf 42334217707533) (lf 1925227) (lf 42334217707533) (lf 42334217707533)) (node (lf 55528357437477) (lf 3178789) (lf 55528357437477) (lf 55528357437477)) (lf 16845873339) (lf 8265082710607389065360)) (node (node (lf 7600842271574514024582) (lf 8855513644349823500462) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 58827831894059) (lf 3178821) (lf 58827831894059) (lf 58827831894059)) (lf 106115691307167) (lf 48933972287513)) (node (node (lf 118209782161559) (lf 16980598971) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010555477762724118670) (lf 3228003) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1035945575462789254) (lf 68725718556701)))) (node (node (node (node (lf 1409359877) (lf 8265136760400524181660) (lf 1409359877) (lf 1409359877)) (node (lf 10330573028832560988180) (lf 139105067049149) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 132504104607917) (lf 3342703) (lf 132504104607917) (lf 132504104607917)) (lf 14564335817)) (node (node (lf 92919001391241) (lf 2007269) (lf 92919001391241) (lf 92919001391241)) (node (lf 121506572181645) (lf 3490059) (lf 121506572181645) (lf 121506572181645)) (lf 31339772715033) (lf 52232104501263)) (node (node (lf 112710479093893) (lf 62129722712141) (lf 112710479093893) (lf 112710479093893)) (node (lf 30239321546759) (lf 3391789) (lf 30239321546759) (lf 30239321546759)) (lf 68723839311901) (lf 5704818709)) (node (node (lf 936845489248239752) (lf 139104664461525) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 33538124898317) (lf 3342667) (lf 33538124898317) (lf 33538124898317)) (lf 106115624304824) (lf 136904298930377))) (node (node (node (lf 13221798021) (lf 123710025195727) (lf 13221798021) (lf 13221798021)) (node (lf 972878684850651272) (lf 137455464202462) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1532087) (lf 3252619) (lf 1532087) (lf 1532087)) (lf 129206509478091)) (node (node (lf 5033287691) (lf 1892551) (lf 5033287691) (lf 5033287691)) (node (lf 34636696838159) (lf 3162391) (lf 34636696838159) (lf 34636696838159)) (lf 106115288719513) (lf 122609439662223)) (node (node (lf 25840603766799) (lf 110016824868412175078228012) (lf 25840603766799) (lf 25840603766799)) (node (lf 1384489) (lf 3326259) (lf 1384489) (lf 1384489)) (lf 106115557073053) (lf 5973401671)) (node (node (lf 99516339658901) (lf 16712130743) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915728511117) (lf 3293523) (lf 103915728511117) (lf 103915728511117)) (lf 117111747322053) (lf 6107521051))) (node (node (node (lf 13355835527) (lf 8265145767599913156766) (lf 13355835527) (lf 13355835527)) (node (lf 102814874558603) (lf 1729450434685173824) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685058213) (lf 3473789) (lf 12685058213) (lf 12685058213)) (lf 59929625469003)) (node (node (lf 1155085) (lf 16711983305) (lf 1155085) (lf 1155085)) (node (lf 122606218043535) (lf 3375389) (lf 122606218043535) (lf 122606218043535)) (lf 9150449853405433594024) (lf 132505178595473)) (node (node (lf 113809185431687) (lf 132507192058063) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416589993) (lf 3244349) (lf 12416589993) (lf 12416589993)) (lf 35738356211743) (lf 9076798002144061472918)) (node (node (lf 47832447000599) (lf 136905775325369) (lf 47832447000599) (lf 47832447000599)) (node (lf 11142112669538808283150) (lf 3277151) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 56630687948871) (lf 53332555816989))) (node (node (node (lf 40133852209157) (lf 843877) (lf 40133852209157) (lf 40133852209157)) (node (lf 33537050976269) (lf 3391749) (lf 33537050976269) (lf 33537050976269)) (node (lf 93696104730989123407757334) (lf 1638472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 121510062301381)) (node (node (lf 42334217805837) (lf 7315742763) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894341157) (lf 3211559) (lf 55528894341157) (lf 55528894341157)) (lf 12550758555) (lf 712789)) (node (node (lf 1224988445433233416) (lf 16175194321) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102816082665643) (lf 3342661) (lf 102816082665643) (lf 102816082665643)) (lf 12819325103) (lf 66526963769369)) (node (node (lf 963857191877664902) (lf 16846250203) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8781505959783715618958) (lf 3391845) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 48933166964745) (lf 139103322218715)))) (node (node (node (node (lf 4630683653) (lf 9298167940976408625308) (lf 4630683653) (lf 4630683653)) (node (lf 101715094462613) (lf 1139548161054572732) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030800529) (lf 3457393) (lf 132503030800529) (lf 132503030800529)) (lf 50033081294923)) (node (node (lf 6198790635083801870468) (lf 16443547813) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 990878240020267148) (lf 3375377) (lf 990878240020267148) (lf 990878240020267148)) (lf 35737953542169) (lf 12322920480632667160590)) (node (node (lf 7526974222789667537028) (lf 59930564993069) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56628003266567) (lf 3522861) (lf 56628003266567) (lf 56628003266567)) (lf 68723570745373) (lf 14564368581)) (node (node (lf 46731190542357) (lf 1135043461982748852) (lf 46731190542357) (lf 46731190542357)) (node (lf 59926403915789) (lf 3490125) (lf 59926403915789) (lf 59926403915789)) (lf 1613893) (lf 9150593986187843240136))) (node (node (node (lf 4764803079) (lf 15101321431) (lf 4764803079) (lf 4764803079)) (node (lf 50029859676187) (lf 135255903944894) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825639461) (lf 3424633) (lf 3825639461) (lf 3825639461)) (lf 129206375243915)) (node (node (lf 80396297311661228071944203) (lf 16040911015) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 10551816850382935736334) (lf 3326231) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 136901614297241) (lf 8781650092566125297806)) (node (node (lf 43432789794827) (lf 62129856897103) (lf 43432789794827) (lf 43432789794827)) (node (lf 31338833158153) (lf 3522869) (lf 31338833158153) (lf 31338833158153)) (lf 139100905971885) (lf 6376054807)) (node (node (lf 117110136316053) (lf 16577650871) (lf 117110136316053) (lf 117110136316053)) (node (lf 792728653582860428) (lf 3359063) (lf 792728653582860428) (lf 792728653582860428)) (lf 125908377247941) (lf 16846135515))) (node (node (node (lf 7305658333200028598407) (lf 6510321753) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 120407194820747) (lf 3162371) (lf 120407194820747) (lf 120407194820747)) (node (lf 16443154597) (lf 3244417) (lf 16443154597) (lf 16443154597)) (lf 51132458639373)) (node (node (lf 24740957888523) (lf 16712081577) (lf 24740957888523) (lf 24740957888523)) (node (lf 999886538786652302) (lf 3490077) (lf 999886538786652302) (lf 999886538786652302)) (lf 4094124059) (lf 132506252353741)) (node (node (lf 96217938911371) (lf 132507191861423) (lf 96217938911371) (lf 96217938911371)) (node (lf 1400875) (lf 3350935) (lf 1400875) (lf 1400875)) (lf 11732417495893935570974) (lf 53332287348761)) (node (node (lf 10256777044239291973655) (lf 1121531563521802424) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 11142328850567594819598) (lf 3408225) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 12027736550504451858438) (lf 53332555767885))) (node (node (node (lf 40134926016521) (lf 1892581) (lf 40134926016521) (lf 40134926016521)) (node (lf 10478020865789331144716) (lf 3482023) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16577405111) (lf 1966192) (lf 16577405111) (lf 16577405111)) (lf 8117504253868195217548)) (node (node (lf 95117487743115) (lf 8255266891) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119098552453) (lf 3375401) (lf 95119098552453) (lf 95119098552453)) (lf 1548349) (lf 1761493)) (node (node (lf 114908697059469) (lf 132507124760752) (lf 114908697059469) (lf 114908697059469)) (node (lf 129205167038635) (lf 3293511) (lf 129205167038635) (lf 129205167038635)) (lf 12819292319) (lf 123709622509769)) (node (node (lf 13745439023113) (lf 2072701) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524526737) (lf 3539301) (lf 97318524526737) (lf 97318524526737)) (lf 1477220814650114056) (lf 139103053766813))))) (node (node (node (node (node (lf 90119) (lf 123709890863261) (lf 90119) (lf 90119)) (node (lf 48932092846103) (lf 8389500989) (lf 48932092846103) (lf 48932092846103)) (node (lf 106114751783057) (lf 3391851) (lf 106114751783057) (lf 106114751783057)) (lf 110514274869385)) (node (node (lf 92919001325703) (lf 7852630117) (lf 92919001325703) (lf 92919001325703)) (node (lf 10478164998020038557708) (lf 3383707) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 16577388711) (lf 1695823)) (node (node (lf 86321394720901) (lf 16040943819) (lf 86321394720901) (lf 86321394720901)) (node (lf 1026919682631073957) (lf 3522857) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 68723570860077) (lf 6241853525)) (node (node (lf 114908697043081) (lf 13724918087123332661300) (lf 114908697043081) (lf 114908697043081)) (node (lf 837765199746654346) (lf 3457353) (lf 837765199746654346) (lf 837765199746654346)) (lf 4362592313) (lf 136903762043033))) (node (node (node (lf 11074084997) (lf 53332690001951) (lf 11074084997) (lf 11074084997)) (node (lf 119309428007061) (lf 16846348479) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827363070096) (lf 3195253) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 58829040082955)) (node (node (lf 7379454317793767399556) (lf 7449927719) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1302559) (lf 3522833) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 131405666967751)) (node (node (lf 1171471) (lf 68727060930605) (lf 1171471) (lf 1171471)) (node (lf 96218610196615) (lf 3506479) (lf 96218610196615) (lf 96218610196615)) (lf 139101174472891) (lf 14832803989)) (node (node (lf 46731190509573) (lf 65427854778423) (lf 46731190509573) (lf 46731190509573)) (node (lf 11068532865973856059404) (lf 3457359) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 46734143692805) (lf 6376104027))) (node (node (node (lf 4765048839) (lf 14967070927) (lf 4765048839) (lf 4765048839)) (node (lf 50029859659787) (lf 8389533761) (lf 50029859659787) (lf 50029859659787)) (node (lf 3557072917) (lf 3219847) (lf 3557072917) (lf 3557072917)) (lf 1053955576194228362)) (node (node (lf 10403045515) (lf 16175128745) (lf 10403045515) (lf 10403045515)) (node (lf 86441664369572064459407374) (lf 3490073) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 136901614280873) (lf 132505178595533)) (node (node (lf 43433863667727) (lf 13503521126143666995278) (lf 43433863667727) (lf 43433863667727)) (node (lf 1333096278779002888) (lf 3211577) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 9298023808194401632412) (lf 16577667287)) (node (node (lf 954862087519248516) (lf 8120901689) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34637770743847) (lf 3359067) (lf 34637770743847) (lf 34637770743847)) (lf 1630279) (lf 16846119115))) (node (node (node (lf 22541666164743) (lf 123709890961617) (lf 22541666164743) (lf 22541666164743)) (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (node (lf 3825655847) (lf 1245208) (lf 3825655847) (lf 3825655847)) (lf 12249124496039062568972)) (node (node (lf 42332338626565) (lf 1117019166727536808) (lf 42332338626565) (lf 42332338626565)) (node (lf 1351717) (lf 3473695) (lf 1351717) (lf 1351717)) (lf 12819341499) (lf 132505178546321)) (node (node (lf 6420178585566483398790) (lf 16040911023) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 58827831877675) (lf 3506497) (lf 58827831877675) (lf 58827831877675)) (lf 106115691372719) (lf 66526963769429)) (node (node (lf 118208171548823) (lf 1702428286225432634) (lf 118208171548823) (lf 118208171548823)) (node (lf 131403519221903) (lf 3539297) (lf 131403519221903) (lf 131403519221903)) (lf 127008023109831) (lf 68725987057693)))) (node (node (node (node (lf 1138823) (lf 139103053717661) (lf 1138823) (lf 1138823)) (node (lf 48932092846089) (lf 114852565098911132447113276) (lf 48932092846089) (lf 48932092846089)) (node (lf 97318390276241) (lf 3244399) (lf 97318390276241) (lf 97318390276241)) (lf 14027399365)) (node (node (lf 110510650499205) (lf 7852564517) (lf 110510650499205) (lf 110510650499205)) (node (lf 103914386186381) (lf 3358987) (lf 103914386186381) (lf 103914386186381)) (lf 35737953558569) (lf 52232104534031)) (node (node (lf 112710479126669) (lf 15772246187) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239724216359) (lf 3309867) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311925) (lf 6241820741)) (node (node (lf 936828446616682632) (lf 139104933028021) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 33538124898341) (lf 3244363) (lf 33538124898341) (lf 33538124898341)) (lf 106115691389105) (lf 136903762026697))) (node (node (node (lf 13221601413) (lf 12913153249393756520526) (lf 13221601413) (lf 13221601413)) (node (lf 972878684850667668) (lf 16577847519) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 168229171806260) (lf 3342709) (lf 168229171806260) (lf 168229171806260)) (lf 12175328519691929477130)) (node (node (lf 5033271307) (lf 13208400242012120989734) (lf 5033271307) (lf 5033271307)) (node (lf 34636696870927) (lf 3277077) (lf 34636696870927) (lf 34636696870927)) (lf 94300641436780481776877592) (lf 113813078204559)) (node (node (lf 17043571204103) (lf 59930162339885) (lf 17043571204103) (lf 17043571204103)) (node (lf 1035923583082487942) (lf 3227955) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115557138605) (lf 9003002018649834291348)) (node (node (lf 10182981059645284720644) (lf 1684411688424226870) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103915728511147) (lf 3195219) (lf 103915728511147) (lf 103915728511147)) (lf 11953940565911115726917) (lf 8255168603))) (node (node (node (lf 11208302727) (lf 122609976598687) (lf 11208302727) (lf 11208302727)) (node (lf 87421711769739) (lf 8120967233) (lf 87421711769739) (lf 87421711769739)) (node (lf 12416622757) (lf 3342715) (lf 12416622757) (lf 12416622757)) (lf 51132458688581)) (node (node (lf 13624369291) (lf 16712081637) (lf 13624369291) (lf 13624369291)) (node (lf 122606218076303) (lf 3277083) (lf 122606218076303) (lf 122606218076303)) (lf 136902151184537) (lf 114912858284177)) (node (node (lf 113809185431691) (lf 132507192090831) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318121808009) (lf 3473723) (lf 97318121808009) (lf 97318121808009)) (lf 35738356244527) (lf 14967038103)) (node (node (lf 47830836387863) (lf 136905775554745) (lf 47830836387863) (lf 47830836387863)) (node (lf 61026049810447) (lf 3277149) (lf 61026049810447) (lf 61026049810447)) (lf 56630687899719) (lf 1810525))) (node (node (node (lf 22541129293829) (lf 123709958095056) (lf 22541129293829) (lf 22541129293829)) (node (lf 33537051025421) (lf 3318163) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309015) (lf 1409068) (lf 4228309015) (lf 4228309015)) (lf 114912724082829)) (node (node (lf 24740957888517) (lf 7449976939) (lf 24740957888517) (lf 24740957888517)) (node (lf 29139809902597) (lf 3260709) (lf 29139809902597) (lf 29139809902597)) (lf 12819325099) (lf 8855378520966094717072)) (node (node (lf 1187857) (lf 1974385) (lf 1187857) (lf 1187857)) (node (lf 58827026554891) (lf 3195205) (lf 58827026554891) (lf 58827026554891)) (lf 12953575599) (lf 66526426865689)) (node (node (lf 100615985488007) (lf 139105067163867) (lf 100615985488007) (lf 100615985488007)) (node (lf 8781505959783715651750) (lf 3260771) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646665) (lf 68725718491165)))) (node (node (node (node (lf 1409392645) (lf 9298167940976811344028) (lf 1409392645) (lf 1409392645)) (node (lf 10330573028832560988168) (lf 139104664395965) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 132503030833297) (lf 3375473) (lf 132503030833297) (lf 132503030833297)) (lf 14027399305)) (node (node (lf 110511187435657) (lf 1876165) (lf 110511187435657) (lf 110511187435657)) (node (lf 121508719730837) (lf 3522827) (lf 121508719730837) (lf 121508719730837)) (lf 66524279136297) (lf 61029271330831)) (node (node (lf 112711552835717) (lf 62129722712109) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628540153895) (lf 3440941) (lf 56628540153895) (lf 56628540153895)) (lf 33538661785629) (lf 7852433429)) (node (node (lf 1220629) (lf 139104664461493) (lf 1220629) (lf 1220629)) (node (lf 59927477723179) (lf 3391821) (lf 59927477723179) (lf 59927477723179)) (lf 106115624304816) (lf 123709622395033))) (node (node (node (lf 7231862348606289805445) (lf 15101321435) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1269787) (lf 137455464202430) (lf 1269787) (lf 1269787)) (node (lf 12483739828) (lf 3277175) (lf 12483739828) (lf 12483739828)) (lf 113813212455051)) (node (node (lf 2885902347) (lf 1892519) (lf 2885902347) (lf 2885902347)) (node (lf 52228882882575) (lf 3211543) (lf 52228882882575) (lf 52228882882575)) (lf 136902151184567) (lf 8781650092566125297862)) (node (node (lf 43432789811215) (lf 1957999) (lf 43432789811215) (lf 43432789811215)) (node (lf 31338833174565) (lf 3424565) (lf 31338833174565) (lf 31338833174565)) (lf 139101174472877) (lf 5973401623)) (node (node (lf 117108525703317) (lf 136905775308983) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915460010125) (lf 3342675) (lf 103915460010125) (lf 103915460010125)) (lf 125907840344261) (lf 104576584825608357357895706))) (node (node (node (lf 11208417415) (lf 1843297) (lf 11208417415) (lf 11208417415)) (node (lf 120407060603019) (lf 1729450434685042752) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685058197) (lf 3383707) (lf 12685058197) (lf 12685058197)) (lf 51132458688525)) (node (node (lf 15944059559947) (lf 16711983273) (lf 15944059559947) (lf 15944059559947)) (node (lf 122608365592727) (lf 3391773) (lf 122608365592727) (lf 122608365592727)) (lf 9150418326558640242840) (lf 123709085556937)) (node (node (lf 96217938927759) (lf 132507192058031) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653513) (lf 3326269) (lf 11879653513) (lf 11879653513)) (lf 35738356146207) (lf 1777753)) (node (node (lf 30238650327047) (lf 16712114393) (lf 30238650327047) (lf 30238650327047)) (node (lf 11142328850567594852390) (lf 3318163) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 47834057990151) (lf 68725718605901))) (node (node (node (lf 40134925950981) (lf 876645) (lf 40134925950981) (lf 40134925950981)) (node (lf 51129237020685) (lf 3416479) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819308727) (lf 1671244) (lf 12819308727) (lf 12819308727)) (lf 121510062301325)) (node (node (lf 81000833945388945089052676) (lf 8255299691) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10773348927599102173188) (lf 3260711) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 16845856939) (lf 745557)) (node (node (lf 149534722342924) (lf 16175194289) (lf 149534722342924) (lf 149534722342924)) (node (lf 96218878664843) (lf 3162439) (lf 96218878664843) (lf 96218878664843)) (lf 12819325087) (lf 66526426767385)) (node (node (lf 963870386017198214) (lf 16846250171) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8781505959233624260750) (lf 3424613) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 48933166948361) (lf 123709890977949)))) (node (node (node (node (lf 4630814725) (lf 1826911) (lf 4630814725) (lf 4630814725)) (node (lf 119307280507029) (lf 139104999932092) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607889) (lf 3482023) (lf 132504104607889) (lf 132504104607889)) (lf 58829174317131)) (node (node (lf 7379382255801213173892) (lf 15369543845) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 990895282651873428) (lf 3408145) (lf 990895282651873428) (lf 990895282651873428)) (lf 66524816023605) (lf 12322920488879339945998)) (node (node (lf 7527046280383705464964) (lf 68727060930661) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 56628540137479) (lf 3359023) (lf 56628540137479) (lf 56628540137479)) (lf 95509714830349899919687724) (lf 16443449557)) (node (node (lf 29138736029701) (lf 1117027413064843444) (lf 29138736029701) (lf 29138736029701)) (node (lf 59927477723149) (lf 3539277) (lf 59927477723149) (lf 59927477723149)) (lf 46734412161093) (lf 8265118743802991411352))) (node (node (node (lf 1543626759) (lf 123710025162911) (lf 1543626759) (lf 1543626759)) (node (lf 32437539397643) (lf 8389599345) (lf 32437539397643) (lf 32437539397643)) (node (lf 3825639445) (lf 3449251) (lf 3825639445) (lf 3825639445)) (lf 129207314800843)) (node (node (lf 9597722763) (lf 16577781959) (lf 9597722763) (lf 9597722763)) (node (lf 10551960965571011592206) (lf 3375385) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 106115288703145) (lf 8781650092566125265038)) (node (node (lf 43433863536651) (lf 62129856897071) (lf 43433863536651) (lf 43433863536651)) (node (lf 10920724715757726105608) (lf 3359031) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 139100905971869) (lf 5839052823)) (node (node (lf 117108525670533) (lf 1117028512710705334) (lf 117108525670533) (lf 117108525670533)) (node (lf 846773498580123788) (lf 3408215) (lf 846773498580123788) (lf 846773498580123788)) (lf 117111747289221) (lf 14832853147))) (node (node (node (lf 1122313) (lf 1585320401457348696) (lf 1122313) (lf 1122313)) (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (node (lf 16443154581) (lf 3277185) (lf 16443154581) (lf 16443154581)) (lf 59928551661581)) (node (node (lf 42333143932939) (lf 16174882985) (lf 42333143932939) (lf 42333143932939)) (node (lf 999903581552459926) (lf 3522845) (lf 999903581552459926) (lf 999903581552459926)) (lf 4228341803) (lf 123709085556881)) (node (node (lf 113810124955787) (lf 16040943823) (lf 113810124955787) (lf 113810124955787)) (node (lf 32438747504683) (lf 3375425) (lf 32438747504683) (lf 32438747504683)) (lf 11732412989545260630046) (lf 66526426882121)) (node (node (lf 10256777044238889312262) (lf 2056315) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 91277957943849737030778894) (lf 3440993) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 12027736550504854511622) (lf 68725987057749))) (node (node (node (lf 40134926082057) (lf 1925349) (lf 40134926082057) (lf 40134926082057)) (node (lf 10478164980977407000588) (lf 3514795) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292327) (lf 2031736) (lf 12819292327) (lf 12819292327)) (lf 936861435992506508)) (node (node (lf 112709673787531) (lf 8255266859) (lf 112709673787531) (lf 112709673787531)) (node (lf 125905692598437) (lf 3408169) (lf 125905692598437) (lf 125905692598437)) (lf 35738222026797) (lf 1794261)) (node (node (lf 97316511015049) (lf 2007157) (lf 97316511015049) (lf 97316511015049)) (node (lf 129204227498123) (lf 3342663) (lf 129204227498123) (lf 129204227498123)) (lf 12819226783) (lf 136904298930391)) (node (node (lf 31337759301653) (lf 68727732019261) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030849709) (lf 3359079) (lf 132503030849709) (lf 132503030849709)) (lf 12101460469257547055112) (lf 123709890928845))))) (node (node (node (node (node (lf 141837671120900) (lf 139103322218653) (lf 141837671120900) (lf 141837671120900)) (node (lf 31337759285257) (lf 8389369917) (lf 31337759285257) (lf 31337759285257)) (node (lf 132504104607919) (lf 3178861) (lf 132504104607919) (lf 132504104607919)) (lf 14564270279)) (node (node (lf 110511187370119) (lf 7315693637) (lf 110511187370119) (lf 110511187370119)) (node (lf 86322065875085) (lf 3424519) (lf 86322065875085) (lf 86322065875085)) (lf 16577388695) (lf 52232104534087)) (node (node (lf 95117487743109) (lf 16040943787) (lf 95117487743109) (lf 95117487743109)) (node (lf 1026915284316102788) (lf 3162411) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 68723570860061) (lf 5973385285)) (node (node (lf 114910844559501) (lf 13724936101521842143284) (lf 114910844559501) (lf 114910844559501)) (node (lf 1053944578930204810) (lf 3490121) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 4362575929) (lf 123709622493385))) (node (node (node (lf 13221568645) (lf 53332689936415) (lf 13221568645) (lf 13221568645)) (node (lf 119309428007049) (lf 16846282975) (lf 119309428007049) (lf 119309428007049)) (node (lf 450613) (lf 3228021) (lf 450613) (lf 450613)) (lf 50033081278475)) (node (node (lf 1138699) (lf 7986798663) (lf 1138699) (lf 1138699)) (node (lf 17044242358287) (lf 3178773) (lf 17044242358287) (lf 17044242358287)) (lf 66524816023593) (lf 122609573945487)) (node (node (lf 17043571204107) (lf 62129722466349) (lf 17043571204107) (lf 17043571204107)) (node (lf 127005338443943) (lf 3522863) (lf 127005338443943) (lf 127005338443943)) (lf 103916399599773) (lf 16443416773)) (node (node (lf 46732801187861) (lf 1684412239321022550) (lf 46732801187861) (lf 46732801187861)) (node (lf 90673421238057828838834188) (lf 3490127) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 55530236715013) (lf 6241869899))) (node (node (node (lf 79187223900077411688054791) (lf 122610245034143) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 50031738740763) (lf 8389402689) (lf 50031738740763) (lf 50031738740763)) (node (lf 7852171285) (lf 3244411) (lf 7852171285) (lf 7852171285)) (lf 1053962173263995018)) (node (node (lf 11476787339) (lf 16711999689) (lf 11476787339) (lf 11476787339)) (node (lf 87421577519247) (lf 3522841) (lf 87421577519247) (lf 87421577519247)) (lf 136901614280857) (lf 114912858316945)) (node (node (lf 81605370651179753903570950) (lf 13503521126143666995246) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11342766245) (lf 3309881) (lf 11342766245) (lf 11342766245)) (lf 9298010295745849426076) (lf 14564384919)) (node (node (lf 1237015) (lf 13872496543863466033208) (lf 1237015) (lf 1237015)) (node (lf 61026049810471) (lf 3391835) (lf 61026049810471) (lf 61026049810471)) (lf 47834058006599) (lf 14698504347))) (node (node (node (lf 40133852209159) (lf 1013431976714764496) (lf 40133852209159) (lf 40133852209159)) (node (lf 15944730714125) (lf 3260675) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825655831) (lf 1277980) (lf 3825655831) (lf 3825655831)) (lf 12249124504285601153036)) (node (node (lf 24740957921293) (lf 1117024664419893416) (lf 24740957921293) (lf 24740957921293)) (node (lf 29140078370853) (lf 3490079) (lf 29140078370853) (lf 29140078370853)) (lf 12685107371) (lf 132506252353681)) (node (node (lf 7600770206283894702214) (lf 131407143362735) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 58826892337163) (lf 3522881) (lf 58826892337163) (lf 58826892337163)) (lf 106115691372703) (lf 53332287332377)) (node (node (lf 100615582834823) (lf 16980599019) (lf 100615582834823) (lf 100615582834823)) (node (lf 96218744414351) (lf 3162467) (lf 96218744414351) (lf 96218744414351)) (lf 127007486173319) (lf 68725718556749)))) (node (node (node (node (lf 9262121092) (lf 139103053652125) (lf 9262121092) (lf 9262121092)) (node (lf 10330428896601853558792) (lf 139105067245789) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030833321) (lf 3260783) (lf 132503030833321) (lf 132503030833321)) (lf 14564270277)) (node (node (lf 92919001325701) (lf 6778560549) (lf 92919001325701) (lf 92919001325701)) (node (lf 121508719730843) (lf 3391755) (lf 121508719730843) (lf 121508719730843)) (lf 35737953558553) (lf 61028197556239)) (node (node (lf 112711552868493) (lf 1126030764498567338) (lf 112711552868493) (lf 112711552868493)) (node (lf 25841275035655) (lf 3326251) (lf 25841275035655) (lf 25841275035655)) (lf 35738221912093) (lf 6241820693)) (node (node (lf 936845489248256140) (lf 136905641205973) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 24741897609229) (lf 3260747) (lf 24741897609229) (lf 24741897609229)) (lf 106115557171377) (lf 119311307448473))) (node (node (node (lf 11074183301) (lf 12913153249393756520478) (lf 11074183301) (lf 11074183301)) (node (lf 7969822186296669536392) (lf 16577716415) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1499317) (lf 3211639) (lf 1499317) (lf 1499317)) (lf 12175328519692063694858)) (node (node (lf 1812062219) (lf 1958119) (lf 1812062219) (lf 1812062219)) (node (lf 52228882915343) (lf 3293461) (lf 52228882915343) (lf 52228882915343)) (lf 94300641405253634983526424) (lf 122609439694991)) (node (node (lf 25839664226311) (lf 68726792233005) (lf 25839664226311) (lf 25839664226311)) (node (lf 1035927981128999046) (lf 3277107) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 106115557138589) (lf 1761367)) (node (node (lf 10182981059645553156100) (lf 16712130791) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 97318390292621) (lf 3227987) (lf 97318390292621) (lf 97318390292621)) (lf 11953940565910847266820) (lf 6376087579))) (node (node (node (lf 10134610055) (lf 14967038111) (lf 10134610055) (lf 10134610055)) (node (lf 102815008792731) (lf 7584096321) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622741) (lf 3391869) (lf 12416622741) (lf 12416622741)) (lf 59928551710789)) (node (node (lf 13624500363) (lf 16175112393) (lf 13624500363) (lf 13624500363)) (node (lf 122608365592731) (lf 3293467) (lf 122608365592731) (lf 122608365592731)) (lf 136901614182553) (lf 132506252353743)) (node (node (lf 87420906365063) (lf 132507192090799) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416524453) (lf 3506491) (lf 12416524453) (lf 12416524453)) (lf 35738356244511) (lf 16577650887)) (node (node (lf 30238247673863) (lf 16712130777) (lf 30238247673863) (lf 30238247673863)) (node (lf 34637770711055) (lf 3211615) (lf 34637770711055) (lf 34637770711055)) (lf 47833655336967) (lf 53332555817037))) (node (node (node (lf 40133315338245) (lf 123709958062288) (lf 40133315338245) (lf 40133315338245)) (node (lf 51129237069837) (lf 3326211) (lf 51129237069837) (lf 51129237069837)) (node (lf 3691307031) (lf 1425454) (lf 3691307031) (lf 3691307031)) (lf 112713566560397)) (node (node (lf 42333143932933) (lf 8255283307) (lf 42333143932933) (lf 42333143932933)) (node (lf 55528894308389) (lf 3309861) (lf 55528894308389) (lf 55528894308389)) (lf 12819325083) (lf 8855446076609906933904)) (node (node (lf 1224988445433233416) (lf 7584211053) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 10994736881380184383498) (lf 3260741) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 12953575583) (lf 66526963769417)) (node (node (lf 118208171532423) (lf 139105067163835) (lf 118208171532423) (lf 118208171532423)) (node (lf 8781442908838841073806) (lf 3309923) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 48933166964805) (lf 105181121531399715726983244)))) (node (node (node (node (lf 4630618117) (lf 9298167940976811278492) (lf 4630618117) (lf 4630618117)) (node (lf 10330573028832560971784) (lf 139105000128732) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106114751733905) (lf 3408241) (lf 106114751733905) (lf 106114751733905)) (lf 7969930299079227113608)) (node (node (lf 110512261177481) (lf 1876133) (lf 110512261177481) (lf 110512261177481)) (node (lf 121508719730829) (lf 3244301) (lf 121508719730829) (lf 121508719730829)) (lf 66524279136281) (lf 12322920488879339946054)) (node (node (lf 112711552966797) (lf 68726792478797) (lf 112711552966797) (lf 112711552966797)) (node (lf 56627600613383) (lf 3457325) (lf 56627600613383) (lf 56627600613383)) (lf 68723570810925) (lf 102762974726248130400518164)) (node (node (lf 15944596496389) (lf 139104664330421) (lf 15944596496389) (lf 15944596496389)) (node (lf 59926403964941) (lf 3440973) (lf 59926403964941) (lf 59926403964941)) (lf 106115624272048) (lf 136904298930329))) (node (node (node (lf 1105927) (lf 123710025195679) (lf 1105927) (lf 1105927)) (node (lf 17044376608779) (lf 137455464071358) (lf 17044376608779) (lf 17044376608779)) (node (lf 1482805) (lf 3309943) (lf 1482805) (lf 1482805)) (lf 129207314784459)) (node (node (lf 5033385995) (lf 16577847527) (lf 5033385995) (lf 5033385995)) (node (lf 52231030431767) (lf 3277079) (lf 52231030431767) (lf 52231030431767)) (lf 101717107875993) (lf 8191291231262545068174)) (node (node (lf 43433863553039) (lf 62129856929871) (lf 43433863553039) (lf 43433863553039)) (node (lf 22542605918217) (lf 3473717) (lf 22542605918217) (lf 22542605918217)) (lf 139101174472861) (lf 6376054855)) (node (node (lf 99516071190661) (lf 16577781975) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936768500368374268044) (lf 3391829) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 112713432342661) (lf 14967087323))) (node (node (node (lf 13355901063) (lf 6510338141) (lf 13355901063) (lf 13355901063)) (node (lf 120409073885339) (lf 1729450434148171840) (lf 120409073885339) (lf 120409073885339)) (node (lf 16443220149) (lf 3178881) (lf 16443220149) (lf 16443220149)) (lf 59928551710733)) (node (node (lf 24740152582155) (lf 15369576617) (lf 24740152582155) (lf 24740152582155)) (node (lf 122608365592719) (lf 3440925) (lf 122608365592719) (lf 122608365592719)) (lf 1531963) (lf 132505178579145)) (node (node (lf 113810124972175) (lf 16175194319) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416524425) (lf 3211583) (lf 12416524425) (lf 12416524425)) (lf 34638576082975) (lf 53332287348809)) (node (node (lf 47830836371463) (lf 16712114361) (lf 47830836371463) (lf 47830836371463)) (node (lf 11142328842320922066958) (lf 3342687) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 56630151012359) (lf 51133398229021))) (node (node (node (lf 22541666230281) (lf 876647) (lf 22541666230281) (lf 22541666230281)) (node (lf 51131384569877) (lf 3424517) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416639143) (lf 1687630) (lf 12416639143) (lf 12416639143)) (lf 121509793800333)) (node (node (lf 81000834017453136196747268) (lf 7449960523) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10773348927599370608644) (lf 3309863) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 16845856923) (lf 745559)) (node (node (lf 149534722342920) (lf 132507191877809) (lf 149534722342920) (lf 149534722342920)) (node (lf 129204361732267) (lf 3211591) (lf 129204361732267) (lf 129204361732267)) (lf 105015642808479) (lf 103972048137830297584173128)) (node (node (lf 963870386419851398) (lf 16846119099) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97318524526761) (lf 3457381) (lf 97318524526761) (lf 97318524526761)) (lf 1477229061188665412) (lf 139103053766861)))) (node (node (node (node (lf 78582687194285503361908741) (lf 53332690034767) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 101715094462601) (lf 139104597278908) (lf 101715094462601) (lf 101715094462601)) (node (lf 7084346957107568115856) (lf 3506545) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 43435877294091)) (node (node (lf 7379454313395251101828) (lf 1892455) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 990895282651873420) (lf 3440913) (lf 990895282651873420) (lf 990895282651873420)) (lf 31339638497305) (lf 12322920488879339913230)) (node (node (lf 7527046286980976582794) (lf 62129722662989) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10847144912192706764806) (lf 3408175) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 95509714816837451367415836) (lf 14564368533)) (node (node (lf 46730922074117) (lf 1135041811574325428) (lf 46730922074117) (lf 46730922074117)) (node (lf 11068316684945203691532) (lf 3359055) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 55530505183301) (lf 9150593986187843240088))) (node (node (node (lf 4764852231) (lf 15101321423) (lf 4764852231) (lf 4764852231)) (node (lf 50029725442059) (lf 8389599329) (lf 50029725442059) (lf 50029725442059)) (node (lf 7852204085) (lf 3473785) (lf 7852204085) (lf 7852204085)) (lf 120410416439435)) (node (node (lf 10403029131) (lf 16577781927) (lf 10403029131) (lf 10403029131)) (node (lf 10551960982613777399830) (lf 3408153) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115288703129) (lf 8781650092016033906830)) (node (node (lf 25840603750407) (lf 62129856700463) (lf 25840603750407) (lf 25840603750407)) (node (lf 1333096278779019300) (lf 3424567) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 139100905906333) (lf 103367511432038939215052822)) (node (node (lf 810733705035423876) (lf 2039929) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 846771849111306380) (lf 3424599) (lf 846771849111306380) (lf 846771849111306380)) (lf 1026932878649892996) (lf 14967070923))) (node (node (node (lf 13745036271623) (lf 123710025212121) (lf 13745036271623) (lf 13745036271623)) (node (lf 981871590655615114) (lf 3195139) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9002857885867424645268) (lf 3309953) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 59929625468941)) (node (node (lf 42334217674763) (lf 16711753897) (lf 42334217674763) (lf 42334217674763)) (node (lf 999903581552459918) (lf 3359007) (lf 999903581552459918) (lf 999903581552459918)) (lf 4228341787) (lf 132505178579089)) (node (node (lf 96217938911367) (lf 16040943791) (lf 96217938911367) (lf 96217938911367)) (node (lf 25841543503883) (lf 3408193) (lf 25841543503883) (lf 25841543503883)) (lf 106115691405487) (lf 48934106505241)) (node (node (lf 10256777044239291965446) (lf 67627146502203) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015240155307) (lf 3473761) (lf 105015240155307) (lf 105015240155307)) (lf 118211393167559) (lf 53332555767837))) (node (node (node (lf 84122371432583) (lf 1925351) (lf 84122371432583) (lf 84122371432583)) (node (lf 10478164998020038606868) (lf 3522821) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292311) (lf 2064508) (lf 12819292311) (lf 12819292311)) (lf 990906280989769868)) (node (node (lf 95118293049483) (lf 7181262891) (lf 95118293049483) (lf 95118293049483)) (node (lf 99517413499013) (lf 3424553) (lf 99517413499013) (lf 99517413499013)) (lf 35738222026781) (lf 1794263)) (node (node (lf 114908697059465) (lf 13724936103172250566740) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816082649227) (lf 3375433) (lf 102816082649227) (lf 102816082649227)) (lf 7084410014100092207262) (lf 123709622509721)) (node (node (lf 48929945346069) (lf 68727731888189) (lf 48929945346069) (lf 48929945346069)) (node (lf 106114751783081) (lf 3424615) (lf 106114751783081) (lf 106114751783081)) (lf 1477229061188665352) (lf 139103322218709))))))
set_option maxRecDepth 524288 in
private def p700168 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7463b4df98e2636ae3008daa9b5f01846d74df7861e0f4a6fac9db142228d2531ca63000d37ce5278dc918f537c60bb8d779aee16226f7ca7b154205da6f6c5630ad210d265ec3d9197a0f4a6f5cc6b05f20f026d4c95b12f5254e00382491b52298a4a6c94d12a62202668cc7b18e631dc4bd894d12a633426f4c5230a5e10d2568ca7115a12d460e582c308c6085228fcb510a3d379e6198bae9bcb074410a4de3835e10f410a4de192b2341c1f64ddf86ee377646888c51101376e34c85f91bb32e7c62a8b7e9b9b1ea43878a5b1b9a298a6ebc6310cfd373652e8a65154e2b2c6e64dd59a0e25641f94dd38ee21dcc6cecd9d18e5374663d8dcf895212946734dcd849210a40d74dcb80fa08526e4c4a51b5d36464a88d909b8f1dc46d54dc598da31ac17d83c09b87236c63d4dc1975e36a66198aca9b3b236463e4d538dca31ca46fcc6b11be354a660ccc118d5362e52e84d71ae32ca421649b598f2099c6338235032a034c14d82991b3a36a46c585330a4614bc63680eb18ea202c3fc8701086a31fc51f8c7d096a26d42b48d6d0e8235c26dfcaad1b7b32b40034ae794fa2b9a6ddc84b12ae1ad2665c8cf199536e62a981d50585338e37c8aa718822eaa4aac955129e338a6dbc22b08f208ca6dacc41165136ce4aa894f110136c66208ac8813302646354daf91b631aa6d6cc45179d36ae46c8c729b5314fc4078c6d01d631d26d3c1c7042936963a8874b05b9368e0bb8da197be367e60e8aa09aef35dc5504b6795022d9a6cec19501a6099c6338235053231e46318d8b0a6e148c2978c7f086a290c51f8c7b18fa107425a85690b2d366e032830f042a36661a18ac3160330745804d979ac231f26c6ca5d17561be26c5c19501a6099c633823505320a6c63c8c711b16363463f880d0ff6284c50a87011b2b293c5268c7b18fa26d46c98475146a355e4a88d569b27276c3a088c1119a28cc6c8c94b1101361640e8d8518f5363e62a8b1c9b1b291c638408b8116003a6c5cc71032a034c1338c67046a0a6463c8d131b13291c63f4d87959630cc59648118df61bfc4084c1b983a306a6c2c82718ee255c51c4d8398ee255c63d4d818a72149c21a4d7f85ba0b7c0a781f49afb08b4119804b03ed35ee5b28be197c62f826bccc1b1aef30745b14d75987a2b026b9c83b1ae328dc51d890313f135be67a8d6c960b2a045824d6d936a35826b5c4b303d6359a6b4ccf51ac1359e3bf822c9acb31446274d638fea200438081f1107a0b72046c08d18e535864ed87231126267a6afc56703c612cc16e822d1abb1edc38c87410e0135660f18d5900fe053c115874105b535660f18d590e820b7416d8475029208a46adc089001d35660f1822d045611d404482d90292003a6abc94b1aab23344404d538c0231ca6a8c4750869353e245848d046635360498c6a9a97172c34c4d49959231045534d4793b622bc44988809a8b11ec23a8a369a8710c421984d09a83291463f883b1a5934fe2ca85990ac2159c26084349a7b34f4437886d0fe633d269ec837107a33d469688709a7721bc43687bd19e934e641f896902b21b4435e4d37876e31b2691c9b3136226bc21a87011a46220269ac98b131a2624380843512ca20ec4d88579147534ce50d898d1a32341e2b98d069a6320ec67d4d2f990e192406783f49a2f27a468b4d2d8ffe1fcc3804d2b907634a64d88a369a33262468c8965136228d2693c6e3100e3262692c83f12d228e2691c455112a1cb2690c4fb1a09347e2878cf305ee2ca46208aea9a3b346c51b8a330af2259421a898913b6112c50c4d1b8ae627ac51b4d199316262438089651a2f20d451c4d15907e1b444334d138a7a14ac21a4d11838e06540fd8d0f84523192686c95f13ce28d2685ccf510c627a451b4cf58efa33d2684ca33147627ac683c579086934164c48a1e9a0728ac51383f29a03065c0cd8cae99ff16842ce8caf800e32bc37c4cfd916617aa67dc9b10ea533e63be8789053e1f1c3804cf790da21c43a0883519eb1e243804cf38a1613fc2164cf182a2052c0074cef86d204e41ec4ced80ee01e46764cd391a2233c6694ced98e633ae46e8c6a99d322bc33f8683120a22544404ce799c231aa672c41b118a25ec4a58ce391a22202463c8d3118e22024b2c95f12ca2202670c8db18f9337e63e88d911b6334a66ecad9162f307458b456d8ada31ba66dc85d0cd22f6c66ccc511729335e369885d104e31da66ac8c51186334e635807d18e533464678880999f25ec63d4ccd98f625644bd4ccb91862202664c82710b9331e5f78878998b0d741ec4cc392ae25ea660c8df18e532fe3f88700997b229418f4cbb826605d265cc885111a0ea265bc00714da29aa65ac35d073d32ce2a785889963036c64ecc9d000e32be5d88cad9822299a655c4b1097a10d2654c94f18dd329e5ed8ca598a22b52651c4c5097210d2650c6370cfd327e3bd87870e0132763e987df0df1326e3c9879718e6319403e821699331e4c4384c9781f60dd41dd4c958c6619fa649c54f1042091c15f82c1007a0772648c48703ca26f2647c72b08ba2672193cc6b064e31ba646c6c10b6e1ad4645c635001d32266358c6d05fa0f02643c0c90c910f861df83c107c20e22642c6b50d7a03243234c838d7a1afc3638646990318042fb803b0bb9) (ReplayFast.packedGroup 6 0x31ba372c4a718fa034c6318c7b01e631b43728c65091606544dac81b045e35544a589e7143a38e450b8529139210d423f8a3490371e1473646e5936a3192049c5551c8d00f63728c6918ca10f42458c79002a06540698c6703520a6c1518aa7155213a4689853f14ba29842308c6d14b62acc5948bab168a037c0038e5b007a08cc1148747090e11fc0498c6b095e106c4df818b1cba1e6c06286fd04c5024e63284a718fa1e4438087c30f9228da01ec0df18ca099c00a80d300ba02540498d5b18e631ac062803d18de10240c786d3103631dc3878655104e05042e58c930d3239ae5728ba5983a2e9201ec42d027e0d746fb8b1d16462a1453d8b7f15ca0aec01e8c930086216438985f890371b4c63b88270282172c1608adf15ca2a1453d8bd9174a335c34c861b1c891b96632848b032a034c7358c6701e631b420a85490dca122c4da82330452062c0f081e50292003c7368c7d0f36129c38d881b18d539b66aa879113aa1c044f68a16936b105404480931ab631ac2538c7d1aaa23341be83bb136a0ef2735c29b1cc20a8a6c4cd8918f139a60ab818c9ccf05540c54c93992610b2732cbdd1cc730f45c14d899b1231c2730c4e9049a09446ad82330452397e0f081e503c6003c38084350e36114c01a4e5d91ba236463584a718f9396e231854f085903d663c8c711b9203d2694c54b0aaa34a4634432387ee0fcc1f8832306e610d207acc7918e2392c07a4e59949e31ea72bc8db149a31f2723c95918dd38ee3628c769c6b2f7453c8b831b6b18042ff87130b9639524a7c8c511a22204207894f06ee0fb41a383ba968712bc2168db5168503d663280f5091631e4638819518d6129c63e8e3b01d231d471a88090fee1c043c28a4f18f626c44ed8d55141e391a72acdbf0359394e36286330cf938ee2538c7d091a319463c843d0916099c00a819518ce06a45538a5d14b62ca42168e35101a203c3fd8c750e0203643c2800700c23894634854f025a38ec728c177007a393e7028a9a9c6b362463c40f598e203d46e1c4a9094a31f46358c79149e370a694c84f1a5135662168a71166503d607a8c7918e2356471a8e4d98d6392e5278e49949a338463d403d857e0b0401e800714b6297c52e8a61154e2ad40d686f303b9206e17d8034902f206c37e88169c6b31a463187cd087a31e41338015094e123463e8a4f148e161463d8c7f1c6a1e8c3db87bb0fee31d40798c6d082a38e446c8c731c8a355c66b86d317b231dc542882715be0b040a28c6f12b2341c51c4d579aae25ea71acc6504ca10f42458015032a38d463a881301e61c0c38c872318da06b44ed8aa7135e26cc4668a5d11022ca44f3842d1c72135c21a4e3590121c043c289b11c6a276c4f5898911822204723c94b14661d341164e3590121c044d889db131a38d421a4e458e161d5c721cce3035939065ec8e3f98aa2e7a661c415198538ee40e882718ee26c44ed8a0f146625746a34c938a9e38ec64986f89c7b1cec0ee4e3b904a075c15f4e2b8b9637fe2e38cfe9ac308b46be842f090e35826accc6501ea318c2458c7918e206545278a47149a31ec63f8c7d1c4a35643808e2b0e32024c1194d598f6e1eec3de87f71ab231d40798c6d1c7210d4294857509f2286451b8a39120e26246ff4e39931a14ec50c4e2b9c4a034c3808e2b0e4620240058c75119a2304079888118da279c1be8a19082a0eec4dac53b061115264da807f032515162a484310a8938de1bb8c6e9c5f31045f34df3835e1c4c30040f598e231e407a8dc9895237cc63e4d4f8d6e31da07acdc9054a319c63c8c71148e293463f8c7d0ff603d2532c4e315c231445a540f598ce3194245819501ea38dc21787191c5e121c11640f5887a00540d48aab14ca2a5c5538a5d1652318c632848b032a38b43c2822d0466353c0f48751011210b407a89da9c6f1c043c28e3583d608b207ac00f09ae029c21a80f5131a192c4084d5b80fe356a716ce2d1af93726633848b18f231c40ca8c69149e291c5268c7b18fe31f440687fb1b921c04719ce2518c9053e0a7800e811702040454e3191aa2202717c719101a3582716c7190e0138ae71287010e3208b411981e11ab538a62bd884f03e20b726accd5903c615ec11682dd0e3221243804e27946e28e445b8c909c4b1e140f2822c9c2f2c7462a8c14936b063c0c981491ab5099e0698267136a385c6338195046a0a6c40388010fea1c0414c8de90a5e38266f689bb1c11358e2b38d629c4736046364e1798e226d41338c67046a06540698e169c430d1457f8a79153e05da64acc951aab23046aa4e1f89d6139451a4e1d992a31da70dc17707b238666c78a9a9c2f0a6c14c87f5100e200463f87011482382c63e495598f625ec637895518d5385603b83449c2712a46f84ac597c62b12567cbd5159d384609a817699db33b463d4e0f8dc231ca706c7550eea21bc3718c729c1733d44d88e071c12354622584e51aa1382641d8a3709d635ca703cd6108ae276a702cc5515bd380e5428a9a9b8309246e086f89c0331ac1918c6e9bff26bc4404dfd90ba2f645ee8a8514f22b7c5608b509b9b37f40bb8a9f154229e453d8ac117be08540e482ab000e373442e4dfd825a0a9c00382151b9a2b0461e8a9f17ba05dc157885c9b8f290c63d8a3f1b8e31f26fdc93512ae)) (q (ReplayFast.packedGroup 6 0x15846554e2b9326285a6ebcbed10f135ae2b384b50b2d358e5f588789387210463b42298452132420c8dd6845331d46318c6b045231fc4e186ff106e35ac435886d0f2e1e543678c7300f615bc6b187c9147228dc4a88977137a12cc2cb4d638f2e15bc63b879518e61d5441b87a318c6358c16f81e103c6393c111812513ee164c2cb84351bd214b42038c6718da05a407487ed125e029c0b98a9d153e29d453c8b95170619a471585fe9ad720dc3dd87bd1ac6078c7278797099a21bc6b584350ac239464bc85969c9f15bc7134d6b9ac635ac25f81e110de08cc37086cf013e002c2b782df0b2e101c0b44dbf8b8e1a7a6b5c4bf043a11546df886e9ac715bc16e49c398ea08a442189c30e021dfc0f2886b1032313c6b581b30516358c21a4d6b9ad6359c6ffc4bf0869313e2b0824f05b9270e635822918fe210c3c5886b10de1f3440086e10d9e319c6398e4f091612fc25984cd086a31f42b089c30b2a13a42758e2705b9270e2b08c6300f603a463b8407082625dc6378c6d147204dc497851b13ba13dc0b982df05ba2a7454f804f02d229d453c80a7172a313c57f8b830cd2199c50683430c36270c1878dff0bfd393e4bc8dd78ade165a6d7c61b0c3e33fa16ac5670b2d08a66d78d2d045221c4436878b106e1c02114c229097e12cc21a85250ac225e42ca42298d9e1b846d78d2d1b9e0b543c588630e0208a40f184350a6236fe4bc85988453373c6df82291bae117422a8a1e9baf10d42b3859705ba0b84203825104b6071400481689b7f373c6df8531086a159c2cb82dd05c2101c12d804902d136fe2c9856b143a1f2416d804902d2002c04f42d59b9e34b443588370e020b546df823085ab373c0f182d5086a14c42c94dbf845a008c0da81bb013e00340248dbe9b9f14942b085929b7f098421a856705b136be37d86ff0efe20f40f2886b10de201c37086cf1b5e08c41168023013e071400680490862098416d4daf897e12cc21a85250ac2165416e82e1080e09640b48009009207141154c95831e064c0a4808a952f20243fb8700936b021c048800e895f29b4557401598e231e400a8e5881ef17740038b77188a297a00acc711b9e31e463880151cb103d63608dd6807b263429d8a1e802b319454b84af18ea31e4638803d01ea10f42458267032a034c4da8c69148e29342c28c7f18fa325463b8135104e0b0456f8a8515362f640bb8daf002a03dc13a885d0eaa08ca07bcc6d032a034c63380f70a7e029c1508a1d09ee27a41314015802a039c06b8dbf035137262e385fe936b3194245819501a6372463380e718da291c5268c7f136a31f2725c07b02ed36a6092813718de0ff42be895907e20ddc6aa46c58d8a36a26e4ce6f05360a8c1198229049e094472f4b3396661be45388bb4952f31c463c80f5007a12bc6e48a969c6b2cbc2164e25886a344c4c68a1e9bf316c40d78c939c4a2dba54bcc7518e2324c6348a971cb12ca672782ba952f017454b8e5718d52a5e21e8267002a123454b800501aa02a40d48177154e2a6c52e8a8515662ca456f8e5b05820aec41281dc952f129c63e848d18ea10f4133801501a6161464a8c77026a209c72840f7802a03dc54b81a8955730cc5554c9398e2392c6494c8b8d8a322a649cc6518e2122c00a819501a631ac2538c7d192631b47448c6704ea03546fc8e589c4b29a45564c8b8d0619fc0138c8a9bf331ac2538c7d00ba10f471283fd18de38d464a8c77026e05dc54f8aa114f229ec5c18bdf10ba208c40f8df91c8538d60b6843d0e1606b45538a5d14b6001c01b89790d063974013809e992b1b1464a4e2598d6129c63e805d02da10f46ab86d70d8a31cc63b8e251d1638d442e4e8b887a2074411881f1c861c4c7458e8d82ee39267248a9e9d17049409b8c6f12b215f41f88a3912163552098c1310b9605dc2fc8e459cc62a7a712cc730e1639140d687a3154e297452d8007006e027c0058027004a1a041dd890d0c91324e632843d091600540ca80d301ce035c63381a91cde3894553829b05462974127825114b61c040038791006e08b400781e3004e10d422b872c895f31e4638803d01ea099c00a80d301d203640758dc918da10f40d48aa714ba296c0038e59032a122c633843d03522aa45308b45192631ac5238a4d18fe31f4257853f1d0e118450e89eb0869324e0308c92995b32b42164c93887a06a45538a5d17562ca45598c6518ce122c0ca84a7091a31f47448c69025a05dc54d8a9f150a29e456f8b8319261c2c6fc4e899c4a0a6c15182511b021c040f1879104593a1e4c682f90a76117a6e1cce3035d053e0a4814e95d32a045744a6f800e29c4537403d98e2370c01e4e858b9617fa741ca6116ed15de2bb84349d0310b443c8b2f1cff30445f64e7d8b62180273dcbdf0c0239e653d8b84981f29a46074e778afa21441704e7589523382656c007195a2cba739c3f118dd39c624381f49cdf093414d403d98e200f45278c789cdb29ac5ea8bee952f2aac6198a969c9329e45c186009c3b1e444c5872c9b1322542df46e59c3a31d201ecc7b1b12318c07a8c7101a600f463a86df0dca31ac20d8ce912f51b9663884a718fa034c36f867f18ca122c0ca86e490371a7471f8b5c8dcb206c6aa82330c76356a01ecc7b18c631e401e86e51c8f3924635494f929e) (ReplayFast.packedGroup 6 0x31c21fac3f518dd3aee75a8d811d7321c475bc6fd193e1e2c0514d818216360275ac4d3014a1bf4024800f004e0084011872d19ea31f4151853f0a6631fc759ca4118e13a264d084889baf0a6c151852704c5134e07f84d31bae1b9c14d871f10e1375e07f84d31d12375a756c1cb039232b2744c1b50535375e006800b1d120272269c0ff019a134c36d867e89a703fc0628d810dfa375c64f84d29d13237404d4dd7801a002c052809d0f1606d46c4872c9b031b9c20a818e89a7003400580a509a61cb40da88710dc21b9c04e44d381fe21c4006800b0dc21b9c2df809f05fa3ab2052c6fd0e3a1cac26980a505360a8c6c085271bae1b843738eb3097608b474481e704c6002c46d809e9d6714cc638853f18fe3ac65208c7c9d5f210c51b4ead80160034065809f081e0eea6ebc71d10e12be65348dd6814b1c7457c88710dc21b9c46d80a3814a00240514af989a61cac151889315f13a960ef8e6d8df22ad4535cc451759266e43c8e6d000d134e132870300ba034c01080ff022e042c0078c7518c600dc2698c651d4a0d6c1d783b11d5a31f47578c73014a1dd444988c5110223ac4838377121631bc4bd8a1d0d9e266c63b8437026e05c454d8a9f150a29e45468ac1170617fc30085c90b8e167c2d088791cba2f9c5f48bed17de29745308a6914da2a9c55a8bb114d606bc37c80070422085c05d8467048a077a757c6e11126230c440890712f53ab646d88d901493aae3ba86009d531b844384ea589a600840858ea5014a224c46c88c318fa22047538af90772104c6388a4118fe279c50e4ea788b60c22752c351081e224c46d83b915f3115c29f899a94e329c457c4ea3885a077c750cb2b188a2ad274bc17115362a145cf869f0d3a17244c7c5c71cb9134e01080ff001e0124025810b18c6034c395871d00ba021474784d31b02149c146853308ea12ec16c8c711d2e31f2269c72b053a08d438e86fd10e221ac367881d18ee134c20983fd02f231c46378a9b026e2a1456f898f049e31a474fc5550581134e38e886b0e560a7437e84d3131f210c13144d388a210cc27784f30b2a134c4c7830907713a7634e8e0382e6380c5cf4e9b87fa31ea74cc321085a2bcc6228b2a9d2f1c8c395871d0dfa098c43886db0236047414e8e958a7e3a4e5208c7e9d1f08b4119804b1cff00840074e5f810a023c0074869845a3192420c84110d1397630d861d1cb71be443c8e7f176139464218a389a7724fc4b84ac9903a28e2559c0e9026a05c454e8a9f14ea29e456a8ac117060a0410a8601046e08ec0e481cd19fd29664eb889311c9295e06980eb14030f04636485f915617fa114cc6918ea215463d8c6318e208a46328e5110be39746378a01137e33d43c9877d0f4620dc639886d00f2295c5648d3f1ad6158427d8de91d1610d46338c6d0a6231fc49787ed14b1295e6388c7b12ee15bc51c8a3b0f9226cc7474517925e145c1d44a0198f631a46388e5d18de1d546328c7d1a76327c63980791566106463584ab108631ec6388a01082631b4075841918d6215443686cf12ee31dc09b8173153e29e457f8b8318760d1430082e7111e16742b78a57147631644d08a61138e30944c34a01882631b4075841918d624bc421856f10da1b3c4bb8c77147604dc4d08173153a2a7c53a8a79172a2bfc5c18c3b068618042ff89c7061e171c5008e5e956731f46348c7110aa31ec421886d1cb61b3c63b8ab313f615bc2cb859508961354219847b1a8a28ec4a589f8956731f46358c65095601e46388c6918fe3a4c63680eb02f22a7c53c8ac115fe2e0c1a185ff061a0c3c2e38a5718ae297455981df04293a4e29a85950b32287c2b3845109a93a461af83d89cbb15ac2038ac9108631f4203856b0b2a165c2258e5b09aa11ec4ac8a3a9a771bf437f88370f421b844364ac98b2a165c2258cf51ad61df441b843509d23a3a42fce5118ca31a46388c7510aa31ec3e6885f10ca2b2472e89bf1a7a33d469d87931a7e35ac3be8c7f0f461fd463984fb18ce01e47458c6d125e2964637856b1d1f0b7416f804f03e929660748179153a29d456a8b1305020e941af835d14b13a2e290852d0869397642f8e5d18d12b2638c885f18d231c463a8c7b080e10642098c6f18d631b45648c7d1d1615bc74787010f761ef451c8a3705ba254424389bc9d1f15bc38c885f0dfe1d1c3a28819189e35ca745c4ab01d601dc3aa8d2d100e1cbc3bd8c6718e605e454d8a9f150a29e45468ac115fe2e0c10a8217068617fc2378041032e066c18881df156a2adc5308a6914be2eb45bc80070df2177411f861f02560d7c05d4ac998f631c42098c6d01d61064635807710ca1f346348855137e34f467a8c7f0f461fd44978c670a3605e454e8a7515aa2c4c14083a5016a138452cc24b1592297462b8a589c5f21e47178c569cbb397463e4e5198d231c42b78c7b18d231c472c886f10d63a2c63e8e5112ee34fc6b58597098210d427584e9146e34ac7474e51947628e44d989b11ca2130421a84f71d1f0b7416f804f1ce13a2e4bc8e5c9cbf36bc3334e5d9cb639742b785949cbb26fc2b7859708961354219847905ba0b843de828f018a098272dc9bf1c9e15bc2cb8cab096213a42758a39146e25446d289bc9cb3210c6344e579c9e14c4292843519560b52727c5990b2a))) (q (q (ReplayFast.packedGroup 6 0x1de405181f9050e31ac04e87fd18ea20046338c6301d21b3c63b86fb1a5a31fc39287190f9a1c0c02e822d1d1e25ec0258c71013e2904008817918fa2a6c54e8aa11aaa23346b08d91150a29d453d8b1d15aa2d8c1dd83c11b520a14140835b09ce0ddc485854318de394421b854b035a16246fb8aa7091a395452e823d1ae125ee38c8725045a1bf437d859707d211fc71649578b423952421c15b04b215c416f4779813a1bec6968c7f10861de463848d99baa31ba421c40f07fb3ad465585210ac616521f4c5991d52165a1abc3fd12f60ff41ab8e9318ca23646398d5718fa1dd4645848b013a200463387fd18ea1bec6968c7f0e321c0c02e893512ae36444ac8a4118ee220c6378c7110de20744218a3107d231a42ca80d3028a13ec7458ed308c21724534898f03322ea410b8ac795022b1a75ec4b51d150d5e1ab8c8b87fa3ad46454eb9847208dc6564eb1839a299a645c3fd013a1bec6968c8b18fd2ec65d886f89d270ff404e86fb1a5a31fc75b8c8a9c57113418442db85b631a26c3c2dd18d1322e6388a4111b7355c63e477991b63ac21fec8d918e602744008c670e321c0c02e8413081e10541fe8c7118d6318c0518c6f03f221bc41f8c77103a2154421877918d12eae172834491b3027437d8d2d18fe236463e8a4118e2104c5d54099813231925d5ce2b12f52e1e0e6876104292cbe3968a7d8b3618022a4c54918d129e63ec823b0501237673f8c8a8d0729f45c343ef885a361c125409d8dfa0fbc53c871b014a027436d86830cf23b0408189050c910d4616a8eb8814b1b3c75e409d94f21e2c37e8cf5014a0fbc46e809d01162cbc761886312e6103c37d8351118a37741dd890b146628e424089bc84532904114409d94f21e2c1f788dd0016003404e86e701f63b0a53cc0a518ce0fbc46e8c73081e1c0c02e88710dce1b3c36d8c6318ee31d4074886b103a3b54634813517560d5c46d83511bba3ad463e8c711dae29e472f837d0776030c48789e71d2529e627d805d18ea319c63180e9026a05c454f8a7915822a6c5428adf18e6103c6328b2f09521dd41dd82171566377c1358e9f18dd3b5e1dc83c106fa397c5974ed5908621aa75dc6890bf53ae67458e4e94d71be45358af285ab12c416a4ea98ace3a2a597c021165e046a6d6c6f9105e36b45d64dd78b9217fa5f6c929173f167c3344b2f801a02721f7c6fd1d520fbc05186e710da20fc5974a678df22ec460881c914ce001a597c3ef01461b9c438871b1d8a31d46398c6b0dfa33d463e8c6509561d54436881d082a0294633870300ba31dc75d83e901a63ae4472888312f624d44218c6912b228c46378595028a13ec74584611da617244c78b9f150a2af410b819914d2375c63f4a698b92263c5cf8a8515a61fb4768891710f22fb45348281165e08e42164ed38d3e37642ff4ed18b92171c4c78e5d174233643334ecf847608dc67f4ecd99b22e021f4c0a3082a1b9c0c780490142002c01283e91d7223924c7c69d131e1a7a1f4c87d12f60eec1e083e90a420e22762c10f0d053aee1f78c710dfa028c373887119ea31f4436841512f6375c7494eb9915e25ea1f7c0a510aa1e2c438886b0dce1b3c36d89791d6e210c638897312f231dc1438c63103a07e46398c6b18ce1c0c02e8c6914c21de41f78c6f0376008c6ea804d013d3ade75a84b3097e3a2c6f685949d6b16642cb852d1bd933ce2e38cae9437286c63f4bab926a36444418e9694db2cc45ea8bb287df01746318c6b18e204d405181f9050e31cc633896d0e0625e41f78c6f0aaa1de441588290df22eac52e8c5719e6009c012802114da1cb2679cc6318d631c408d8d890e5a224c7538a6d87820eec27d845709ce37c42a184a713f629421f7cc6318d60a1c02e8a6d013e046c6c4804d0e5a0fcc1f788931d4e152c1bb83c11aaa13ec63e84a71be129b602e8027004a008439683c10776224c27d83771102355445a8c7d07e6129c2a58df094c301240b34779826a05dc54f8a7917062bfc54d8a8515be155474f82c3047608dc75986f917562eb45d88bb314ba29845348a6d17822ad45338b311d6a1de42538df106860c346794eb59d6617fc30085cb000e077400e848d06893ace2e387350bfd39d63418c749c57233c6c84dd7944e38ac6c84ce187e631ba52dca5b000d134e005800d01410a1e005800d013d029675a8d81014a1b3c75e8eb8814b3ad46c08dd7014a3b1c63f84d30dfa3aec6708287051a1cb467a8eb718fa103c73a826309de16547594e75881e0a347638c7f1c9e3aca670ceb51bae134c010800f0096338442182da8aef31bc2b8857699c331dc75a8d8118c6375c7628c7301a6017463481351d9a06540da8c65014639d40b88a9f14f22b0410b877519c13b3675d80a51d8e31fc37e872d19ea31f414e85331d653aee7628eba9d9716546384ec98976131c21a4ec58dfa3aa664f8ea89d77375c08b80211b113a565408aa49baf134c37e8e9518ca1e2c0da886b1086375a74acebb0dc23ad46c081f90146103c74a8c710a661654762829f09de32aa763c53f143d3a5675a8d811d761b840fc80a3081e236c63e83511d2a0f0273ac40f091639d4762c5330b313aee75d8ec39d820d4420788d1118a220448383ba9d83103c4bd4ebf87de31ba75ec40f11a225344bd4e759cea) (ReplayFast.packedGroup 6 0xf861f08c6c87730ee463643bf877e31b250fca1f18fd287650e8c7e877b0ef46364d0598fa341463f45998b3231c22c9c59318e116462c88c70814307e42f6833301411bb6342896d0bda192c0b686ec8dd32154342864b12da17b437448e78bda26fc4b6833311cd1bbe42a816d0d0a25b42f686ee91d30ccc4df85ed12da23a2375c85502da192c2f686850dd51bc642a896d0bda192c0b686f087770eec63646058c0a31ca04bcc7318c6025c6354185830a318a0bfc17f18c50246639809118c908861108c64812b31cc631809518c902360468c628113318c0448c64811f31ac0478c648307060c631434d869a31aa04cc09918e50206631808118d506260c48c6281370ccc0fc816d0135028e19981f902da17b40514421878625b40b6833307161082184c33306110c1e199838b060d23964df85ed06662392470c333137e25b44704c9b98f2326c63e466f8cde31d2336c66d18e919063208c768c7718ec63a46458d0a192c32246478c96191a697c6851a5e31ba324c6850c9118e631c8c748c6f18dc63a463f8c7e31da321c6850c96190a31acc750c6a31da04fc16d0bda0ccc04f41f383f20a940f94121871609943258120823309941c5816d023104761c5864b02da04720b3c68502da0a940b3416587860a940b6816482d30f0c342816d02d1062e0c58c6285bf0b7c63442e385c631a2170c2e118d106360c68c628323064463146bb8d7631da2e1c64b0b85071613281c4838707e40e141c184ca07e40e045c18bda17023c0cc730f0231f23becc790efa31f20f7c1ef18d107c60f88c6883cb31a40f28c64875f0ebc63643b3876631b2299cc7118da14cc633453998ce14e4636453f98ce31b429f8c7e8a6b31fc638853518d90eb61d68c6c822331b40888c668217042c633410f98ea318c0878c6c87630ec4636440d98da31ac2068c6287ef31bc63683f718d5104e6368c71082631ea208cc7118c6104463643f998da31c41fc8c6e822b31b408a8c74820f318c0838c6c87f731b463183fb18dd05ae1e18685054a05aa20fc3c30b020ccc0b6838b083d108e1e1833302da25b42c08422831f063c63141938326318a69fcc7d18d234fc638411398ea044c63346c798ea318c3638c768d8731d463c86c318ed040e63a810318d903f663a80fd18c5042663a810918c51b666398c630db231d236ecc7518f21b7463146d798f631cc36b8c748db731d463d86db18f11b7e63d8c630dbe31d267acc7d19ea31e2339c67318e919ae3358c74901f203c63346718ce231d233bc67718e91ffe63c87ff18fd203663f880d18cd201e6338c7f100e31e2696cc7f1a5a31e2432c86518f11fde63a87f718fd1fc663a87f118f1202e63a880b18cd202663a880918fd1ff663a87fd18f119d633a8c74900731d463c880318fd204e132864b10aa204a40ac85513f6099440a47fb98fe1fec63347f998ea1fe4633480598ea319c4028c78902f27ec13288550c96205a425c84b18ed20e663b883918f120ee41d8c78909f213c6344835906a31e2350c6a118ed21864308c7890c7218c63c485390aa0a943428852908f31a44238c76909b31a44268c7690a331dc4288c689093212463442d385a631a269ece5918f1270e63c89c318d120f6634883d18f120de634883718f121c64388c7890cf219c63c486f90de31e264bcc6f18c6325c636481993f60994325881892cf31a463e8c7f1a7a31e2203cc6f18e2101c63d43ff87fe31c2202cc7118c61014637441998e231ec20c8c6a883b31ec631841d18e125864b089671101042e631810b18d930ee61e8c3a9dc328e42408a329dbf2494493880f98fe203c63a4edd82f205d403b813307ff31ac1ff8c6e9db71e2c3bf87008f2b1e546324e31947228ec4f389af1c613b664f583770b2614c4509843510d626ec3c587009daf01e40bc4ed593ce257451c4ec38d921e4c4374ec18d921e54754c86f10e220e46964e93888a06b273fc7930f2e31cc03c8c649c57279c6868a1d13622a5a6fac5250a6210d44d98df49c07200c3ca88709bff04d40ba4dd59c061a7a6abc4c1096a10d265fc4c3036608ca645cd2d10d92a8e0938aa296672b546288abe964f13ec28d8a009547035411b816f01762a6c62a8a8c950b0c44187899a8d6f18d435b4a8195022c9a1f9c8d707e529ee2ef86b6845708ac6324a75983e29b65f18aa294d329b42164a61817a39fa52ec7fd197d25ee43e887f11c1232e36a886d10de1fc464f42d98b2a015416c4779832604240a781908dc32ccc216459585b20b7c3a681f48a870dcc2af83ec8a4f0124063800e87e7232c44043f190fe0cac1f683f3018e0e1a1dbc3a507520d741b082e705d63a021bbc4b31bfd0d5e2a5855505bb0b64634422d8a4e14a440b409d813a1c6439283570dc21b9c3bc828701460ddc16e8025001e012c11688971c550dde4bc835685bb02743fe880106ae1b9c3708779050e0ddc0518c670df634b463f82dd09f6144c1db8c710b3212cc25f8595078313b421a43778042046a16ec3570dc21b9c3bc80a3050e02743fe8c751002319c63180e90d9e218437d8d2d18fe1f341bb82dd1d6e31c216ec21f0916318c02e8a4102f231f454e8aa11d9229d453d8ad516c60a042c482350a960b746348a610aaa024c637837307e10dde1ab86e10dce)) (q (ReplayFast.packedGroup 6 0x31aa17fc2ff18d9185e30b8c7291ab31ac46a8c7c9983330463e435986b231aa17ccc6b05f231b217dcc6d05f631aa25ecc6b097a31c2258cc71096231aa655cc6b195631c2651cc7d194631aa675cc651a9a318a265cc7d18d6132c63848d198f623446354ce799ce31ea672cc7319d631ea462cc6b118a31ea4c5cc7b18c63394635467d8cfa31d2340c68118e9079e0f38c6483d307a463245e78bce31da041cc730106318a043cc73010e3192042cc65010a31aa03fcc6500fe318a129c25318cd096612c8c6884b7096c634424d98ce093463443e587ca31ba356c6ad18ed0b361668c688d671acc63b414b98de052c631415198de0544631415398ee054c631414d98ee053463146a98d5231da0a4cc63029231a20adcc6f02b631a20afcc6f02be31a20b0cc7702c231a20aecc6902ba31da0aacc6918de0554631480198f22004633479198fa262c63f478f98e61e3c632478b98fa1e44632454198ca1e2c63c426584ca16041c58540907f31e441f8c768bbf31dc2ef8c728c7b18f463b463398ee18cc63a46ab8d5631da357c6af18ed1ac63588c768d471a8c63b45e398e6178c63b415998ee31bc0ac8c6292b731dc63d895b18dd058e63b8c6f02c631a20abcc7718c6055c634495998de256463d41818302318a1aac35518d505f60be8c6286a70d4c635440198de31ac2008c62882b31b4631841518f5102e6368c71081631aa707cc6d1d3631ba4bcc97918f525d64ba8c7a880731bc63d840318d5106e63d8c6b0836318a204cc6f18f61024631441798e2318c20b8c6a881f31b463d840f18d51fd663c87f518cd32866508c748c6331d43188c76908b211463b483398ee20cc63c425584aa319a33fc67f18e919e633c8c748cf719ec63a4d1598f2318c68a8c76993331e463e8c9918e533de63e8cf718f133ee67d8c7c90d721ac63c486d90da31e2112c22518c91e56639879518f1087610e8c648c1f183c63946138c2631ca113c22718c9182e3058c728f0731943c18c728f0b31943c28c7c8eff31e43bf8c648ef731e43bd8c72993f31cc64f8c788f2f31f463c879718c91e3663e878d18e51e2663c878918f9181e3038c728f0f31e43c38c728f2731cc63c879318f91e7642a81f90bda1e723cfc1f910aa26fc3cf479b90aa17b44df879a822f319c63a811718d904366338c75021a318a0bdc17b18c50a5e14b8c6685230a4463343b5876a31b2146c28d18cd03fe63680ff18cd03ee63680fb18c50a4e1498c66830f061c631410598ce041463140f998ce03e4631410198ea040463347f398fe1fcc63c497792ee31ea306c60d18e5185630a8c728d9b31cc63186cd18ed1b2663c8c770d9231ca353c6a718ed1b0663a8c730d8231da66bcc7b19ae318a36acc7518f21b5463946e398f231cc3718c629aa731e47078c7a8d9731ec63986cb18ed33c663d8e3b18e91b3e63d8c790d9e31da373cc7b18f21b9c63146d198f231dc3688c62991f31ec6a98c628da731ec63186d318ed26664df8c8e92d727ec4df89988f4326fc2f681f90f41048e1c5826502da192c091411b84ca192c0b6811a91c731bc6788c62884b0e2c199816d12da1604212411f84ca0e2c325816d023d1a162f6896d0666238a2f5c5ed0bd517a634285ed0bd10f0e1e1896d0d0a25aa4b2c96518dd267e4fd899e860b0ccc1c583048b7f192c2f685be933b26fc4ce46b98d7231da68bcc7f1a2e31e21f6c3ed18dd0a8e1518c66918f31f44638c72990b192c6428c769a47348c63e49f993f627e2643c685190d320e6318c8318ed34ae63e8d2b18f134966378c771a4a31e2130c26504c1097e152826504bd06fe13281f9037d342663f8d0918dd347663e8c6f1a3a31fa686cc6f1a1a31fa685cc7d18fe342c63c42a18542319a14ec29d18cd0a6614c8c6685370a6c633429f853e319a1c0c38118dd0e1e1c5838686f70dec6364e379c6e31b21d5c3ab18d90f7e1ef8c6e86fb0df4636437598da0dd4637437f86fe31ba1c1c38318dd0de61bc8c6c870b0f0c1c5838487130f0c1c44a19943231fa50bca1718fd0d2e1a58c6a87cf0f9c637432598de0c94635432f86660cba198c3c306610cae1958c6e86530ca4637432d87860ccc1964349869231aa4dec9bf137907de15281f683eb07e40fa454784ca27ec1c585469a0f341c637454593f61604132838b0a8913460fc85810666134226ac9bf066607e426a452998fe14a4636452198da1484638437398de0dcc636452598fe14946384d1b98fe346c63749f193e231fa12bc25718cd097612e8c688ad315a463842cf859e31a22c6c58d18e1162e2c58c708ae715cc63745638ac631c21f1c3e318dd157e637855f18e11596638856518dd0b461688c6885af0b5c634457f87861604152857e8afb31a42be8c6e8aeb15d4634457198d215c4637456f98e215bc634456d8ada31c22b5cc7118d215ac637456798e2159c634456198e215846344d3198fa34c463c46b58d6a31da35ec6bd18ed1afe35f8c769a7331e46318c6f1a7231da2dacc750b6a31ca646cc7518ee323463945bb8b7631d22d9cc750b6631ca2dec5bd18e916e62dc8c728b6f31d42db8c728c07180c63949db93b631f2119c23318c908be1178c64846308c463245978b2e31c267ccc7918fa33e46334d3398fa31bc63f8d3318f1) (ReplayFast.packedGroup 6 0x3ac073880f053d239e474887b11cd31be76585990abe32aa4b0cc7712c231ba633cedf18cd31c676e8c7098cb319476d8c7898d731ac63f8e3118f938ae6388c7918fe3b646324e0398ee3b5463f4c7398f231f463b8ec318e537d66328c7f18e631e47608c769bbb31dc63f8ea918f136ce63e8e7f18f131d663a8c6f18fa38ac63f4d5798fe31f46fa8c70999731d463f8c7918ca380c6394cbf98fa355c6384c8b98ce319465f8c6a98f731e46458c7e8d6f31d435b8c7698db31ec6658c7287e731cc1f98c6a86670ccc7534a5998e231b475e8c7c8bdb0ccc2f68a58813b31ec636809d18f1360663d8db318dd35ae6328ec918f931a663e8c691ad631c2631cc7118d631fc72b8c68989f319c6388c4f18d129ee63c8c6718da318c6c08c7a929b31dc53d8c7291bb31d463b88dd18f5192e63b894d18f508a663d8ddd18d505b60b6864b045231e26c8cd9118f539867478c648b2b31e47578c6883f307e42ca8c6885b307e416c8c688aef15dc634454398de31c42a18c6c9cbf31c47458c6c9ca331fc6368ec718cd0ff66388c6b07fa31b21a8cc6d18e231a41a88c6a814b31ec6368c6b18ee029463c4e4f98ea318c7628c6c9c5b31b475a8c7087e331a47288c78871731bc1c583f0908731bc4218c6887d331b463883e918d10b566388c6905aa31aa6e7cc7118d2393c63549b598e626d46324a5d98e231fc6e78c688ef331a463a877918c50dde632837718e126fe6328e5f18d525ee6368c711d6e3192420cc7918d2210463b485598ea297463c422d90aa192c1168c6c92db25b44df833312f5134e19985ed03f2134a143c3330bda05b414348cb98ea31e44658c729bd731946348c631cc2319a6b7cdeb18d90a9663282a51c5927ee63e89fb1ade31e2704c9fb18e2382463c4e1d98fa319470e8c7e864731b4637832318d539a66358c7d18fe3a1c6364da998f631f46348da918d900f663e8c7f007a31b26aacc7b1aaa31f24a7cc7b18d6253c6364093812631ea733cc7718de39dc634408b98c6022c6354d5b98c6356c63240f598e631dc07a8c74992b31a47378c668b03318c6358c9518d1005642a8581002938a67148c689c4b31f46338e2518fd34a66948c7c9c4f26fc6328e2718d133f62f68cfc9ca731dc63d8e5318e91b1663d8c6f18ee1b1463a454998ca15246314e5983f239c271dcc6318d239a463b4e3998c631bc7338c689ac331f415289fb1ac23192719cc7d1c6631a2711cc7d18fe38e46364a9798ea2a5c63f4d898c9617b46c4414f98c6053c63448db91b631ea661cc7718f6318c6618c6c9afb31941528d7c9b7731ec6dd8c769b5731ec6d58c7c91bf237c63e4d5f98d231946af8c709bbf31ec6368c6f1bbe31aa6f6cded18e1382e63e89fb1c1631e26f4cc671bd231c26b9c9fb1ae631e26d2cda518d138366318e0d18f137ee6fd8c7a999b33346374db79b6e31926b6cc7d13f635b26e9cdd318f5364e63d8d9318f935a64fd8c7d1ad231e26cbc9fb1b2d381e4fd8e0718f937867118c669acf31946b38c789aff318c0fc8d7f18d1351e6a38c7c9a870ccc0fc85811a85367663d8de118dd35066a08c789023215432589fb1021236646c8c7a92c7258c63b495192a231ea690cc7d1a4231fa4aec95d18ed257e4af8c6e995332a463d494b929631ea4f6c9ed18fd27be4f78c7e93cf279c63f42898512319a14ac29518cd0a2e1458c66837b06f463349af935e31f2127cc67049e31a2128cc6704a231a24c9c99318fd272e4e58c7c9393272463e49cd939a31f24cac99518fd262663e898918fd28465088c7e941f283c63f42c7858e31a2165c2cb18d10b261648c6887d70fac63749b3936631f20f6c1ed18d114f6633853d18fd263663e898d18fd265e4cb8c7e9323264463e452f98e214bc6334263854a098a0dcc1b918c906c663281b118cd06d663281b518cd06ce63381b318c906ee0dd8c64836f06dc63241eb83d63192648cc6518d226fc64841e198ca07846344219843231920f1cc6503c631a225bcc6b096e3192352c6a518ed178663985e118ed17962f28c76936326c463e4d1998fe31f463c8d1918dd27a64f48c7e92d331dc4b48c6e9a6b31f46378c791a6a31fa681cd0318dd27ae4f58c7e8af715ec63445798af231ba4e9c9d318f912ce63884b318c913266328c71099231aa25ccc7d097231aa25dcc7d09763192262cc7d098a31aa25fcc65097e31c2261cc65098631aa263cc7d098e3192267cc7d18d6133c632421f843e3192260cc7d098231c225acc7d096a31c210dc21b18c9088e1118c64899b31f463284cd18e133a66748c74939f273c63e49d593aa31f2469cc7d11a631ca46bcc7311ae31aa464cc7d119231aa4ecc9d918f927464e88c7c93af275c63e48cd98f6233463e48cf98f6233c6394cd399a631ea66fccdf18f5230663d88c118f9230e63d88c318e525ce4b98c7a99ab335463d453b98fe14ec636452d98da14b4638453198fe14c46384d1398ce344c63f453798fe319c29b8c709427284c63f4a15942a31fa147c28f18cd163e2c78c708a5731fc2958c668a47319c2918c709a4f31f46398c7f18ce318c6938c788c23184463946098c1231ca3cccc7318fa1e646324d4d9b3a31ea181c30318d90bf663682fd18d50d3e1a78c6a86030c046364347868e)))) (q (q (q (ReplayFast.packedGroup 6 0x214c37d899e9fc314cc2cc4fdf9fb632fc52c8fdd8abe3b2a7edc5990b2e159472f4b0798822c1a7eccca5153936866d0885c9faf37a42c84fd58aca37a27e9c8691afa3f463a889da9f9f01dc0b74fcd973a2c6e5b48b1a9f9701441974fc9874a3f1e7828a9c9f8b3e942af8565197e37a42cc4fc3898237b27e0c2eb1ef53efe18883429f7b064c0c880bd024200240b54fbb809205aa7bdcf7b07513bfe77f83d8963b2b4c55e82810556085256fcadf163a0b041ec83db046e0d845424fb99f6a33d43fa8fb7906e21b27dac87110de20043fa8fb3907a1c027d8cfab19ea3ebe3fa8fad906621b27d5c87110de20043fa88390e013ea67d285691bda37a47d3c4c10b313e962cb8ecb096a37a27d1c61b0c3e37027d0c713003606ba7cfc7b30f560af27cec5051f370d741d2451785ce145a598cb3108593e663d588271ee618bc2d48f9794de2e4a7cac2511b0d3e4e6f68f9193663e3e6f485929f1b1edc3e1829c9f1706cc4344f8981d605e27c3c6ff0e823e165198a3b09e227e27c1c257053d3e063958d7c9eff06640cd89849da33b4434f4b95804204825c2cbdb17be314460e8b95170a17fc2e485c71c613df62b78a389ef70d14589cb1318a22bf27bcc49306853dde0a985ea9ae331046b84d1180ba344252dcc4114b53dd62b78a3a9ee7209c4128f718c5e379e37c8de717193bfe1ed83611dfd3dbe43481c5004708c401188689edb1e5c4384f6b90661c027b0c5611ec13da629b85989ecf16646348a5d0a6210d27b2c9af14653d8e333885d0c32207435a4f618ace10d27afc25118ed3d7617583449eb7073410a4f598e321e747abc6ff10253d5611d81cb0dc13d4610b821510ba1c3c0e681cb0f9e1be45d98bd5166210b422182e7075131de14f829d005231da5c1ca3515ff26346f64aa1987a2bfa199cf5117061f8c29f8aa10f9a0ccc0608f54866714fc50088971eae3d641148333143d3d6629f890b14393d5e29f800b1eab3d0450e4f2990fe23925c1cf2917063d4e5268d4c97073d445508f290f9a293442d8ce711b6355403d8cf1121604dc50e81771ea62a7c2cd8c3d170636aa7a9c4e707621a0448680cf07113d465238f289e73139c1c4489d913a1702591cc1d16452a867948e471e52291c79c8f290a7e14a429d87e30fa61f7c21a8461149a216c42b89b311b633c436b813700f605dc5508a9f183a30f45618ae5170635544b985ff13ce171c2e58a350a9615ec1618a691cd93d36319890e9e731f341dc83bd00563ce47a68f2f143d3d3e44b83089e9b391c7944f2d9c0608a2794c7cd1e5a14d450f8f4d07720ef40158f2f1e513d363e68f2d0a6a287450f8f291e82002c0608f2f14013cb63e687e10fca3ce429983bd14023ca47a68f4f071221f4486868100663cb27a7c00b019e032c33f868105421b5c44e87290b813d3629984f3053d3ce63f087e5022d3ca63e68f4d1e5214d479c8a1c9e531f843f28533022e3ca45004f4d9e9a1f843f28533022e0ef27a6c7cd0a6a3b627a5c7bf0d713d262af856508693d1e2b68ce09e8b26641504f4398ee287a7a0c90b09ea0e2279fc7c904c53cf671b83bc822303fc088800e9e6703fc7994a618092298279dcca912160fb279cc90b04513cde39385c09e6b32ac2b285909e670dd41de4dc5822a3712798c893143d3cbe44d83329e5b0c2422c82a29cdb39b40ee4f2b9bbe0ef2794c34f0b313c9e1bd82288a4f0fb42938ce09e4b012c2444f23826a1a72790c07b1a993ab60b78a9d1542314460e8ad515ca0a1414082c30332065c11b8eac94d30b04161826b0472073410b86f9093e29a278fc57d07e9004e009870b1ca93c7645d832e9e37286c51989b11a593c6668287bb14313c5e4f388c69e2b0d1437c82f717663c4e5ea8aee80b708541a181c70616016a788ca4d11b53c3e6c186bc9e1b214435d4f0b8ee23532784c7730ee233022f3c6330bce2202783cbdb1e0b31445894f0389523302780c897060d3bfe1af8a849dfb20dc6324efb8e9a34b277cc75510e13bde0f28d869deb093414c4ef38ede3392778c113001d3bbe2cd86789ddb2da4552817495672acc6734eeb8afe28ea774c54b0aaa3b9e4288a3a9d530a8c05f829c987f093414e4ab3949a3b7c754842f1aa61b6c3678c3f09f6112c689845508ae08a44b989e7142e1f346968861147228cc2a587511ace01e42548775156637c409b857c987f30fc76c4edb930e271a61fcedf0db6354c75488071db6218407484a90eea3b5c5508c1d187e25cc11489e71dcb28cc50c8ee3934225f44e34edf999e3b764a582289db734b44b9883b098608a44f38a3314321d4422e8d669db339dc50e4ed5999e23443254ec990063b1e6748cce9d8b04dc0ba4eb785f23ada761c80d0ff61c02754cea913153b0637f874119093af607c8105001d3ade71b83b89d6b06cc6874eaf849a0b7a754ce470dcd3a9e5128a169d430dd407d8d369d37333c747c8cf1b0130263e68a1e97d721e46048c3317d53a2e15d8695057d38c6334859d1c613a1e4808c1718a2301273fcad9173330745cc4e7793ce08a2595cc45165610b2738c5cb03ba39be750842c9caf1ae435d874919f9329e65382849c6319a4333859f1cb931fe27d8a1898fb1e043c6870098f336447704c7788ba1cac0e148e981a6) (ReplayFast.packedGroup 6 0x2bd66088af497c730cc6b14b3d98662cf2216cc330859298e6198a62979730cc6184bc99866309a5d7cc45175d2cee6228b3a800f31140034bc7988a310a5d6cc4518492db66228b6c955331145544b7598822eb25b4cc4116e911265b4844881772da405d404796d2011a00fcb69003d2b765b48adc951b2f8c5464a8397c62a0a5cdcbe317352e9e5f18ba695b72f8c56d4bb9983a2ee2545cc1d15152efe61e8bbe976b30f45da473f987a1cfa596cc3d16592a3e61e8a8e94ff30f453f4a5f987a297a480cc51120122466288890969f31445a7471798a21c5a271cc5109c52a266288a8894e731445394bc598aa2f125decc5517792d2e62a8b4a969331545a44b3598aa2cd254acc5515292a1e62a8a8694ef315453b4901980a24025e2cc03120122b660088ac977f2ffc4564bbd97fa22b2448cbf311212eee5fc889097732fdc4484bb797f622425dacbf5112121e65f88878975f2fa443c4bad97ce21e23dacbc90f692d3e5e387b4969b2f2c3da4b4b978a1ed239fcbbf0e7d2d265dd873e96832ef439f4717976e1c5a59fcbb90e2d1be65da86f8967b2ebc37c4b3b975a1be2271cb4b09c52ce65a784e2966f2d342714b359692138a239cb4108e52cb659f8472952b2cf4239444996761122549cb3908912a4659b8448951f2cd4224442d965a10b205dca9501752a3654980ba95172a4405d4a89951e02ea543ca8d0175011e545804695072a240234a7f950e011a53bca83008d007e53f801e94e729cc00f4a5f94ee007a003ca5f000d42b6207853b08622acc65585988a93152407d8d5b20112ece3288bb29cfb250c73e5065a0ca15ba851d0a30a6d36a609a8da893f71bfc4fd4e09885e3822098c063026126de37f89b69b2726c46c94d738dfe35ca705c6ff1c1533e64328cf899af335c3734deb851237aa6b6c42f1ad9326e3aa8c9a8acb15948344f9781663e5a7f6c3f71fd93e1e3a28f869ee71eac7b94d218a263482665c6d5199531fe2898c7e9d6f0fdc75b4f1993123c6277cc76f1df13cd62198f349e67383c7994cc38da6330a74fc1331d3d0e2e219838a9c1b1dcc7064cef8aae33ba68fc4411a3d420e36190829f5f1b247d74fd587fe3f52637c3ff18dd3f6e1fc8fda9fbf0fe47ef50ab880a3f12009c20900253a863658cd087fb102c1fe435188160d42733c1631ccd150e1fc85429a631df46984ca18fee3282727c6df1c9d255620189549cd30fec75044c5898a39a264ac0f91929325e1fd8c969d2700647494d41949e350272cc7511cb142a62b58e72a14f152407e8d5aa14b093c77bc84f1ded428e6f48523137228d451d90a18f8227e284fcecb0b3215841bb4f75903a3dd284ec15f001d426e0b0800e9de304047785099836a06c42e05097836a1c0284ac80b0ff21c02849c2a3053e06c4126800ea1230574007508f842e0654151508d94c21ae2845c6350d7142263db8700a10f415c6ee87f318c941962a58ded058206cc8325085861a0d0a841d05710aa1dfc41c886e936f20ec4db8f84a1032e34316507f861a0f4a83ec5b30e0141766dd905ca0ef27ac50d4faf9f563ebc64f4bef8e3e1c02533cb8714ce085204dc04902ca002c04d4bb38fc61dbc2ce859f0b42217441088250df22ecc5ea8bef15de21e41b0862511ee0e941d18cff07ae145483b4f9b8a063e6a83dc35d166141e667080c7070d41de18782f4a0eb0b9c1a25073839a209416150719f421802837d05920d214c46f6506d83ae0b0a835d0410a6214946f68cab0b2d40ee81d9040a0d33b2c2cb852506ed419e23a829f054613bc2278434a0cb08d414e5063899216627eacfd518de12c46f4506193d228ca82fc5310a4a10d282ec6b520b7211438050598b323b2c25f8deca07312cc81c505790e221b44198c64a0ab2e0430050538eaa1dbc437505193320a72827cc9f0c2d4136438886d209720d464f50498eaa1dcc438504785020b047028ad2a08b0a7479f8a1a95bf3b2c2cb844b0a8e10cc26a4ad5957e2af46288c5515aa2b7c821c197050941062cc8ecb097a37b281fc669207b3b34300503b9bd212c481cc5690b2d40de43788010fea40d641d8700a067085410b81cb039206640cb8cac9b5f199c6d78668a0631674300502f8b32343c22a81c4a05b356c0c8502b8326063c0a58d5a9cfb250443c8be718822dac73e50298ada404451a8ce1018e13d41c34ac1958230f4571455f9faa0ddc2af85231d9515962b2855f06ee10d42988598a04f21b44389025906a3192811c2c1046a0a62810c3ed018e059a5c5cc411715407e2738386a03b3eac7d78c64a0371bf43cd50199bee39b2741c8790bb63a0c5f4501786223a0280ac311061a3a027eac5991faa165a809c54b0b2d40462b683ec96df30445b7500f817e098a552cb69154a32ea7cbc135025a3e5c317500d80ee05e2805c52304c53ece41b8fb2a01306440c98107029d401e083800ea00b03ec0a6818ea0072f543b4900197661be27ffcded0b213ff641f86bc9ff7199c30f861d13353fe61b783d29fef125c7fac1cb04293fce1f483770a4215847654fdd86e60ef27edcfdb06ee14847ee4ff18a663b2a7f7c24f19553c4e17b8aaf9e262aba7f6ccab064e150a7f5c6670cd2187430f859f0b42266a7f4c3e914b234fa7f3c88f06893f962998d3e9fc7)) (q (ReplayFast.packedGroup 6 0x32a46aa5135877a38dc6aa51338b921a5a898c6331aa91b963728d54a25f22542e0512d8012002c0b5464b999e233432545fd808617f2895c7631cd944a66de87dd0fa22ec256ac35f01560e9236fc6df15aa429a88fc2e90751446e1b0894107b12b5688f86df15aa043c7634ad5a23e1b7c56a911b223334f44364ef9999e36444a58895112619e450b89e90c912b5656a9129021a1b7c46d8ef9223144a688f86df1d8d449e2d881df15762dca892c55505820b0c11d823704722ec4585836f1bee0f4c1868e6ca24718ec33e51219ab230e44d64f3987763ce45004f0d82ae3c3288fcad50dbe236c88d911d9482200a88dc6df11b6293456a51198dbe40b288bc94307b5445603e8215068611bc18889aca21b064c0c7814b0115429e667894b18d940b66c18cce9df3143c667893512b2024c6c8894b0452051444184a70b122d745b08d8f15423bfc03a8e4f85d20d1256ac6df11b6429c667893512b2360c6c8894b045231b4449889515aa393c6748ef90cf2043408480fd21c2192437f86fd0f8a1efc50b910d1ab640b4813804f0f3640bc889c22b097e0712886c88319a612ac3d088670fca443256ac6df199e364444a894b1b06444c56a810ea22719f43dc8c87031d2b563e686df214e333c4a58c6d1b06236c069810d01fa438456a8d5b205a41bc027851b221e209c3b7885d17b63294142819504561c6440a86ff0f35443e42a883b163b1dfc4374ad5821a034c36f90a7199e252c11489590f9a36444418d83028a31b449a88db19a612ac3ba910d1006146c56f854b1bda42e421b830d06222b5458e8d8f07b20d741b08e8095ab411c56a8237047240ca886c145104e21746fe8be517be2c145408ac71cf20d1410b860105d20b9c0cd8eff0b62155c5b78e34a14f15bc765859708961b7c3bc90a711b6333c6c18d91129608a4636889509aa134c2198479221a444433e910f021d44463dc8648a21f0434530854705ba1fdc130510d99d219e453086490f8e0b722a1c83b076320d438043298ada259419480512022150c1d89102a2172e4458651098a6a287a883ca6f172618b2882cbe30bae298a194c56d12ca0ca48728fa8a20732fc2c85101a04e21b4438883b0e361e8287fc5b3193e1c0441d88669d5701e475550fd80a2013c24450fba0be26cc6a38d569e4b01347924deb809237aa194ce7319c20dcc1948cbf21f3397c2c850f78f2226242e050f590061b0c31890b2929b177c4a687410c2d43ce59283d6a1e324f449c8cc6a1df287c50e859113ce37b44ca8880a1db27ac50e50eb8ada380482f8590a1d31f7c3e986f8a1cf225c1ac50e58012003408c50e38012003408c86c702a602040c850e1821203f400750df9362212c51d900b0d6a37b450787430982276a4bfcbd518562cc44bf8a9185ce066424f8a9121bb2c041a250db92e20edc86ccb1b1841435e2988525086a26cc65f905b12ba258c6a389890f0a1e2c86aca1721a727a4380505b8a4a32fc2988ded1aae1e1482d50d193ce31024b1c96312ba2202867c197219b0ba400f50cb8a6e3e9450e859909e232fa864c5990b2e14942408434a18f0e8c1d080db0a0632b2862c2c10586430e11b82392183072c65650bf8a6214945098ee108692db65b68b76a16342c450e90bd93d632fa85dc05d032542e61ed8343216f2a8459050b582a6053400750b399ea20fc433494992922f8c606505b8a4a14c421a89b3099a355c3c5905b147542c62c88aff143d42be3878bd4a1471b0483e8a9701ea1c0283ec8091861413e2b68d570b21402e4d8884b146540062998a009f0707a40f387011bd23e0c21a425384a610d279ac2a320160a6a799ccf5187b21c461e886e9c5736342e68b749bd7009c0074d6f831e064c0a9814d011b02340074d63831e064c0a6808a94eb29d40bb48e18c2e22bc44a88e0991b2b745a64c558f26219a5dacbb51831314648288c6988b03840cb816f1fb20a12608ccf510dd1abe3578c11188a1ad42ef88550cfe19e405e802d001d311660886310d5a327c64686169823014c0278c108d5f20e4357883310aa1c04621c5b30cf1304635a86310c66327c30b88950b66220460887008cdf310c2f185e10bbe215462280c30c6218cc337800f193e1c04440802911261cb2622c8550d7619e4419907c98871af435c88330cde413a620c8d511922202178cbd51762331c1788dbc987b20e442a4c3398661af435d85e30bbe18d400788550b6e39d2619c839106621543808c318b6639d2613c6b90c6219bc3c18616984b040c08a800e913b00cc44e47838f1e1e0c3804c1d983a19f433f85b70b6a16cc40a87b70f761ad402985e1001e22040638f4c983b18c431986ad0d5e301440a87011cea1e0c2da8c8d1102013c608c8b10ea530162d9878f0c2d300e33e867f0d7616cc600c7b710292ffe0a985e30d722ff631988c697f7165c52c8eca97f3133451d85911366397a5fbc52d1add2fd633f86bb0d721d2484a4bf3944638aa5f8c87f214527ee21789fa936f21fc4db416d947a05b25f4c28d1bd52f9e1ff8f3496b714fc7994b5596b62d52558cb5b15612bc65ad8af0961f2d6c5874abb96b62aea5eacbd520012e465ea8b9096f72f545bd4b7197aa2dc255ccbd515712e3e6088b8e96f330445bc4aed98222bb2585cc111615) (ReplayFast.packedGroup 6 0x2f7c54f8e63153638fc6c78e051aaa25cc8e989e7103a287450b84fb1a2627242308a350a9615ec6f882c30582126475991d91ce31d8c83d87b3048e39c434c51db956a077283dce6d17aa41ec6fb51d99d6636ac2ff885d0e1a172c3d48e6ca3ab344c50f51d39aaa25cc4f38a331392285a8e8c6df239201ec5a991b1026e3ea40738179153a2a6c54f8d9f194a38146ba8e6317be47445298c5918b647543b891d3104e208c40f856f167a456c0cd84fb042e475e2458590a3ab13348c9882723a61d5c3b1885b167608ec16082810a9613ec2c851d390ba17fc3ef87d30b8e2cea8e8d1c90dbe2d4c8d88fa900f6039c0bc8d9f17be2a7c7318d75153a329409b87e50a360a1414091d10ee2456c0cc885d104e208c40f919f167a10ac2498acb042a17fc125846d0d220d7c70d51d1a3921b7c5a991b11f5201ec0738179153a329428d87e505020a146cf8bdf153638fc7828137099a46344138a79046e21743ab8763176236345c78aa71d260e7c1d48361125618b457c91cf8b921a6289cc49f227147365688b92a39708dc1b0862ca3932d4c67351c78aee056c73951c58eaa08c28e1c9bf001e06c411951c18b9629da8dfc5c90d3546de5a991b199e2192a64ec8270d3e32742f9885c9bcf379c316515d86be0e7a763c9b320bd2d4e5268b52929f15dc4a74e2185f2377c1dd4da38aea15ec21a4b538dbe2d4c03c807b22ba28fc2648535215a3ffa5a9c6df1d8e33c45a981350ede45744138a3f1b4614d436f885d066615b47654b53a2ba3b1c6788a3f0a6a464c5a980d3077a28041728e21236212ac8db8b03068946e68b98320a36f28fc8c98ec722ba33c429a8b5301a60ef45008e21236212ac2b58ff10ede2b145f0821704ea46da710c2e523261b7c09b91b9095638828dec34523772a8454f51b98a6a42b417e8f610b2232ac27a8a1d143220244ce4b53947e464c8ae85351d8e1dbc36f8b530ad63fc42c8848b236a46c28dbd15d0a6a1644763876f10ba20744ac8a3b116217b44729109112e19d450051b582f22a7c6ba8aa11cc644ec10b9147068a18040cd888f0b620bdc5788b7296a728fc8c9915d0a6a3b1c678876f0dbe0ccc09b8171153a2a6c54f8d9f194a363c6ba8e6317be2174411881f0ade3fc42c8913b0916085c10a914703362cf437c8b530bfe172c3488a6f1d4a10ac236846f0a3a0f748d9c0b5050146c62b5894f184a25cc8bf515d949a45728d3c29f1a2615ec0f18d86a2bb3b1c678876f0dbe469c073915d104e04d48c78079147e05c454e8a9b153e367c7828e051aea2a847318bdf16a244ec6eb885d20d61f7c25585ff170e451c1a185cb21d245c45388320a35f08cc687874703ed46763ef87d321d239b453782370579457636f91a701ce3b1c678876f22ba463c03c919d02f212ac54f8d751542398c10b8215228e0d141a18dd70c0217fc0cd82eb008a11bc8d6c3210b622dc457b5187a30e2f7a8aec6df234e039c7638cf10ede04dc0ba8a9f1aea2a847318a3f232601e48ce84ab0c0217fc10b8343042a451c7f385c70b9645728d4c39b068144a62e385cb225129f653e8680a34f1b7c7638cf1235204d43b7903b00f6469a8d4d1a90ad646ae51f85371d9546a636f919d00f63b1c678876f026e469e0bb8a9f1aea2a847318df9231d46960928170a347356487451a180f2403454f8d751542398c6fc51718fa617fc30085c721d236346ac8b6b22e23e6a8cfd15b10ae208c40f916305022f5437c8b31047a17fc2e58a6e9bf312ac3008217068a3f9c389801b05ce37e28ceca3f18c5466e5f28e951bfd466668882c2993b1a7c1eb85c706be32728cbc39f22d70d8457c4ec7949a3b1c8b58a3f199e14d46c89195912e28028b5cec7149a1b7c76f916b01a6309401b8ccd00f61dbc1998179153e367c6ba8aa11cc62f7c6678ff30bfe180442e8d830956171c40f8343042e085418687131d493ca643e8f28a323079442682e0a24f07840075111908e21343804ec7999a3b7c8c884ab224e1b7c526807b22d61dbc2b78ccf1d8e360c6c8894b026e22540bb867d147e2a7c3dc9111152e35d464380cd109e08540e382e2a32741a484f856720bd449e76f86df00f645ac3b780d302f22a7c6ba8aa11cc617fc300919109560d141a18fe7042e085417480410e2611bc39e9126a32329348c7ca3f20dd46362b78596a31707140048168a313077c10851879cf217fa8c2c737230716c48c0cb6f176145fe192815f19c145f61278434a2f70b8427782daa2f324244cc8a1a9c83390434c51779c6a45d657682f49f9304a406b835f1f9205d28b9c00715e545c644385b0a2df06cc21a516d8b8e396a8b5c76f0dbe333c4ac8d831b2204cc41388d1112a01ec0bb8a9b1b3e38fc5ef8dfb10ba18643e68678a2d318d435d5167a2ce21543be883d10dd459e438886d106e33d28b2c1df06422bd455b516381da410a8b0c93507b1457e2798386a2bb0c340cd9126a2b7066c3ef8284a2b3200c8ab5113a22608c28abca17143a19e439384571339455609d9153846e0b028a8c7c7053544fe401913ea29f2aec61c514d900a3b1a8a5c83319e9452603f8190a28f065c0398216a28b0d7c06d83a4a2871f9428d8281050a08ec8a0c2371a0144fe50b913da1ee19e289dc4a32273066410b5137999e))) (q (q (ReplayFast.packedGroup 6 0x3532756d04704723ab291dc84904a23e5402782dea473250c188869d07ae02e4316460f8c1e1e0c3fc8678a11b18248465237845636dc0fb523590923e52919c0bd02d148c657a8320a45f12141974edd9dba2cc2916c1c7057548ae1758890a44f12946e54f4d9e9a220248cc36112320e92907c2e90681477e17583a8a3332f6c5f28ca515d2466414251b5838e20746c34edd86be32da619c39f227e0f4a36fcb1b23bd0ca619486db199e256436f8c3306521b6c6678d911296225444b867d0776033c79c46df86521b6c46d83290db6333c76e86df06521b6c913920f026e333c25391b50aaa429c6c8807b112637c452084fb2453200c50f51b5a44e129c36f83290db630cc08b80d3214e01ec88787752369443e69e910f10d9489e19486db11b60ca436d8edf1866045c36f80d306521b6c853807b12f61dd425591b4a44b35c41898a5aa4473ae413d52218b8219e290fc09d0e01487631b8c6ca4371ebc140521980ee3392909c00706d22caa905c8b5065d44be89786788b771bf42dd86791cea030c3244fb79f6e31928acc2d51bd2373a8a6c9c310d944fe7828b1e98670ca436d8ccd06521b6c46d86df1866482c667914d126a360c6c88137110623440ba807b094e2a7454d8a9f1b1e38fc550834506860ba4173830f061a0c4477f85550a9a0f147f18b2b1ab22f3c43c86291bf61a6c54487af0b8e20ba77cca6f039e3562764c775042937e60ca88689867482c19486db241e37e44018ec9199e22bc89f915911ca3be444a8c32a2b31b6c11488d122b144fe40186db1aaa240c482913f005a19e26fcc3290db63b7c19486db11b6482c36f920f00f6484c09a8177199e2a6c6c88e3f112a37e490b867910ce186440e8dfaa42f215441d886e9bf30ca436d86df11b6484c6678d91112a220c905807b241e04d40bb8a9f1cc62a846ba8a9b1c7e363c4ac89350eaa485c8138679095637e48a38619042a3bfc15b8dfaa42f1d54402910f0956451c56f92158a963bfa909cd3d0ade21b44028adf221d48465b885b0a41f0ca436d902c8d6f1adc1305159920624148ac517394c636e42164c33818619e2357d173063d19be357866f18653dae41c8f6aa41b1e54438514d86521b6c36f80d301ce4532194c32924171b5c8535209814e29ba82ecc6d0c661b5c2d9860320b9481e4189205967a2f42901c00d070602f475f8e7308fa0cba900ce7300a20fb28ffc75b176147f629784bf0366117a8fdc2db05c213bc13051f9868a47de5828be4a3eb0e7c8f9c35f1b7947c671a85d315f147be188835f07ad39be0ee850909fa39ba8f6c5df0c062a5c33c51e9950a0d028f3ca8107a547861a2834305d62a128efca81073e0cdc1e951d995f2331c5d88245196d47266b88aa703593f8e17482e7195936a6092813322221af25a9c3db13e72c8c57246c5a2b6458c657432996a61b1446d832913e625646aa8e3713ce4754487866b142d27ce19486df0d8a2d4c46d8cf11b520ccc6738d5523be01ec47589e7103a47ac0bb8a9b1b3e38146c78bdf10ba1dc43ab876313e614d4892853e93e71b7c362833316a60ca446d91df1aaa279c8f5881d19e236a4673807b02ee367c5ef885d0ec61d5c3b88a9b1b1e3814475897323ca4764892880e86531b7c3628b5313e623346aa8e3706520ef41dd84531a0e291c5fd4329984a291c19449f38dbe1b145a988db19e236a419991c919ce23346aa807b23c2291c52c8e5f0a5a05dc2b489b31b3e28d451d8bdf13e6207442e87550ee2276c7f18ff2a3c32d4c36291c90dbe339c19988db19e236a452391d980f605dc6cf8bdf23b221743b89058a3b3209c7ba856f13a216428e4cb5312e6236a8dbc4cb0b213cee2bb832298eb0ef42c88373197d1b165a986df239201ec8db8c750d8a236c4ac8d5523be3cec4f391eb026a05dc6cf8bdf23aa285c3e6866b152e21744878d930ee20e046b551d5931a27246838d0ca3633bc48494fcb901e475279dc81d104e15f4763c8c11aaa256451d8a391366242c79d8fcb1ce531d652391b723922d4c36f91b1215215b46aa8d0d1d8e31d28c6c5c90b96331c17583450682119419050a980f635544758fa901ce1f9428d8179153a367c6528f0517be0a1414090a910ba1dc43ab8763099a463453c823704722cf46c68b09154e0dc48e8ce93073d42a64ac88c11aaa15b440e88271eea28e44d9890b1e760cbc02890a8a36f1b7c8e4807b23a246dc09b8177153a2a6c54f8d9f194a38fc6ba8aa11cc62f7c8ec80e70a1e479c8f48771094a456c42e91e1042947a68f391d123b2143c36f80e7239201ec8db813702ee367c5ef8a9f1cc62a6c6c78e05153a3c146528b5311b6291c8f487570ec6216c1408d5523be279c8f58555047637c41618499091a41ea8f5c849109e2a5c3808791142d47a642e85ff0fbe1f4c2e485c7176235546d588eb15f20bac44383a8a3cf47445a988db148e20748efcd5512e6474c4f38a3313622a5a8ecc6df23a2472403d91b7026e05dc6cf8bdf153e398c5508d75153638fc5a988db148e203c8ec8771094a085c10a91df10ba1c3c8f284fb23c337c42aa91e0a3cb28748f1c9e71aa9478636f807b026e17fc2e3855123ba1e9c34e83d10685477e5a991d1148e236c407881d23a547767428ea4a3b301ec09b81771b3e) (ReplayFast.packedGroup 6 0x25d451c8a3313622724922ca971d4d0ece4f3863320162a5c1d9524393ae285a913c7f713d2285a8f6c42f04c946860e3922703c14676194811922e3291c20e512986520464872ca4d08393a2611c8d58992335541efc9e723aa285a08cc329023232444ac8e891aaa279c8ea8a170ce22a5c48789b107be3432744c1190652291c2034e57a0a228e2648c119065229342034a69850208dc11d807722b6458c3b98a6693ef1e2c3804991936226cc380899108690ebe4fb87c1086a26cc51d411982320ebc72343b3942e26244c68a1d04ca387c27389af121e22021d7c1190652107c1d783b3149a291c4ba8d5513ce2874338890e8c1f27a450e4385858607248624293883e339208cc0d30652104c20c82930c1e0e143b88119101e14dc8d091e48233183c1c2877101a60ca420c8413023204dc7e78d9f17be2a7c7318aa11aea2a6c7028a9d1e0a01dc14987d114d215bc4ba8d5513ce47ac51c4a6980ee44e409b882716a2217452987df0fa6316453485571655310e50e8a1f13d627a44c68791086a1c044d988dd909e28ea3e8c771227212ac30085ff042e451c1a18fe70b8e066c2d8830d22e22dac42e881f1b190e16149924701a6183c19484190826046409b8fcf153e30ec6ba8077052643944ba8c6d1186233c6a689e7065a12ac3b98385142e287410a897d20be163c4e3858b038e3a2208cc3290832183c03b82930826034c67887d10ee2403454f8e630c02166c08c880f234244a208cc329082610643e8807719e2360c069900d153e398c2ff8601154235d487288dd1cae18cc31a8d55023212ac0088217042a2e1c1a18fe7033607241888b6d8b622db42ee48dd99e2360c2ff85c50ade214451c8a3b1e1e27ac4f48e59017a09846c347d199e2360c3e88c6d20ba4394319880f0cf11f46678832912ea31b43e8863323da491435c47d199e20ca44ba8c6d0fa218cc621460f85260ca420c841301a6183c09b8c9100f605cc54d8e051b4e23744078537143a27ac1bb85930ade209c83248dd826e034c03d81731b3e2f7c54d8e05153a3c1454f90e5246609c446e4da78652369c8f2858b20be26cc8cb91e3142d465e50889891b2228d26d3c4cd06522a5c3c289b113b625d45078b8284e3209c7318aa10ede18042ff8dd710ba171c2e587cd0fbe1f4c8748da7143e25f41388e6d151f1254842427185860af42ac84df046e09ac1388d591fc612845474da78fa61f7c5d884fb20be11841db919d110e0ba48cb48dd8ade369c170924d03c6133446e4da78ade213c4248a97248629742c9905f03c6369c16e524d85c20b7c71380bf0f92492e27b8260a493263450f5247901e14dc910ca1d20a3279c6364c918dae0a4c194841312ea31b44678d4d13ce0e148ab8a17143a030c31b89990b1e1e0c7304385901219c448780c1070a10c4292899d1431237682f85928c1f0a4c648860f101e040429b8a1d143e27ac4f389e91126098c8288d548c1f0a4c678860f1922360c194841301a632ec6cf8bdf153e398c54d8e05153a3c14099841900f6439472b86710c6618c431a8d5502ca237408c876f002200a430085ff0b8a1af440e884b10ba1c043ef87d32442490e2c790ed06ed48869108a1f09f6417c2308d0f038e0af411b908d16d616c44398887076d4886449871d11ca08bc44f81c703ee0af4230823704e20edc44391318b622dac846cd8d0b9e296a648c2931b0615bc4288e03147228ec6aa89eb13d222c464883772492361c6d3c0bf04c130162e286b48c1f33c419484131b4e1f4463688cf1a9a18cc8f6908d18861ae460280bd02ca4394027880f0a6e183c50f823108a22672621c84d22222a5c6214da792ea0ca23e8ccf118da18cc8f686b485270ca420c841301a648f403d82930ee2403454e8a9f1b3e32946ba8bdf2262369c413922110ba3bc401b87d09b4f01ec3b880d3201a367c5ef8a9f1aea15bc6d38ef1234200dc921881d0fa22172921d2410b260a346f481ed1b0d49062458cbf042a071c6274da781a640346cf8bdf153e398c6ba8a9d194a1dc403d851b21ca1f941409233050a217411a8199103a467c17184931b4d44c614983290832104c069923d201a367c5ef8a9f1cc635d454e8ca50ee201ec6789131244246846aa8dab0bfe18cc2cd85c51b76491a910c51b0fca29e48ad8281050a217411c8237033220948198bd509262cc2898d243247944a6898867885270ca420c923d00f6104c0699221026e05cc54e8a9b1b3e32947828e051b1e38fc5ef9241147e209c266892b1de2040401b87d110ba1d54730829324951f4603d813702e62a6c71f8a9d1e0a280c3e88a0707523f2448c82e92252441c34c524b852241942c9492b904e146c3f28a7912320a1442e87570ec61be45d88ab1171e3a4c91c83a912562be2920ca3f099a490487281e10ade4922920c07b01a604dc0b98d9f17be2a746528ef10a361f9414082850ade08d40ca923305be207442e8755248149262c98291051a343c53082dca4430ca491e841319e225d49218a3f119a355426686331cae002400690e5249239840da8293244149263c587850b82491e84a86789caf395c922c0bd02c9490e194897519e228fc6aa856f10a218cc35d86b5147605843a78cfca48339841438232a47f213c380460f8f0618dc307523d947e)) (q (ReplayFast.packedGroup 6 0x38145ef885d0eaa1dc42668e071b2e164c0d9854b2045106e2b788dc87670ca4203841d04e223346aa802712f225d436b80fd0dca18cc729909510162fd44d88dbb109617040298a3b001605942b74271949a009c194897901fa28fc40785371cea287c44a89990545009e194897912ea1b5c07e8027083a1054204841b0a1e09c46aa88eb1256491c4f38ca1076620748f581450aaa214c39789b116da30043e6885d0ec629942c48b5d16c2381455082c1047608dc5ea86f90e4201d40348a6e94cb1554287848d0932299411d82c1208e2b8400a8c05994a09fa532cbd518962cc44f0835d047229949304c01943a285c70f898d04c92db62aa814517ca2f7c5b38ae9174a162416192610582123424c84a51c6a2cac11d8237171e2ad492c492b8652009c8b8472186860d1418882eb198d09c619490e5004f0ca44bc89750dae03f401382710e42339c9238d55103a23ac4f38ca123d624ac70791d507662864429905d1b26112c683492b80f6107c099855502ee2a6c54f8d9f1c0a363c7318bdf0586071c4958e75142e166c4ea89d721ee18043b8802292571f3454b885d0e5e1dc43e8c76322491c86526802684e3291c013c6d7065225e407e84130832101c073807b02f22a7454f8d9f1e0a35d45508e6317be009c13887710c0217fc2cd8e750f9a2a5c42e872f103a491c3e884ab0686451c7f38217061e0c443898b6c84e3009c36b8329083201ec20980e702f2367c5ef8a9f1cc62a8454d8e05153a3c14652840712f225d407e8da70ede18042ff859b0b8a39d433e87cd152e202493a885d0e5e36a4138881d10421af431a8165006e1c842818515151e2cc440a8bd50e2609f240aceb9166216945ea472185020a1411b92830e26006c72a40278dae0ca420c807b0826039c0bc8a9f1cc6101c51f8d55004e467c60086e4804f1b5c194841900f6104c0738179153a32943f2851b050a065451f8d9f17be2a7c7318a9b1c7e363c782840712f203f426687210dca39d409b859b125618043aa823310d2009c0f0809e8e430ca420986d7083201ec51f84cd01ce05e454f8aa1153a32943f2851b050a4a0c0ca8d550502367c5ef8e63153638fc6c78f05080e25e44ba80fd180204dc40a892b0e061c64390856f046621a433e828703c21864484800f1472004440e885d0d321d5c2e58f7c98030ca44bc89750dae03f472986330b361c842fd8c011809477610b821503364772950c1971b794a7e27d8a1ea53b26bc440529b9fce16c294cc5751ad54a5e40f87d310b94a562a8830d07b54a4e29b92731bda4a469378a1ca51f078c82f52758ade2a5c427905d217e49be4f592749e9b213c7a6926ea51b1a442fb528b9b4628ea944c699250f166c30c8680a50b093c65f519f826e01ec0bb8d9f17be2a7c7318d751536363c54e8ca50ee21f9428d80e722c644e442e915b233e208c40f842b09260c3437c82151df211b41af83d2a5070b9c940c43d06893df6721823f1ca9205609b807b02ee367c5ef8a9b1c7e363c54e8f05194a039c40a8c0112561eec7be526fa4de063293fc1e11b0d49f63c289b11a8d1b5e19486d71ea6101a7a6c1e51e9941f63df907ca4f7250c57c46d79ea61b5a83ec7c514651b5e36b80fd0652104c20e8cf1026e48f483e897518da233c4f38ca10e0241742a5856f0b1616344138a1d14321f3440780e702ea2a6c6cf8e0517be0b0c42e81c71a9a1d544cc877310d1417651c874b146933c66c180fd20ba394c63646e599e203f4372527982860c3c1ed45bd8cfe16f473a4f4d82fa3d340a746278332065c6ac8b310df2189c65b527789fa2cc293ac3770b2549ce0d9852f054549c6127829e825f018c0978176a4df07946ad926d849a0b6a046c0830119067e0ef8ea5156a067c003526b9722331a8a8cd6b00453d360d8822a980708ec5a746398c6a19f42da8721212a1c046008c030f761ad406385e11e9916f631c8d5b031a053c2de803122a21c0231ccc950c72425a934c14f03c20b6a92fd11102c207bc1704da9826e36a273ec34506860c3c7f14c3d8f221c0207ece7d24be0ca44ba80fd0db6493c61e8a4124cf493c401919d10e2440437e871d0cf2285c06189090c9139f607e86db1cfa493a932c791143d498e2e3875f0bfd498611c85570581494e4d88a3a9cfb497c1948419083a101c209897501fa1b6c73e4eef8a36246453c8e5a9cfb034c61e8e7d10063e1c42a4e7d80f604dc0b98a9f1cc62a848ce90271dde1c0c3ba84ab0c020d14175801d1cf93e1e4db883b11ca21bc43e8f86987b20fc61e925310d9497e07e925d8db6412e82588cb24b720ec42a525983ba18b46a552578b92375292ac02d21ed494e42a867110721d0c35a52518f223eca927ccf710aa20ec3be886ea49b08dc883519da04e21b4438883b0f41412e465904b10e1455e401886d10e2327c3e087bf142e455c44c8678a2533f8c1a24eef82e621b44388a9f103a1d547318e9d0c0218647774d9585ce12841a24129825e04660948dbc81fb0ca408c841d082a102420d810d021203f48708037225246744ba8d551a9a279c1d99247103a47ac2aa8145249a489c50c88531362365451a8e1f0afd4936287897d0f2226344eb89d5038a398403e8771094a2a442c48b5d16c238146ba91472189491e6aa89e70652) (ReplayFast.packedGroup 6 0x10944ac479f9a2614dc148852b01f23af46ad81e71a1e35ac5258a4d0dce409a2ddca3520ba26f20dec56d07fe1642089c5bb037a044c2b5879f0b1e2924887d0fb12be355a3cfc11320be1e7c0de50bda09e257c87d479f949231a22ddc11320be06f42dd86fd0dfe15ac42489e9146e26cc3cf92af20dd182e305867e8b7706f408985370a62417c29284fb221e15ac2dd847903e2078c24184870e021c0c38c871b257242f407381c70eaa01dc8068d0d153a2a7c6cf8a6d1e0a35d45508e6317be307c10a84ab18fa463468492bb05a60fd295dd2bb070d46362ff893512d225c494b891523194aee1ad80c1019e0e944938680a57315ac959c4050b2d16ee089853720be14942b592b3022614dc292856b0b760b846c3815b04c116ee089905f217a06f429b910f01ce1d54292856b103a1d0438087191cce4ae48068d9f14922f7c65f8c7d1366217437784891a1a1f8c19585bb11014ae63a08701256b29243c541bd9a7a06f2959c155080a0b742cb826108ee032c1f552b18f22276a0ded10f0226417c85e85370ad606f40e3847903e2078c24385971a5a1014435886d01ce01dc3aa900d153e35d410a84ab1a1546369318bd521932bdc8c641bd8226417c29b85310a4a15ac1708d8702b609843e481bca17b0ffc16a41bd8ad60fc451b8d4507ca4322089c56b037a044c85e8fb505c142f69588d3c82274ac469e800b037a447408992b10ad60b846c383e503eb0fc468b924a837b447408992b10ad6164c1ff90bd08f206f4004800b1a7a3d0c26a81f51cb210c437f826125720b7a7a1c1e5044623a6696886a837b4ac469e92b10ad6164c23c8113223a0ffc85e8405221e06f4006815b10860b7c1bb80cb00ee07d43a3886b1006249c7c488e914da0fd460f81ef926a25c20dec479001e057c0f081ef05be1354696843108a209843e48a1a82274ac42b58593217a44741ff88072566044c23c84d508a2287a089d2b1100e15ac2c992b3256a0934089800f02be34f41704113a562201c2b5911d07fe101485e8593256606f415192b504a2044c69e82e110d621b40b186ed193d06f695a8251100e113c26a847b08f23d0c0de8fb30e020b8495cc3e50c654ade4cc8a1ea56b201c63b8a1ea56715ac1bb824f053a06c410d8fb505b94ac652490bca55f28e471383e505c14ab656e8c20a55702fc014800ea3bb1c3c10b48e986164274474859308ee4772954c9eb197e164a953cc7714354a964e182dea5471bb492cc9c310d54946928886aa17b496485e92a29d4711bc0208ea29d33085442f846f00823a62951c56b0b2549d63ef8e5aa4db13342c9525d8d0a25944d78a34a4b315ac50c89d70b2548fe5368c1f12e1471e424923e9e3b262450c437f886610c4006815b06fe471c78e83eaa43b12ac90e52478e46267290ec0770ee605e490bc2151aea2a7a8eec0d301ce03ac127880f086a113c151515f8196457a8cfc3f91d9545c617283b8a29f2a84172833ca13b12ac03b909d068538562458e1506ed452e17e83b8a24b208c42e511d8ad63b2a887c3f90ad614d476550e580ee05da84ecb0314da05e284cc7cd10e142460e581c91d31046609780eb1f1213f40ba806f023238d2821c07b0c01408e38c879a9f6b056c84e4f8782ba49b27bec0bd2466002408e4f4d853202f473042959bd20a546af4e8d80da0ba48de81729ca7369c5984e078c5e199a6ddc7830c0e1ee435a4da9951e39f26d3cb710b5d1b6e1e2833c81fb1c643cf4027804e1b6c07e924e99e312941a24c4585ca0efa0b5c8670f1233d4318816b0cf53006436914b10e124ae3be886f0e961d344348d6908ba276a194c0e1208505ae2e086bb0012002c0b240fd804e1b6c07e832902d6300236bcc6510dd0ca601386db02d603f4495416b865205ac36b841c963b036c11b828082d7009c36d8b1d02d603f4600d1011ce92fd67da8b6d90da1e1c7d94b1d82d603f401386db125739d433f921d21fd2376027800e90173d041df46e5916223920b5c16b0daf009c88e463b907a2c7231bd14f03bd16f60b090908767077c55c8aee82d7009c36d80fd06521064203816b204e01dc1d981371cea166c2de87751d1916f6013925c8767009c36d8271907e21b20b5c329080e106401384130db61f34401880510aa1fc428d80e70e5e20ec0b58137209601ec0b98a9d153e32947828aa112322a3c1388281242e08e411b8c65095639f2138c07b026e039c0b98a9f15422a3c7318d75153a32948879053095631148ee8281047e47820b5c0270652215440184190db6360c7c38cf0804f03f419486d712f2009c1388ce71aaa233447583b31016105420486370dca19fc73a863b0b3605ac3b8807d094a18045c48e63160a2b1c5ee872106860d1410a8217157212bc187830d05d20b9c0d786f30e1e33240ef416b9cea356c2de818d225a05ac2e0804f0f161ca411545bd8b7a1e147a6480b876609c46aa8ce7004e0ca44bc80fd0c6e19fc484880b142e28748ea841f0a7d202e52383b28c6f0ecc0138a47101d18ce2be88dc876709c44668d5519ce009c194897912ea1b5c07e841d080e01ec1d981370c6e18cc40746378cfe39d431b89090c76166c4058177153e398c300877121323cd2405c56f146a26cc4e88f8e8c6742544d8841b104e1f340bb8a9b1b3e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec96f874d07614b7e0e3886b0f9a34b413e875115a6276c7028a0f057634a468e52dd8f2e3ecc0f28a4511d14b6e5cd8c1ea5b3291477d52d79d7209fa77dc7971eda3bec43752d18dba29144018f6c93df01f4245801500ba129c3cb807500d2123424c89ef21aa4a3638092698fea401a271c25504ae138a905c6e710e1267e4ed8893133d401e41a886a802b293c00a4bd39092368c16f48858b6217da32fc3fb1c7102be07d9006802b005424c84a7091a0cec03d806900ea01f402e848b0cbe221405782350916161c5238bd3082a1524905818b059a0b1c96a87bd23a5482e07d8107001e0784687823125aa1c7c4f48e2303892f4e01380f305022b6458b839f06b63b74204815512b215f473940af8b0a02ba418cca519b20a14331859d0359205e0ab82de815f017403e807500d201ec19d8339091a129c24c8015110a122c32f8027102e143c079920b1dba0e7c5888b151632363c7318adb17c20f4c1ea8285050202bc6de8e5500262f4c37986f50e2621749468830a41710240aa89590afa0b7467081e303c2482a40bc05d0916105440b8e3901f6041c007926903c2212496a481780ba122c40b8a4725aa079496887010f161c9411952d59a1e08c438f87850e014b4601e81e503c61c0421a87910a52287a40bc4150a92205c52384150a9200f44f4884925a1205e01387bb102e1edc71192d1882a368c16f8a390292053c0bd8d9112960c0c79c4885891627bc86a8701110a291c3fd51a78532078c6f04885948e06a232fc0270f9a1f8c3f089ef21aa1c040d4c2511092469c75e810524d10056245805d00fa01d4034848d094e126403d801513de43543808339067606a43e68587148e293c2c28c3313d2009c96888851a2626cc9698d9118f228d44228579028a197c76ec35d1db9197e1e98b1f1e0a0e7c32f83a0a5a7262450b4885a1aa1c04151829f020206cc12b87c3110a10d2968c09323c94b1e2e38698835301f403a8069091a129c24c807b06720cec52781a8a39f425449187faa1ab06d43c582329c4b389468990ec910b26cc7708a3b13d211fc38081b51a1d138e00781e7086906a6245805d002a27bc2c38a470b0a3b0c0d484e3103a4b0c8f28d131aaa279c77044e3948e27bc7618c33110a138a619c53f23c9138e4f78c33196e312c59884d709c63b0c8f28e25051226cc1198d0f08fe4352271c4d71d86009c8e7835d073e0e84069891b053638940da87010f4627a44f08a1709c626245708c791a2221128e7ce25136615e48e2cd0d1aa930ce01380df073e0ea41b180b906ce02c41af892d1c6a2be4160840912b22b946678ba5239e1b4a442cb11163238145f082bf10ba071c8e241a9846a221461992c716322f8496581a9048e091465652c7a59a009c1cf80ab196e2cc412381a90eae4b2c73292c6a59b138405a8caca58f0e7c1d080ab0cba24b448d8cb70bee17346634c33821614fc14f41a983521d8c5ea86f91662090c53741a998662ad40ee802710ba2f6c5f28f0515d20b0c0578cb71b7a33fc6158b31155a2ec427081a90e2e25f44c08e51125a0e82619cb2b0486001a442c02710b22084412882725860abc3698ccf0812105444280ab016a30ca442ccb71b7a33fc6158b31155a2ec427081a907a62c7c7828717074222144c052c1939e28d2688c555166b051416049ef8f0a08c411988ef83d207ac960401580ba122c5278027002a1bec37f8785102608c4119875103d61d344ed8d55119a11744cf843513de28742728a36802b293c01387e31d720174245801515c22e045ed88ef032a34441198d0f148e16143aa878b057e0aec66b8701103a209c961812513d23b847878057235d23be52780270fc63ae447787630b3a217466b85870bee207441392c304fe17146678ad90d6a10545cc861901e6198a00ac0270fc63ae465280150b0e09fa00acca5004e1f8c75c80150b0e0a02477c7e31d72122c2c38a470b0a09fc5698ad9194a38145cc8bdb25964b346258b3109ae4b3c37c8e6d14de4b1c15d80b30162199c59a88ef13c14b3e3d188210e020afc3c8878b038e276c11789b3037610d2966cab917aa077441082bea59720943ab885ca59320845ea52c7857e0aec41280a9195d4b1656d8b64a587209c6c152c1836606c421a800f09ae029c65652bf91460d141a08465008a177449f8320a2171e9438686f893271b74825879fa33a33da322c8ff0c5e442c1b84357987e3982080cd91143e28744c990d28127034c76184fb1a2614ac14682910a6e14fc3cf83570c8a36dc4348e6100ba29840e3847f03c6120c24380c1020205e454d8e05257e293c04983f5147604cc2aa881d0585024e6c18093026a209c16152bfa04e21ac40e883f026a0b0c2aa83f507d6256421286ed0131191627d8d130a560a3414885370a7e3b0c3cf83570c8a11fc24390d4a57b1b3c63d5197824e36f286ad2af149a293c3c5919721a94abe63288350cdb27a451b46459a1e4abc3cb8c650a821e5441a89e9233a1f2c77086a30cda030c4828644a55f00845268a4f0f32009c08e828719cd0d5e069848b1ad611dc23d8479096e11d41ab812514c208ac9578d87149a3bf2957c1751b3e2d8c2c48a4b149a024c68b8c6486af034c16e92af06ae16245b18d9f19754abe95780c11a1a0e1a957c3f507d6) (ReplayFast.packedGroup 6 0x11842ad4e3b80f600542458b150dbe01f4766807b002a122c374902f0822101458a86df00fa0ce402e892724ea164c8228a431c7541162a5893f1a76308454083db024a05140c68f611d7a078475a4e3b802a122c03e807b162a1ba493a85930dbe017471d8eb51bd938ee23f8e3b01f23af40f081e91d864b3c119829d09de098c21a90450dfa1e6c4c652cf9d8606cc85dc43509e2287271dc18d1c76013c85a81b1235d1ba6374848b00f6005403e90bb162a017493a85930b32061c9678ded036649cc11987471d854b3e52186dea4eb1b7c00a8a430a6d3b360868a430a6e203c2c992731bd91ba6245807b002a01f485d852d038e2c5436f833900d201d437486c714864bac7668885927e209c0a2888517522f94610869f0d3a25c42e385f30b9223c4490885d252e49d2442c145104e24fc56e8ae915020af496783d7047608dc75c8361220e32dc537843d08721a745b98ba31c7e398c60a897112420e5c66382850b921f7c42d8884a59f122c230846320be0f6c2c981450add1ba658a86df1486122c03d801500fa42ec36f8b150dd20cec9768b111d9b078c82f8bbb8ade164a588c48b00f6005403e852d01e61b7c3f18b15124e0cec034807500ba4bd42c98599080a2c441d483a30a2a0d7c76e8cb714de12546158b7d259e307c4b8893d21e217742cf8bbb1d9a1d8c4c152cf97364b8c334859d1ca92c462a587e309162c4458c8e0517364b8c3348195087a16747678563046629247218747259d4bd607984fb20be0ea42308b1915b64b8c14092f3887a3ae2976c48b0a5a03cc3f18927038e4bb427d905f0752078c58c8be125954bb607987e3124e122c2c985990a9610142b792cb104a2f6c5f28bdf1e0a2ba460d83a305860f344b850bb962a1b7c03e801500ba122c85d85931492290c6f692d5131a27a450c4ecd8cd23b342fb52e395b62e6c13e8ecf0cd142ee00a86df162a42ec8ceca4320bd42ee02e848b00fa01ec00a8d0f08aa1b7c58a90bb0b161014118871f1492290c96a89b30a6e27a424481c5146a002445d832ca177343c2cc8b470b2d2c5636f807d00f6005419d806900ea01742458027083a16642cb902f0da62c546878b4788aa37b258ac48b0b3213ec02e81c70a5a4b4421b84550a6214bc11987e5125e03cc3aa83a9162a2c645cd86670cd236bc7f5861f0be2208c65b873f168e11a44d184aca05f01f403d85970b32017485d819105224b4423f82d1009e11548d742919a1e08c438f84550052071414846df80fa01ec00a83390676017424586df1a1e08c438f8797092a12848ce86e7083a42ec2cc8029205e0a428cec07d00f64674208897aa33b01f402e807b1a1e08c4632879700d201d48ce86d10dba249c9768c1718423c1454092f3257215bc76e90c72469467603e8c650f2e1c7c8ce46df80fa005419c833b09161b7c3cb8495094201f42a0821d18ca1e5c03d805d0a5a4b8c0f192b925ea1b9c20e859705a2064297ac07500d201f42a08c650f2e01ec8ce8edd0da21b74432893f124e25c460b8f05218e09446f4829ca5c701ec03e852d00d201d402e92e3233a1b4436e892725da308454092f3a5de1014978c56d0b2d4bbe76e8145127e0f5a976cd3b147a4bae2028564a33b467451e87f2a5c71b9c20e8597032211fc02791ae8a5b10442cc852d25a11b7e03e807b002a0cec02e848b04661b7c0d881b703724b44202841d0822422436886dd127e249c0798971182e3c141d484fb25194226438908910dd4b462cc859709ca11fc21a46df80fa01ec00a805d091608cc36f81e503c2053c00792d103763ecc380825b0ade0b7a968c1e1001e078c7b0843504b227be69e82de8dbf01f403d801500ba122c119833b13de1b7c21b843909424b44438886f0e4a42263a69088a5a31b9c36886dd1bda164c2cb8405082224fc4938971182e3c141d480f3036a37a429b8487133d27be03e807b002a0174245823306720cec2308463092a27bc21a928d0a4a397c29184e5038a165c3928405083a34544928145127e25c470b83daa51b37b42c950d99c2e25c24f7c1b30376115422e92dd0b32164c4ed92e3080a10443a88a2f124a146c380886b10de1fc436888ef81e634ec86c83a88dbf01f403d801500ba122c1198339067601a403a88ef036606ec22a86df0e021d3443785990dce1b4436e84050822051476e893f124e0f5c89f90c68dbf01ec0348075200e1fcc3f887b710de16642c986e70da21014208854b124634ec0a28edd0a3603cc36f8c2091df01f403d801500ba122c1198339067601a403a89ef036a23bc94649ef891608cc0ca8eb9038a1c944f78ded204e165c2c986e70dba104427d87ed124603cc1d48cdd050527be43886e70da21b746f6906f0b26101420884fb028a3b7449f892701e60ea489f83d6802b01ec03e805d091612342538499002a1e5c11989ef25a21c94395920b148a276c43592e99446285a96fc00f04be0782968c07d00ba1e5c119807b04624b74968845508ba4b7c97152e783ca1c02972c9db0ea21c043de87c310d54b8e3cb89db11621d443428f190e014b7e52292dd8f2e009c373920b1df621bc3db8818a5a301f402e87970466065403d823100d201d496892d90da24b745228eb90f2e4b7c65b8b3109ae10d40f592e18e0234b480352df81ba)) (q (ReplayFast.packedGroup 6 0x25f450c89e7110225ec6678c8f19a6375a4bdc41d14523b2a2ebc2a7083a009c27d853720be11842eb88f58da640b22ebc0f30fc61dcc413885d17b62f64652915b22c60a041428239047606646ac8eb90df207242eb89a316910a9e20e802721ae3534413897b13fa0a9c2e4906f0ee2337c8c3885c854f27f420e82a70a6a2d1c47a854b083a435c6a68827004e25ec86589fd205e433c42e8bdf2046337c73c8be515d215b40a2907305823b3c30042a7804e10744bd8d4d21ae432c41389fd205e433c42e8bdf21be408c15350df883a27f483750cf904e1d5c3b18771099a49d497585990a96051427d853501e6246c496904715f208ec5d8502f93fa432c013841d12f6353486b902f0eaa1d5c3b884cd24ea166471d84fb0a6a06540798e311cfe0a12817c9fd2196009c20e897b21ae209c42e8bdb17be336473c902f19be133493a92eb0b32152c0a284fb0a6a03cc8cc502f9a9a435c0138e85205e3faa5a3c4cd0b3127f68658027083a25ec86b88271a9a2d1c3b88cdf10ba2f7c73c90231bae27f4817c0ef01ba29bc817906d8b3e1802817c879141323ac6aa49299252245c43c49fd883a435c6a68827004e25ec8658b470ee2337c42e8bdf1cf2408c6eb8bdb19b232945ec8feb1412009c6a690d724c627f2504cca50ee216740cd915b14121c5a4fec929122e2be472e8bb104762d2c4fe8a78968f209c26692750b3240bc42e8755168e38ea817c4e509f6152c4138bdb17ca329466c8ae90ad2397c21a80f3125e10dc140828514f219a42d0859d205e390c0a0906ca19710747d44c1390d206d44cf497b8f9a1f843f190ca91eb3534673807d083a3e9486b8d4d104e1dc401387e310ba2f7c8118ce71cf22e945f28ae9158e2f645ed9139219e16442458cbf228e085410b84d7039607340cd86271ab238d48198eb918261be44bd813b01ba2d3c2ff869d150e23d42e483cb128d433e20e90d71a9a209c3b880271f4a1f8c42e8bdf204639e45ed8ca509f635546d585ff24c623ac2d0859f1d9e17241408cc701ba32da822c5c7039a2d22811ce791fa3019c74242a799ce10746a6877121ae209c01387e310ba2f7c5f280f3054e01f482285a1219d0a9e86b8827083a35343f182a70a9649d43b8885d17b62f7c66c8e7921bd0a9e86b8827083a35343f180f3054e21743aa8771099a49d42cc84fb1c760654142902315b138ee266859910d208cc02592d108fe07dc22b8fd0854f435c20e8d4d0fc603cc5ed8bdf194a336473c82a7099a166427d8281050a4b3c2d08e3b0cd14b3e0ca823b046e16643f18dbd205e10dc0d392d11762343c2e3805d218b1d5c2ff502f846e36f455680f31d7206b4230902e854f2f945748ac717b6329441387e301e601f43b89139228e0854862897b03960a9c71a928f8a060a0286fd0d7104e10746a687e30a9649d43b890df10b949d62668596a1bf2f945638bdb194a1f8c079807d0ee244e410a846d0552073414085ff1b5e140c2e4891b125a3a02822c8272089435e20e864aa08b1f8c2458b9920462f6c652859901e613ec1408285186e08dc21e846109263954817d05f0de624bc6d7502397321f8c07992cb10ba36bc3b88e3b925e41ba64ec1451dfd30de14092f3050925ee862813b1b79221609380d902e11ba609981768dbf2044811464b8da6192a2adc4d31f750cee209897a802b221419d855b0dd22c5436f807d00f6005402e848b14862d642c98ded0ad2263461b8a19143e06345148a970ce2437a61bc157216a054c0db91ae96b3416c86b895d24fa2a5a588ca97143d221658a8a490dbd11a62c9928f05c10cee58a86df14922c5436f807b002a122c374902f082201d4034833b080a38ec3f180f3067211a44428a4317b624d42ad807d00ba416c2c9856f1bda26349658b111a1e4b540db89e9108a42d450d87b90d7522164938f0519b20e8c334835f0b3e32dc878446981e6249c4b88c1718323c1466c83a3075219a41af83610a2a167c2f88cb71dba11a4663455b9c7601ec00a848b0dd240bc2088405162a1b7c19c833b00d201d449f855b124e1f8c07988ef1a76145460b8c191e0a33641d18feb1dba1724234c469177d156e2ad854b002a01ec24586e9205e101458a893f00ea01a436f84111c76290c19c8b59024a0f6c5928ae70ade37b44138885086e0b042338eb896b3005424586e9205e156c2c5854b00f6101458a893f0dbe38ec521807d067201740c6810921c22d6468782310e3e071422e8a1f152e29243c24b59838e0784413814516a72d4c161455b86761b7c58a807b002a122c374902f082238ec521840500fa01742c984fb20be23bc2ad818d0522079c87048ef924e23ba2adc12500ea01a419d86df162a01ec00a848b0dd240bc2088e3b1486164c82f846109f6101449f8339193a25c45248915124226cc87e904506be156c65b83db186e331c5908b250b922e9c5ac504587ae2c7c5908b251e0a2e9c1cf80db196e30dc66385c916b32efc34f87391355156e03a80690dbe2c5403d801509161ba481784111c76290c2c9905f149226cc230840506720d7c1ae8cb716b2331c2ad889f110a0cb4766c1c70911327600a807b09161ba48178405162a24fc71d84110dbe0ce403480751842305460f8a811c7e2f841ed83d706be0d7464e8cb716b2) (ReplayFast.packedGroup 6 0x1064209840712ae2a7454f8ca51e0a336473184951a9a31b44618a3f1c06279c2c585691ead2c5637f89bc892b009c58a84952062128601380e917aa2cf462f8b8d14a624bc28d89191f92381a24ac0e909421254821859d0b421be47568d59047209f24d1c0270fc60a9c1d3885d2586209c4128821103a08340748ccf0d96268c54e8a9f194a398c7aa807b19ce08a44628ca7147e15a44f3905f1eaf286450e8a330e463d5c4de4f55804e18042ff859f0b3a168437c8bd51d5a0a1413e843904723b3c6ac85d1198e23ac6aa849504513ab621e8e429347333c36582a7134615b46538b1502f1329e6738229147e380a1d3c48b041a0a9c01380e90fc62f6c5f28ca51d2a255c4d1856d12b2164466784fb050a10f46ff83a6934732ec15349579976101a1d3cbdb194a009c0748281047608dc14286cb12ae01ec4d183a692af2f7c73c8be51d2a05c4300812d0b3a255a1d3c0e900de018c52d8a63154e2e343178830841b0e9c153802701d2329c673820d15b2367c8064ca7947e12ac157c41920d508361068dd3104a20841d382a7004e03a43f18ce7092601dc24f8d4d055e29a40cd86f917aa356462f823914a6141c1404a6984fa0aac108420d874e0a9c01380e90fc6083420c840718e2124c24f8133153a2a6c6cf8ca51c0a2f7c930885d16621d9c105875b04fa12f611d8bd4841b0e9c153802701d21f8c25e8a690266410427d820d02e22a746cf8ca517be0a14105885c841b08341038ca710b929a61d3848b25e112f61d3848b054e009c07487e30b32165c27d854b0ada01dc0998eac874f29a41d382a7004e1f8c44584bd1eaa3b2c2cc8ded0ada130437487731b413d5653482a7004e03a43f18413080e31c40998a9d15362a7c6cf8ca51c0a35d45ef926110ba1d9c3ad8c4b050a09f410785151ea9312e930819903fe0af4161823b0ab21b8225eca69097a0a9c01380e91042209441392c310b21b2c6678413080e31c46368a9f11d635d455082170e42066c5ea4a69854e12f490c488b883241021d3c4bd054e009c07487e309f6222c55f8ac3194a367c140832902f2017c1d3488b89f612f4153802701d21f8c5348001039204b402f8215041e05c43b3875b03322a746528cd91aca0a0411c823b17aa36346258b3116d6118482f8e5f125e19a42d78875111627945064a6989f612f4153802701d21f8c534807700d61064811902f219e0a045698ca51c0a2f6c42e87730406132c80982bea19f1f8c11b823b1b7a0e9c5ed885d0ece47fa817c419104e1b2c76f43a7846e296c5b58cb7161a08e427d80e90fc632947828cd9050a456c0cc8eb908c2417c72f892f197619a42d78875111e0dc41d35023953a367c6528bdf05020a1411b823b04123404412885c94d313ec153802701d21f8c0bc8a9d194a0a041428237047208ec819875b1a0112f6153802701d21f8c03c8771055e085c10a9147097a06640e581c909f63ae41408ad9194a367c5ed8171110b0ad442e42af8ee201e407487e3157e2b0c6ba8ca51b3e2f74442817110ba4b2c09682af1042340413e44bd854e1dc403c82170332451c10a81cb03923ae40e6802701d21f8c25e8a69082631c454e8ca50502450c2818e1594a62ece6ac8c6094d33b2c7e18598897b0a9c0138a69147e12f2534c2a70ee201e410b8199228e08540e581c91d72009c07487e30832104c2038c7102663b7454e8a9b153e367c84e8ca51e0a363c5508e6317be0c445348bb3068912f67658599097a37b42b68cd5889a1144669c3b9140228640608f40897b1dc403c82170332451c10a81cb03923ae407487e31bda10c425e8179153a2a6c54f8d9f213a15b46528f051b1e2a847318bdf02660c4476e8a691c2a2ece82185031fc60e645d98a889693019c819471783361c5a5a3ca19143a116c44d9246934723ac114497ba0da21e246ec233046202f401488dc91eb06440c780831d79175e6b78ebd0106054c0c842a7883a009c66982a70f9a1f843f18f691346287a153ccd3168e10744bd86d3054e27f43b788f50bae009c42e8be517be2ba473c902319aa498c30085a10b3e1674765856d166a05148ec89411691335620e89fd00fa410259ac54b166a15b2669cb47054e10744fe876f11ea009c86f885d12f61b4c5ef90231cf22f945638bdb194a334c81785970916335486750df8fc21f8c29b4cd580fa33542588cab09d616ea867c76f0c0246ac5c384fb1d9e0a0407990cb947e14d2817c569147e417a669c97312f70a9c20e89fd0ede23d42eb80271dbe333c49a8d8312b236440a28883112625ec03e8a3f16922f7c42e87cd0fc614dc50f4b49974a39e4818898e91eb107447a45d78bae2d1e153897b883a463a47ac82725861b4c66745d7854e28fc20e82a70bae14d447a88270ee627f44bd8a1d0f9a21745ef8e791bae01f41fe497b883a0a9c2eb853511ea27f42e48773113e279c4bd888093fb323c853497b904e2d1a2ebc2a70ee6227c20e85d711ea209c4bd89a11142229c4fe89e711022d1e6368cd3112617fc50f8e630f9a2f7442e49fd904e28743e6885d17be2e9434f81450ada256451a497b92f61074835497b883a0a9c2eb88f5104e1dcc44f897b10ba1f3450f90ef134711446f68eca92f70a9c20e85d711ea12ac3b9889f17be2f7473c8c3b138e))) (q (q (ReplayFast.packedGroup 6 0x331c42f88a30ba2229c6de83dd1fea356421b8ded194d3fd60e58559092e11ca1eec55706d20f726fdcab116f2009c03b86e915362a7c6c78d751542398c6078dfb1ab23fd42558d4d0bfe18047d085a1042207246de85dd114633ba7fac217035e00641a24dfb893e085c6e0c4450689303e2498ff4928b222c00982a7004e0cec4ab8cbb153a2a6c6cf8f051c0a363c5ef8dc11bf6208437c8c0f1ab215644a24c0f8026255c19d8027086e145c6f6853724de36124a2d065004e0a9c009888b067632ec54d8e051b3e2f7c6fd88211762303c5b788271b1e2a7466c8957061a0f6c1e9835f06c241047b989450576198c43981d508ce33fc74685aea0cb004c01387cd0fc2437c807ca1d21da4a4c94889e91bda06cc807829c9bf721743e687e121be41949484dc1885610a42ab8dc105820b0c123907a9b83155c1ae83d307b22294214842b004e20844138bb120f6303c15d894509b6246c1d2488b8026222c4abc4192075222e4458dc1054e374c19d8cbb153e2a8454d8d8f1c0a255c867854b1bf5433e0098a3f235614dc94885931d860ddc4f5897520b937ee16082bb104241ec73680391b29222e1538dd300260cec65d8a9b1b1e38144ab84610ab237a416082bb111620840ea846708de2ec41e98e8d23e5370601382a71ba6004c19d8cbb153e2a8454d8e05153a336478289570eaa3d3467387e1125e145c7ce86671a9a01ec6e08559061a0aec23383429b83356459586f9168a188c2568e7c92af1d546fd8dd300260a9c0138fa90676255c54e8f0519b23d343f0892f1f3a199c05b87b31b813d3626685372152164c785caff13b537ee78582350eaa004c15380270ee61dbc65d8a9b1c0a363c71f916120b23d341bb858d09ae28fc86789eb21da0ac4761905d1b063e8c6fd5161947e14da7a6c0130b26152c2b48ded058606cc40e88271e9a35f436585df1e1d3c2e11a875500260a9c0e382a91e161dcc65d8a9b147e363c29b90cf10d2450e2c990ef836637b2867d06f0a6e0ddc2c689eb21da13e4761835b22c24172785c0131e16071c3aa8dd310d206cc6f685930a6e37a44d98c12a15326cc4d88ec31c49410605a84e11b81408e175892d07450cce20983329e173c2c2664ef3825a465a3acc85d0eb23532772c30708bd385611d826917620e7c4d1cb0b06e114762d08600874f11640e2420d968e0ee2009c3a700263bcc6734013802608346a644a18f6e204a106c4a1054e3b94099851d004e03a403d8179153638fc54e8cd91e0a32941d387630eae004c10687e3104e268c30d86f917aa2ac462f8a53125e146c1428e930751268e34c85ef0cc512861538ee50266147401380e900f605e454f8aa11536363c54e8cd9194a0e9c3b18757041a1f8c25088210df22ac470a90411ee6198c81185a1134633fc7568df7056209f2820c003000a3d5270ac013141112861538ee50266009c3f180e90a3a01ec0bc8a9d194a125454d8e0519b23c141d387630eae004c250823b05020b0428a851b0ab23852811c36106be199c331892d072216848f44ee5854e009c3f180e90a3a01ec0bc8a9d194a125466c8f05041a004c26683a70eaa101c4ac904f125e146c8548667074a29e4322c0b90c8914761068013074e009c3f182a70826236c4b98d4d1aaa1d5c3b186eb11d601ec26680e902f22a7454d8a9f194a38146c78aa11cc614742c8854b0ada37b409984371dca0c3c186831115762df443c90138bba167c2fd4abb957607746ac8f5784720aea772c3d306820d6c8b8451d89f6416c72f8285050229e423082390df23564222928080270e9c153802701d21f8c3b787590eca004c85386cb104e04d47ab8b5502ea28fc54e8a9b1d2a381471f92611dca329428e4b55a14e1b2c2b6895918da230c4678e371ce60fb4900832f02ce10bc00580bd06120eea28ecf57054e0e9c3b78013214e1b2c09a88270eca083401380e90fc605d451f8a9b153e14d47028aa1138a147426b823906ee2cd42c8451d96aa404c1a2806100da29bc11b828104fa110c28e501396aa2ac47498285088214727abc2a7074e1dbc00990a70d9604d441387650eb2083401380e90fc605d451f8a9d15362a7c74a8ca519b238fc5508495138a3a347038f5500c236541a183131ab1381e0748c4d0df208ec30d8f23169a199c47689e280270e9c3b28759041a0a9c01380e90fc6104c203895702662a7454d8a9f194a2a84703806100da3d5437c823b050209f428a801306be188c5434f55956229bc11b828104fa14540d64ee5989a1be411d861b1e462d344a089e29c0f125409987650eb22a3c6ca8d5916621be4257823b04fa271474681ac892b08e494743a7841a0a9c01380e90fc60e9c24a8e070832101c4ab8a9d153e367c6528aa11cc62f7c42e92cb1042410c2ce8ce31345381e24a82a7004e03a47038ce700f605e424a82a71c0e339c03d83a7041a009c3f18a9d153e367c6528aa11cc62f7c300885d2596167440e88210df22ac44d1856d1d8d381e106918e9347167403d80e9068a0d0c749830f1d9e09f224ac2a7004e03a43f18495214e1b2c413919b10b912561d382a7004e03a43f18957153e367c61d8bdf10ba207441392c31a9a31b451f8e0313ce162c77243a7841a0a9c01380e90fc60e9c42e881d1042209441392c31346) (ReplayFast.packedGroup 6 0x23544b1463990b218e25fcc26d057518e606980e901ce18e45fc807b1ffd2fe606980e901ce18e44128827004e038406a9219248e2fe45278a431ffe14d430080f724ee4a060998fdea4ef05dc54d8a9f1b1e2a8493b40f79156011407b527786820d0c172843b111e0efc50082f706b60fe457583d30aae15646b8526f936627ac21a52479492009a90cc0d301d2039c06a8639004e17fc5fcc825104220745c48e95158e05dc90c8133149e29242b683f917f13ffe0138a4f1492290c265840b0a6a2fdc7ff5219856a04b46808210a3ff2a7c851ce630bfd307603d86e9153e398c42c85fe8c73209c40e8639004e29245fe46398d821ad42f185df0cfa428c33f85b70c72003a302c6c10d6a3074302867c983b1b0435d86b50cfe30742ef8a96a3e704cc0bb8e1b153624e47028d8f1bee3fe6531800716122ad47fc8eb903ba0aea7fcc42b061a3fe28edc3db07b20c3418792cd2426476c15d51ed807a388c4c68a97144a1e144ed519f8ada467a8f4c285050208ec11b82391762069c0d28e35150a15641ed51df92b2383c66751cd8e26006c72151bd894e12943cb51af85020aec13d87e91cda000472151a7905607728cdc915126e25c28ccc92123bd42be6638af91c6a08e424a82c104f620a441590aea32f34f4435518f92ca1a1492e916d10fe27ac67083ed02960e1a8b6c8b50d092d2e21991ec914317248b640179142006c00b828504f61f4c11c881491433ae445087df0fa6460a450c28104fe066c2d88b6b1ae2296c6c68b75015a277c5a547398e72228472d5187904e25a28b0c2df05c20944973430580160c1408f8034a26b033417150cf8fc224bc334508f9fb20a02757c15d1d5d419610c91a6a05f270c43750018a1249da7fac4fb211d3f7620c8c629e972ec45b785ae9e8b0b1c14c4a8383920194187813f15053b1e8a28f9b04953a1674288670fea1c02742c80110cd39268e6862e9bf71fd4128829a9b771f1483e8ee1137936067a586bc99db1f8c3e690df0545329e707913496ab226c7a24aa580123af40d8829a930b14a47ee49458eae353246cc1b1001600246ad8ebd235e0a8c14c84330f7a098a453c10b0779222e0348e848d970cac739837308691a9e28b8cb9130914165988fe3196e03c41d443dd8a1a2cc21a7c0d9196d0d2e03680e502f10cce65f859884870a9c12181330ada0ccc1538243026604d44ad8407024a004c0138ce11ce60d2c29b8ccf0b221b2c45a84770bda0cbc50f8a19001a01643fd8ec31216191c42586be86970a9c1218133080e04d44ad81251ce6009c1a5892f069d0d2e15382430266101c09a895b024a39cc1a5834f9c6e28fc6aa434b854e090c0998407026a256c0928e7306b60ccc093812d0026009c075855f199e01dc80686cb153a2a7c3b88f051aea303c1d183a50a0a3f8a199c013048604941538133026a256c203856d19c20d2c7008fd68487004c1218333069e14dc6738be70ada25644628e770b750d3e1998a3f19cd0cce1a78243080e004c1ee852f0b320a9c0138243080e0ccc00983dd0a5e295c0b88d9f17be2a7c6ba855f086e122c26084510ee62e1c10b8a3f143e28643e689e710ba31b4410888b0b3a338c7d043dd8486101c00982a71e920d3c353881d07ba28fc76346a7880e157c7a4802712b2333c1ee87e1147e25640138ec71a9a35543b886eb10ba1a9c5f28e731d2a38dc075817087bb101c4ac8ccf0abe3d2401385370b220e0426a847b08ee343451d88d918da1bac35343819aaa42a4686434f8486101c00982a700ee157a199c24305ca101c00982a7004e157c03b83331a9a12ac5aa80eb237a4032199c243080e004c1538027112e360466786eb112e3604203856d066623944408ec70d4e39cc71b8381060a32fc2978590866722c445a8a3b0d4e3382121c013054e009c12180d301b203ac209833320020b941ee88a70ee201e41a786e9153e367c5508e6317be4b2c42e88210c020d041878cfe869f0a9c013824301d6104c009853301a640045fb8ded069e1642453c3dd054e009c12180eb08260ccc7508827128a229c42e49458ee63532453cbe51d2a33943acc0770dd10f761538027048603ac19d424380260a9c01383dd04861d643b1859d111601ec4ab488b9c9205c23acc02707ba090c3ed82a70eb21d9c445885d17ca3a5490c817091170f7412187590ece004c153881d258640bc6a68c6d00ee1ba451f84ab13ce2a7c29b8a1914661d9661d8ee28eb3009c3ed8013054e0cec65d8a9d1b3e33645ef875910ba207441392c31a9a31b43658a3f10fa279c85385371c06286450e8a330b1a26647618dbb0ea221a23acc7db0eaa1c1c3b28669125e3d321eec82507ba222c965875891170a9c5528be487bb1cbc15380270f9a1f8486f9065143a287c0ba89e913ce2a7c3808d750f22265c6f68c6d00f22e1c24584ab08321642121c2a7128a33b41ee894511160a9c0138171153a2a6c54f8d9f1e0a38146c78d7517be2d4442e87e10f9e0ccc5d886f916762bd462c8a53114e35642ab835d05820b0c1ec83d309b6090c0e488a5063e0e7c1748dbc914f128c10b8443033a11141cf835f14cd0f764a2888b00260a9c013881d1042209c5d886f917aa37ec673902f00f208a40b888eb15362a7c6cf8d8f1cc617fc300859f0b42)) (q (ReplayFast.packedGroup 6 0xaac26b8239197e1c2403b8731039237bc54d8a9f1c0a35d415d82150a96155c3aa83f90b22397c4d989db1476224c4b24731a5021c2411c8a6f103a232c9278e4b0d862a744158829194a340437c87eb04fd1c26214881d004e420c7ed88cb10562ca42ab8e4b00f647cc85c8a9b06d60c3c7028d8f1ff10aae07480e70892207494080e101aa034c15584cd0f2e3f6c465886b1652392c03d88551c1626c46228d97061e0c3421b8cac855703a407384492502021c07080d50e12296c5318a6f16d62f045e88077103a1cc436a8c550f9a21543978bb920661ddc37a870b105a083c70882ab180a2a72398c0771c962a7c6ba8aa11cc640cc1a187310ed61be441480f7253617ea384c07701d2112407080e701aa034c09681c91bde2a6c54f8e051aea2a84731820f042a066c133819905761c241a18045244a17ec5b5929a8e13152c398881d0daa1ddc62a8bc310aa2cac70585590e1137be09690e4810f112407480e709f609b41398087025a418c02f81c9222646ec1fc856d0b22122c1078bb99bde2b0a019d2eb00651c261fc8c748b831c243838bb88067170401951bb8392017c096875915362a7c7028d75041e122c15d84fb0a96164a889c08701d2039c224826d20c6072402f812d04e613ec205817715362a7c7028d750576083c2a591d6a0c713ec831812d09f6009c03090831fb624fc18786e915362a7c6c78aa107b62fde2a5859309160d0a1e0c91d1222118c1d5c31715f1021e13684fb089203a407080e701aa034c5318cb71612021c019850725da0f041d584fb0266444c5928a6d15ce2cd440e92f317ed444e2ac8995061a418e2059062878303540708cb701a603a4073844909f6021c01992ed0a0e298c584826d03960f04099855905762b945918995061a2fde20583bc932b0f4c1ed88f906dd0f0606980e709f6021c1d5c3f90779021e06980e901ce112406a80e1196e4b9c139826d09f617049768087075626547ed835b026615645948e1b00f6102c5fb83c10b212ca6013893f2105265603c81cb132a04cc2ac8b290dd1265603c83f906e6280421a82e525f20be21d5c48b075601e40e5820f1586367c37483f906e628042268434875713241bb84cd00f60dcc37491bb151d021e97a835b010e10d41b984ed026615641d58a0108160c341e98b2515ce2cd440e88ca875715641ad82e507561644245899509920c341e990b7a16e0cfa4cac5590daa009c0e582bb15ca2b8c5918d7507b2083c49a893f00ba19ba043c431132a444c1fc8a0105ca0bfc22c844d001e4bdc043807725f3124c10790dda1ba2b0a043c0870f2a08ca97bc1cb0f2a071c0e58087045d444e36a835b02660e242ac830d121a0f4c33f867d164a21543fe85b715ce1dec00782bb038e072c0439112a5eb0d6c1ba83790266156421a8995061a0f4c5928a6d15ce0b0440e92f39c96232a4cac40b17ed17064019109143a13d421a845b132e265450083f91e82002c067867f0d02170436a52e789f61184976880325d63cde8848a1d00663d0400580cf0cfe1a0436a88991e6d00ce4018a1d22120ef41df840b1e5e002c01986811cea1f1448492e6a5d70fe497583bca5db141c28c8b30a5d738dc1ba842f1e920fe42198803220628048848be711363cbc4ce80330dfa1a0473a92e78c921b0a961c4ff0a162cc2224c0e9004e293c07392c308924b8e205906aa5a3293c01352cf85f214ec50052c381d244165218026a10344148404b35858211b415e43e785f60d641f383ba889303a40138a430891118e1a1834108760bda224c44901d2009c23180e101ce293c524853521a647b409a92c300ee430c8cf8e11127e2a6c7028d8f1669430e954905c966b152c6f68b35058649e421b90c2a58726c4266878513b626244c68ded20ba28ec4f389eb0e9a231c21a916d091147b686989b11096402c51d89eb1bda15b465f803d131a47b43e689db0eb21d546d0528f8a5210d27ffc903118d18e609a813312d1112606980e901aa039c07084630c72009c52488d301d2009c52480e7149e290c86989b10e5e25944b1813301ce14d406980e901aa03842318639126a009c9478e110eb201843cc84cd000e32dc55a8b7725860ce419b830d06224b3c69d8fff17522ba49308b3103ba276c15e897d04ce09b422450d38a6a2a5c8848a1d0f22434a967cc21182a307c5748e3f17c21a7c2ed87330e7a09be42e826f05794b0e5318b09004e4b0c69d8c21182a2ba45408e3f24c20f5c34e88ff06dd4b0e5318b0925862ea47ffc69f1ffe1a72961cae9150249841eb88f306dd4a3e0138a9b14da38fc60f869f0d3a34ec7ff8061061e31127ffc8f1220e1bdc7ff4c45953e2a8454d8d8f07ae0d041ad8c449fff296c0038c0716ee24cc43985da8c7324d4013807b149e292452185350c7225944b181330dd22a6c6cf8a6d1c0a38fc5ef8c1f0d3e1a7469d85c70b9623c40039107156a4a5c11d8f9f0ee23146160846d03b918e631c83f90ada31d231cc87d00f6009c3748d9f17be293c5248a43131214d48848a190f9a2a5c4f5885d197e1dc493e446381d2038407380d501a6209c4128639126a461c4b1813311063ffc628807b183a05dc07b8a9b153e363c55083db06820d0c231855708760bdc93bcaed1c69314601386c10b6a19f45248c50a433) (ReplayFast.packedGroup 6 0x1ec92b4e8f9aa63a3c994532f862629da996c2e90b42297a995d3270b1212345985329880e333a993c4990b114c96215830d13294c8e3aa85f8a6432cc466382ef893e0bbc1a25013996e29bc6638b7d20254c7e2458e7ca63b13ec29b892f076d4c6e3f4819b04f94c66598931797222f543f4859d0cd2198c478862ea62b167c49686649dab1b3c76a53138ed61802988c49b0a121622987cbd5261b1dac818530b848a1ea43d98cb70b42198a984c6cf20394c1e1228a86a60b22ac2fd5303996e2c32980c7ed05094bfe28a8b2aa5fb104c29a8ccf120e240c10652fb8a2a0ea297cc30d078e3f8c1cf52f78f9a20144918666a5eb08c411981b503621c040f4800ea5e7425c91b52ed836a08ca975c2bb04ce083a949c26b04214a262d78662a50f2ebc5e151f383360664370517990be17fc5d78b770bb9362621781bb1af931d606980eb0a7e0a8a486c537143922764038f6d1f5e1b0c41988390e0206d46c48e1c91331194237820e86130ebc69a42a183861c04632889c819f038429f80d3101e0c2406782a114391a865408ba88543203c29f84f509ee0efc1508a1f0c1b226c4cc40cf8d42038440780d3019e226413180cd0c1922760f5823088b7116c4ce48998d42038440780d30f8e1832067c6a106120384407853f01a60a8406785b5256d033e06980e1101e14fc18486811132033c44e83be9133038429f880f0612034c150868111321a8473a86c10c921f1463a8a1a913321f48bc46a186120384407853f01a61a8444c8681121a227644e8a1e921b034c070880f11321a0435083090a7e0efc50080cf121a0e2452583f8913b116c44d899d13321bf415080cd04c52266350830901c2203c29f80d3250e22643938999113a0a841df91f314394a1e070880f1ca147ce0658f3ea1ff1a0c59246a181a60384407853f0d420a8421983091f9631d644989988d430384407853f09ee2872195c00b019a4bb2184c6a101c2203c29f80d31c4a42a42178d05143a287c4f389e90f22220438090d10612341c4b2832b1476275c603c74d09110c262118a01077a0c240058f408d43301c070880f0a7e034c019803d18ea04cc94990a91bda01e43b88177153e398c300859b1cea1a0437786a10d4628ea63ac3f91e9231d2603c0e1180d183633f860d0d01301e407853f17f33c5c50e40e181a603a40138449010e47cc522880301c21b543c988671cea20d487f40e181a603a4073844923e6009c0438a4524ba04d4401803d01c20354975807b1c962a6c54f8d9f14da38146c78e3f1542398c5b18c1f25e62fe42a9858506864a1c60391b98b9617248dc52879a0e009c49a893b24de4a1c2e591b8a50f4a242fd4bf9807a341c0138bf9126a24dc49d926f05820b0c11d826d04723acc2c48499091a356475c86f910f2172c2d185faa4df2074564926f14752fe601380d312e22fe42e58c078d364a1c2fd4bf994b6001c5758c0715e64bd45fc832110e621dc4994bf9891a11bc5fc8588a5eb0d044448462a5e7155449f929507b20f6c69d9279062223cc5318cb70e122c24961888706de16242fd8429094a171c8ed52eb81a603a4073844923e6021c0138a4524ba200c01e8c411192279c50b8a1d139227543c88529086a0ec423f92eb0e0220ec3a98ee10bd2241400492eda1ee1a02975c027148a200c80343b19a560ec451b52e793664a3a94dc37307d94976361925ca503152c4af83eca4ef21f443f8684a4bb200c87a867e93e327c4380522593ea243a8f9c0e9004e292c04351d78daa19ba8ddc54f0aa638d2889cb71198d418e683896506460fdc9008e3706e6220421a89b9096e43f23ecc7d90fd62f52825c1c905853fe673c8ae49e6f376434d4e099056171c7694def9c121c02043c0d301d2039c2248033010e0ff2622c3d907b60dbc5848be30636298a618cb0f0df130165858e3497a307243574bc395e60c7a5e0ca3d004d2ee651e8c40936f26cc51b8a3b1197240c6a34033900614d479b8032810f03a40138a3d010d1eb636a904a812316dc048861687830bdc578887885572e1c5ea416b8f261b54266887110aa1fc449540878892038407380d501d2034c043816b107e20d441d870110aa232c3d68cf5026a009c725807b15362a7c5368e051c7e2a8460f89b724c20f0415549b787f215b42c88e5f0a4226cc4ed889324ba1a1443f89f89197009c2458a59099a32fc03b84d71c222a7c5368aa1183e0d14172873107830f0469d47ad8daa30c20b5c16b11951dde7ff8d2a8e630fe41b98d3682d73f7c01392811c9629b460f8a9f15422a6c71f8e0500f6498415583c112e234ec49a893d12721b0c384888302d621544db86848e132dd45428aeb08c50f0648e8911150a0d0c2318493093e49da155c02721062ca434f8d3b0b96172448e89111335021e22480e9004e021c07080e701aa034c40e92810556232c1e08e4b00f61e5c7ed8a6d10d62ca460f885512e2382c48e8911150a31121e0c027103a232c94080770926127c3848b2b1ae22cc471a8bcf15d632dc0e48def153a2a7c6b28aa107821cc41878fde8e632a8453f87370b960d04231882d111a1eb43ec8a0c8e13207494082391fbe155c9798a9d1536329470282bb039207340fe8a6f04fe1e943f586f8855703a40738449103a4a0404380e101aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1e41a484f1148a21062ba89c3004e1b3c63d884118ca1ef443648418aea08cc4338e850e4a1ef440c44f1869201e403d84b7086a0974632863f00f201ec278434980f201ec4208349099213c652584ce869313c403c805d069208ca278c841138601e43cb84f103c6088c21a8a4b147a29727c3d34506b1210603c863f0efe21043cb4cfd89923d8445cc4190b2d210601389c30d9e05b463d463f8d9e40ba0aec15d08690d2602e80790aea270c1a492bd1a5a21ac03c89c326b608746c38a4b1ec10d2603c89c306920874278434980ba01e42ba8225138608c40f181e1086a0d24380863f10ce1ee467e86b48c7f270c367863f10d61eec51c434993862102112c9c300f20174112857506923194380823310831c94435434980ba01e403d822510824d5c37e834904ba1ef43e3843503c6343c11881c50f2e00c4014816d0d471b0c33d434993860d24278cda31b0d0d2637e805d00f201ec112884126ae078c21a84f10466071403d807900ba08cc01781e103c60d24457833106b225d44e1863f05be1aa4817463f948a1582278c05d00f208942ba81e10c7e270c3cb84f10f721eec4328d4f05a2389a31fc8b90bd513c603c81e3086a270c27887cb0d4621b2278c9c309e20b7c354886c82bb057431f909b05bd21062ba89c3266a4bb41288f8703c6078421a93591cce087412889c31082470c3518eaf213713c43e54f879a1e3e1c16d81b121354bb663292ed0e014d6627584e50f961ac416f535780ba01e41128575138634b49ac81e3086a4d6c9ab8a5ca6b736cc435535780f2270c02e822526ad4d6603c935500ba0894118879713864d5e2ba8a4b25794d564e18f61210e210e35482e08aeb07943bf8230844b270c03d807900ba12dc21a88430d524d542ba8225205d15d61158c6504ba15d46c35355844640ba421c9c300f245ec111821b00f201ec26484cf00ba210c1154e67a66a0a72421c9c314823d0a1a4c9c300f201ec02e81631cce15dc8c882e105be078c0f08435108613cc12e800f18ca1c040dc823312d239cc1a483f49ccf399c03c8163138607940f0935519fa25a435f535580f2079403d84c300ba4d541199127037618fc380535580f2058c4e18c650f8e15f416f496b912625aa893c233046206dc893517d8aee0b8416f81e322f93a3e1218e8ea6a71e9c3d9827ca49b3e7c92682bc8c5336f43148af8a69b05d40bc806b1de54d2651a856d20223384063890b070d4bc61d183a508820bd2935ccdd075149567cb862f0b5649aa8e5c371161e21e285ec9e914721edc50e43af997637fc4b48845075d40e6004800d02353ade75b8c409f03115411749f78ada42f2431c78513ed1f764d98a230ddf417c50c41d589924bc41fe886303aa090c65d8a9b1b3e29b47028d8f1c7e2f7c60f93490fba1bbc8e587011b123e046f689db0b2626cc8ce4f818e0213247c0872b20720d5411951cb89921d3442582311a760d54492906a9f033e0438046ef8f6e1efc3e08845127e290c66089710dde249c50b867924aa19fa3eec81d048604cc26487550f321e143c5885d0e02290c3e687a30f82211449f869f1e46172c2e485c70fba417c57fc59315fe286a3eec7dd167a2e3459d8af3099211842b48e6d063e164c15e83d70a6e437c8e5534989924d343c2878b0e0228b483789e92692162c82f9351936628da9a4c9e90b264d246f6534f93d2417c51989cb14314d362648a2d20de31044f38df5269737b42c59349931a2862999c057009e1afa6fac593136e417a516ca4304850ebe1d78a3883ab4bc4431813307fa13243cb8cbb153a2a6c5368ca519b2381460f8a2d10d61f340ea8df51ac24ccc99a4df58f2e132437d8e0b136241641aa899f13b6117411941d5899241bc4018419124e07544b84a2d90c61e5c264883b106a1c046c48ded0b2637d43c88d57145a276a6fac4c910c64bc441d88350e0220fc3cb83fd197636246f685970832332e5368c1f124a34ea557c7971a5a1c946b04863a5e20ff42648cbb153a32947828cd910c6009c20c895719ca41ac2cb851b0fda24bc6f683a9050a19a45f6843700321c4c17a8aaf0359218e978813307fa32ec54d8e05153a3364652922d099228f48378863126a25bc49f883f03aa21ac6328b2993d2345c2c58a1c83ab24fc6fa883f127a24e459489350f9a201c69690bf092a19a4333872f0b2616842ce859f1bda43c443c8af9086e2f547aa8e3503aa3e7a431d2f107fa48b465d8a6d183e28f454d8e3f1c0a25c40998921124e245466588032106409c6288c650a82218c4f49227143a115c82f899d1dc221f443d83c298a3401c435881d10761a7c79187010b9617242e38703198e228455c8f9f0f6631429a3c6c910dd48b652482428fbb13243e687df0fba14dc2c9854b1bda06cc754829d137e08d49168eb4a68b22d41985343926a0fb29a0cb7b196e16842fd86010eba1772978c3ff09924bc299fc6c310cd4cf61318298a677248c29b860ea6731bb44bc50378b26158c6f682630366398414c4f8fa4d208cc0d981b503620a846f68f8e91c340dc43848398d9220e42ef88e112da32122e1c617112a170a99bc61510dd4cd63fa88010e014cce0ca851b05094cc633286670e1a16ba994c6cf2651282e2cf82eb125a2edc33483a912fa1f34505929ea4af) (ReplayFast.packedGroup 6 0x16c50b89dd08c201643ef87d307c2169c441866b08922cc41ae82390aae2cda335c0271cf248442ff8601122a16c47158b6a8b4f009c3aa846100fa0f843ef805b09e222048b6889f115e122451d81c70e8e07cc40e88530f3a00dc38d8eb91dba169c6cf8b171cf21ba430086c71cea034c8cc83a50b62245488945a795ca112415f85a38aae2cc2224cae515861f4c3ef8bd5039a2094108826b057a04fc09c8cb687c3016c17480ed032e0e5456c8ac304f6084411c81cd23450e5658b8b0123320ea41cf8341122a0d7480b40598eaa3104463807d00b6118402c82e901da065c8b18ad715b2329452f8b1717b6169c2d2839f10ba4b2c1ae882112fd016e17390dc80b33104463802700b601644ee8a1680b701f42308755110245b445784891476071c3a381f3103a00dc42e8eb907c1016646384f1188201f423087551106225402c8a3b103a1d04429885d0f3a2f6c5f28bdf0e06329474a8e790dd2180436385b11cea2dac06984951ae1016643d888300fa009c2308755126a0f0c1ca879d0e06016424481c703e600dc79290fd00ae3ae476e844900b6168c56c8bdf050209fc42e80db104234022d1c0271cf2484448a917888934b2c41283e197ca2ba415f8ac50579016643d888300fa009c230830b065a014402c80371e4a3ae476e805b25962f6c5f28bdf194a2c1490891a90501016e01b805b0aae37f44bf83d710422c945f0885c872b11843aa872f0e861d1c244830b065a014401b8f251dba016c2ab8dfd16620e541eb8cb706862c7c06d8ca5186d03de54b8a130e8228da014c8c90eaa426c0138b11089232fc44188d5244e287c50c88c7112e33d443187cd0e32203c54b89dd00fa1cbc3a187410b26152c2b7856d1bda28a421b845f1b3220540e080290cd6002c008812507c203dc2d1893d06223bfc60e8b210392174453f4d99861a124c6cc8c0e958b0f3c6fe439595fa2bec5818aa1194a363c5628c1907ae44e44b8839522c63b726fec55702720ae47f1885d23ee0d0202dc037183a04e402d897118422b1c5828a8122720d041ea82e91db9016e01b805b15ae2c845ee83d510ba0e541cb88210d89016e01b8d75154244e402d834105d20e647f1839107363ae461b8adb167130761ed90b9163e2c846c78ca5154230541a0897105d20e641cd8c369193381c4634449910211244644b1193d6158c4ecca1b26b228da224c7551102227c84d8027118e276445788b326b627744f48cf510c601f458886fb0e5e1d0420d8a3b0a9615a42b68ded086e3a1c50f8fcb0f9a205433581251bfa112472591ed153a2a7c5368c1d104232946ba8aa11cc6307c5348601032a1c4c22f86f917623b941728a7116f24afa772ce1b12e223cc4438af89bfb10440a690b5021e0bfc79c4815904e24fc0a2885d1bfa3b4c5f28bdf0b962ba473c82c124c2180411d88149d0f009c772866b104e3f2c0a2893f086e3a1c008838515d22b946108b231a76248477f466b8d7a1afc3358a1e9dcb10dc440889f26ba3f2c2d18e8783823b922d1c19b024a009c03e80090016004489681650d8e1ad430c85a305d63a1c18781c904222afc5618f0516022c8c1a183d309260e341c78391076d3a1e3ef819b26c24d7c5378cb710f243c41b08e8712e14d861af80db046e2a2c56c827ca6bf24541cc8391073621e48ad8a6f15a608dc54345a3833601f42d1891512422ebc6638b77218e177465b85ff06be036c11b8a891701431e18781c926be0d022d1c19b00fa431c5c48c210bfe18044b885a3127243c443c8b7b14e2177495f804326bf2c0c5628210a6bb10dc9af8fcb01ef049403e81c10012002c008912d02ca4d743638e790d6a17fc30c9361061a03da9b0cb2316020d041e982eb072248429afc125086e01f422f82e5060e00240058011225a059436386b50c32287c407935d160239e41a283410bfe124c07bc30f01ee3b7475c80db15154d765618ae5181e0e14839882117aa2cc41ae850304722cda908c027183639e44b88601242243c286ec49f21ba44e2863cac716362c146078341061e3b74863535b9466286c9acc741152d4ba64f585631469381e84d80271c0e276c65f927713d614942b18f1d146a22bc440509b936626c482f8b109c0f132c4ed89b118822a5c597c9e7142d13c637f86fd0f3912f60138a4f097a12a4245886b09e2210697489da897b009c5278a45100601e40708027148a04d40b88a9f1cc635d454d8e05153a32945258b2f1be2153c2a98e0709e2401c435881d10761c0438188410ebe12f410782a904f512f60cc81ff166212f415e4e078eaa33d410a82170f4607348f94b2f804e292c27d8a1f143a13c44f48cf49083085c0ca8b2e89e321ac41a883b0e02038403c813502e22a7c6ba8a9b1c0a20743c8877516a2292c27880268d4734f494544f180f203a409a886b02e2207441d8a9d15362a7c74a870119b2381471f8d750e061e443ba84a92276451c5c383850a9e2cc46ac8e070fae2f521a4c9591a0e345a112c8b506b100c603c807b00ba08941a484f109923d849a293570dfa09743de87c7086a078c1188d0f0f2e071401880290d4605b468b44f18692270c03c805d09e215d4420909b1a5a292c9ad5357a68a15d46328701046608c40dc81e325be096421a53458aea0944976509b80ba)) (q (ReplayFast.packedGroup 6 0x24b457c40438486209c3f181a70e161c4c0d2885d1d722f7c02180391cf217e47a94a5f93b2090c3f180f3104e0514823823b04720c3431586a116be2d745b28ca51c0a2f8414282c310ba1c2c39a49d98fc603cc4138145208e08dc11d8239124e24fc4ec830d07b62c7c5928ca519b22b9c142866905861c4c40a49d9927e249c4a28d8f24f23f8c4774733828a209c07987e30ab215540098927127e251471f869f13b21ccc2e9885d1e0e0eda4ecc6f91ab20b9c4774945982a34ea464c145104e1f8c1618ae51c0a2e9460d8b5d17b21c6c42e881b10f7249c69d481b828a209c3f182430b122934523894514c91cd60a2882701e61f8c154881507b6250c49f8243102e0bac49683a916323c145f08b5f148e21742c4873514c9205e57c88791762076439a8d5910ba35ec993481581e61f8c58f8b251b1e32947828be116ba0a1442e873503fe1be45ea8ab126563a4c009892707511e763e7861b0ccd1a861b0871b0d420f4a38dc61d12821a721e4c3cb07921a7235bc59d114119ae3ab91248c9315442c4846507b518ae24685510b11169e092814505bd13c6142828104960fbc56581a71679112650c8e23251d0e6e49f8c9c84d726cc37789b1142e34b45278d54820701e48ff8f8880b3466c4504051972218ba023c051008e26c49224047802e009c02c89e9008e01444ed8d5124524b4400b405980a2016407bc9db1aa2286202cc017244e0162028c017004e293c028408793ce257451a4051802e014404389db091603dc6b58ca3244e200c5978a17143e112c21a847908ee0e6c27d88c71006009c135853f020612f408786dd19d219fc93786191a5e24fc2aa814510361622081c0271a7a1a8c457868507862254224810302b644d4340444984c21924171868102be3092135c8c700fa09ac0a3439b90061b0c859426b804e13ec1cd826b0d450e6e513886a872b35e42c4426b826a10946f8855503e741e41f641478dba493a07bc051010e27ac51b89eb002e009c6a08a16810f26c454b8b2f244e287c50b89eb1a4501464e7801700a227644f48059a5a233d2028c0f7002e009c50b89e9008f293c67a4029906a33d200bd09b002e279c5978a190a4a417c65f856901ee276a00bd09b119200a482f856901ee285c4f48863213600a429288c71192417c2b48c4101ee285c4f48cf50a6a009c230853709f61d5403e804700b6044c02c8d9f162e306c5808e790bfe18042cd805112ca461c4b4808711061724931888b17b62f64652801680a3009c51d874110a6014476b92bb080a0e6a043c07d230e46343ef885c80b3009c08987550a6e14d462088c700fa33d402d905f0ad203dc2308525197e13ec56c8bdf00b2071c0e681c9091245b44418895010e456c0a3819722c609ec3e9823912fd051e8ad81c9039a01f402d8461028e3ae458182810d061f4c8c18600810f03b406d826b1d7229bc874827e80b3149482f85370a6a32fc2b488c7188203dc67a8027022601645ef8ae515862b6403e87550422066c0cb81f3010e09ac2028895231d07ce01381130eaa14dc29a8c41118e01f467a805b20be15a407b84610a4a13ec0f98405231e220c44a839516d616c43008b811cc63c1460c92bb073625a48cd83e1a52e22821cdca3b1ce61d044298158872b35c424a87d3211a363405385c7203e25a40ac8e7283e7009c03e805b02f22a7454f8a6d1e0a2a847318c1f233218048c685b114762dac40e8d7110ba08e43e982bd024e423202ccbdf15862b643aa807d00b613ec2ff8b891d2a2c1402c814704220e54244874703e61e7400690fd0e36407c1f5826b1dae10121cac07d0bfe2e2474a802722da22541358ed7256509ae13a8cc900a1051e23081c7039a07242448eb906160d0c0fe827b196209fa02cc2e9032e0d04108830b1d99011e84d80290a4a32fc4638c4100fa417c2b488c901ee14d401384610a6e13ec3aa805b00b2011c000800305d203b40cb839515b22b0c8b1915b04f608443e983ef1d4a0d7439e839f0bfe1a0c58c404789e201f401385690eaa011c6cf8c1b1cf217fc30085c50b36051c2e4919b1a76222c4908cc716e232dc2d880a70e060984714879c828f21440288ed70d8e055c35b8816808f01f401385690eaa2b645ef804710ba207451d88af07861a14441889500a2456c14082350f5e205c0bc8a9f1cc617fc8c2860080a3034c0738448808f2b0c56c84f100fa15a42308755004e0144440916d113e22bc244841b1476071c3ce885104221c6c49f826b04ea011c49090da80a32b0c56c807d0ad21184441887b112a011c11a826b0422071c244832d00a20b72023c7d30fbe009c03e805b028e2e445b88bd50b6218045c08b8916fe3c1471f8047196e036c8a2891507c204bc76e862b150d04be49f85c710461a7a023ce9500fa0c3c2e781d1025e169c02341478fa61f7c013807d00b62cc4878835d028e25c460b8c191e0a398c8a285ff226218020a3c02721e21f4c3ef807d122a331c188866b0b6218045c48b7f1d2a2c145408e3f06820f5c1cd885704f63b5c1f085a7000e34048838a990b9a1a5c0a3466b804e245403e8b6b16e638ac2ff8b891d2a2c14540834107ae0e6c76b83e114de169e01b814321c211263638e7487c30494053813d04c2214416f40598eaa310401388c700fa) (ReplayFast.packedGroup 6 0x18c433f8855191b290c54b4bff842a19be5638c208c07145459840919bda28e2041c0910d8e020c5fe8bff21c219f42db8603216a1ae2041c0910d8e020c64692470cdd32360be8c8c996307246cd408381221b1c0138cdb21c2020c6588bfe99b71b1c6b74cb1949219ba650c2e901da49ac8b14c8d81221b1c04686092115309e15f894d84d2084a358c5df0d6919c65ea90f081eb066410940918d8e024485a86b1021216dc33e40918d8e258c44a88d301ea309c048867d0c6a02340c640fd9d7216ca048c0910d8e43843388083129a185c07e8854984f258c46980f5112a1b1c013867919d218c4061808d0c2e292464f47f989f6146c50f46ada0be287a355c23b0fa6323430246779ab23132302c23b0fa60a022d9c27f073a09f207ac6c70c12178c301860721c21aaa048c6050b6603d42d980910c621b1c87085e3108a353a2d9c091012a1b1c3c186770b6a16cc38085df0d5a258c61346778c0a025436386170bc6438473a4605812a1b1c30287830d5a438433b85e30c2d1ab604886c7012a0632355c67d0d56185a302c0910d8e18c43f887f90f6e353c2f190e10c09024636390b5021216dc356809119421e0a356d0b50b6e042436386ad0cf9181633e85b512c61812650c6310cf9307640e882712c628ca5acca1913b62c464f58d6a890f259451a439b941e28ca196ca111469079e2008ceb0315021e527807f854e10742088087124a24544908927080a1334023898d13121e446f6859309f6417c29b8b59142228544d98145127e0ec451a8a37104e01fc6a388810eaa1e64431889f0f461efc243887903ce4384340859b21ee09bc00885cb065a228203fc2a7083a10440438927099a2494023898d1bda164c3c8905f1366284451a8405142a105c43f890500fe079c8708c1d0cfd0cb63ef8a6f01b605aa137c5f71bb21a7a0b5c82710ba2f6c5ef8ca5174a0a0434f869d046e4202043c2a7080a107420b8411099a05ac1cd80870f32218c1379277090d01fe26685930a62417c29b89b309120cb4004807f038a343a243c9e92696164c82f89b3091228d451b88bb07862112137c86313d21e643aa84cd24ee4d2c0e389e90b2613ec82f853708c2121c51a8a37126a20744228971028a0f0c6108c1f113e2ba45f0826f21b5021e0b584cd010e008c4348b110a62417c29b81c50f2226cc4ed4b11854e105c20e84cd010e08c404a816b0b262b166f6898d24ee2a664ed826b944a09aa043c16b099a2b14043905f1622164c4c689db144a286a043c4cd054e1074202816b07362a6420b8411090e07ac23f81e713b6164c3c884fb0e023284009808721f5328687090fb1942307693b86d89623417c21a85630b252b16562905f0b2637b482f8593131a276c5128a18958b121c23f89db142a164a54cc16b099a14dc2c98a991d861d447854a99899a05ac29b859308fe0a9c85d81b324e6060c119439b82d60a9c26687970e960624118839b0ea2121c696905f10d628bc2c9439b854e10140b58417083a0e6c3a586d11a76305c66c84cd0f2e062411882330dba276c93b88930e56220444f8f4d082203cc970872f0e9a38c43e6886a8e971e5c2668efb10e221bc40387ff1a5a1d2c7b78a65931a276a1cdc797099a02543718efb046105ae1cd8ac514ca13343cc809504622a6459b8751090e07dc027800d00120a9c2088b110dc605ac090818c966f276c395899e958b0a9c20e8a4315892cbe47f835f0c592b161cd82a7099a1e5c5628b110df6267c3a8874b046206244374b118f2e0a9c266933510e206240c3823121aa267c7c1848703ed2b163cb839b054e13345888b2f133e3dbc2438f6f158a071400481f6965f13341cd879716220a9c208851b083a105c2028703155e21ac438881d0da21b740a2893f1a7623bc07987ed182a0bac71f8ed096231bec4cf87511edd2b1611988691afa062437d908887370a9c20e84cd085e0e6c2c9845708aa290c3cb8fd2953313343cc809504650e6e153841d073606245218a989563218c218870124ee26c46a389f913b628cc22e874d10d12a66266879710e221bc41d87b71b121c021cdc2a7080a152c20e8417082213345328797046208cc7c781bb08ba146c84489db0da21b8c36e88b10d0a23bc69d888305d23084540839a94cb0a9c4ecca4308390a9e26689d920de0a9c93a859908aa38ec52fca430f2d0a9e15389f78dce236a4eccded24e923263af8bd490370ea47e68668902f06d40d98da322c12056186831122411cd64c38bd518551cce2a98e808d4336e472a41a58036111444791768087132c0de83ff13ed004e0a2882701e61f8c02185550aae004c493893f128a38fc34e861b0e6606941428ad9194a2e645ed86690e0e21720d2c70b0e26336a021c145104e03cc3f1804311920b0c5708e05194a2f64142870b10b9010e3f180f3104e0514823823b0472010c40a911b0fc603cc0218a5f104e05148238237047206941878fe306222764121823b102e24b41d48b191e0a2f845af881b10b9010e0d2830f0622297c4ec87e301e6209c0a29047046e08e43798043050a2b4c56c8ca51c7e2c5c5ed871b076e4be442e892d0d3e1d8c74141a594be276412187e301e6209c0a29047047608e4350873500860a145698ad9194a363c58b8b5f07b64c9c4a18e35076e))) (q (q (ReplayFast.packedGroup 6 0xc0e431870105af06ec11942d185a20cc416b42ff9b4610d427482de85af3fcc52782d185a2041c32f84150316002c17f83bb1e723d04273890705ae273c4d9912708690b5e51a82d714650bfe17f8303005e368c6c882331a1e273c29c42d1820e197c168841509c60ef229cc2d31475138e0058f4114020bfc181802f1b463644960823285a3041c198818b149e16447b082d1036e343a198ca4f08210a86142827f0156092a129c331082a104412981b10466293c3cb42538662104420a83b5021614e486a8797046208cc0d98253053e201c99a87511b2d094e11981b309c64bd415082528a730cc4206c411149e10521daca450a7d0cc6085818b076a053c03f8331009e08c43c28797081a14e4523853e8a73293c52391e4881b291c76143e78e7a1a62198c3b50216062c0078331018a06cc29c8298876b042c0c581b10466343c3cb83b50a7e291c29943b5836223647a243318216062c043800f018e08967a783ba810f339c1f3807f0662042c11280fb001e133c675840d010e1e5c119823100aa0d641da83a70e4a1cac5228a1e810f021c1f344859a1e08c43c581c487cf089419880fb001e133c675840d03c20a441188797149e34fa198cc4107fa0cc41f3447d808239b21f3ca4f148a279c403853f14390cc61fe8c41044a133c675840d06621e5c1198a45259e279c60081c513921c9450b4331949e0ff2112c3e7099e33ac206800905f608941ac8331090a11f420682fb1882041c1dd8907121628d21f3c4cf19d610347c3818b07ce238a7c3c4cf19d6103407d8107001e0c94873835905f2418a7b4c1e103c6397c2c88f6105f23e1a7b3c2a71ecd30063cb89db046626343c881c4973f0a1414080b71a0127b650e8a1f13da30f259fc91f173d1bbe2ce876b03362cfa116ca191c4608b421a46c7980237743f98cf48d7f380482f40838d8e293c041898d131237b478e408381063c5c52786c701061afc4d986ee8d7f423435f47dd9d861f7235fcf171465020e3638083131a262435f8f1d92c628ec701929c8107020c5278f6913b6358c65f896313d6149478e4f699366417c4d789b113a228644f389e913d622043808435112e1ab466ec72508bd320e2cf859d0ce130267cd8cdd0929020e4e78a4f01051fe64f58a368107005c36380831906220c604875501e61f8c4938f69126a25a48308a3713d2218c7ac897111aa305c60c8c1f00fa32947828cd91cc62f8435687f922b60a047cd86670bfe217423087b30e6e25fa830c017145215bc50b8f5900fd3da651d8ded0ade14c403f8f59143d320e6048963147628cc4f488631eb2293c2b486ac981326344c489cb12c628ec35fca4f1bd9020e36386bf131a26243c88963215228ec6f68da313aa258c51d8a331a12279c4f489eb0afe2204380847f010522164e5906110c51afe84d8c09002e1b1c8598927217643744f487010e5e27ac4f390e313b61d543c28743188201f452790ab1ed2164c2a58a290ade3b040c3818119061afc0538619019a0a640ca903d0b3e168486689711842307c5638a8117c208444428efea07b40f433050cd927224f403e90f110f243345c48be50c0221742ce92c8a19b01f45638211039229bc2d080f12199438e5278cbea1bb28cc78e8962a17726c44d987011d86344c4f48a1aa167203450f909b949e14da363ca4f0d8d14ae2959076917b288c4d987dd9a26286a363c84510961c043c88851103a005c03f88bd21161b1c3ee908d91a6258a845c41720d51f7600b884b108a1c043c888bd10a201fc40e86c718fa1f746b14a83827e2a0c18790f2a0f3019409f81c9061e29da80bc5151fa706641424fcb85ce4bea772cd591c6a1be49a98623254111ce2ac849303960c342394d63a5d2239e65f89da8d8f239c36348bd9d8614dc50d8a2b25511b1e03e89270fc603cc02d885d207e2f6c5f28bdf0b3e329466c8ac7183639e424a8667181e25c42ff8d5911ee228c43c45e580fa12ac5c3814da2f20d0a00bc0271dca293c00b40838bca1d4a00bc14d0012020c77280170d8e358c45e4f83931a011a45ec027149222f40238ecd131a1c046f68f5b9096494a7a9ca4900fd22f642286ff0c6227a435a8a33117a17aa6b1d1051dc9239e3b7877100fd05360138ee51486020c6b18f53216a0534013884b108a1c044738ecc8e4f39d43938a1e9ea73b940138a490cfd3d364258845187a011a799c76b0336085a792c75f1eb53c2e52280269dcb009c3638e810106239c6b1c6c71dca105c7858d631d0e438c8704f0b9dca1b1c0868e869e0f11f42428a3a9dcb009c52786c7004e292c9274d638d8e043c2068d628d7b3b7435783d28bcf072410a414d802e1b1c0a686bb0d7a179c007414d802e1b1c0a691689d9b1e440234e87882e358a740cf3310661fc4436403f808a00fc1ed41098822063a00bc109002d38ee26692d49c0f0f6c1ec831122d5005e00b86c7004e3ccc51e8dfd900609c26ecc3211b3729c443c43c186860d14188844500320f026bdd205105935e611d86e09a9f009c522880299b719fc4b14017804e29245218a4f002e26244b14c8d804e2914525867f9312011a084c67f191a1bf436380830c62042437f8855225d323637f8c8d0c621b1c66d89629a5f1a0c60f4cdb912a19e2646cc8d004d19fe36380270dfe) (ReplayFast.packedGroup 6 0x2f9471a8e95269942de82f84610a6e14d407384fb0f9a42c4859cad91b3e14dc29a80e718e2403483541eb98ca0ddc0f58f6ea16312541408285047647ca84dc30b268542363648866a0ef0a7475480caa0cf28cc50d839d908a30f2109c663073a198201cc213042e00e40ef5065871e0e44334506186ba15341ec505783ca078c0f08ec31a263af48495035923618743334ff390461d6c42e4da59b4a28da53bc5cb00d229da7f2c98f1056156e4148bd4881b107403f8f6124e9042637381090ab610327c3c53521613dd62098fe49ecf26c43514f4f8a9621448548d8314753c46788880724a13d164d893349e7f4cd47d9886a9e5f21ac16f825119e93c464038e508d971b2c670422590fe089277dce371e7a0ee40158f4e9c2b099c70a4ec184fa066c14084430dc1048e5278f10823f047c00581228d6f04ec35b4e8190ee48e2505cb9d141539b698f84c88233142408c4e1d826a4952691d31d0a650c264c68308925724ac7b64a91a48213324c8d2670f591aae4c88d228657208435540bf817e0caa313c19b0c4d145628a8a9097e728945f9422580160892600c00918010b16162933a9bff01d49964dfda5ee201a6ddc6ff1b75365e36a91569b13440467b439b949e0e6a377c7e90ddd35be37d8d889a6f1d0c7604c7581d231d268dc555250106a63fd81a89327200c4c9487f90fe480a63cc3ff21d5304e4138f7493f703846ff42d194960b42483c4131fe523763618dfc8e63148439845d794c223722b8c6cd0bad033e067802686ff15c41bf489b8dba459a3a6c6e32419120637d925e852b1b4482b428f851e0a5222dc4191dbd114e3618e80876b100488643a78d9a35ba1becd5120cd05b651f816c86f3290c91e42c58dfe473a017c02f074d034644d845a819713dc79f408781a2032c20a8d5b01f60224043822586f20b14112437984aa0b161be8d5484af15dc12ac2570779032e0658a4304a90a9e4318c1284af114c1dd425581960344153818904ae293c7b340cb81a20a9c0bf818904ae356c07d8089012a021c3cb82550e9a0b141da83790196120429d898d13b622c48ca8684890310d40f182dd1ede120495843b5844a14ec1de42c5854e034412b8255031229141f44255854e1b7436880d102fe062404a808704ae356c07d808900fe09545228797058a276c1988791131a192c1d88f6f08fe0ed41bc8434876b3cbc1dd42c58f2e26c44d98d2d11d235f4511803d142e1cac0e242558f2e095448381b3076a0b124fbc81d10d50b1614f83bd266a201c1bc89fb08690956065825505120ef212ac0cb04aa08d43cb8869038e27dc63c8ea91bc214fc23f848312460fac69d814518422ba42aa82c498f3200414792e51e5e34da4fbc797103a21ac99a8801100e1d44558899e920f21a414c829b1bc207ac99a474d9ab603ec044814f049a419443482db036a3eca153c2d1054d190e69e886e8b7f0c3c4ca45498f2e21ba277c61d0cc90a9e20882a70a910b46527879705a1095e06884cd044e095c20a818905a3293c7b68d4110dd095e26680d11ab635ac1bc80fb077a14a452280d11ab635ac07d8379077a236c2668d6b0a52291452386e684a7053c16e40d181a2094c2668d6b148e14a44f581e993ae2862068c0d1082a27da068c253099a2914168879704a635ac26b84c7099a122c0438529120e095c43788e910d61b8c36e86d10df61bfc39787cd100e27ac4d88d1b14660ec46948da309de13b42df81e90e9a00441de800f0302034448286428e9b051449f874d173a2ea46108971123e31e4489889f0d6e331c5428cb700d242e263cc145127e0f0c1df88eb05ca1adc6228a85216d1ade06e861f0d3a1a6c33188290d6d1d365748a8116ce476c28585888b7f1bec1158cfb038a22cc00485e884af094c16887970976095c00485bf04561d340fb8d3c8b7f095c168879704a613340dc839b9a82401c81a425784a635ac29485bf04ae0e6c0da425784a616fc4838d6b0a520b4426381c5100e0a7c833825709ee34ac38045bf84a635ac29482d10f2e08ac3a68efb1a5a1b8c2df86dc920f094c1688797098e042c08380af1802241c4744c018df607a40e2822a920f094c0858d6b05a214a4083810f0f2e0e6c115874d1df634b437185bf9a0a16fc70e90070e010e6e2638d6b038a1c94395907685a3094c52784cc84a70b4403f839b149e094a32fc8451465192e4f389e913d6231c4408701086a45b445981eb19f628ac244452d808e26cc1168a1684a710541cd82d100fe138c46d8a4704a6009c6aa897313ce388c296864b139227543c88a3309424794272843508fe08c2325cd5513ce23340138a17045a26cc63c8d5d13b514b66aa89e71472417451a885313921edc50b44e3882a192a242c555028a0b0a1cdc2530f2e08c4119839b24161c9496e439b8f2e08c4168807f25b2021c168807f0dc649dc5228797046212143a8874d24fa276c1cd886a890b1e5c119825311d220d438081b90e5630044d98a230891103620a86e703250cc644989da85a30b443cb82310aea34f4296886b10de34b452286e685a3094c168814f0662138c242433185a2053c198840d224d14e61168a1a86630b440a783311a1e138e0f0800f081b03ec206818a8663218c424821d05c20b6c3e487bd08aa11742b78a471435)) (q (ReplayFast.packedGroup 6 0x215410f863f044233f46a9807b02e62a746528f0519b20e943338d49155608ca10fc0c1081a3ecc43785611b0e079443588550f9a1c043d1927f0866088c72f821b01ce417c49284fb09ae10c4555859713e22a746528f0519b20e943338d490466087c0b185bd0842023a6a4c8ff017206540e282830016092c5668b0b171e0dc40b4862e93e31584092843320be397c5558597018221bc10d80e709d610c40b9805d13e242ec21083e514712aae0b684cc93e31bb4018440d844613ac0608561081a270c81786a9147110360608561081a27c4392886904660b4c10f886e93e303042b0886b10e20b4c10f8230881b088c26684eb0ac210347138d86881b030469e4223818234f411141b98292053c6ad81b90455088e06085611b0e10342c9822310d510362b08d8703ca03046968855081a05b4936440d8182158476581810b26088c437421b818215842198de9049e0c1462782df03ca4cd4733829f043608742eb43059f6620f40da8e66818303042b0840d060a10747654305881a0c1245cc8b1137921362b0893f13d621442dc440d8866417c51f80c108621034219919c860b158449740c18182009c2b0884d14860c12426c0c1248d14865218112860b149493640c1818210cc45c8de90ac2164c51f84cc818310cc45c8de90a420c142b08aab13e2464c203884d036a06c488880c1053e3bdc761484d909a2aaa4f8c561117210cc6f4892e909b0a6414e8ec303ca21347be82dc81833df408e82dd018207944f884f895570b7c6c381e51d860a7414f81b1017a047245cc56111722aac292892e9557290c45c49b595962aac0d648b98ac222e4292919324da10cc4f589751b42230c2dd48b98ac222e429089250a361f8c075856109ae28fc2668597080e3f244da8a9d194a3c1466c82850502145c1d486690cce0ba438987b3035a352412549b59e4205e2290c5610a4226d47654caf8c36187c6574e4983ca425472449b58a421584209892f949249b2182c431049e096412e90f721fa24bc26683051492104a3f2ca391c4e28dc11588b7137a1bec01783be8b7324d451c43058862093c12c825d21ee24bc26490fd060a1f943f190f3004d0c16127825904ba43dc218892f099a292412780e70862096412e90f7125e133487e84c90f0626d427484f7046a158420383050e020794115819504fa2b646cf81751d8a04948c843058f0626d418292df04561c943958a3f14350c1601381b90b72233c182492f8f0626d487590dd04621c040dc92de9027009c50e8a190e46204a492c92f124a009a87ec56109d23b2a87bc4e90ac23b2c12784e909ee15846d0c59324da13243b7807b21ee29244ba8027082628e47c4881d1b4143de3e687e5143943ce2108112a1d726d43c18232a1c701240b450dd8df607947b74c01980205a24f7c5410ffe21aa4cbca1f132e164a110c21f21c60884321421f843e438a45cc4c91171087e86e8d53043e078445c8597050e101c0b489eea1bb4374871cd3d1b0d43760f281e3043e088487185970b26397c21090dd136a056c4f750e7a6060dc2871c0990442079486ec6ed10aa465a16bc70118ca0b5a859c43504b209744df93569ed313241188d0f1dfa31942a090b30ade164c6c382e108aa096c8c54e4983c607846f491b082bb132411881e103c615d44e1902f1c924bb499a8c8b268a05748e14e49938621ac26482311ed21b0c3678927046606542ba87cd1a5a1c9440c90b30f461eec7248c1712e2433649a856f07e1392628d8ca51e0a33641418919228a199c7248ec6a177465c26485751a5a42ec6a98a3d198142fe0058168a177132411987251f6621ba7b4c1e30992102c72f8f690ad61642859c56b07fe13242cb4997932e3d827aac5370b2538762b3843303c6361c3de834a9abf357c29b905f0a4a07ac70e856708c214d40738a1309f61f3451b90bf136624d45248d8312b225d409b919302ea374c54e8a9b1b3e32946c78bdf05020a148ad92971fe606645ea8b3106ba137c1ec4d5f9eaa2a5c29b905f0a4a07ac70e84610a6a039c27d87cd10a2357c08989271d8a3f2454e8ca51e0a3364140828507523e6c3ce844507dd357e0f588510a6e417c2928e1d1eaa2a5c2508725103a14d407390b31abe3b1480684072325357e29b905f0a4a387427d87cd153a367c6528bdf0502217411a8dd31abd42ce22d86eb19c9416e74a8ec49eab417c0f58a13109e159c4dd8a369c3b159c3f987ff1a5a3ecc385c1f10697361c17080c504c107ae298852520be14dc859834b0fe61ffc0f58d2c86970d2c29a853701ce42cc0ea905f08c214c450984fb0f9a090c70e849505020a1458e860520b62a7c6cf8aa117be37b485b870b17aa3d540d18b309eab3d540309283239142de42e881d14924d4282dc17502f204b40368f5594de3ae40d386f89c3b090c29a853701ce42cc56c8d9f197627ec4b48a4920b50d2e29a853701ce42cc0ea905f08c213ec3e6872f0de61bdc6968a970486249c5b98ad91b3e2e6458b81750696199c1d288ff1f2d2dce0738495050a2dcc54e8f0507523f2c17491c896e72c740738285092a3e240ba834b00f601848e48f551fc63f2c5b9881b163216bc5cd887310ea387433350b3a0be118429b853501ce13ec3e690b70e5e34b4859875b104a1254142885d0332) (ReplayFast.packedGroup 6 0x2062011c0c106ee0224129802500620574011856f1a7a164c435886f0b2e387421a8e5f08aa1084119886903ca215411182870dda058c69282df0f920982111c56f01820ddc01185931a7a0094018886b1c3a10d422a93370465088611885750442078c0ad843505ae096c41b82de844308c4893830282bb05741a841b98f9a1fb499f415d82ba008e0118a4304a505760608377006206e4119823103c610d40dd81e5011200940738253044205747d9886b10de1bb442a41b9837215bc1aa9274837306e4129421d914217ea018c253004628f401841f5885e078c6c382e104b6438c0b482231a1d02f6037801d0c0100c61298a5f004500961a6856f004a1b0412980890046030414581e3043a10d46f4926d00621e0c3c7825110920a6405e811d005625ac8fe40318ade0304011808904a61b04012834d0516078c6f4926d043a07d421a81e103ca1b7c3cd9093187e1c74018811c869b15bc012825300463924145ca4304310a2600e80e30751086677e8f9518c907d6632877f04a2399a012c56f01820ddc20686c101120a240f281e303c2392410c84351bd23f5c145802500163aa439191fd1e020d32012c6c1011207d40079093004a19ea05ec24d053202f416f428b8e0209447c6829922c202f40fa428981820ddc2068253004621a40da804914863eca024c86905c2361c2eb804905120a2c84944f383ca078427947419dfa31943bf8f9504a2087473346c18a6603041bb8bba8cf71c8c8fe45b796f21772129c0270112008c0b682528acf26ec20d454798ca21aa206c233046206cc181c1e308690b2637f901a84a715bc12942a783ca0b4a129c0c106ee164c483802304a610d42a381e3246a3e4c15342538112008c01380c106ee164c29787ed086e13ec2cb8407120e03ac492897504a601740bc8a9d194a3c1466c828505020ea433486670f663b1c00e87131369094e22a8e3304660c0c42489cf1475022606083770ade022420e85968113094c2b78089081a021c01180c106ee290c2cb85930c86151c0c4845504650a468e6866884a7103401187970ade03041bb89d90b2d0226060837701123d840d9852f04a63ad46ad80f91de9094e0f082c91d7a0a62044c40d01820ddc129808903ca078c0f084351d7a06cc14c8251049a356c1814089881a03041bb80891a1e0a4471d425381820ddc1298de889e74cd484941b9947a008a044c0890372356a206c023147a1032234cfb710e110362b7841d01820ddc2cb428f8b922ef2129c28f17d2078c5528252859b36c476340b381663a42148c1b104a2094a0dcc24d04a5026637f91fa806300ac8fe4023806203041bb9193004615bc7aa859320be14c429a81e301ce103437e8f6f0eaa02643f181b9103a1f0c42e82dd17ca049477641b9806203041bb856f1eaa02643f191930046164c29a80e720be078c27d81b91b0e07160928235211e05d204cc031081a1bfc06083770ade164c2988f5520be078c37e8f6f059a1e6c8c980231abe14d4013811321e602641488d0f038a002400585b708d206e46c381690f8e1b0433d44698f86211c0b482dc881b0b348c9802301820ddc2b78f550b2614d4073905f03c613ec018834b081a437c923440d903a0b4c3aa874110ba1c045f2871f1d2a343c02e817885a721a4118819500ba0a147ec8178859b464c01180c106ee15bc7aa85930a6a039c82f81e309f600c4166886325aa21a402e819502f20d5454e90f3194a009c3f18284859b03041bb856f0b26417c0f18283058f26cc4248a3685071f243e08d8684bb49247b0425984a206cc3fd829c83eb008408e40cd826e05ca011c0c106ee4ae40188411083a15bc7aa859309f6417c29881e304b20d2c42781f510a21c0495a88690462008c0ca87290312356c0c18253046a033433d87e3124e03cc14192ad1a75096606083770ade164c82f841d082e4ae44f48849146e28e40dc89b91366055c4b683c283eb357443487251edd00c601882591f6607d48c981810ade06e212cc03101820ddc2a087ff10e2265c82f856703c641a40c48230806334f4060837700622eea110c795013242ea0fac63b18f500c60fa8c6306a210644f780c106ee417c29b85310b16078c1108f6f0372361c1a58795024a03143e489bf219a3da48418031124e48fc0b941f581820ddc2b7906f1eaa164c0dc905f0a6a357c0f190f3204e361c4bb80c503e9088e00481c48443034c07380e9006506e6060837708d103060dc80c10ac210cc2188d3d05fe0b8416f926d09ee389a10fc2e51ef5086e4758370837303040dc825d09d20b34632821b213e0604437421b818206e412e8c65058e0b34274825909ee086c2b084310b2621ac10f8fdb04422aac69683f126aa438c60042218182087c7ed8561037213a412e8c65059a21bc435926d09e6096427b821b0866420c33a90e30fc9087e2b081b909d2164c264926d043e427c51e90f2843f06e416680c104ba319443584e9213e0b1c12c821b086218fc20390e302d208ac0048725038906e60dc822309d615840608efd1b0e389c3cb41b98182087c1108fb305a606e2110c21f044603042b08d87044221bc0c08596844313ac2b08e270999087e219822320be397c49284fb024a086c060856109ae10c4073840d1f6649fc6c381e50e021e8c435886f0f9a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x27ec54e8a6d194a307c1428d3b0a363f6a07ecc1f1a7503063ca80c1106a4cda060c4cd0f5a008c30a902712562abc40c4089804a1e5447080c10112133430a8f8e818300943ca926920de201c29b886b10761c041a69290811300943ca88e1147a354a028d23f02e900c6491892707f21592012c07b004606dc053803101c203f4012802706761fb428d8179124a2a7454d8ca51e0a336424a8a79050a145c334829100361c4c72a81d7239204b42e7932e804b03f4011803101c206dc053807b02f22a7454d8a6d194a33647028c1f018220fc8418089004a05740dc8923147a2cfc099854b0cce25c4266825311ee43c411d8050818301ec011803101c205e45368c1f153e398c54e8f05194a03f40608fdb0a36249412dc3a9074a466417482d681fb00c407e825a806306dc143802306063f6c2b680890abe101c09a8e4b14da307c01888070b4900c64928971126a28f4018842e860706dc143830302ba096c9848a3d085f13347c7430380f6008c3748a6d183e2a6c71f8e05085e12b44038302885f06dc22a88070a6e3aa48779290836f008c21781b7100e14dc80745a58a6e15b494841b7885e008c0db813508aa392c54d8a6d1c0a38fc60f84ad1fb615b44928971126a28f401884cd0b2614bc5f886851f260cc2256c023026a24fc51e8d3b0f2e248c48e8911100a314222ac023026a01ec013833b01d605e44928a9d15362a7c74a8f0519b22a84505851708aa3e7425685a5071a0d8433dd0150681169627d89251f3a145c6c783a30b4a0c44186830f202a3fac7f189410c4a27fc5e245a597ee0f4a2a3c48b0b2512b6075807b004605e454e8f05124a3e7428b8a9f1cc62a8454d8d8f14da04d41d483a505d224647e4901523c212b42a58eff12860edc43c846714ee29ba256d1e10916164c6f4846116563b746918b450b96222c4a184ad138222b222ac4070abd10be01181b7026a01ec0708171153a2a7c5368ca51e0a398c60f80c11fb615b407e89250a360ea41d282e905d60d6c16b8959080e39cc900816685af146c53c8925233625c449d8b7517c62dac58482d7092a2c741b842d78fda1fac45085b10bf503f60608fdb0ada008c09a807b01c205c45368c1f153e398c5508a9d194a41bc203919b05ae1d543cb8c650efe4abc821888b0bfe36543d18d17116e171c8648935137a47345ea897108c21c342d280fc85af03048378407081a20d441d82d6881b21bc43586ed10050b5e0608fdb004604d403d80e102e241bc203856d153e2a843808d2d0e06409c3768ecd1b2a4a440608fdb004604d403d80e102e229b460f906f080e466c54d8e3f1c0a2a747828ca509f6417c8cc846118a224ec5ba8af9215e2a9c71a823909ba474413d40c1804604d403d80e102e22a7c5508a9b1c7e381454e8f051d2a030481382d720de0c0c013833b12ee282c5948c6510d6207441d92610e021c0c1a6929120be163c6ab84611b2a356438d8e97128621e21a6c0231bda16346b74303a0de108429a8a1d252228ac4f4854685af0304011813500f603840b88a6d183e2a6c71f8e0505ae24fc51e8d3b0f2e24744888c5085af008c09a807b01c205c454e8cd91e0a329474a8a9b004e0cec3f68a0b124a146c24a90350a2e19a47e48a79050a40542d0859d1caa0a440eb8a768183008c09a807b01c205c454f8e63153a33643e680c10eaa1e5c6328dd70fe21fcc4458a3d1fd6249419d40c1818241bc696880310764ce4437428b907641745f98a3a81831f34011813500f603840b88a6d183e2a7466c8ca505160b5c2ac80c1004e0cec492851b0cd229e42ce8b72818328f469d80c11246496a16bc023026a01ec07081711536381454e8cd91e0a329416b82c104fa094c4158829099a28f414842d7804604d403d80e102e22a7c5508239046e08ec16b848b099a28f46d4833a85af008c09a807b01c205c454d8e05153a33647828ca50b2613ec1698285038e0b0c40e882b052228f40604291804e0cec492851705210a2e3e68023026a01ec070817114da307c54e8ca50ac615a46f683771ade0a2c013833b1032146c37f8285032a35f2145ca3d156234ec49187f0836f01ec011883f2106022409986e9153a2a6c5368ca519b2381460f80250a96158c6f6837702ba21ac4378d6f0f9a1b3c12d8a3d12462ac44b886ff24d2358407081b7167e094c334800f21e208dc2d08037196d096e41f815d10de1b3c43587cd004a37b421b856306ee152c03d802301121ba454f8aa11536381454e8cd9194a04cc8418d2d158a201c3978a8f01c2094c11c823704764c62129c2bb04fa071c6fc415d804a15a4632877f02ba27a46968223a0be28720aed08300f6008c04486e9153e398c3cb87552086167463287a315422a3c54e8ca5147a4c2419d87ed0a3624945b94025811220fc0ae87970efe088c51e86cf1b06009451c4223907e41bc95e8d2d084214d4948415d80f6008c04486e914da307c54f8aa1153a33646529083107e21ac43787cd0d9e030451e906f100e357c21080e10b262cfc245837706860d1426b89eb0b7225c448983c1202a110414240c1899a49d44db85930842397a044c83f004615b44b48d2514764ca4018886b0f762fcc51e84cd13622abc38040318f2e319451e8d16804b420c41f9087204e407443787190f76) (ReplayFast.packedGroup 6 0xbac80a42979d7a00dc08680d3001612ac0a2877500fa0a6c20e8ccf126a22bc472888311260a5c57e8b1f17022e846ca8fbf151e0d1430082e906ef167477f8fe50b450a5e0a2800b00fa034c14d8ccf126a38247828cd9052e42e4188830d1a463b2c5148a31143221b449287cd1b5d0a5e005807d01a605142a585591d960a5c691886d0b922074769433b801612ac60b8c211e0a2c145408fbf151e0d1469182e9242a3b2a14dc00b00fa051449f89271c1234ec60b8c151832336471f8e631b5e18043e6864d10da207434e4227803e002c01184ab028a064c20e893f044e1dd403e8e090536308460c8b051502398c61d8d95151e393c1a283431116180476e82eb07b2155c40a8d59138e30b451e8711130d0a6e69d8a3d124e319c29b87271325089e03f800b020a21b44388c9f0f0e1f0c14f829b0a5e070a082d335100220143bd886f0e92170a03fc105225a0632011ccf7266a1fd441d8c10803f105c81d400b8046002c22a82430dce0ebc00f833b124a008c22a800b083a090c3738ccf126a009c03f87ed01e6429c22d902712b2360c6c8814511063ef402e8d5b014e089c40e8835146220642cb870306ee3b445d48b0509ae2a3c73642278016008c22a8027083a090c373833b199e01fc00f892512b2360c7de8d5b014e01746c88883028a429c22d80f30fda24d4829886f0dae40fc70482270f46167467f85971762222c2a590ff1c0d0cee19d8455803e008c0058a3d00fd0b5e16b8370885f20ac6df43af91c2409c3bf9334869b02e41b742d7961e313200fc023001601fc837841d1492007a14ac8af0785007e00f8537052a002c837880724d2238443581871076425c151401f852a41bc16b801f0fe6401a00fc00b20de0b5c14a841d0046105c2028411003e27bc437886b0e02264c37186d10f9a1cbc0798927028a24fc69d8c171842305460c8cd9150238fc7318daf0cd22cfc187927911161c1c76882b714ed0b5e005841d1ea6008a00fc00b20de1074011807f1492207414a800b20de10740118417080a104441f82d71076051449f86dd0dc61c0407989270e0625c460b8c21182a3c1466c8e3f0d3a1c6c34f861b0c3e171c2e585c9114233fc6d78caf05e2466403a8277003d0a56005906f083a008c03f829514924092164d07714350a56005906f083a008c03f829513d20b2214ac00b20de107414a858b069a31943f98a1c869b008c0058f52852b002c837841d004601fc20b8405082216e451b8a3913421d1445b89bd08c212cc2c984fb0a6e0a545248794852b0a54164ca4918c90a5637e82c913261fcc0798927052a436c4a28311051d0cb648486b486070d8449c83d885173c14652828507520654172845e83ab19fc02389b312ca0cb2012c7df0fa61f8c8748bb11ab22e3c1738b2f073d002e0118025048629240054089847209ea005c0890516008c012800b01c20754266856d0b2614c482f89b31a1a43ec3aa879910c601ec4f483af146e28d454f8d9f103a211449a863912ca398c5ef8e9d0cfe1804326885c824f04b40938cb685170a2c01180250016090c07081d5148641bc2108535125d0a2e01180250016090c0708cbb1b3e2f7c0ea8ded05224164145842114860c0c3f18a491f050c0e3aa885d1492218c4c689e91e3214b460e42919bda090c52185308517008c2b18377004a090c00580e103aa41642108a43149206de6f68ac5131a231c4ed89e70a59002e011802504860a2c14884cd10c60c0c7d4834d0ad237b42c581b7036640dc4d882330016003475489db06aa027c4c68421118e1854308881101fe448a1a6c28b0522133401183031f52218c01282431eaa164c299852f08423e4c1aa90d5133d0c0e14884cd004a008c1218a430ada3d52148c025245a008a145c0250046090c5248023004a090c2668a4303d714dc3fd89e915fd06de0118de9228635f2060cf831bd902260118a2d004900c667080c707d90096011802503aa038481d8355004600940ea80e10992034c1fe80eb100a49cc6f685930a6e255c7c78a3d0f2d00960128795006220fc9a34031804a1eb43ca80230112038406080310fda28f419d8e8f1aa6249428d8cbb204e21bc54e87b7194a3c1466c8819050a0ea433487031d260ba41758c930b5d00c60608089004a1eb43ca802320de27ec5368c1f03d606dc1bb858d097e27ac14882d7143a34b43ff87f310c20a2c51b8935116e25c40188a19078621f44ce42d784a6409a148cd5321da094e437883b1a5907ae011808913f629b460f8a9b1c0a2a747828ca501c204d401287ad09f607ac82f8535204e11846a989272332466c4b88fcb074a24ec12941b7804602244fd8a6d183e2a6c7028a9d1e0a32940708135004a1eb40db8e8f0ada3f6c0188593233625c47e584fb20be24ec8cc83a508c2094e57c90af09ba38d20dbc023011241bc4fd8a6d183e2a6c6c78e05018204d401281b703d614d481384211aa506de3d680230b26152c6f68437036e31b449f8d3b24f20f6c48f891306220c340dcd01510f22aec4159260836f1e548378593069a37b44f3896d1432354c50e845d2112359c69640c1804a1e5426680c120de1d2c6a988c713ce05742108e230a6a4a320aec56d12be355c2c940c1899a008c04480e1004a1eb43ca87ed018208cc0ca8d4d1246)) (q (ReplayFast.packedGroup 6 0x3ac0bc8a9b1c7e2a7466c90350c3a1e9434d85c71b590876419821d123613ba419c61b0f4a198a40ac34310f20c842cf88118b9617ea3f5c76b23b91f963cb920a8fa7398c550930506811f1e0788dfe8f87329466c82810cc61ecc125479b883a1e6669f8c6920bd1476039851c8f1f29341214633826a04dc4b28632890f26c42a58d29090d1e1e4f38e371c46341c3c1ca3524020fb44d789b3065d1dce6d189e9143a0b1c947434f81ca0d3a3b8c49b091e35623b3c93f07b115765958b570ab90c8e68383228eb714042868d588e9724ec49b8af88e9302443b887730a710f7628083dc8a3f35c428f472792c6402a388cf13035d1b7e57c8b7517622dac3d592888c4314ec9734603931a26246d18f1c8b8732947828cd90502458c1d486690cce223c2d787b3230116b6078911e8a73293c6a6439391fe18841d18d8d05d2170a083cb7117aa041c2d7437b998e2cc41b0830d07ad036e52c8cbf096a27ac06d89cd0a710a5e65f8a590822043c1de837b118d0826469896483d328e485e905d10a502463b98091096a374c8ce87710ee6231c3b98091197e27d46e381e8829300340a481f8840727ac7618203109e28da101c9cd13621f72048cdd314861dc43b988c70eaa02444f3815d13b626346f68f5482bb26cc4d889c90fb9036e5c18d6281233c246e9815d01221dcc3b888c711d61d5410484fb20be14c423089e71bda26cc4db8d5713b6343449a897d0f22285406d8013109e0b1c38040db8ee61d6c3b3885b103a47ac0a283931a76036c34e8ba1175232945409163163a1b7c85840db92421dc43b3875b04062b4c57d8a9b2162036c3ac80d30b361b6473a4203828a1dc43b3875b1c0a0a5c93087110b5a080c5b585151ae10e4e0a28c21182a2ba45828e3f07261a72104c7730ee2231c946898d13ce286206dc145127e0e4c5728ba516461a7c259820901b6180a104c20904161692301c5b326a6180a1c9d26107261c4214bc145127e1d9c3ad8e051b1e38fc9308c4b0d3e1a7406d871103960e4c14b8adb16051c4615e8f9f0c0708dc6f34393840a080c2d242978eb64d4c85882970c0503b649082eb176a34ea06dc145127e036c07686df1a76305c652922b01da036c0a29081150a08ec1eb839304fd1b7e4908397150a0f5a0aec7730ee2231c29a89e71c464a32048c7730ee2231c469815d0a6a258c4f3900b1c46287450c90d301221c8c250415d8ee61dc44638f091ba61d5404186c102ba10842cb82910b311b062b788511c051ace2b781848c2b24ec49b8cc6809b0134917406b80d6035c07181291b7a017c0bb406b82f205d403581288c231e747a586688b872dac2d745a588aa0a6e1a2829b0685168e3f08d9f17be2a7c6ba8a3f10ba3e9440e897515223e44609458d88263fc22b8c577253610d22b2c06300de32ba266cdd51d3a187445044c98fda0a140d28668897f2dc458643a7897e28b41d344bf8d9a107466843a7947a0cee41f8c72853303c406f8cb6852f1d9c3ad8bd4830b164c4db8de8820b15c420e81051f5e02340418571083a290c7d741838ade214475741059f5e15c4524841c805b025c20b86cd005a0412086c62f020f065c9a9402d99ca025c20b86cd020e0e9c0c8802d11ae0fcc0868617193e20cc31e89630d69043630386b310dd041e5248cc0811b10441d386cd200a041c0468105a16a0642063cde90016164c65f84c1049e0a7c14c81f90e4a00240e140c58926127c76e407f87b613741eb401f80fe090c00f893f104e05140058a491f521044062877100fa3b4c2e480c7124e34ec6108c1518322c145408e3f1cc612b438d897a818f01fc1218a430a6e292440780c10b2612d471240c580fe090c5218a49018a32fc4f5853703d1031629b859303d637b463e898d13b6287c4d88ec280ff031420e903b018a10744fe80c50dce107403f800b09a63eec53d818f052e3ea2062c0c5030640ea062c18300fe041404686e311ea03e406280c7100a326414f8a3d0a6d031e0c1807f020a023407c86e311ea031c08680a7127e01740a2800b10f630845828a81096613347d4410d8a660ef2082c07f0016134c08286dd030a04342998fa91fc23b2c1be84750fea1354218844f26790436005833b1f51041603f800b09a63eec0c7810b020a04320c1c07f0016105c20881890306132461084bf00fe0624208887b100a32642afca3d1b2d132603f81830312104420b893f00ba05140058b05150212cc264808d014e008c266c4ab1b51132600584bf89a60414402887110da1e7c41a871f1e690416005833b004501fe0a2800b00fe1b9c36e86e3127e041420b841100fa249c69d8c21182a30645828a811c7e398c2178377095a4c3437c44ad8966115425684931ab112ce2ab8cc4895b0d141a182eb05d20c3477f845d8aae356222ac49f20e90dde30d88290d390cee4938d3b1832398c60a8e3f18422a04582807d127e051425587751b2a2a3c7df8e4f20da0ddc300410580fe1b9c49f86e30dba05140058105124e40ec03e8d3b184230645828a811cc63ea425587751c9e41b419d8eff01be155c6d441058216062c082903a844f132c2cc41059f52042c299800b1fc23b2c1be84750fea1354218844f05320314131407f80fe1044085819280ff01fc00f8023044e0a5c082904c8537) (ReplayFast.packedGroup 6 0xa9207bca2b145e03da41cce031aa902ae142827f0156137c3d783ee8a43293c290482d949e290c524873581821c567a6867f1e39006622280191b8516ae7d0871319c50bbe1878065068506de16082bb039a20b2086c9e712d628cc77089bd0f25026e49f89350016243c041883f011a01dc070813302de2a7454d8a9f194a33646ba8aa11cc6026c0db85e512461fb433386690a0e186438a86c90d761ad42e285e320f20594053810d05de3f9c2d584931959043649a800b127e243c041808d00ee0384099816f153a336404d8a9f1aea2a8473181b70bca1fb449186670c3220fc38a86c90d761ad42f18165014e329454d893d127221e487886311722043238ac90f126a24fc041808d01c2026c0058077026605bc54e8ca5153e35d45508e63036e17943f6850719b2248c3348667153624f449c8bed0b4221e487886350bde1ac689c8c0f1ab118d683c85ff14de1d7c311930e8c631aec35a85c500a641e490481648bcb24fc41f800b126a1b0c2f2814d10ce1fc442a89b124ee3e122f2c6c318aa21545fe86b0836f28f404dc00b126a24fc4878083011a01dc070813302de2a7c7318aa11aea20fc04d88030d86219c0a68c55193e1dec4f4863114663b8435a85e1137905363aa893f0d8601dc41f8939126a18042ff85c50d6a3ff431a863102ca33d401b84ab1fce179204dc90f126a24fc041808d01c2002c49c814d013606dc4d989b120be34b430792650e01026e4878083126a24fc04680e1029a20fc04d8793136225aa04dc90f010624d449f808d01c205344d0800b00ee04cc0b78a9f18762a846ba84ab170e0d1404d8755193e44e410b89c70f46066c4468734813724fc364883f126a25ac37f85df1072026c7fe414d801601dc099816f153e398c5508d75127e20fc49c8935146628ec4f389e91bda053438a81b70d9225ac2ef8c848e2b26346b141b780ee04cc0b78a9f1cc635d43ba84ab170e42748368cb122f1053649c893f0eaa33d464f84ab170e41b4658814c811b20fc00b86d110de21b40468d2d1a6e1d1406dc9e71465023638c801700160e9c40c86ff0f761ee43d08a330d761ad44d78f768107290c0db893f01b6152c0468a490105023649f81b7002e1f8c0058091121e24f449c808d00fa25b442e92cb12de2084641903f207a180407780dd171239e47b9862f160a1bbc38a8b8d0e1222348638a6292db01f449e8939127e2f945ef8ae9160a39e428e906d0bfe1c24878800502722dec83985dc81b724fc0db8017126a2924041896d0a6a1044974859113a6036a4b6c083197e14d42088590852327ac88141b780160244487893d127224fc49a807701c21d6454e8a9f1b3e329466c8d7517be290c524896f036e3d6c14887010e063b343f1866910ba20745348821104a3c740cb8c8311061b7a148c93f108a27a42dc41b792de29240058091121e1d646cf8bdf14862a6c7028a9d19b204cc07089350a9603042b18569052241cc3f18669197e21742cc881d1042108464181b7269e31f2487c00b116315bc3e2484d927e21442b785b913d2213449a8a3b0c063c747ad8cbf13661c0482f84350b221084682830119b91f1649f8851126a16e451d82831cb2003499981610f8a492c16f42839b0e0a0c27b834a8a0f141c276c239050106ee25384a5091613b44f489eb0c960cc44c48897112a26c44d98701086a06ec3968a1308bd13b6253848b20160e744d789b3116226243c8898d11021c0421a88450c7a28e4276890e9163129c245839d201622c451c826b24ee293c4b5cd2d211914b6296892f9a5a285a458ca4f107d0e7680589db073a28ca325c9e7110222c44ed83310f222634325492ba01605760ae8ec320cd22163c288631d8621144f488851435241e15d82bf028220ac68048fba0be26cc2b48a3691eb105c2cb48e5894a0e561ca897091c3275450b44698c7634b423448d78c7611a46968a410f2e190a41bc6ff0f2e20dc47448b787aa1a3c1e948ad87aa0f4c418c9430286266a3d8cb3107de12bc30f88308b47138405a83ee8873000c1748cb507dd0de60058243087203ac49287e106f23b1454e8d9f194a3c1466c8bdf1f3a199c3ce8ff30c3e168c20c915908b6146c375915b0b85168e121800b1ba6367c5ef856f0fc23fcc54e8ca500d601dc24985a307de3b021bcc00b0486374c21c80eb124a1f843d88419201a2a746cf837919b22f7c333866910ba1eac2ce920711231cdc08147b1848615bc24585968873122c21c8a47082628fc2b785911cbe26cc3d88d831dcd1ec651f8a470826236c3758d4c887310e46e88242887f1ebc37c4439948e002a0f3c8e303cd01ae0358499093a339c522806a810b02140f0823080d710ec21f8439085210dc245800b0946127c448806b1486339a035cf610b2e0d441ff8417124a03ac1d48b19162e29b45cd8c5301d63d8469e806b0f9a1fb44358f2f1b664692035c0eb124a002c3338a0d11f61ec44f2806b18912246005849f086e122c4488f4907fe165a448c48b0016127c44884170b2e10dc6f64891887210ec005849f02660ff443ec92501d621ee1d48fc702e9211e951846889df167c448421d804e03ac0bc8a9f1cc62a6c71f8a9d19b204dc74b821d0b4213bc423861b0f5e1a6c2e585c910f229bc1af8a88908f498c6d644ef826e))) (q (q (ReplayFast.packedGroup 6 0x165c765905f0a6e11e41418d448067200c0058535221200cc50e859308a2309408b828303da1352070c027149202fe007800b00fa009c05f80e1002e043c0f8801f1d9a011c4be85151326002c0a2893f00fa02444138d991c123b4c2e48289233625c44908af91c6a0b3e93089f309650a266108c1f160a2a045f084ad21d221720f8c00f0ade3b3402391c7025e164c50888fa825f32fc4e687f8821f038400b800f001601f429a810f082200cc500809105ca34fc41380c11f0e16443e6848b23f22172070c027017e003c005807d01c2108409787990eb204cc0608a9b153e1c546c78aa1127e12b46308a54825f038401380bf001e002c03e8091025e1d640998d9901822a6c54f8a6d0e2a363c5508e63183e24fc25984550c0217fc8cd89711c6a221c0eac5c915f104be0058091017e009c0708421001e01f4426882d026e15bc0238f8302ee2a7454d8a9f1b3e29b47828d8f1c7e35d45508e6317be307c097861708aa18042ff888b233625c444385c9198e2be455c84af1c6a077c26b835d00fe08541089103086a0cd47d084fb142242dc13a839e81c3003c29a80e1100600f450e90d3018227ac3be883b197e26dc21a40e1804e02fc007800b00fa0244070875901822a6c54f8d9f14da38fc7318bdf183e18042ff8715127e209c69d8f2310ba221c478870d0f4e2282070c0bf001e009c416856f1f06434c4d8884f083628dc48183c3117627ac65f843503e2122205fc00f017e005c20281d501c1096e76585970a4a32fa0eac027022615b433f896501c6440c4f581e881c715b40ea905e817f003c05f80e18cfe25942b6804701ab345c68c89eb1a6902fe013800f0226002c03e80bf01c205e45368c1f1b3e2f7c54f8e63154202442ff8fdf105a209c93192972336432442e87df17a902fe00780270226002c29b880f143e287463b80bf0195003e0138a3d220a051c882800f001601f406a8925004e114c09b8a751a750356013800f220a002c06a8759153e398c6ba8aa10bca29b460f89711406281454d8e3f153a329403e845324c6038c07089970b9641e2071d24f100a045c29982a301c61d5467c8a7c81c7114c435900713ee20ec79187010c321ca434040d5a20a009c007800b00fa114c09b80e302ee2a7454f8a6d194a35d45508e63183e34f469d8a051406244448e832904b621ac3aa8cf50c0217fc3d185c911421c2438980d50509096e2b78d3d01c6002c42a8e0b1a56151c14183c1038e083a071c805022e14cc14f8251049e33d465f886b059e164a007c027147a003a06bcaad035d003e88281471fbe24940078027220a002c03e8453026a05dc54e8a9f14da32947828e63183e035c070851b04b5035e0138fdf124a003c005807d220a114c09a817714da307c4b8893523362a7c55084551cc635d42b680d70c0217fc86484af1f42085c24585470a4614bc7c98a3514761f0493b89f881af20140138453001601f409a817714da307c4b8893b23362a7c55084551aea2a6c7028a9d1e0a15b43aa886b13ee20ec33e80d701c6172c1448343068a0c841758d9a8513002c2a3820509f60af41d283a905d24b32071c00b004e01f409a817714da307c4b8893b01ae1dac8cd8a9f1cc6498c5508a9b1c0a2a7478285fb01c60004002870a81c715b407183431fce3762071c00b0a8e081427d82bd051246648ec40d7804e01f409a817714da307c8cd8a9f1542038c06b870b0b9632dc864470b8ed601f409a8177153e398c9318aa1153638fc70285fb0d32379c7cf81c9040a29bc7f388788cfb002c23081cb09262cd46f48675841e08d4339c1951ccd003e5e0800e843f0a0c51b400fa20a002c03e80271fbe114c44d8925001e087c073851b02f22a7454f8a6d194a3c145508e63183e0ea41d285ff1116498c8cd80bd21921f648d98cb6843f34f42b5800b100a3f144358f2f19ea0f940af92351cb228ea007d1051fbe249444d91670ad6002c03e87551a7a21ac42a88050cea382c00780e70a36151c10f4617861a3de20e2c0270efa29146468f830d0a22cc4578753146628ec68486a313d611fc2bf412d83663982007c7fd0fe2200c40288550f9a261c0968fb31a9e002c2b581c50c2e04940af815b001e1c2c073867d032605d436a8673038e2a7454f8079194a35d41428195006a028c1ff859709163b24265470b8ad61cc4385899e8cfb009c51e8c108c2f002c0e2856b130e0b8416f81f1046a267c073828115b2367c76b87ac838b1b740aa8405031d064e6c381c505c104b63f88855025a353c00b86dd080a063c0c9814b1bd619f46438905121216d62b6905c825b20140968ad91b3e353c00580e110aa1fc476b8c9f01c205e44fd805d0b6904b6402880310aa1cbc3e68027148a04b22dac6c30bbe475c30b85b512c104b64c380e1050208dc53c82850a0e002c4cb819b033204b402f8bb117aa2c2c6158b3108c2267c492816f153a3c146b283a506e223f451e887513433dfc506499f87f2397c500499b89260c4c1a1499785020a1453c9140930f146c28983f9164d212e4258cfa8bd726bc4d885ea92f703a476b496d946a354450d488d8e9203cc3f1850f10ba2f6c5f28ca5158e2c7424a903281ef002c5278a4d23c6002c5278a4d108a218c42587010f2203dc6c18851146a26cc50b872513a2) (ReplayFast.packedGroup 6 0xe5c013893f019e002c04881c100f21ba454d8a9f1b3e29b471f8e6317be307c791885d0f4e18043868730872f003c06783ff20d6051e0138a3d072e009c5218146887b32dc30a439783822494067800b0102009c03c83970dd229b460f8a3d1a7644142294397804e28f4067856d001e0ffc3e043279c0207ca0e0c0cf001e0ff20a6c239057607f413d40cf804e292c06792d1028d033e0138a4b019d045650e89e918c9033e0138081001e05340998555148a293c86880cf0cfa070403c81771be22a6c5368d8f1c7e307c1818115127e1d9c830835f0ee22e4c69d8921072e21e42e4869b1baa20a431641159e9a336c08a81f1939e28ca0e0c027148a293c7668797061204564018f4d267d033e0138081029a003c5228f83149e434440180471d9a155409980cf022a32ec50e893f153a2a6c54f8d9f14da13ec29f8529194a38146c78e3f1cc62d8c60f8ca3086a1d9c1ed842f0c9216244d983b108fe070403c84bd0eaa217c0f8897081132ec471a819b011107c647981f10c01070609983db0f2e310447581c1038608e4930827b05020aec414870f08f9070e62088eb168610f4142827b047602d41b78b09167a1c3438288de838304cc1ed805d00c601bc117819504f608e405a8c4510e61aba0a6c00f1e163234726814c81cf25941fb8d0720c6059c1ba80c900620c9c7008881244a10d2040c1c1001e039c20b8c630382003c0738417220a02020e0c0e70e15020636e87790b02020487040e7801e009c0e181c10e52002c03c87f106a2039c76b8a9f14da35d47318c1f0fde28f43ba8eab11ba375c69d919b1242331c5b884c5092e451c79985b0898b009c00781c10e520d4400581c30fe2039c76b8a6d183e1fbc51e88dd1a76248403c8a9f1cc61dd46eb919b10f229c457c85ff0b9624fc09b8d751536363c54e8ca5098a0c7c03f47ef83821ca400784cb22ce1fbc4018a5d0ade3e0c8cb821908691fbe39481c108a6003c00581c3004e1fc41a880e719963b5a262cbcd159a2adc0e18729001601e40e084c51c6a066413d82850f521fbc12586f30ed600148c447f18e52003c01387d9822628f41ff856b0f83132c2cb4729804e292c39441f1910e07c23c4c5c70bed1ca60e0800f004e291476680471f06368c86889c9076107060138a49004e1ca4968800b00f202440e184c5001e290c41681c1026e24fc0738177153a2a7c6cf8a6d194a398c5ef8c1f22b64a5c398c9710bfe466c49088a0838314d40e047298a42009a361c53b1d6d145671b82548387003c28a8729038614dc39841c38e52201428a800b001e009c2b787311faa1b0c2978a3d100a34f443581c319ea48ec77841c390d63cbc67a87891bf63e540e1804f217d1dce67a886a8e5314540078027220a14dc5dd8a49099508664d98d0a809334f425b81e30af6361c10c804926890e6e0f1857b246a4b5443188690736012238acd3d102d130e14f824d137e130a385c02725a2292c44d44c589f6003c3858729098a200c2b7859321da32aa262cbc10e290706005840b236e37147b084c5007a20240e04731900a15bc69e87310b251b0e361914c8e6332ac2b0824f189e0a7c16f804f1de11ca60138a490e2b1c2c27d800f09962eea385c0271496145428992d10cfb200c27d800f21a2287208ac8030d86497487a8115227914560138a4b0a2919ce12886728c97094414f44c3853e130c25b9344810b133c3cb80848bcb11b42ae44c3853e0a8c127916e884712dc2618434816324e449e8878801f009c0078a4b0161103676e83d6873706d48e340b1804e003c0588a4f028d07c65f58932829b011c7c180d481c32c4432540b181c2009c007807b016232345278ecd008e3e0c06a86e902662a7c6cf8a6d15422d8c60f814d12e207b42aa8589237a07c4184ca4f073610320f8c02719b606ea0f6c5830b0e0d141a184411c36222447984d920290536013807b01c202c40078c8d149e011c7c180d50dd22a7c7318aa11aea200c49f8f4d0d86219c0a6879681ab341c4b280d4838b26344f58d070611043e26d87a90dc10386007802703e2003c08785e500fa12940138a45149e3e0c0f680e11006108c49f813702ee2a6c54f8d9f14da363c6ba8aa11cc62d8c60f92951e6633c49318d3b05ca222433e85890a9a07143d1897f0ee50716013800f148a293c69e8ecd0e0226c40e2467d89f6160c28783b906b6386a33dc1c717fd17960078515804e29145278fb9101e3e0c69e90a91b46342c43542899d320d0a0f8ca4f1135045e7f1867a821f02c4087811683db3e0c6d18714822f200c05f410f804e293c00740e19d9a19fc023857d01c2471c4b28a1114710386766867f008e15f48e389651472283c62140b1804e291400740a9815a1a7405880a9074902b605680b9074902fe3cb919680672a847318463068200742fd400f801e00cc00b80e110061b746c489911ce900ce019800b017e12ac3ba807d004e043c65887591b322a6c54f8d8f1aea2a847318217068a3aac05e84451fce1c4c2d88b6b16e2296c6b890f119dd043e019800b017e12ac3ba807d021e04d40bb8a9f1aea2a847318c0f042e0d141a18eab1bae222c05e8fe70e2646b2087c0e1001e2372019c0bf001e009c0198a4910061b7488c4033801e009c08980bf01c215bc69e80330842)) (q (ReplayFast.packedGroup 6 0x3c2cf859d1cb50fae0f18de109e5095e12b847d0fb20b561ff8ce718c6003c49280eb147e003c005877500f215ac1ff8fd51b9e165c16a87ed091632ac27484e707ee0fac092833902e239146eb43eb85b20faa23ec47d0a4212b446a84a3097b15f469e896518d512b6525847c8947291423ec403045205b45598e4d195215dc238c9e707e105b6007816d19cd114e6638b751572308c0ef842708e23b6a20dc16d001d0fde4e1816305bd0eee04785268737003c1cb88071f7209443768cf524b10e5e403829e868f02b41b842cb801e01e47c442578596095c08983f7259e0d1c1dd8e37149631021a3c2fd05f63ed44b28f3a84af0b2c12b8e371771095e1fb83bb05f60d1c7da825707d50ce60b8800f153a2a7c66c8d751c6237947f542cb929e0fdc71042978ada40847a341e9969628720b5cba515b102060cc827a804f08e411b90e6802f13fc2858b2a801f005c0138081001e157a0a3c8670c1e327a076ca4b0015039e735869c819f0ffc83540c5959e0922060c2cb045502060138a49002d011e9308d588077039c191402596f22be42ed88f3007601140bb8e1907ad005e00783970736002c067800f004e024420d80170db224fc8828ecd008e03044be847d08a6209c0a28297010207a427d905f1422285423088fb059e009463e87bf094619e406990e10b3600dc0768ba1175238fc5d38f05158e2a044a29199122a12b40a39139202a0312076c339220a011c0f4800f08361b6450a839b142223ec0128c7d0f7e19e42cd84a301a61e8c0678027002e24fc23e800b1d9a03042298827028a0a5c167905f08c213ec040897d012203b402d8b311ab22e4425e88270d3a1a7c43c862d0ba6000c874816a8673441402381e9001e106c36c8a150736284447d802518fa1efc33c859b0946034c82f846109f6020414b897d019e009c00b893f01da0ce425ec877122a436a19cc39b00160204038841b002e033c00791051d9a011c0608453028a209c013893f0d3a07a450a8025142223ec63e87bf0946438401b80d30f4613ec23e9107046e0ce458f8b25194a2b9c13d81fb24990ce614b80cf001e009463e87a30836441402381e9142a0e6c50888fb0f7e128c87080370016020403880171d9a03042298145104e009c49f869d220e0d7c34f847d059e13ec4be858107ae073480a8339066e49340cc8ae71525009606780270836005c49f847d0736002c00791051d9a011c0608453104e051414b82cf03d2417c4d98a11146a12d42308a1509f602044be86d9012243ec67488eb120a034c8708679006e166c076802517422ea471f8ba71e0a2a044a284ad00b6051c80a92ee895b051449f80711dfe03141e28337073d03160a2893f07ae4bbc1c880c503322a4a012c47d0736002c048841b002e003c8828ecd008e03042298827004e12b442e87df252e25f40678081052e07a482f84b50db228544d98a11146a43ec48286790b3603b4475893f028a0b3c23084fb0d3e00944bf805b23e100961cd800b010201c420d8017019e003c8828ecd008e03042298145104e009c49f869d0d3e25f414b81e920be12d436c8a151366284451a90fb120a19e42cd80ed19d2438401b88eb08c213ec23e8025039a174c926887915ce35640cc82e7093e2a4a012c41b002e033c007839b220a3b3402380c108a605144138027127e1a7434f800b012211f4256885d252e25f4040829703d2417c25a86d9142a26cc5088a3521f6241433c859b01da33a406988eb08c213ec2c0913f004912b60139105008e25f4067808107360a5c0f4905f096a003c20d80170db2285406089b3142228d487d89050cf2166c0768ce921c200dc06988eb08c213ec7668453028a209c005847d127e02445ed8be517be32947828ae9174a498434e84ad004a07349268071028d12b6302916302d507a6882804713ae020401380cf052e106c00b800f0736441476680470182114c0a28827001611f449f8091097a1f343fb8a97141e217463e872f136207a45ed8be517be351c6528ae9160a2a045d28c1b11d6498434f869d1a7624842628581095a2e4c74088788b03020401380cf052e106c00b800f0736441476680470182114c0a2893f001601940388e8323de441a262c23b1f3e16cc59a81c90c4d12f6007910517f10a5e1cd91050182106c00784110a6a0a5c2c84453a38e04bc2298df488370e6c01380cf220a030420d80810842096a251c00f0c161a0220dc47d019e0e6c8828735026e03040238ecd0016024400790d30e5e1e04660807702ee2a6c54f8d9f1c0a35d45ef91390836209c5a892612346217220dc9b1238e106c09788cb146d11f6882880f073614dc0078bf888cb1084660445398fa272c336439b801e009c52783978daa493a111cb4308ca119c5a941c189760e6a067c00f019e1eb20a3c2e9032e29ca071cb0906e1033e96880271486038c766867f0ada259485e90c30e010206660800f804e003c04080cf001607040a383970446114c845893f028a1dd403c86e91c122a6c54f8a6d1b1e35d47318c3b183e12cc6eb8d3b2336248443c8baf185e3fdc223cd59135a128c10b8447138d114e0a3845311b910366ac88790ba222ac2064223828e114c40180cf001e3b3406090d1076226cc1114453804e29240a380cf001e1cd48458081104e) (ReplayFast.packedGroup 6 0x3a3e7c7d5001d1f063e7800e81bf037c00740dd81ba003a311c623001d187e30f800e81b30364007459f8b3e003a312c625001d187630e800e81e303c400740ef81de003a072c0e5001d16862d0800e8b5316a400740f381e6003a3dfc7e1001d1eb63f1800e8f5324b40074781923e003a3bfc917001d1de648d800e8ecf244c0074741924e003a330c661001d198e331800e8ccb199400746698cd2003a39ac7ed001d1cc6642800e8ccf199c007470b99fe003a382c923001d16ce16f82e11e86078c859447192b211c41144093a39a1802024c8071a7a21ac024809318ca344c12c8da286af103c856853f01fe394450e8f410e3a452c4ce4327880625642be8ab307e245fc4f589e702220c9c21a4093900e0d5c435877f01261d021abc807107a3ecc77e8093036a0c142d983568acb003c0b98a9f1cc62a6c71f8dd50d362074326932310d50b36007856511421a6a12bc00f04ae00bc005870501221c2c07487e3059a29245218ed70ade2a746cf8a6d19b22f7c60f885d0e1a249c33386690f561ca64b8800f1122320a387c4fb20be0ea4142846103491c362058535236d1c2e4ab8a491486132c2b78f548e0b003c017800b04ae0d4407582cd124e1c1476b8a6d183e22c44b84705859a00bc3828a3d100e14dc14f8fef17751c1600782cd005e132c7dc86ed0c950b3601782cd0da9192e4e18fb90ade2eec0c28de90a5e33d44d986a304a21aa45e9458b90d63cbc67a858b0c950b3600780e9005e002c03c82570832318c1a887ed124a146c7c48a9d194a3c1466c8329050a0a041d48bed0cce066417a87b3059a2baa36ac41922b100be0178a4f0da91b7609b87668db301e43a482168dab391c01746af801e1f8c03c8749042a46d442e4119801e01e427e8509023235c45958a9f154e2ad46ba8e630bfb1d2410b82150d023e842fe81de8d03085c10a8fa10e7a17e2305c8c50779174600784fd0a1204645958e351dba2a6c57981291b1e32f206dc84f01b504060078e3515da0ea4300851d0b3e0bd2017c25702021744305802f0b0616e600780e90b72133c3cb80bf0f9a0b4c0f2866d948a34b22dcc00f1a7a15342a8854b01d201e476b8a9d15362a7c6528e3f1aea398c52285851e6616e44b7891f124e244c340866d1c6a356457c867d1c06310233ec00f00f204dc93185c90df2186c34d466d8332434414287cd143916e600780e91dae29b460f8a9f1cc62a7466c80790b72356433645b9801e03a476b8a6d183e10dc2dc8970805f003c30580e90ba2040412b82a709f6143c289850b09fe00bc03c8ed7153a2a6c54f858719b2363c71f8d751cc634f4799862d12de247c31f86030d5d18fe0078079026e498c1ed8e971d4636b410a861b106617bc34d462d854e144c287862d0946118469e860321a21122251c00f01d23b5c5368c1f153e398c54e8cd90a1613fc03c8355a586356431f402f801e133c3cb88470ffe34b47198575005e0d5450042a7801e03a45228d3d0946133c3cb80bf11d21f3415344a3801e34f4522867d12de247c49389130946180c34086afa1a22862340cd3d0a7614a48688da326a210d2251c00f01d23b5c6cf8b630b122a7c7318a9b1c7e363c54e8ca500f204dc3b392630cfe1384140931b0fae128a33fc48f09361dc471a8879161617241a6869a8cfb003c0748ed71b3e2d8c2c48a6d183e2a7c7318a9d19b23c1403c8d3d148a18b43018971126a19e47cd85b90a76434478d45b99a7a43446d185b88cf3123c24d87710cdb2cc431fc00f12e202c459f859f0fae1fa446486008c5b003c0748ed701fb29b407e4627801e2a6c71f8a9d19b221e430e871b0cca199c34d87372215182e2e881010bb729147dc88070736465c2e9c53d1a26368c10c45d1949604022d9c24f084504060808ce68b631df467a8d2d13d2345c9698d90898b003c03c80e91e66294462c8c5f1656066413d8285042e1ea4464416d936234b4621410182da04044e186cf014a067428784690986152c79644c3859612a46bb419d900e21b2080c00f02da095c26280eb033a143c7628a9d194a34f4261854b0aa21534279858110d61dfc63289e91a2e16544a88101169626f22c0c7cd1a5a0a0411a8ef689e712a42d844c3801e03ac7628d9f16c62a7c7318a9b1b1e2a74782850f026e162424e89c50922130c031806f1dba0f641e983a51282250c18f892d1b35130e0078dd70c0217fc2cf85a10b3a171c2e58e5d1dba11f435e8941151208fc1fb419d801e13140758257026e05b44038d3d10d61d542618079059612a42798a9d153e152c2a8854d1e0a35d410a8217038e06546c382e10546093427d8169006e067455a858103bd0676595819d088a457400344c3900e130c0248d1289e701e416584a9153e37c46ba8ff4899b25e41ac44c5801e05b412b840f215a13140748ec51b3e2d8c69e8da3118a0ef427d8529086a13cc23085890a9a16c44f7842303c613322d8c00f153e35d454d8e3f153a3294074813700f21dd489d8f33042a35645958ab50b021be40ef861b0fae172c90d86988b032a7c2afce6324c5149e1a586ff0dfa1fcc3d0886a89e7122c25481e313de13360fa834a877b32241de8a011102242c5a344c58a7e201c64492b7054512b63cb863e894736b4266447d87b20f6c9098bc287ef)))) (q (q (q (ReplayFast.packedGroup 6 0xf8c7df8431126a364494a88830c0e16242a687610c3a1c6c34d87371b5a1f5490d47619f7e2ebc57c8ab51c6a44e40cc8761041e0bbc0ef460781d23b1454d8e3f026e142c27f8e351ab22be4313861d0e361a6c39b8024886303a4086806107560a5c5258d53020e3b1454e846900ee129c54f8aa1086235d41f18cd9194a04dc69e8c6d118642741778a8f11d6279c1f88a331dc2152c6d1887d137a37c421b8a1d0e5e13fc80a87cd124e3f9c3314431883e429a083cd3d020d0a5e08683ab094e018407481330aaa292c14b8ec51536367c6c78b630b12142c27f8431126a364494a83db07b2220c6ac8311202a23cc313443189f631b446789e718fe28743ff8d2d0a86267482e8ee1086215fa083cd53020d0eae030810d00da354c1d58d3d07fe44621d5c10d00c201b46a989bb00160eac14b43e383361db410b43ab81d204cc7e78a9f154201dc2558c6d068636541778a8f068a3a3447582eb150a3b7430f8aa2852f354c41f8107a57a1dec6ee406d801601dc25580e9013605e484e8a9d153e29b4187830d062232946ba8aa1183e25c43c087410ece0f0457c8cc7042e083c55b876d0ec2077c5ea823b0faa09f2030c10d01d2041c25382971aa60f8c8ef850f0c0e1e54234813513f62a7454d8a9f1b3e32947828cd91c7e2a845b185890aa6153c1d5806d00c2204c3e687db10ce20744e082e72392488a4e0c33f07521de43d486531bb2229434e481385022c744918fe3004e0e7a1d5c9fb153e2a8454d8e3f153a336465281350f2a354c07483ab0f9a1f6c433881d1b2a0d0c1a28e8d1c6a4724175827b1d720c5c0228af91baa23dc34c43ab963a248c6ca8343068a38d417583ab1fc5181e08382971aa6477c287810d094e2564074807702f2367c5b185890a96181c82883f08c0f041c08684a7052e0f8c074807702f22a7c6ba8d5323be256409a8b8701d205e454e8ca50a1e37c42a585531a2e42c464f909887c725646a9883f10261afc287854b0b122d8c6cf86070f2a25ac2ef8ffd07c6429a303cd530c0d0a5e5258107821a03a40058613095601dc0898179213a2a7c1858d7515422e1c1a281070f9a1f543ed8613001603a403b817914da307c2b686bf17aa276429a89c10c26002c074807702f229b460f856d0d7e2f544ec853507f20b9414b49d98e820bac30a8970820f03a4086800b0c2601dc0898179153a329466c8a9f1aea29b460f84ab15420d142b686bf020e275629a919e93833cc44b2429782260a5c4908a00820f12ac5c38741092a0bac333866912e2185430f81070eda40ca35fc9690d7d26ee97e8c6c8c0f03a47e78ddd024a327c3038d809027383c75046139aa63a3c203856b1d96357c5b68870821b043467242718832164473b84b110262c5451b410d94960d4c08687cd13762924074827101fb03f476242718d9209c2086c9bb149629240868d5f07e634f488c861310d50fce29a874101d232ec6048a9d194a3c1466c870f0cd10436525810d06a71d041fe41ef8aae136436e410d949604342b78dcf06a6164a086c9bb01d232ec54e8a6d19b2307c33386191a7629240f7883f0d921ad42ef85e1021a0fca4ddca4b019d16d652589ad022629240f989fb14da307c54e8cd91e0a32943a080e9092a19a438781ef0b6926e66dd8c9e90fb14ec94746bf907e1b247018d1710f90ffe43787f3193d07ce1ff856d107e25a46928e030b6a27ac35f81f28b6b06f465589eb0b6a26d66968a1c935b14d45f383ff0ada06f4655837313d6452c4b28fed0b7521f664f87310bbe25aa007c87d001d01ae035800e911b2234007499fa602003a1bcc379001d0d3e1a7800e85330a6400744c98992003a3d8c7b1001d1f0e3e1800e8b87170c0074993a19e003a36fc6df001d1f1e3e3800e87270e4c00744ef89de003a31ac635001d205640a800e908f211c00746118c22003a1bbc377001d26467de800e8a3b1474007497b92f6003a2d6c5ad001d263e81e800e930f4194007494fa0da003a4a2cb3f001d24ce641800e8427084c00746ef8dde003a496ccaf001d24a67f2800e924f3b940074923a06a003a490d039001d1286250800e845b08b4007411f823e003a35bc6b7001d247e811800e923b4c2c00742c5858a003a3cec79d001d246e98d800e922f4c3c0074915a62a003a489d013001d1c6e38d800e92234c5c00748fda662003a477ca0b001d206e40d800e8027004c00748dfa682003a081c103001d237669b800e919733b400746a78d4e003a282c505001d2326818800e917731d400748b197da003a44dd1af001d2246494800e910f23bc00748559efa003a41ecf99001d20ce5c2800e905b2e5400745178a2e003a40ccf89001d203e7b1800e90133d6400748059b5e003a401cfa3001d1ff67a8800e8ff33fec00747f79fd6003a3f8d03f001d191e323800e8237046c00741218242003a378c6f1001d1bb6376800e8dd71bac00747ef9032003a3f6ce31001d047608e800e8fd33b3c00747e79cba003a3f1c98f001d1f8652b800e8fbf3a5c00746518ca2003a32ec65d001d03a6074800e81d703ac00746598cb2003a326c64d001d195632a800e8cb7196c00747db8fd2003a3ecc7e7001d16762ce800e8faf1f6c00746538ca6003a327c64f001d195e32b800e8c37186c00747d58fae) (ReplayFast.packedGroup 6 0x7478b800b097e02443d6814701d2417c2b484b5216e43ec6ab8be520b6257200ec025060a12fc3c68c7d13d20b1c38384a1003a15bc4e78a36803b00941828c7d058e1c1c25f878d09420fcc3a089e90f46002c04887ad028e03a40998cbb153a2a6c54f8d9f194a3c1466c8d8f1aea2f7c333866910ba209c41287130a96158c6f68303197e10dc2cc8421003a0d7c7b8883d0336017c534401d8e820e8c1ec801d111e0bd457880b08e2728dc4e9859287e731f44f484bf07e628dc6f68569045b263411643f39366272c11642c7860a27a401284bf0f5a051c27d853520be23ec2b482c7108a004c1f94707860a00943078c7c897f1e4c78b82098412287469689b11a56158c6f68cbf14c9082682f88fb096a26cc9588542828f0c1401281470a4215f469e82091e2e28e20a3c305004a051c25f8675949e1e4c6a08d2d13623c5c68e44bf804a0c141ef433b91a625943c14147828e03a41828025001601dc0bc8a9d153e367c6528d7517be0cec3d6809110ba29a47ef8821104a066c24a86b10df10cee3c9833a87cb071450f433b8ada0f942c9833b197e1ffc69689eb13620ec21f2c56d20be12d4887433b8ada4aa469941a5850a06943344305804a29145218793060a0cec7d48cc1084214cc1f2856f232e2eec99a84c10eee3d9a1f2ca4506760094521830519823ebc49f800b0e0a48fc3ac433b948a002c0748305004a1c146608077013648fc0bc4305804a290c3c98a450ada0cec7e283e5148a002c521833b1faa01dc0128fc50f2649a47d7876101d615b438281351c222a7454d8f051c0a12fc27d8de90b1e0e9423089b71bde2074381830509ba138416044bf8ec2290c522833b1f5e002c7ea80771c222a7c6ba8a9d19b203ac2b687050a8e19d43e68669097e1c4c38382168ceb0094522856d14860cec2c98cbf09ae3f542a387611f5e002c03b8e11153e35d454d8e05153a04d4075879310d627dc41d85430e0612fc5038305039619d459a44bf948a15b4521833b1faa151c3b08faf001601dc7088a6d183e2a7c5508a9d19b204d407587050cd23f9c4b88e8d1b4e185219dc76101d6291400587050e6a146c19d8147201a328454e8ca51e0a33641428281074a466433489230336138405a8371097e16ba19dc02514860cea3b0ca45004a3f7a0aec72712c60572395c56f177612d465f820324e11b2643e8a1887bf0f7c46346bf896a32fc4f582031219177e3c9883f0d92219c4b587f30bbe234c4b1872713ce1cc2095c12b0c3e1a6231cc5110751189e41f8f5b1d090f9669e91970d664cd42608cbf1ece093c1f282de82df2f245844147998200960128a41147e106c51e800b1d1e354c67284ab00ee04cc0b780eb124a3f3c54e8a9f194a3c146ba8aa10a2e3e747df8f5d0c4e051c7d74627970e0f8c77743eb846e246a1f3c11107d50eae49b861d0d350dee49683170fcd0a2e1458b5e860b249478280e30752145c2d6888f1ca5038e4928f0519b2145c1d28665085a02b430e80e2852f0d3c59842938c3a4052027c04f1cb105be20990a6828f051c4a085a4828f12ac54f8aa11f7e35d45c38f5d153638fc6c783770c4e0dec6ac8bd50eda303a030c2f7067900960128061060a051c5268d5302de0a4c853416f900e14fc9104147860a01840128a4d19ca201c6a984a7241a2fd48ef8077052e03ac0b78a9b153e367c7028d7515422d8c5c383ab0b124c4427d814709fa20742a182c305821c0c0e481cb07ce2cc41228bd487570c140308a4d19ca129c0128d53100e483403b91df01d62fd414b816f153e2a847ae8d75170e2a6c71f89590a96154c2a783ab1a2e327c43385430e0631b422a909d11d646ec5988af917aa22941bb461395ee0c82308c74900ee085a2c6c749042910c63e0861b04250f9e25384fd22510eae2a586be860b292c03042c5a38e4582060cfb3060a06d40604297824a04d431c883f0d923ff435d88670bc226e2086c7810ece331a030c061021a002c03b84ab004a14dc16283ab0122090c2b7858d01d6403490e8a9d15362a7c6cf8cd91c7e35d45508bdf042e3efc0ca82970f9a1f0442b87d711963aa408e8011086204dc38d8f5d198e18445ea865307cd1846663887916e22f5447e81d10c3e29ba218c6c118d90a5e1d582430ade14dc76589750016024414b43ab900e354c82642c594920434030800b00ee009429b8faf100e04dc49f817714da307c4b882c50e8224348848c9f10d634f42a1872b20ed04361d58a4902190eae03080251f5e3394028c137127e0ff4075874100a101860128061149214dc121840722390186005806100ee12ac01285371f5e201c30981131c222a7454f8a6d19b235d45508c1f170e0d142b6919f01d61d0472782eb13b225c45b88935127623f468b87e7193e1c0c2a1886a821b090c7ee40619faa00960308a4d0049041e3b38666804b01843d6810d01d2002c04884ab00ee29241d582430ade48740bc8a9d15362a7c6cf8cd91c7e35d45508bdf07c6085c7df885d032e1cec08389351b06364409b929711062ec430887e7004a1a6a1d5c0e9021a01843d6800b149225642b68077012205e46cf8bdf052f2174083c81d1cad018608680e900c20eac25382971496354c2348077020e04dc7628a9d15362a7c6cf8ca51b1e38fc6ba8aa116c6)) (q (ReplayFast.packedGroup 6 0x383c07480d3051a201c5ad853f1ca228743f080cb16a90a361468263000e03ac7078a41060b03a407585330fc23f84765844d08ea1352146c26301d203ac06980071faa2904707853f1e55098e003878f04c612ac00e877500f20a340bc909d153e35d45508e63181e085c10a83452086217c0e4844506423e845548af2853b101c2b689590b2e3b2c6f4852f0a6611ec23b8d9d146a242c814428d84c612ac00e877500f20a340bc909d153e367c6ba8aa11cc62d8c607913b228e0d144a78e991a3e32ca146c263095600743ba8079000e101c141813503e605c454e8a9b153e32946ba8e63181e44ec7999147170e253c7e88dd70fce3ae414689d5092a42743ea8a6b06410a0e4ad86cf199d098e003878f000e100c00e877500f2098c1418fd5100e12a45598edf1a0e1b3c09a8171153e30ec11489e71a1a3b8c50b4283800e098c201801d0eea01e414184a91566256476f8d070d9e04d40b88a9b153e38146ba8e6322763ccc8a38b87042a375c0e581c9125a3ae4146854f070a39dc564428d9c7e10b45989033181a2f54543837711f2251a141c0cf04c7098c5208fd484c7001c0f9822d8d9e25520f9c735003a1dd403c813502e22a7454f8ca519b235d47318507116244ec6eb8ff7030738d46ac8af91122034630e866680db045443540079496292400380e9147a03ac29f806d177615bc068800b01a6007440383971a7a22ec88c919704a2113c376871f09aa1c0423c88430acd01b600580d1095601b400e877500f2001c07480e501b21ba46588a9f1b7a35d45508e63155a085c1a28601088a3e82068c00701d203ac205903a80db001c0748a3d01d614fc06983f91492201c7f0837d1d95014669e89ef07e228ec68b82830ea21c02003ca4b000d011e5198ee11171001e5248051147a011c29b80070226002c00e88071a7a067443586ed0ade060c76590f3121a287c7a0871d0f4203442408111077d016600e807902f22a7c5368d751542398c60f8217129e25c449c83c080a3292451e80470a6e001c0058807045a2eec63b852b1955011e51e8007022600740368257023e14d42058dce800f0074005877500f228f40bc8a9f1aea2a847318eab0a3a16740038537008e12ac6078b87042e0d145248195088a0064403829d1d5206bc3d182631b162a9a023c047003a002c03c8179153e398c755859f0eea17fc28e8a6d183e30ec6ba8a9d1e0a0ff4028874112e224f449c90f101622be45788c3525e20d7c1ae88df0392173c10a8497088d011e51e80070a6e0074005807902f22a7c7318eab0b3a2a846ba87751faa2924255909d100e2e1c10b8215068a217c0ca84450032424414e8ea90f46135c1314007803a002c03c8179153e398c755859f0eea17fc28e8a6d183e35d4023806d213a303c42f80451bb20c843b38af312e2001c47c88f71545011e005805906a604cc00e80790eea05e454f8d752276398c755859d0b3e17fc5368c1f1536381454e8cd912e2292469d80b103e62d4402341f38e6e35ec3ea87ab0ccd016600e800b00f205e454f8e631d5616742cf87750bfe29b460f8a3d003a29242da89ad0faa01640f9422d849e007412b8cab051a2eea0dcc8a31291009610881c9039a177200ec025003a353207ed1c72515013e16f804f1b0d035651c8a331aa2273450c40919b06197a03bccd90f86187c331405f9ebe287a00ec025060a3c5c00e830500be14dc0128a4f11a6201c2ef853f0e8203ac29e8a1701fa035202fc025060a00740dc8a4f001602446608077045a3c5c469805f0f9a3b0c4d887270c6605dc54f8d9f1aea2f7c42e881d104e2a44359422d804a0c1400e81b9149e31f44f487fb121906e678b8147900e287200ec305004a03a40a3801d149e177c09b8ec51536367c5368e051b1e2d8c60f822d07e606e2232c5551a7a152c51b8d2907e226bc69683c3120a285c4c6879104ca1c0427487ca837313ec2ef853b10fa26cc0dc8d3d0af61a8c7ff8a36837324fc324855507b6162466088c712e2129493c8311264e23ac3c081b8845b051c074801d004a0c1452785df1d8a29b460f822d07e71d0469d42c79a5226d2116c025060a3c5c012801d149e0c1402f8d2d13621ffc1d8822d1c46368a116c147004a0c1400e8a4f0bbe24fc09b80e91d8a2a6c6c7805f1a5a34a41ed86dd13623504519872f0f9a29b460f8a9d194a08b4163927d11d633044b8929506221e0457c860723d10b1e09b80e91d8a2a6c6c783db1b3e2d8c7028025091635ac267858909ae4a54188850b1c6a181c8ed8b0b10ea000c1b7422d828e00740128a4f060a017c6968d2901d2177c7628a6d183e367c5b18a9f154224fc09b8cc112e201dc25281ed0b11017e1828a1d004a0c1478b401d860a009400e805f0ade08b4163859121e63302163c22d0e82002c0128305097e02443d6814701d2122c2658077201a2a7454f8d9f1e0a33646ba8aa117be199c3348611042a3efc42e8fe70336065c39d83930dbd08b602f856f004a0c1478b800b097e02443d680e9198201dc0bc8d9f17be217440e8a3713622724296405f804a0c140a384bf1e2e007450e800b01221eb40748cbb1b3e2f7c42e805f045a158c65f84650b3108b60128ecb0b261084265405f897e209c40e8f1711a6307478e89b3045a37b200ec025060a) (ReplayFast.packedGroup 6 0x4cc3ba84ab0a3a0bbc0818b87042e18047df8edd0b3a07cc75c80cb050219641db41f3835e16ac5538b6914b6177430f9306819703ac2818927154640ca064c06d003a018c03d86e91536381409980c90aaa129c6f88a4109f6032c1a480bd80c601b400e807b0dd22a7c55084a706860c3c1a281330aaa37c42208a8f1cc62a6c70292c3157205d411d8eb9017a1d7480141758aaa04cc74f8e3d0575032e0368063003a01ec3748a9f1542129c1a281330aaa37c42208a8f1cc635d43ba851d042e18044a7859d1a3e1c42064c06d00c6007403d86e9153e2a845478e631aea2a6c09980070016104c3ba84ab0a3a0bbc1828601129e17fc7df8b87042e0d142ce844505ee2bac5b48a5b1b1a35c42ee861f06d2091c5434063800e1e3c065806d0266001c00e817501d632ec54d8a9f1b3e363c7318b6303e615541cb8589138a124424e80c92612018c6eb85ff0c02171c2e5859f0b4216744968edd08fa1af44a091d9150d018e03680cb03e60e5c0648007003a05d40758cbb1b3e2d8c5208807204e15542c4849d0922122c54d8d8f153a3c14099805d00c601bc76e839f07a60b9418584cc819301b400e817501d632ec6cf8b63019607cc2aa8589093a12444e28397153e398c54d8e05153a3c14652800705da1b3c41f8d83077617fc30085c50b423ff435a80c902ca00dc61b8edd0cb20e921ddc55502660074031806f186e3ae43ea8e9f05760df639d889a83e705d40758007001610644ab8ed503e641aa0bac00707fa0df406980e9148214fc0ba439780da1554099801d00f2384a1bec06d07fa155400380a501963b145208a9b1b3e38145b1858909520bb429f880702ea0dd41ab886a85db01b400e80cb0aaa3b146cf8b630b12127424889c509522a7c7318a9b1b1e3814099822d1bae17fc30085c70b96167c2d08abb08fa250443c422d8aaa3b146cf8b630b122a6c7028a9d194a04cc00e806300de30dc75c87d51d3e20ac44d40cb819603a407580d309f6001c4ab8a4102eb103c30540cb800e1e3c27d806d0266001c065800b02ea2a6c70282ed045a14441a4c80706ea0d2443543758016207441d85431d3e06d411a8e668693201c08a42ed80da04cc065800b02ea2a7c7318a9b1b1e381400384fb081e02941768a41100e23148768a1d077a108c4f480ff06ae26fc97a431390561be2176c00700da002c2aa84fb02660074289850b09fe42b418982af086a118496180171c6a356455c8af316160d2417680030b4226541a9d305063d0d260368555026600742e58263090a20a441586f90b3a1da42fc42ed801615540998eb905d90c4e003800b0a2613ec03690ad0a161554099801d00c601bc157843508c24b0c75c8ab905db3a7c8d382ba855f103c4f58b471e4e0ee2131c00500822652065c06d0266001c00e80790eea05c454f8d751cc6032c11689570952155410a81cb039214742e8422d8a1e146c15740cb800e13ec20780cb207629044038ed88197001c03680a5081e0074099807902e22a7c6ba8a9b1c0a2a746528775227607cc83584a90aaa13fc8198217170e08548a38385046e09dc0e588291d8101b6065800b149a032c005806d01d203ac5208807045907a606c801d023b1c2c300406d8196002c52680cb0016047400e807b02f2001c1318959094e2a7c55083431cc62a6c71f81e9100e4c2409a806d1be2152c2a785531a2e3194435881d0a861c0c1168f5d1b2a1f7c8dd8d59114a2bd440a83210c3a352a116c53f045901b6065800b023a007403d8179000e098c0f49309026a201c2538a9f15420d0c7318a9b1c0a13ec116858305da0b0c40e806c85db002c00e846f1d660104737422d9ca22874449899920ed04760f480cb0016098c52680070196002c2018ab31a0e25644038349023a3194689886b096e380441d83bb25d9047600380cb0016100c5598807069208b4632886b1076150c0da82a31d5226fc08e800925e508b640384031ca2287483b8ddf22962662114c3f70c0107a6065800b149a032c0058007003a07a403d84a702f22a7454f8d9f194a3c1466c8aa11cc62d8c1a28343148208a4116850f1eba365417485890a9e154c6ac8b31051a222c18b87690eba21e45ea87d512450a36005850f10263ae43ed91c904f508b600380cb001607a400e807b02f2367c5b18959094e29041148a9f15420d0c18583451cc62a6c7028e0f045a16242a58553006233840b38037051a16841769305246246ea146c0070196002c0f4801d00f605e46cf8b6312b2383c2538a9f15420d0c1858a9b1c0a398c1a28a41045208b42c4854b006233840b3803707da0d6c2a98135153a3294146844504f60a1411d82370fb629bc8dc86f90eba17fa146c55323763ae46de861f150d08b60038e0f06160b9400e807b0196002c27d8a01077224841ba811b02ce0044670854b045a005c68f8af310e6167c4088320845b04d400e846f06260aec161823b046e20ac53786f90e161da482142298016256c36791df107e143c2c4854b1a2e380c51d8c650e62219c3a78d2c83d3032c00580070806098c559822d12b2341c14688c50452279c82e85bb1a5a07a2146c9590016100c55988d10075098e0658a410015049e00e859d0b42002c2898b312392049c4cf8fd902e1032e06580070f1d032e003826301d6))) (q (q (ReplayFast.packedGroup 6 0x73439b82c2822b00743ac8a6d183e25c449c893d1a762a7c5508a9b1c0a2a7466c813300f225143338669175e16845e78709016e188c0db40cd803a0ff402080a5000e3ea4209800b0eb22a7c5508d7500f20d0c18580cd0f021c143b390a90782201c1078e25038e15a425a8488819b00743ac8a9f15420bbc03c8fbf14da307c73189711a7624e406680d901ca1c24489875f129d033600e875914da307c69d883f12e22a7c7318a9d19b22a6c03c80590eaa21ac3e68dfd128a19a487880b10b4217bc31a40a5801600741fe80410eb229b460f8a9f15422a6c6c78a9d19b232940998079000e03a4052841311b61b3c0668735116202f42838493093e38d40c18aed0622172401940cd882614d47168fc31d9502f600e8759153e35d403c8f3301d2398c54d8e3f153a336465281330e6a141c05e80cb0332146414240cb803a22c46ac81830193250c33e40bd8e6a38140e58559061a303c53b820f05761d7c1348996814b00740058079000e026c4b886170f021c143b38a5518b22ebc7df8311093e01fc595406d84fa07f415d4063944a276a022c00719cd01067ef8007808a2934022801d0ede02f4020800701d605e451f8a9f1876398c5508a9d19b2018c005806d09563efc4a79043243a185c08182ef0b3a1cf475281df08a61f0455b89230b6d001e052804100c6001c0058413019603242b78ff08197001c209804500c6007451f91590a6a116c2b788c50dd6214413840bd808a007403c8a4d001501060228a4d00810296526804480830074022876f00c6001c0058079017a03ac16a900d153e040c90e909d1cc61cf4020885f08de4592024d1b90bfd01160318007003a012403d80cb01d634f40228115094e02940b98807033a465c3678755026e033454d8a9f1c7e2a847318f5d0766410c2ff859d03e631943d18dad0e3622820f9c01d009202940318173100e465c3aa8045022a01ec06580eb000e34f40ce86cf019a2a7c73190430b3a222c1d984a715423efc7ae8c3b1aea085410e894108a505ce0248115094e011406580eb003a01ec40c850f153a2a7c6cf8f0515422d8c7ae8a8f1f7e36541a18589076e15343bc9014822b011400380631a7a012406580eb003a01ec005856f0eea12ac0528115100e067429b86cf1d9604dc4bb81731476287c3b28a9e822b002c0528049095600743ba80630ade34f406580eb00f6206454f805b020642746ba8215038e1cf475184d70a4d011600380631a7a012406580eb003a01ec4ac857d1476045425380a51a2e07cc40391970eaa31943a282cb05da1e84081909d153e1c0c45580451aea2a847318321042e115428e8af3155206ba0f9c0a50092001c03180cb022a129c075801d00f60abc40c850f0eea0bb454e8a9f00b6130c081909d0aba32946ba84df008a0f8c10a82810e7a1f5475241159a7a25642be8a3b0016101c14e85971d962b7c23d905e81ff16842fd40cb80c603fc06580d301d20e5c403853f1176394414f8a1d0c1a093440540cb81fe012406584a7003a01ec0318369019a2a7c6ba8aa11cc630ec1a18a8f061e0ecc1cb835703e6201c29f8e51232e25f43aa8115138e085431b911483e70e5c1ab81f301fe032c00e804900f60da40668d9f16c62a7465280631a7a129c064858913de152c2c09197022a319443e89e903ea11ec2ca41f381fe012400e807b01960da40668a9f15422a3c25383451cc635d454d8d8f026e018c27d8441072e0d5c2c181f3100e147c8cb84d90eaa04541ec894f042e25041e041f381960e5c1ab8049094e007403d80ff06d2033454f8aa1068a110427d8e6307663efc1a18a9d19b204dc03180c909fe04548cb87cd0fda07b444481f2822b219408a43b3803a01ec3ae8dc8872f29040654369800e032c3678a4106af018c69e80ff009211a4064819c869307841f340c18a8220040da809d10d636dc6f080c0864f3ecc8b040ff8196007407f804900c6001c69e89590afa28ec52088071ca2224c37243059c1e3cf2176c01d0eea129c03d909d02f211bc90b42839c1e0a0a07fc0071c1e012406584a7003a01ec03180e902f22a7c6ba8aa11cc60d141a18a41050603fc157c9590afa014207fc01d00f6018c3ba913b042a14747e89263129e0bdc23783b2819701240318007003a002c20983e9017a03242998ff11ec215842268a01077203fc7948388819312ac00e877500f6018c0748ed7213a2a7c186830f1aea2a84731913b042a451c1a2894f0bfe0bdc39e83b2817b001c20980630ad63b2c29a80a580c6106a024c063000e007412b806d148234f4052811f064e01240ce80790eea12a416586cf153e21546ba8215038e0b846d1897915650296031806d003a001c69e8a4104ae034c20780a51566368c23881370192248405e8ec524662a7c2d98d7500f21dd425482151be211b42a684f28193201c1ab9196817b001c0368063003a29042078ab31b4611c4052825701a63b1454f8d750b0e13ec69e8921246616cc03c8775042a0abc0e3852680db018c00e8257000e1b5408f835080c7001c3c7801d00c601ec03686e9153e2a8454d8d8f0266001c06480eb1b2a032c00580bd0aaa129c9848df11d1a0d0c7ae84fd1dfe07ce4a0901481970074031807b00da1ba454f8aa11b2a03ac5478e631aea2a747828ca51536) (ReplayFast.packedGroup 6 0xd40208537008743440a34041800e00d40208133007e0074005807910322a6c6c78a9d1e0a1d040758f9b00860d841818a55074a156497f8c588087001c01a8041007e0074005807910322a7c731806d0faa1f6c0218a550b3e3164300875f167501b601f801d001601e440c8a9d01d6001c01a804119b22514021c03f003a002c03c881914da307c3a08035000e25c452a893d1c5d01062658043037a33d401489e911f500d601f80eb003a002c03c8925006a01b402087490f7e0a744ab837902f22a7454f8d9f1e0a33646ba8bdf0a2e264c333858d0db2217439d87ab0b5501060368007006a002c7d480410ade34f47dc8977014b28ec4d8804f266a094467a91968083001c01a806d014a255c0208fa9007e2494075801d001601e46388133153a2a7c74a8f051aea23bc7ce8517016e1f343ec87cf0192228405e89430ac90326782892506c224644a0861d13fe240205eccc710f22f546ac875f181d02de01f80eb006a01b44ab80070082002c00e8fa918e22a747828517124a3e7474a88ef153e398c6ba8a9b1c7e336409980a500f219a433389230b42167430d861f202a032c75891c1181e1d7c40240a58d9e3ec2036ca43000e00d400e8fa900da3ee437680cd0b1e192a036c035000e3ea401f892501d6002c00e8c71153a29b474a8f05183e01b421088ef12e202dc3e68a0719ee0e9437688f9014902de00e803f124a002c0758035000e3ea46388a6d183e01b44b88e95153a3c144778421153e398c66c80790cd2199c2ce88f7014a498c49d87e6814b24d42b68035000e00fc005801d107e3d6c4a49335114621ac3aa810280db002c01f80eb006a001c7d48c7114da307c4928fd51a7601b2051c7cd0fd901b600380351faa002c01f80eb1f5231c45368c1f153e398c54d8e05153a3c14492883f00da281c1d28971079605ca036c83f000e00d47ea81330996002c01f80eb1f5231c454d8e05153a3364492866700da1e8c3d587b319ea0b042a5818480db007401f8925001603ac01a80071f5231c454e8cd90cd216742d088b114da307c54f8d7500f225c449990f10ebe07342578de3042101062038fc4806b00fc49280eb003a002c03c851b0e6a0104022817919422a7454f8ca51e0a33646ba828505020e9428b8667033602dc27087b3006a090c1f7824b09262b2c2c68b3d03a2298a01ac03f023e249400e873501d6002c03c851b008201140bc8a9d19b219a42cd80a3194a0a140ca8f0507520b9401a83a50cce23fc14087b309c202dc11a819b1d2a23bc54f8e63153638fc036824b0ade34f45658ad105be2f8c2de80c91f6901b601f80eb124a002c28d8041008a007403c8179153a3c141d2873519b2199c47f8ca505021ecc27080b7050a066c28b8e9511de2a7c7318a9b1c7e32847588f9700da029405e84930195029630c86cf107e360c3178631172501b647f87b309c202dc32291cb004e228418b8a7e80831cd401f851b00162494075801d00f2001c40c8a9d153e29b46528f0519b235947318c1f22c60a1414083a9074a22c4333819b033202dc27087b311fe01045758c2305ea1a9c506897113ca026c16b4041803a01e45c58d8d24c618ba01fc00b000e010401f81df0a6a02947ba83511fbe15bc395854701a601b2052c1df007e002c0208749003a01e407487ad014a044c76b890f153a2a7c6cf8a6d19b2398c5ef8c1f128a18042ff89710b3a1d9c1f0801d03be14d40528007007e15bc3868041022603a40058ed70e9201e454f8e630bfe1eb46cf8bdf10ba1cdc40e85c50c021674036848b0de21b0490386030f46442450c8731101228844ed41df8082290c052c007007e15bc020801d0826236c37588511b0628ec4d989d121f100fe00580410e92007403c824307fa077c01f8759153e367c5368e6317be307c300865d0cb625c442e92cb104224ca01fc1df01a6001c01f80a50a660fe42b689852205077e00e80410486001c1fe800b0e9201e40bc8a9f1b3e35d45508e6317be303c4a786010a3a16747ef806d093e05843b3865910ba4b2c4108bb107ee2bb4188846282c304cc00e874900f205e454f8e630bfe17143008a6d183e367c5ef8a9b1c0a2a7466c897102c202c422e907282c300743788d3b12e224d449987c1101d01b600e807902f22a7c7318749129e2a846ba816100b100fe020824300161d2400e8079000e03a43d681df0916029429a8fdf0b263b5c1fe81330106152c54e8a9b153e32947028d8f1cc618042ff806d20e600fc3f441df801601043d680e904861d2400e8079000e3f7c76b83fd153a2a7c66c8d75154201644a281618db21d9c1e040a5945a010600e800700823fa420980a50a663ee437680cd93863ee4005856f177603342608cbf02c21aa46278e590d4503362c992852549029607483fd000e01047ef800b003a3b5c5368c1f153e2a846ba8079121e25c4382853500c6122c5dd40638ece1e0430b8fbf05de0f040868217041e2ae43af81de80830ff4003800b008202942998fa90826033424585470a9637b40f9880703d6263450e8cf500c507ce00e875914da307c54f8e6315422a6c7028a9d19b204cc03c870512e234ec49e8939107e05cc08a80d901ca1c242cf894f0cc21dac3af82051f3e3dc20b9c133003a01e43e687cf10d61d5430085ff1266)) (q (ReplayFast.packedGroup 6 0x38dc8b841eb807601120bac17525d505c600e807902e22a7466c80351be2281c3f6875f067105d60e581c9052d045639a8513132d00ee01a8a4f003a0454376803b01d20104003880719ed045601a8a4f007603a4020853f000e201c0648d0512c6220441f8807135e28cc4f4877281c3136c28f406f83962f4201dc035149e00ec01a801d00f605e45368c1f008201bc6cf8b63153e2a8454d8d8f1c0a04542aa8173127e03820b9c0350aaa04cc00e807b252a25c41ec83db0f021d9c0f68311061e2be49938ab71c6a13840ba40e1800e032441f8797003a01ec01a8935127206ec1a183450b1213ec22080e11106341480a84ff100d03863cb80e11eca220208ac00700de01040b9811483bf276c511852c822b1e5c4b480c9038a3d6c6968114838b1e5c68384c7131a2a6208ac0c912d220fc6928f1d1476345c4f586ab1a0901be01a8a4f006a007401d807b02f22a7c5508cf1094a29b460f8d9f16c635d454d8e0500de04cc2aa86170b1211040e2811500b21fac3af810f1d3e1e9469d8d7a838b007403d803512de07b2037c17300dd070e00e81859d7619920b9c041019901be003804112d201bc0b0c8070a7e05361f28d3280df25a40038041107e007401d807b006a05e454f8aa1094a0d0c6788a6d183e367c5b18e631aea2a7466c80a30f9a34b44a289b11eb634242a584370b1213fc037876702260c5498285a11a3d044e8488b75041e2bac0cb82f680df25c4452806e814720fc4358cf513d22382037c01d128a199c47b8948807700d45278007008201b400e80a3008200ec65d8a6d183e001c01a8c41019234ec3c08a9b1c7e04cc49f842f06ee15546c786dd13ce23ac6cf8b63153e398c7028a9d19b2329403781130c9216240e184290472226a089c0350aaa04cc1ed801d09f613fc50e87cd0d6e31141b785a116124c145f1406f803a32ec54d8e3f026624fc21783771b1e2a7466c80350aaa01bc16687db0d6e3114215842903de08b2064c9e712ba20fc770900b10fa34b44f6403b800e032462088d513ce257c711803a8147001c020806d008200d400e807902f2367c5b18a9f1cc62a6c6c78e05153a329400380a30f021d9c4b780cd019204cc2aa83db07b2044c5d7887915e605343248df1063e1dc40e48f56829b142c27f8102822700d42aa8133003a01e442f930506361d7c32c87e904fa07fc15d410397c62be45848e3506de072c11b82ba819b00d4003801d0dda33dc3ff87f319ea0c22051c0350082007403c817914da307c54f8e631aea2a6c7028a9d19b232940038971014603240998555019a37c40a68678819b00d42aa8133003a01e4251858703960aec134820e8147007403c80070dda24ec93180a319ed032604786c31a0d023e41f896918d501b629f80428083291401a403f9ed6227404790d4806b001c01a806d0ade00fc35f8f54807f00fc075801d001601e402080c902f23a5400380cd006a2a7478288ef1b3e2f7c54f8e63154235d465287490f5a44e442e8a5318b2315c62e8bad13021bbc089877915f2217c08183411c560e6490d4113807e03ac00e800b00f2010406481791b3e3a5400380cd006a2a7478288ef0e922a7c6ba913917be1eb45298c59175a2604377885d19b2199c3d58b3b0e6e040a066c0c900da001c01a803f003a002c03c8741022620645368c1f109a25c2064c06d0ade001c01a803f003a132c12b811f1ea901b600580410e92001c01a803f01d6007403c82430e821bc440c8a9d153e367c5368cd91aea2a847318bdf183e01b429b80c9181e253c4b88455020624d40b085c50ada03343e6890d13d627a465f90a91c4a287c51d89890f2245b46038700819b2174413880e819303343e680c8819b001c01a806d21a22432064c03500da14dc00384cb037a00fc00e8041001601e4121881914da307c6cf8bdf153a33643a0874901d6217433488210e5101b601f801d0082002c03c8243103229b460f8d9f17be2a7c6ba8a9d19b232943a08749006a03ac3d6849510ba19a496588210b3a1be43588729019d01060038035008201b43cc896712ee15bc69e85b1147626c4474406d800e00d40368807016f38942b484b51ea901b60038035008201b4099803f01d60074005807919ce05e474a8a9d1e0a23bc54f8e6315422a6c6c78ca501921de405b83110c2e0d0c1a082e907320e441eb88a320f217ec32c8c36816f00fc075801d001601e40bc8a9f1aea29b401a8cc710f22be462480b70faa1f6c5ea89e10ebe1ac42ab835d0472140c59c40b7807e03ac00e800b00f205e454f8d75153a32946cf8495202e02da064c007006a0104036803f01d60074005807919ce05e474a8a9d1e0a23bc504803f01d60074005807902f22a747828f9b1f9604cc54f8aa11aea2a6c6c78d9f006a001c80a80b70c2e0d046b882e91846260437780cd20f203247f18edd15450336451840c8193002c01f80eb003a01e40bc8a9f1542185c54e8f051f363f2c6528a9b20f2040c3af8926816f007403c800710f22be46ac86b1186a11cc3af89a680db25640364041800e00d401f801d00821e6487984cb04ae047c29b880704ba3d52020c03f0e8200d400e800b00f2001c40c8a6d183e01044b8893500da026c2108fa880db15b468b8cf5041207146b189b3136234b43564041800e) (ReplayFast.packedGroup 6 0x144449280eb003a01e41658a9d15362a7c6cf8f051c0a398c5b180e5026615547ce8df126221dc424784a5020208143b5875f058610fc15d40e5806a29140038ce7006a00ec49280eb003a0b2c54e8f050c72367c5b18a9f1aea2a6c71f80790a22129428b85ad05d616242a78553237635c42168ef3154e308c62380e501c616740968fa1041e085c0e481cd056e17bc4968698825b007401d803505962a746b28cd9194a144449280eb0e6a29e4070892313c9039601d80eb003a00d41658a9d1e0a145c6cf8b630a2212942c485530a9e35c46118aa71662152c492863905d6291403c8959153e398c6ba8d65194a001c3678d2513ba0384313875519ea1a043d1891681c3001c39a89a1133d00ee01a8007003a00ec0f5807b025a059c0b881330aaa038437480e915362a7c6cf90a90a7e38146c78e6317be03940ae848d093207cc6aa88cd1296279c60e8a1d1256121474f87cd1d661384123885d1bee44aa0aec01d03d601ec003803b02ce05c43748d9f16c62a7c5508a9b1b1e381407080e9215200d42aa8133025a16246aa88cd06860d144f3830d088230740f984db1d3d039600e81eb00f6001c01d816702e21ba454f8e631aea2a6c70280e101d2039406c80350aaa04cc09684a50e921b642c690731b9a072474f882103d1038601a8007007607ac0b381710aaa04cc096801d00f605e454d8a9f1b3e38146c78e6317be05d46aa89e701c2123424c815d104e07d42428e9f0a7e3acc50e87cd10ba1d8c0ee84e1048e40620eecb2b085a2ad4584826303b905760b3803b000e35544f388cd041214fc0ae4209806a07ac0708499091a007403d81791b3e2f7c54e8cd9194a04b43d692cb04120a043028237047208964888b30841303842c3803481c3059c01d80071aaa279c4a588cd003a07ac03d803502f2367c5b18a9f15422a6c70281710aaa04b42c48343068a13ec1868441143a286439189c91466307425080e11d3d07d600e81eb00f600d40bc8a9b1c7e001c01d816702e204cc09688270e3605d46cf8bdf1b1e38143d692cb0fa221720bac01d03d601ec01a81791b3e2f7c5b18a9f1cc635d454d8e05153a3294003803b02ce05c42aa8133025a12943a486d920e61624607844302ea147c26d8e9f104216ac6d541758e9200d43d6826909fe21744108ec082e3383c4ac87871aa9059e0968165948e00d2096c007007604b40748165100e30ca0b2c12d01d200d40f5801d00f605947088a9f15422a6c6c781350076001c0b8879702ce15546aa894b02ea122c2468499049607ce06c842d16622c242df834e82eb00d400e807b1be20d0c186830f069e0f720b3c12d01a6001c01d8e0f02ce341c28a8d5482e304b401a81eb003a01ec0b28e11153e35d454d8e05026a1294104855502e904b6003803b02e21e5c0968d551296279c0fa848b03e608764e487910a8628ca0fac12d0076001c0f581711aaa279c01a81650f2e07d42aa801d00f6384454f8aa1026a37c41a18a5109f60c3462c821d143907d6003803b03ea355424589e723aa07ce6c9852d13b504b600381710f2e00d40f5801d00f605947088a9f1cc62a7466c8ca5007604b40f9848b091a12646aa88eb12960894116824b89ae092c41d88350a860274976424b800e00d44359335136235b4775422d806a155400e807b1c222a7c7318a9b1b1e381454e8cd9026a2cc411687cd0fb21f3c4fb8bd51d661212116c01d1162060c80a9116844b089400e41f3806a04b42aa800702e21e5c0f5801d00f605947088a9b1b1e381454e8cd9026a37c427d8513140a281c28083750cce19a4458886b0c3e18742d0859d266a311439789430fcd04b600381710f2e00d40f5801d00f605947088a9f1cc62a7466c8ca50076383c4ac81f30916123424c81671a0e355471b825510fe04b4112c7350a0e049c45885fb0b92060a0b3c03b12b2383c0b2800703d6355471b8e73240208940b341f38076001c70781eb003a01ec0b28e11153e2a8409a822d1aaa38dc0f9422d8076383c01a81eb003a01ec0b28e11153e2a840038d55068638dc1858d1a82e300d40f5801d00f6059409a8007007612940b881f50aaa37c452884fb18b2316c6308bcb045a201c8f2422d826a007401a81eb00f612942aa8df11c222a7c6ba8a9b1b1e367c00384ff002e1ac494a84730ebe250c4d3421d802e201a0fac03b006a07ac00e807b1c222a7c550813503e905c601a81eb094a007403d81651c222a6c6c78a9d19b204d410485551be22814503850102e222c4333866910ee250c30f85a11889082601a81eb094a007403d81651c222a7c5508135007607d60038e0f1aaa0d0c71b830b1a3607ca0b2c007007607ac01a801d00f60a0c09986e90aaa2a6c54f8e051aea07d40b280e9261212940bacdf10a1a14040ba4165800e00ec0f581f5003a01ec14186e91b3e2d8c54e8cd9194a00d42aa86cf107e059498487350a26141c53c82810c564c9c11b842d024e2e3433486630efe18ba0fac0c91aa90596099801d006a07ac03d8555094a37c43748a9b1b1e2a7466c803b1b06281450386670cd218642d086b50d761714029816520f2029c65b8b0d264a0f720f7ce0f1aaa07bc6548e370f2e0c1477d83b910fe116473041f3806a007403d8df1068a13ec8b841ef898e35ac2948efa83db))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c26780850222144c02f884719cd017e007800712ce1e5c2eb8d2d10c238cc0f292ab05b501160038ce7001e011400e84fb000e010440389670dda270c435805f19e901160038ce7000e00d428984ff0a160074007802f01a601e40228179153e398c6ba8a9b1c7e363c54e8cd90b0e160c799862d0f0225bc31f80c981923102022c4fb006a0074007802f000e038c088815f008a010440389671a0a1bb44b0803d1e75038e01a8513007f001c007803b91aa12f2007c035000e007401d800f0266038c20f8101026a00fc09186eb1b0603dc0b28173a152059e8f18a3282cb003c00e8133007600d4071841f01d6059409186eb0aaa32ec6cf8b63264e18ac5ef8a9d19b232943d68605092a2c74965822482cb00fc09a8133000e038c080803b006a107c007801d09f6143c85481230dd6360c07b8165162228ca0b2d0a91b0622148f1839c826b04cc01d803501c6007403d80eb1976367c5b18a9f1cc635d42aa800f0e9212949888c0f0db21624800850f095e41c2099c007007e0404099813521524714683853d098e26344ed8d550f0a3b0c4f64135807600fc071800f01d6007403d8179153e2a840808133026a367c5ef8b63153a336465280350f5a181424a8b1d259605942c49327091a2cc45ea89110ec633220b2c03b01d6038c00e807b02f22a74652803f001e2a7c5508101026604d43d682811b3e2f7c9658285163a12543028f05006a154c158885d0ec6363437c8aa71ab23a4c7e587791c2904d600e807b006a001c27d850f0b0e42a48e28d07098e26340d98bab08bd04ce01d80e301d6007403d81791b3e2f7c5b18a9f1cc635d454e8f05001e00d43a484a5129e085410b81cd026616242a782b710ba1ff444687d70f821de432c801917621f4c57c4133803a038c03d8035094a00ec0758179153e35d400787491cc62a8427e8509051104ae46683068203059400740e3808a00fe0078a4f0069003e01d80eb000e003c0808cbb153638140718797007e201c854886b06ea150c68987910976276a01fc12b007e00ec07581011976367c5b18a9d1e0a329453680350aaa003c003850f0c564c9c5288c59178e04d4595412b800e038c3cb803f007603ac0808cbb14da307c6cf8b63153e2a8454d8d8f1c0a00d42aa800f0e8205cc0668d3b126a143c0dd858881c7040401d8035007e007403d80eb1976367c5b18a9f15422a6c6c785550266003c00384a50b1213ec28784fd100e479418185a4807f003c003812b19ce00fc01a803b003a03ac0808cbb1b3e2d8c2aa931114da307c54d8d8f153a336478281330e820c0c0718589074a3f24247835d085a1dc45c68d3b12e202c44a289150f4e18ba095c0070256339a09ac35d092a3e6c11c8b390faa1de44f0412b807603ac0808cbb1b3e2d8c01a85550a1e16245368c1f153e398c54d8d8f1c0a2a7466c8f050266001c007874110f63e6c21d812b168611842338649058624d449f881d1882279c701821d0afe139478d412b81d600d43a08f9b003a01e433c4101800e003c0b387970202049e403886b2152150c3c889db0a5635aa080c12b0076049c075801d00f605e454d8e05153a32940b38035020204d40ba842b0852153c24a82390faa0aec1be82c082eb001c007812702ea04ac01d80eb003a01ec0bc8d9f16c600d40ee93270b1212345d98a5083bb001c0078175006a355446689e723aa121c49741c3803a01ec0038a5118b241d4595410182ea001c0b38797001e1b3c4ad883f1072219c08081c482eb00ec09380eb003a01ec0bc8a6d183e367c5b18a9f1cc62a8454e8cd91e0a329400381670f2e003c01a874112e203342878fcb07520e948cc88f902ea276449d81c30e9612bc43c859d23763a4c2c4827b091a3a220bac935037625244528342819b001c3cb880710d6033441f403f800e0074403803f0dda3db201fc8070f2e21ac267803e82cf001c00780350076007403c82cb153a2a7c6cf8a6d194a3c146ba8aa116c6307c09384a5025616242a5854f0aa604b42628380825b00d40758741084a0e941a1897106b6426a095c00f007600d4287880709f6001c0a389eb13d234d450f4127800e339c003800f019a25a462080a30203279c8058d2c81cb167498940e3807600d428784fb000e010c007c035007603ac00e89250a2203940718133197615540078a9d1536367c5228ca51e0a33646c78b63074a1624035810100f618ac17482eb076e049c77f89432611038e00380e50f2e00d401d8511124a03ac00e810100f605e454e8a9b1b3e32947828cd91c0a2d8c31c83a50a2e01040718589091612340939309026a04ac27082bb0582071c4fb8869266a06cc4d88b368257040401d80eb003a01ec0bc8041000e367c5b180350a22038c2c480e5153a329466c89251e0a18e41d28517091a049c6aa88eb26120bac54d8e3f0f2e35642168879161217240ae83710f9a27dc0954127807603ac39a8507024d038e080803b01d6007403d8179008200d42888925153a3c142d68517153638fc66c800701ca1e5c2a78553237635645858ef3025a4c24071859d02ba1f343e7864d13ee4b1c37c415d874a199c4918346825b00d42a9854f007603ac00e807b02f22a747828517124a14441d2863919b21cd4093c127130d04060038035148a339a072c0350076) (ReplayFast.packedGroup 6 0x359466c8f05008212b42be8959055e0fc449289dd074a19a450684e10b3a1a9c0b7815c8083001c0158797001e007405f86430dda0104400933503ca212c4d880590d4a03f2020c03f0056005c01a850f008100fe003802b0f2e003c00b8035003a00bc267811f0bae34f405f88171c664cd2015c017001e001c015804500d634f47dc8053007e201c8e9403f806a129400e82cb153e2a8454e8f0500f203ac49285111f3a00fa035c00719ce014e015800f000e3ee401a801d148a1bb440380a2808b00ac04280a48057007400b80350596367c5b18a9f15422a74782807901d6003c08f850f005e12942c4802b0c56153401f81c30e823efc1db403f92321692015c035002e143c00e82cb1b3e2d8c007811f005e12942c4854b14da307c54f8aa1153a3c1403c8007025a34f44ac8a3b07e226c44ee802b0b62345c0b689eb13ce34b4355402b806a143c00e82cb1b3e2d8c007811f005e12942c48a9d1aca33647828ca501d6249439a88b1074a03841408667016a137461188ff160e0dc200bc00f000e005c3cb802b008a030479f834900b212b400e8da31ece34c4193895100a617a2015c007002e1e5c0078045005611a469e8d5512e623a44f389b1146500ae01f802b006a007403d80e902f2367c5b180e30c562a6c6c78a9d19b232940078045000e005c25681370f2e1cd44cf8281116234f40ca8235026a122c03588691c6608cc0f08287013a027c871870100220b7c3d1854b0f62168c11e8e1b07a62504542413581d200d400e807b02f22a746528735050208d466c899f1b3e2d8c3158a9f1542003c2c4854b0a9a361c16f81e102d2029c6e08133803a22c409b800f03060fbc4a187af24ad038e0078045000e005c3cb80350a2611a469e8d5512e623a44f38e231ecd032e30f8cb6802f00ac0038045006a00fc00e807b001e129400b8fb90d9e04dc8728a9f1b3e35d45b180cb0b12152c69e80e3232e4cd44d88d291476240c6a38d431ae63c42071c00f000e1d5467a8215038e3e52065c03f006a00ac0228007001e005c7dc86cf026e439454f8aa11aea129427d80e31e22032c06683dd05de0d3a065c017001e00fc00e8035005601140038fb90d9e04dc8728a9f1aea13ec0718f11232e4cd439787cd0a0214347318a9b1c7e2a7466c88b1019a1d6c065818317ae1bd44a1882f24ad033600e813721ca2a7c5508132802f00d401f84a500560114003801d01d23b5c54e8a9f1b3e32946ba8b63019a005c2c4862b0a9a131200bc045019a00d40038135002e3164528413581d200fc00e8ed7153e2a84015813380f6185a083c59f0cc5033601a803f094a007403d80e91dae2a7c6ba8f331b3e2d8c7318aa1153638fc54e8d6519b232940158007008a003c2898735133e16243158329116206642a5854d019638d46ac8d8315da30b41f882f71efe277419e8a0d0efe4052015c007008a003c066879700560d2406080591f6615dc8be8d871f6a093c8a8402b800e03343cb800f008a383c01f8107106e00ac6b581ef0a7615dc86e921f044100ae007837f06e614a40154107820e007401f807b01d205e454e8ca5000e03343cb800f008a383c39a8281046a34f44ac80bf0afa064c16f83f1147607840f1815b0f7626bc19787ef0ae20274263912682372b3c03b81118b4216748e44107800e0334022803f006a13ec28981ee8057261408d802b0771033602280cd014b003c0038d3d12b215f405240cd807e001c0228171006a033401f84a501d2007476b8d9f16c6162454f8aa1153a3294007807b0e6a267c14081990203137c2ae846b0685033627d8007008a03340698ca6819b003c06684fb000e011401f801d00f605e454f8d7501c634f44ac857d232e3d1451d40e3801e00d4252800719ea1df43398c9a819b13ec0228e0f000e00d401f801d00f603a476b8a9f154235540f68cf080bf33d43be87f31e3227b44404045807e011402f80cd0083001c3cb800f003a01ec0748179153a32940208d3d017e23a43e6858103ca368c26382d280bf011402f80cd8082033202fc4fb000e01143cb800f003a00d42898967108e1bb469688610c0626c45ac4059898e3e2a022c035007e007403d800f000e011402c805f12f605e406985da80bf00d4252801d00f6003c54f8d9f14da35d45508b63183e018c1a1858907a225c202cc045006a00fc252801d00f6003c00384fb0082017c403839b1f72034c376817913862a7c4358d7515421d54031805880bf00d4252801d00f6003c0748ed70a1613fc54e8a9f14da33646ba8aa11cc6307c031861706a901160078007003a011402f4085801e0074003805f8082201c4b386ed1386058c2be8f2e808b00d401f84a5003a01ec00780e9148a3b5c54e8a9f1b3e32946ba8aa11cc62d8c799834319e20c2c02285891a7a11ac02f86ed010a219c3e68281050a137c222855c810b0074931800f000e1d5467a82151fa21e8c752405f801e15f469e800712d2058c7ad8f1d1e3e338469683ad1a09011600e803500f603a476b8a9f154233c425283431cc635d454e8cd9001e142c27f8e990ebe3a8c107819704ee251417b8d1f15d62bc44cd831514b621e43128106807f001c6738035000e00fc522806c807f00d400e800f008a001c020803f0b720a9a022c035003a003c0178007008a)) (q (ReplayFast.packedGroup 6 0x349a083c003081104060018cd681fb000c66140fb8006105207cc003083903ae001898a81d3000c73440e380061012070c00302b1036e001815481b3000c71c40cd80063252060c0031c1902d6001814a8147000c0c0409f800605ea049c00301f50216001818680f7000c07c40798006062a035c003032101160018c96808301cc0338cb6806b000c453402f8f4200ae37f87ee803b1d7c704401780061cd406980af006e265a007c00308223fa2003cc171842329466c8ac70cce303c4934003803a001c01a8017000600bc3758a4f0246011403c8041002e00d45278a47003a00bc00180eb0056003c0038e4d0afa2564035807b215220643d68a9d153e367c74a8ca51e0a33645b18bdf1aaa0a0414288ef0b124c9c33589e7091a28e48e38703010a168417486630fa61f9a042cead0482472203cc017003a00bc37580350246293c5238003000e143c854804500d7005c01a8a4f148e003c003857d2389010600b801d005e1bac01a8123149e000c0038041008b107c6734041806a16142c1854b002e293c523801d000603ac00780071c9a471403d90a910321eb454e8a9f194a2a84140828525060402017c02b002e00d4003802f148e293c07b8084805f00d400180eb002e003c00e811f0a1e1eb4017807b10322a7454f8d9f194a2a845ef8281050a293c020885d25061ebc00e800310322a7c731802b000e36ac2ff87372399010600b8035003a003c001811f005e010403d88191b3e2d8c287862b0056291c07b8a4f01d61eb454e8ca5050a0a047828e95000e1d5c3b188390a9616249938d5511d623bc022824108723ab2022c01d000601ec40c8a9f154200ac8e49015241d010600b80350056291c07b8a4f001e001c2be88388007005c0078035000e00745238a4f00d61bac0918003014642a47618d5512ea036a001c035008a007403d8017008201ac09b8177153e367c5ef8e63153a329401580e90f5a19ac04f8859103e02d414280030932024a001c017006a011400e807b008201ac09b8177153a329407487ad016a0a14140809f103e367c5ef866b153e2a8403c8b630056003c2c4854d09e2000c6e087b0816b00740228017006a01ec020806b026e05dc54f8e63013e21644a7881f1b3e2f7c3d6866b01d2293c5238aa100f22a7466c850b09fe4b0c6ac8bd518161674334866311e224c204fc01d002e01ac01a804500f6010409b81771b3e2f7c3d6866b01d22a7c7318a9d19b2329401580c105020a1405a84990b0a027c12084e1239a386c75d8662813f00d402280b50932005c00e807b008201ac09b8177153a329407487ad01820a146cf8bdf10ba1d8c04f40b5818200d4022801d00f60104035813702ee367c5b180b50b11030600b801d006a011403d804100d604dc0bb8d9f17be1eb442e8763153638fc38d866b01d2293c5238a9f154201e454e8cd90a1613fc9618d5917aa302c3ce861b020e24c205ac017003a00d4022807b008201ac09b81771b3e2f7c3d6885d0ec603a454f8aa1153a32942c182851b82005c01a8045003a01ec020806b026e05dc54e8ca501d21eb42c182850a9a027e54f8aa100f200ac0078b3123922b3c2d0807680f31234842406b802e00d40158a4701ee293c00780071072014e6d191e31c4500ae00b8035000e0074015809f0596367c5b1805300d60114252841f00f2293c2c4812321521bac6c18ee880f3007403c8017006a027c1658a9f1aea011425286d9005601ac7318aa11536363c3a4800f0a1204642a8830d067a0ba41c683d302522ab46f940a588c2389204fc0350056005c3a4801d00f2003c02284a500a6293c03580a30f9a3b0c04f872f01b2029409b80cd21ca2a7c6cf8d7515422f7c36c858d10ba207c0cf830f02620cf422285aa814b014c00b8035149e01ac051800f1d86213c00380848147001c854853f001e3944682803d0f22364407e409f803a01e400b8035008a12940158179153e35d42c686d91b3e2f7c5b18aa100d6014c52780070e92003c42e873b013e109c222844303420cf4993830f1e9e207c752409f803a01e400b8035008a12940bc8a9f1aea16343a48d9f17be217439d86d91cc62a7466c806b013e207c2d586630d0e17e204fc01d00f2005c01a81790e92367c5ef885d103a001c527805300d602168548d8302cd01ae01a8045094a005c007801d01d21eb44bd8a9d153e367c6528d7516c62f7c03582810b1208d42a586ae80d7005c3a487ad003a00d44bd8d9f17be217403c8045094a2a7c6ba858d0e7644e4550800f09fe3a8c1a1402b802e003c003857d00a600ac29083808057007403c8017006a00ac1658a9f1aea0114252858d038e367c5ef80eb001e15f43a4850f0f5a217440e819280a700d45238016808b00d47268016805700ac020c017001e00d40038521148e05c2015c017001e001c2908ce6802f003c003802b0f2e005c05f81c1266a079402c8da3214a10d201fc9250c71005e00e803f00f6001c0158797001e00d400b80eb0a1e206454e8ca51a7a02fc3e68285032a01044748581253238ca020c035002e007401f807b1032367c5b1850f008a18ac0758a9d194a001c007802b017e1f341408cd91e0a010425689250a2e3e7456a8132808b005c0758035003a00fc03d8819153a32942878007001e00ac05f87cd0502) (ReplayFast.packedGroup 6 0x169200bccc10ada02d42cb8cbf09d6139c19d4007802e001c69e856f02d200ac29b88071d96465c051808505be0b8415182510e8e2fba015c0071a7a042400b80cf02d2057c005808900fa00ac060856f095605ac09480a30e820b8433d8d3a82d702242b78d3d0016165c765905f0a4a11e429341698ade34f488c819d10de34b43a38745043d02260b28168800f002c00b80cf095600ac003815f02ca1dd403e8089016a007c0a2801d1b3205ac094874100b634ec60b8c211e0a336456383e3069105ae00b80cf001600ac003815f02ca022405a801f00fa1dd46cc814509561664765854b1bda42e421b8451089a0c4466980f30e82436c69d8503183e095c1af82370c3e2a3205ac56d01c63b2a044c00b00fa1dd425584fb0a6e14d482f80f30e82016c23089711f82305c6108c19194a3c1466c8ac71cc60e941a38b870111001e00b80cf005605a405a800701f2092c66785351c5a36444a885ed112e334a003c00b005602d400f801702d2033c0a2807d003a1dd425580070f9a1f543ed886d0df22f5440e8ed3050e17242ab810d0d6219bc69d4007816a005c067816900161dd4015801f095632c40a2807d003a05ac09480f30e82016c60487f1000e34ea0b5c0b5002e033c0b4802b049614d47168ecb19aa37b2067c17520d502d6015801702d2002c3ba856d01c6033c765859700fa13ec29b853520be14c407982d508c211ec23b8125016a343400e901f205236744b28741110625c402d8c17183232947828cd91cc60e941a380899bae02220b4d04d0fe61ffc64f854310dd005e00b804f147a057a09bc56f1a7a002c0ba81e7195612c46e784e909d636940b441098ade038c0c680db1d960b84225847905fd013e2b78d3d001644644378719005e1fbc38087470e8a313c6b9402f8f7a1eec016c04f146d005e015800b147a03e40af819308b6333c3ba807d12b2364400f81450496220c084802d0a861c0c00b402d801621b4017886e802f002c00e881d14623b4c76585c909f61f8c0b58016805720fc0b3886d10de00b440387f31a5a1d1c09b80030056360a09bc56f02ae45ec1a5402b805a0b340b3883f10de21b46968743026e00ac397800b00fa201c25587cd0182000c658817f0e8203cc02d89710fe23024003c59d000d05fe4ae8167107e21bc4368d2d0e8604dc094853502fe3b2c2b18a2907120832016c167147a03e4816402b8e32002c01681a102ea1e84015906a86f3129428780f30b122d7c5ae8b611e0a38145508375064e01f414491e086eb065c3e3436980fa185a1b3ce6506a90d961d0839f0ef20d5e3d48299198d016629e805884b32c14540833d071a0f5202cc1a904b2218c02c43558b8e43121a8cab9095e17f21a7c107226d0d260798f9b0dc20d1e3ea861b0ccd0ce6071825b1e9214c47d3432982b2041c4ad8cce864f0d843bc83a48613059c3cb8ddc860f142c7e9430589fe13b2181c1670d8d0b6e09e8dbc82b7056c16d40cd845603340bc409d821614fc07d8e5105461834500409982be11a406d810700d604b416a809d09a602bc7d9804b013231ea17ac7a905d632e42cf8bb685db21cc3d483b685b7041c74d40d18ece034216bc1c91bb10b56096806b09a620b2169d1391666098a05dc0f31c6a095c11b813b0412187c7698ba9017617241b38af8859b05946ee8c9f0fe63eb212bc25716610b2e0af8966855f168433142a7833600e214fc16712cd0a765bd8c80852f09f48a38289184e13fc28590c0851304e48a94287828a1dd476985cb01ce0a1c5728ae3174a39e46ba83770a3a0f8c5334287858249843f490330c020a0e73c8ac284fb04fc8254277800a2d22138c1a50751098e0799016811303cc85880890fb62be45ea83651661082630f820884bb171c3af81cd0e7d039e30f91550276039a12bc04120662b0c73c8fd10a3a32da0aec15d0cd2199c584859d0c362cf20c4cc191cc63f420c1c9251e0a336428b8c0502b905460a8818280f704cc0c4807b02da022c0a8806a812f122c781813302ca1e540c085d7012d09562cf82eb1035092e005801f0386134c7dd882d025908b607c9136844b037c1af83a4812f059404b806a841304ec34e41f5827e37da0f9c1671f6107be3fa8cf481730e9433380b9239500be38c802e834305d40d0807b02da022c0a9806a83db3f44385408da0f208dc65b4003800602320f5c003074d07a6001879a805b000c016414980060522082c0030209079e00188f483c7000c0f341dd80061f9200fc003003d070e0018990815f000c05741bb8006138a043c003010d06a600190568213000c08441a180063a1a0cfc00311b1064e00189fc8323000c0d4418f80061d320c6c0032571062e00190d68313000c1da418780063c320c1c00322910606001902a82ff000c802417d800642aa0bdc0032011054e001815282a3000c0a841578006055a0a7c003029d05e60018d5a8217000c085417780060fea0bac003082d02560018094812f000c04b416f800605f20b6c0031d7905a60018d7e82cf000c368416580061b8a0b1c0030d99057e00186e682b7000c647415980061b4a0aac00302fd052e0018188826f000c69c4135800633aa045c003011504ce00184008263000c0c6412d8006063a094c0030821048e00188e2823f000c68a41198006))) (q (q (ReplayFast.packedGroup 6 0xddc217808f01d21be411c8cef14e20aec0e482010e160d4a047c76b0fb6066c7e8851d25ad01fe5708b1f05760f6403f81c906d64a1a03dc02b04a6023c403807b0343025c43585430f2222f44ed852b1945025e67a89e9028e344c2bc8218811f00ac12980450e82001c099850f01e6025c0d0808f099e1e5c09a8231188225c48ea8c171842276c7828b67136226cc1d2858903ee0d6c1928d1a834300ac660408f812e00ac1298045000e143c3a081a1011e152c1ca41ed983625c20d0c50f0e8203043ed8971182e308460a8f0519b22d9c71f8589015a06840f682b1055a172434f40ad8a1e03cc1d284dd075221d41798915237602b44d141ed83da0686079850f15ba2c6c13d83a90332065c8ba91ba818303cc2878741023e25c460b8c21182a32947828cd916ce38fc140815d0182162208fc0f30a1e153c24a92c50b11025e0158253008a03cc003850f0e8204cc2458097023e1e5c09a8231188225c48ea895f182e276c78289b113660e9447481f706b628bc9004097812e001a08fc02b04a601140d0883f011e059c07089690d76341c30c898d04ba1f3408f8cf520fa18f4135425d81e61d043338cd904b7305c4b841a1800e16140158253008a03cc287874101161f543ed8971182e308460c8ca51e0a2ba473183a501d208e41b180fd04f503a6247849b0ee22cc437c882b24c6039c020408b891e03cc287874112e2305c6528f0519b2125413840458342011425c8ca310fa15cc1b989eb09f228740748d2b1a321ef412f87dc808b0684099804501160d646208e0113ce47543644253948a001a125c27f0552083a116c00501ba1fda106c82b04b907f600280dd050a39fc3fb41ed85620ab43f141a185f60bf417c812312ca0c8a07ec1fd120d0306156842e8057001c01580fd018207b4253820d1a7a06840af80fb020e11a463d819d20a621bc03e872f0e8e1d1428780f3043e152c2c48b5f16c22d9c7828d75154230ec17a8327013a3ccc1778fbf08a5083607e81ed000e129c060802b0342057c07d8107044e15543ba807d02f6201c436879f10e2207441f87030e3e1c740a282c91da613ec2e4822c82f701f42aa820c81fb030404440998e2a06c40a7402b800e03040158d3d01fa06840af8c7b033a11a4075886f0dfe1d1c3a28dd1013205ec079850f05aa04940a78011043e152c2c48b5f16ba2d9c7828d8f05ea3bfa0bdc0eb02f6333c2698d91129647ec44b8a611e7103f60b283ff03dd027625387751b9500ae060800703da129c0d0815f214e00ac2aa822700fa03f4403879f10e2027443687030e3e1c7440e883f028a42e418882c909f608b62c48b5d16c238fc5508f5d0fc503f6853807d0eea155425380fd041b03cc28783790b122d7c5ae8b6116ce3c146c78d7506ea0bd410a82b51dfd03f6853807d0aaa129c07e8ccf028a364400e8883112e224c1438cd3105213ec2c48b611aea2a841064227a04e1fcc3ff85430dad08363ba807d228e44e41f18f148057068401541ef82ca41320c7c1650f2a094c0c741ed8342070e0af80ea8343292c0034183885e2f520b5c65d0cb21fa4140413786ee10bc450892d0d35031e11b813b0c3e2a245d0869a8183290400340859a7a361c1278d728057057c666401787da28d451d83732141001e0058007002e0c0c19c84bf019e01f4015812901f21d044b88c17184230647828cd9160a398c30b80e50182115493189671a7a0d240518085100e162a060c00b00fa051400f80f3003a3f2c1a4402b84b615a42b1905f0665005e003800b002e003c69e856f009e04dc492810902be059c0b2807d12e2305c6108c191e0a33645828e630c2e115493180e506923ea405180850b16031c43284b5136d005e005801702be059c0b2802b0252038c0ba801f0e6a0302015c01702be1c140b28167000e002c7d4817f0e6a03cc28d802b00fa25c40608c17183232947828cd91cc6141c931815c8057001c0bf8fa90a3603cc0058735002e057c382816502ce132c0f3854b0ada05146048971110e305c6108c15194a3c1466c8a811c7e13241428a79163a246433483db085e340418e83f6802f001c0058cf70f9a005c015812901f2038c0ba80c1003e07bc7d540c180fa24944b88c21160a115430b8c17194a306460a80f30a360dd460490db050242c459885cd011900ae00b800719ee1f340058fa9005603040bf892501e6146c16a824b1942049441f818b182221bc37e87bb04aa25c40b58c210a962a0477f417f97f63f0c716416b8b2e274c1d840c1802e002c015807d000e3ea467b87cd0ada3f7c1168597124a03cc28d82d5197e04940708971003a135c60b8c2103063294582899b132d00ae0038fa9002e002c1fe84cb044e339c49280f303ce15b46f68457005605140e1805d0116029c69d801d1832398c0b58029018105ae67b87cd0016304443787a30eaa07b43f8402b9f5248640014017800e33dc3e6800b03d635343c9870510de207441d8543266a1c0c66088c711d6005c09480e312e203cc28d8145182e308460a8c090b8632844438ae9150238fc0e682eb05ce1a7c16190150baa15649774017800e1e4c4378cf70a861c8c06088c711d6330441d9335103a353400b8bfb028a34ec0e182cf18420174582802a8183158c51788e68057002c5fd85970916) (ReplayFast.packedGroup 6 0x48c34f80112371032603e89711832398c93184a518422c141a18ae9103a239427f850b019234441778617021e09b40a340c9903a05dc8488d03024a0b0a047c8c700fa1c0c52284a5110200f444188951a4210d43968461032a06fc06480110aaa051404780e721721d9c542407b8056001c01d8a4500fe2744021807b146e28ec4ee89e71e2e22041e18883112e05dc09b87cd1a5a284c3978a010772034c057835b006e051c3b380e909fe142c06385830065031e28584ff00fa12945c08b89194a33645638b051e660d141a18113062a347c49382ae80671cbc0a3876700fa039408180c70bf6193c2d087e90e1636f465b88291c6a2bbc08687b5062a00ca081c72f0b8a172445087530fce20a411d81c7169e2b8415f40e98e5e350c25281030b12154c0b591bb086e0c1c21a8ad708f2398c67d85c501d105ae2a9807d094a2be42e480c701d236f45c08b89032e3294563824a820701f42528b5f16c2040c6528d75154217241828307068a044c1a1414792e24b6c40241378056001c522804310d503a603e84a501ca17ec32e85a1018e03a46de81992375040e5af8b61194a398c0b585fa819301f425287030e5a06540df8011011e1d9c064858901d22e245bf8ac71c7e083c0e482b3026d03a603e926301d204ec15c82ad05660504537820f125a1be456387d5169903a603e80e917460ddc450869b0c9e17ea074c07d1aea2a841078343039204dc6ec8ba1260a329432c824a819301f45ae8b611c7e35d45508e63041e0d0c93181c906f604dc6ec82b52265023e03e84a511ca25c46108c1518322b1c5828e3f1cc6083c1a1926305660adc1bd869c80ff00ac021807f1076150c3c881de80ff00ac021808b136e01ec43e807e811734b44d88d2b141e276a03fc03b0056219c682868502c901ee4d788af1475010e67a80290fe627a450e8621146d00ee0158ce7008600ac003803b0083291414f403b808600ac003803b099e02fc09a85750cd900ee021802b00763ee41298807232e33d44f485d3028d00ee03d8741000e010c015850f148a00ec0208c411a76279c6108b670b12119416340418056010c03d8007148a00ec044850f01e61d0424d848f1a76305c60c8ca51e0a336473182251f360d1c3b88b3107de010448d92630df101ee021802b04a63104037cd3d13ce388c6d18a371a5626cc696887d1439010e0158ce7005601bc02181f280db133c045404380de001c0158a450086001c03d855500da01fc3a0839480ff01bc015848b00fe022e3cb813521aa322c2a1886b100e4cd43fa89b11ad101fe036806f000e01ec0158a45011201fc021c4fb008501fe0a2874100fe4364259407f8e82126c247808f1e0a08940a287711662010469d801d182a306471f8e6306ee039437c406d80de001c522802b00d901be0158cc100de001c287874100f615541ca806f00f61d04079807f1f363c1412d407f800e00ac037807b0e82291403f8309091e126c079850f0ee22cc45c9808b027204fc65b85a1011e32947828cd922c60c9c33287d50c5d023e3a0825a811700ac003806f00f61d04522807f06121dc45eb848f09362cc4079850f0aaa25c460b8c21183232947828cd9158e2ba47318225075201040d280e50faa1be40db875f039a4a4a03fc48b000e01bc03d874101e6143c2aa802b028a023c03f8797026a08cc0ca825b194a3c1414283a90f9a10ec4fb822280ff1d040a2808f01161f543ed807e811f03cc7cd913f096501fe2aa8d3b1a5e03a2037c02b198200ac03d800704a6032403f80870aaa051403787810ece023c215842909fe16245af8b5d194a09ac71f8271237d023e03787670f0205140438555011e142c10c8ba917462e945748a8107b20f6c0818319115238d46b88d59041a2c2c611836f1302039c37788290df108663b38781028a021c21782770432172434d864f04ba2c8473185f70bf61dac0398067125909761ec825d07b5086657c821884ef05145708b1f07b20f6c12e8102811f05142aa858916be2d745b08ca51c0a363c71f8d7507b20f6c1bb842f011e172418d869b0ca6195c5cf408f8ece1e040868103175e2f542138af30ed609dc18f406f8aaa01bc27f839480df0514043855504b6336469d8c21182a2ba45408b671c7e0f641ed858906ee10bc285808f04ba0fdc03786690cca1f6c618834c80df03bc06e826d00de0aea12ec3190b9238d434d8b0b0699023e30e83ab06da172c385808e8433097c6148980811f198413c866480ff094c01580c9000e00ac043807b04a6023c3c0876704320514247849b0aaa08e403f8ca504d61724138869b17522e8c5748a811cc6498415d83db19de20ac414825c84e3194c32b830484d705146638af9185230d44c089a904be2ea45d18ba515d20834377855b24c1097e6638377085e24a41fb876b0fb61c5a03fc14515c22c7c5c08ba100fe0aec1ed8cef06ee10bc12ec1c904021c2c9824219828a021c24d85550ee23134616887913c626042e4821904ba1f543ed86531e6e03a212ec49b091e38d45858b31028a155412e8ba917462e945408e630dde0f64074834d1052300a12ec377085e1a6c5ea864f0ed61c5a10ccb1f174219fc1ec408f800e161c03d8145000e00ac043848f0936155469d8c171842305460c8ca515d22a0471f8e6307b6)) (q (ReplayFast.packedGroup 6 0x2b8428785892622123c020807300ce080475c8e8a80832e045709263003a2f541fb8205166217ec11c803f8d220afa019ccc1000e00f449f8339008a143c3a0893b126e24d401f8ae116be2e04021854b0b0a153c2a98c6b0082207437986f70066498a021c50f0b124c4424780410ebe0734415851d1fa23ae415f404181e642c473f87ec807f03cc3a08ca51e0a336424a8945017100f60038935007a2914001403d800e24d449f803d148a15b407180b50b2e32fc27584e70f0500f6003893f148a15b426581e68067019c0398abf15c200f45378033007500f611b813b03fa07ec15e403b9d6203d412b40338ebe1be2015c98f1fa2167c21e401da4c608a2003c007005600ec00e8d3d0066057c1658fb90c8600a467b89250a261cd43aa8cf50f2e1e4c8de834f01e61e8c650802f00fa0b4c2a5858916be2d846528f051aea0a048a28f9b042a3ccc1f781d31df21be2019c01d0056001c020801d005600cc05f803d0132201c99a8e3303ca26c42638da3010900f6003802b0066021c3a0801d0f2e190c0b28971182e336405f87cd1a7a03cc52288e90e5e07940a387ed19f600dc44f85e88067007401580331f72094c403919719ea09444f485d3254d00ce01d8007094a00ac522808900fa00cc3a080f30a1e25c47e088e5182e308460c8f0519b22b1c5828e63074a0d1c799834324c61374235897e806700ec00e8007148a022403e84a51a7a00cc01e919711d21f343978043007e13fc285806f0f021d9c80a90b9068604f40a18afb1606363c34183d506de2c245f18a630b9203fa037c07d12e230845638b0506860bbc751814700c709cc10740438056007469e803d11d226c4037854b052a28ea01fc07d094a23942c48b611aea2a84031403d805600744b38cf5008621944f48da30a762872019c02b003a022469e803b000e15f406d8177008601fc16f91971a861ef413084d3012601e200ec02b003a057c019883f0a92001c015801d006600f42aa883f02be00a4011850f01e600ec252858916be2d846528d75154200fc2ef807d06f20da4799808f10ce1f34696872f2161023e3aa8cf5042a1e8c0e68d7a807f143c07984a50aaa16245af8f05064e2d746c78ca516c2249439a8a79007e145c7ce85ad228a0a141758a8503363bfc758813f022a32dc2828cc7134a2cb201ec15f069d00ce015801d02be00a400380230a1e03cc01d80330f2e0774113886f0f9a249440e883b106a150c38187230e4a00f42aa8145208e08dc02f848b0b122d7c5ae8ca51e0a363c14285ad0a2e49e472a405f93b626cc152403d803a00ac0ee815f0f2e21bc2a187251076008c014803b020e25640a88181246e20b443f8d54806700ac00e815f0052001c011850f01e600ec2528d4d069e01f42aa81450b122d7c5ae8b611e0a363c550832709661692014c0fb11b50076015801d0f2e00a441f816710dd00a6015801d0f2e00a41298126805300ac00e80870e8200ec00380f30a1e29140c78971182e30846528f0519b22a042d69199006600a43e68d2d092a1cbc0ae4029800e00ec015801d010e1d04522818f12e23084540850f01e6305c78291990b5a00cc66c83471f96305471f8b67194a1e5c43585430e061e44420848b1ad6162426b8553051a2cc40a08182803b00740038a4500560c0a00ec03b000e1294015801d00521d045228807023233dc03e89711842305460c8ac7160a2a0471f8e6308aa0d141a180e524c60bac174837b0066025c4fb82090d2e172c8dc8dbd01ae2262019c555193900a600e802b0052094c403853f10d649942a14029805633d43fa82530a7e183a00ec03b000e1294015801d0e8203cc2878029103a25c460b8c21182a3c145b38e3f074a3f2c2c480a909ba46ec2aa803d1616086c46340298052001c01d801d148a00ac0198555007a059433a8866807b15542a9854f0a1e03cc3a08a45094a01f47e080c112e21f543ed8c190abe25fa019c00700760074287874111c900a6003801d0a1e03cc3a0803b094a00ac3aa8cf50f261e8c03e88e51f8205ec02d854f0aa6030405d8b310fb620ac5ea401d800e00ec522802b003a152c014805f1a8611d46a889d109a215fc21b844d02ee023c4ee89e71456231c01e87cd1a5a1cbc1dc8a0106b6034c0578037028e1e043b380e9018e13fc019403d807600ac0038a45003a017c23a803d09a1023e4e892431a82347202fc029003a001c522802b011e150c515879100bd023e014801d000e00ec522802b011e27ac4f389e9144a231c19889db0d0a26343c888b3086a1c0423f8752811f00a4003803b148a00ac02f89c9043a351c93b808880f7363c71f83db0d36187c542405f93b626c42964029800e29140158cf50052017c4e789e9115e28ca02fc03b00561e4c03e8007148a33d44f487f3003a152c252805f142e00f427d897d1a0e23942c481450f021d9c5af8b5d217238fc188825e803b001c01d8a45094a00ac021807f1a86275c03d881d1076150c6968703248627744f38a27118e01f4047889f116a03243c08767021a00f450f8baf086a13ec579846101ce16242aa81770d96049400e87e30fce2f545d0823b0faa2d3a073cb5d16c238fc55087e3068605140a08320819301f440e84a512e2308460a8b051c7e0d0c10480c90aa615540bb8d03024a) (ReplayFast.packedGroup 6 0xf6002802b009e000c0af80eb094a1554287858916c6018c00380511a9a250c0798b5f1e0a0c9c5b08aa11aea2d7470287a9198e00f402a8cb680c70514079835f046e187c545405580e2393a028c94301e6143c25285550b122d7c782832716c235d466c837900fa1a2c41588291e66245472d4037809e000c0af80371482008a020c00302be07bc99a883b0ef621ba01bc005009e1444492802b0aaa001c0798735006630246508037094a16245af8b5d16c232947828e0514f2098c1428b1d064e0e941d4819b1d620f1c1e682eb05861ce46bd8737165a0104598404f8006057c003893501f2333a01bc735124a146c65080f3028a250c4a08555094a16245af8b5d194a3c147028a7904c60a1458e83a507520edc1c2819b1d620f1c1758739152900ce00181c28057000c0af8007126a041c66740058006057c003893501f6333a001c005000e00ac49f80030016059c46b402b800a000c00389350afa00cc01580508067000c0028d3d0afa036c17081e103ca0b7c162917d049a093c99a816d212615040bc844b04410016001800b000e001449f816705a100c60b3883f0a910016001800b1496001400180230f2e01b40b2802b100e00cc4358d6b0a861e44295402b8006291400540278c9a1a62002c0030016292c001800b000a059416840058062000c3cb80050016143c0798741000e24d45228227061224dc49d80330916131c6b584bb1a0e27ac68c8a3520ba26bc6968a1b09ce1e0c051814b07ea0c2c197802b006e01546528f05045616b41d28195004e09ea019c0030f2e49dc0e2808b10d6150c3c888408063000c3cb80050016133c09a8231148a31048ea89db136226cc0fb8009001a04840f14005800603b40434003800e000c69e8005021224fc0b38017809e05a2002c003000e001449f8a4b000e24d40b381870c8633dc3dc8cf4800b000c5258d3d0afa036c17082df000e24d41f88a3b0f9213dc4d88e5919ea1c04006919704c22002001c007126a000c0198005127e20fc0b38fab10da4cd43a2874311ba0cb451940058ada038c05a85970a6637a4291847708f64d22001c005000e24d40018033013602d42b680e30b2e112c26a843308ee11ec8088031146a242c1c380170a69010e1f182aa80830a141408197011900f6255814100ca07241f18b870ab60b0a001c007126a00f40198002807b00140038935127e04cc525856d18de079c65584b109d6387c27385bb117e4042019ca4b000b001c49a800503e6008c49f816502fa00cc01e8a45100e025c43585430e061e4442088bd12da28ac94f8a450e82129403e893b126e24fc49a80430c2a12bc020858916be2d847828d75154216b41a18455035e083c44c82d680831d2c3a084a50a9e154c8dd804105ce037c7bd40438e8201f444182eb143e1a148b68cf11a260e2c57e80a31e0a0fd41ad83a080831d0449d8937127e1d2c8e58e3505ce115458983a0807b001400381f3127e05f449a8a4502c100ce002800703e624fc0be8023148a201c0d04005807a0014181402b95fa2d7c19f858905d60b9c2a78732800b001c019803d127e0ce4015850f01e61d0401f80050cea0f7a01fc23b0faa0d1c73f8280805700f40448033007a001c49f8339094a24ec49b893500561f343ea8041000a13ec0a64005894a01f4022893b126e24fc0028cd912de129403e8045007e01bc5b08b890b122b1c582854f0aa64c847928bd480831f5403e804501de037413a8eb1041e2b0c5808e79068a498c021403f80fa2a84731834524c601bc06e8042800b01f42528afd16be2e041a183450b12498c021855317aa0014309402b92de24fc0bb802b0a1613fc2528937007e336402088290476186c5a7866113c6167c3a58c48808301f4022893b126e24fc0398b89158e2c1405e8343128a4244031403f8a1613fc03e84a5127624dc49f8abf15c22bf45c08343068a044c84885830b3e083c2fd8269007d00ae03e84a5127624dc49f893512de01046528cd90056153c2a98081045a01fa040cca5105208ec30d827f169e066433b89e280ff01140398b89158e092c81981990ebe1b82039d26307ee3aec33040459e660a0c072402b926e24ec4b7807d094a16245ae8b611c0a35d45508e631e660d1493187ed01de037402188290476186c13f82bf03fe00aa021c3f710220bc2020c07d094a2afc57e8b5f17022e8479983430b12498c185854b0a9e154c67081250246004402087ed173a2b741838d790501010606e91b90bf619441fb88290d3100ce01e8303007a001c49f893712760ce4022874101e6143c01987d50fb633040208ca51e0a33641d280430a9e02b43a591cb237608dc04040438a1e03cc0218b5d16c23814731806f00e6019c013827b03f63a2a037d26307ee0612021c50f01e61624988848f008601cc03382072445010e28780f300de1dc4189804280df03cc11c836304f6082c07e8ff90039010e2478771008630e437c8b7f13521d7c8224041800e24fc49b893b007a0ce4022803319821f6c3ea850f01e61d0449a8b810082152c2a7855318d62074021807300ce01bc2cf807f0ebe1e2203fcbd5125a2cc448a82f3173a2c6c1d4406f927624dc30a874b11422f5461a875f039a26a45a04043a4c62f541fb8cc7166217ec179868907523f3448a404196be)))) (q (q (q (ReplayFast.packedGroup 6 0x172c6794025803e008c0178d4d06520d3c01287cd192100ce0018749042a2b0415f4025800601f400f8243094a001c3a4810117ca2f7c5638b051cf200ac607894f004a1de41a185ff11563762017c003003e291c1214025800601f400f8243094a001c3a4882710ba2f945ef8833158e2c1473c80df01e2303c02483428047339c00fc0031492005c01280330046007c0824023800600cc0038023002e1d043a487ad010600dc017885c806f000c003802300661d043d680f31812005c0418025104220944b88c17184232947828cd9158e2a043348667006e00f4032883d046e02cc2ac8ec0807b000c4128821000e03cc3d687490d6229a401dc19b0df100de00180070f5a098c41280f3181221dc43a83610c4a0e4c1d1803712360cdc15883d4806f000c4128821104e1d2460786b116622df437c85d90b522a0c65b4033800600940118017000e1d04071817d0f5a03cc0198bdb19b2199c30c803703d6058c07089691e8e1aec35c88450bc6178463e832f096a413a01bc003002e05f43d680070e8203cc0198bdb19b2199c652849504c62f7c60d8be515d22b1c782856d01c6008c41380d1148625c449a893b0d1e00dc48f919906b613ec1488782806f000c00380f30f5a1d043a488790172356424981cb129a2cd2019c003002e05f43d6856d01c61d2442e8a43103a209c8c380e1006e3d1a012c003000e008c00b87410e9201f401d8033007a010c0208be517be2b1c5828c1b1cf211544b8894f0bfe180449e90f1095e2dec7d080248087000c3e687bf016d0106001803d00fa1d240038d990e822174965882100821fc42ce89330df225c46108ac7160a2a0422a85ab1ab2084415a84b28083000c01e807d00661d240038d990e82037c078804112e224e44998601131e2e243178b0515022e3422a842d14c6155c1ae81f48083000c00380f101be01f43a48c2118322b1c5828e6308aa039430085ab1d62084201ec00300fa1d240038d99002e1d043d680f300b6020c3f88c0912e216745988c1f17c2217496592c88067005c019801e8077000c011807d000e005c3a0874901c615b40be87ad01e6290c3f8859f006603844b48f47006e207442e8bdb17be336460d8e790cce25c42ff88f7037100de51c8f0713d6417c88140338006001c07987ad0e821d24413803190662172011c023198100be0f68bde8047000c5218007002e05d47d480f30f5a132c3a08023005e30240198bdb17ca2f7c6528f0519b22ba460d8669128a168438791b70a9600dc4128031007500de0038741051209f453780b112e100ce0018007002e132c5218023005e05d47d480f30f5a1d043a4885d25962084018803309f646dc2a5803b173a2e5c01b8add1cc621cc2cf851d19021fc45bb8b7d00ce2cec1f58a6e8077000c41080f30f5a1d0433486670b3a24cc7b989711c2e02ca01bcb9719b2398c60b8971127a43c4499829c8067000c410800701e61eb43a08749006e2e740198add0b3e2c7436280670fe100de001882101e61eb43a086690cce16744998f7312e24ab458e403380062e7466c8add182e456c3388970806323ac620402f82ea03844b48c791e8d008e0018007002e05d47d480f30f5a132c3a08749104e21745ed8be5194a336457482630cd2168401191b7037a152c017402380061eb4003874101e61d24413885d17b63364333861f0cd216842ce879d194a12545ef8e7917ca2b1c521801709f6417c2308fd1186e00ea003c003000e1e3c0018a49000f000c01180070e9200c412180fb11b606ec6a68171094a209c03e8555028a00cc085853f1402479417287cd02022f945ef8ac715d22c145b38ba51cf2085c688833d0b121c6c4a7844309b64052019c0030aaa1d243d6885d17ca2b1c5748b67052e1622018c017025205fa017c1450709008e0018023145900ae001874900ca179a011ca470005001e00392e3003b39340014017949e000a003c003147e339c002ca430007001c49a800302be007469e886d10de001431d86d70f2e1eec02340058056000c0af801d1a7a21bc3aa8017000e24d40028033094a008c1658089033a31ec03e80f30a1e1cbc3a38745043e28cc2a589e70b1223745af8b6116ce25044a18f051aea2a8461d88ef008a027417784528047000c0af801d002e2904002800302be007400b8511124a00cc2528d3d10da1f344378007126a3ee467a80f30a8a00bc3dd854b1b4628cc2c489d313960a2a00ec00302be013c00e8227148200dc002801d004603cc027802b0006057c1138511124a155481387cd000e1e5c018886f1286051440e883b106a150c82387030e461c9411b805f091616245af8b5d194a3c1470282850a2e16b435083b6806f0074001815f044e013c5208ce68047000c0af83ae803b013c001815f000e00140158555006e03ac252803d0046201c020886d0f3e21c4824807d103a20fc38f871d1282250c16484fb0b122d745b08e051542398c688805523c2091400e403d8006057c01b80eb00560014027803d011203cc28784a50aaa16245af8f05064e2d845508d75194a027403e81cb039a1c8402187d5216100f601e8037060500f600280f30056013c287800302be03ac25285550b122d7c782832716ba38140038943028a00f42d68fcb07520edc1c282eb03961a44663808d0575) (ReplayFast.packedGroup 6 0xec5c48b0508a900ee001801d00fa0d5201cc003003a01f425280070e922ec400f8ea50b1a2b0c5d28b011cf20cf44a783d1079e009200fc003003a01f43a4830f0b96007c19e40358006004400b802b00661efc854802f0a9a007403e87c10fae2cc45ea8035158639e41aa40358006153459884af003a01f400884a50e92085410b803703a206bc5c08b8905320ba47828b050db60e7a019c0171a9a000c0038011002e00ac52390a9005e0074252874900fa00e442e8ff3006a207c2a58da30b1210dc5ae8b611b1e35d473182170b5617e4349869120c24a540194039803a01f42528be517be2b1c5828b671cf21624315854d08aa00de001801d00fa0044252800706a22cc201ac0030022005c52390a90e92217440e91e3146d00ce0018b31095e2ae400e807d002212940038749042a17f47518b81171233645828a81067a261c1eb402f800e15f406d8959020e39cc6708d0d22be0b7424182d88057000c00b8a4d00060044011ca47003a001c0b880530a7e03ec8f28ec3109e042c50080352152008c51b80371e82093471440118006293400180110056143c52781ba8057000c0088007002e360c0ac818702ae214478785c5003a12943a48a47008e01f4014854b0b12428c5b04029947228ec70189e90bd6003432340118006293400b801d005e353403e802917ca2c1430b80030022007425280171a9a01f43a4802917ca2b1c10b827317be39e44a78215228e2e945828bdb19b2142c27f802f0f5a001c71a8d1f067a0c441878ea3202a18a43fc88230b8e23b434b40298006291c00b80110a1e1eb4003874910ba207446680530047364401540118006007401787ad094a001c00880f30052008c5ed8be5194a3c145b3916304c6456c2c4862b0a9a2cc45b88acf00ee0bb42d74023800603cc00e87ad094a001c3a492971fe600cc55f8b5f004618ac0cc826305ce0b4c01c8ad900e2019455b8b1723e900ce00187ad1fe61d2494b885d005203cc00e84a5000e32947828cd922c6456c19385c30df22f545d887a915a2331c5b789430b5e01dc331854d0d0e1a342c4807b16b900a6079801d094a01f40148bdb17ca3c145828b67064e16242a685a48053000c00e87ad0e9201f416980f3094a001c94b8ff300463294782915b05020c9c37c8bd515a23b1c3d488a10e42007e2ff8683160500460018a47002e001c02980030f5a1d240178a47002e353400f885d103a3fcc94b801d00fa00a407d84a5000e0114092814f013e004401d8033085215342c48b611aea2a8473180488067000c00e807d0f5a001c3a48033033244e455f8abd194a0c1c13f82a101ba08d45668dbd1b0e0c3c020401f8006007403e84a50e922f6c5f28bdf194a2b1c5828b67174a39e48a391390b1218ac4a7854d1c6a2bb417b833d07a20f3c00f40458006007452380171a9a01f407d802f0f5a1294003874910ba2074022862b00762d840578d7523420b82022c0030f5a3fcc3a49297003a01f42528007008a10a42a6858916c235d45508e63228e01267998215129e3a9437c830f15e20182022c0030f5a1d2442e881d1fe64a5c00e807d000e00cc0cc9139157e2af4652830704fe0a8407780dd046a2b346de82e3061e050c020c1c7238100ce00e84a500462cc4652803280771184186862b10fa2d848a78a00806f262422484f5060210d2019c0030f5a001c5678bd503360a82017c003148e005c3d6801d094a001c3a4857d12b2056c0b8807d01e6143c169802b103a21745ed8be5194a2b1c5b38281042a162426f85e48057478c51c401d8006001c00e80cf02ea15bc2cb8a3f0995007e00187ad000e3564598802b103e208c00f402b8d3e1a742e580ca804b1a7c38d81d48047000c0038749157e2d7c2c4854d0aa22cac6ac8ab5054e1be200fc03b0155001e001801f04862934001801f0486001c01280371b0600ac4928d55119a279c011881d1b0a307477089c90afe139450c40238006007c01b8d83000e00ac4928d5513ce402c6a68023048600942aa804906f21f348548a17012230f2015c01f1a9a000c019881d003e00dc6c18243000e00bc015850f02e500ae001802300fa00cc4128821003e090c2528007004a15543a4858916be2d847828d751cc60894015811c8067007c0228cdf0006073402487c10f5a007c1218023094a001c0128555008216340198139027e2b0c6ba8b0116c24c442c484fd0492254c56582e9085a0c3419e40458006007c02487bf0f821eb43eb87cd0486001c5d88bd5008a029480040458006007c1218023094a001c012855500890126001801f0486008c252804700fa1d2442e8be5158e085c0128555000e0de45b39311181e162480084af1f4239ea023c539000500de00f80371a9901162c4803d16ba381413e403d8b122d7c78282250b5a36f201bc003004a0514413801f0486008c25280070aaa1d2403e803d0fae1f0401b804117aa3664800858916be2d847828aa1064e1c82020c003003e090c01184a5004a15543a481cd20e62b0410a403d8006008c03e8025028a209c00f8243094a001c2aa874910ba2f6c5f28bdf19b22b1c5748b0516ce2e9473c802b042e0b0483993110b121c6c4a78267100a13f41cc9015067900de00187c10fae051400f8243000e037c07886551d6212145728ba50d32)) (q (ReplayFast.packedGroup 6 0x1c00280950022004c6738499091a0064079850f0f5a2cc45678001194a01dc08882848003001c00180050022004c0048ce7093212345988ab902f2029c04a801901e6143c3d68bdb0cd6076c000828515a62b5c3e38cb7061e050c53b40018006001c00280950f5a00440048ce709321234598800d0ec62bf42578179014e017400c80f30a1e472474980010036206c3bc87a9022d0036002800700061eb40088ce709321234598809517b619ac5c0805d252e23245ea40098026004400c810712b215f406d8ce119ce00748e289b3135e013419780d90012003409040138006001c00c850f0022007c0098ce6803f000c003801d003203cc28787ad002235346738021023e008c21b801f17b62f945ec8ca51e0a33645b38281163a248c2c48553055a0aa48dd8b0b06e2247c1cf8af91fc60c5c53b401f800e000c002801d004610dc00c801119ce1eb4010811f1a9a209c079850f259621743b1801f1aaa154c475858916be32947828281050a2c743028e1505d2390a011c0030022256468391c5136226cc21a89eb147232443db88528043001c0028003003200446738d4d01e6143c3d68499091a00540108bdb17be32947828cd91cf20a1458e80228043000c00380050042004400e8d4d0032339c2c2848d0932122c41380f30f5a4b2c42e87550ec6007c26b8239060a2b4c6aa8e0513ce475415f8a19038e3e041324021800e001400180111a9a00646738015091a1264079850f0f5a05e4053802117b62f7c6528f0519b239e41428023860a248c71a8b31161612bc1b8839f05d23a4c3b18db48043000c0028011003a0d3c0aa817919ce122c4ac8107104e1eb442e87551aaa23048ea838313b6013475f401f800e000c00c80f30a1e2cc46ac8bd5189a186c01f832b0ef2278a00ec003148e001a00cc007000600145268086802f1c6c93d8024801700140da800a8023000c5278006801f00140da86fb03523b0c066400b800a06c48e3814f102d001e0058005800e0074008856f000a21440ab82e1001e03e40ac8f0f025a01ac02b860900420282007c0031492000c003800510a200442b7815705be062c007824f197e290c7aa400f80060044002818b000e290c36088c70006001c008856f000a062c42881090f8a003c07987ad003a1d040ab82df046a0b840e3807d12e2305c6108ca5158e0a042c684fb0a8d00160018007002215bc0028019002e03e48d540198022005c07c819300061d243d68007002215bc00b80f90b2e00740028ecb0896135423d8479043e207442e8bdb19b20064079892315be2f7461d8bdf1cf22f9456391c70e0612ac03e83551bae3f442c6894f08a500660018007002215bc00b80f9000a432c765401780062924002c0170056004400b8d4d0032001c00f91c7000a2034486401f8046007a015c0031a9a290c78b40238022001c128824f18fa32fc359401980060044003800f002e35343a087490f5a00640158003002e00446a68a431e2e23ec011402b903a21745ef8c1b1a75008e0018011002e35340038a430ade164c65f89eb025e286200cc011000e003c06d80e3016a06346348cbf09d2006200bc0030022001c007856f003a1d2403e801701f207a47658fa90b2e1efc49280f3197e13a4275801f103a00c200fc007002215bc0164019800e00442b7814905ba07e4004804b024201e200bc003003a01f40088007001e1d243a08017008605f449f8d3b182e308460c8cd9160a398c30b84550bfe180428e8fd1129e0d5407285c91dba24b43fc80df05321c2c5988cc713be240200bc003003a1d0403e80070e921eb407988330fe2148494b8ff3126634ec0c481468023000c5268003003a001c00c815710a2004400b81591b06291c0238187215241f451989e70c8e134c06181308033000c52680030a72006400f8511003a01f4011802b005e2b0c5808e790c2e000c00e807d0f821f5c00c900106aa2f52017c02b0f9a007c00c85110022029400180110056006400e84a500fa1d2410b87d7003e13f42849001006e12bc5c481af160a0152015c003003e006428884fd0a12008c00e807d0e9200ac5618d7516022f7442e8ff3103e00bc2ce8bd50c2e2cc2017c0030e92007403e802b158639e44a78abf19b2007c00c851109fa1424011802f0526084a015c0030032007c28485830a22008c00e807d002212943a48217042a00ac18681d3039e00bc2d085ab1f42207c553885d14b62f941af813d23cd00be0018019003e160c2888023003a01f42528749005e21740198b89173a17e4343821280672c145408259067a1a541c683d2805f000c00e807d0e922f6c5f28bdf19b2096473c82130d1217e2015c003003a01f42528749042a085c00c801f09fa14242c18511004600440039001006e12bc5c08b891cc63e8466c8a8117ba084c42e8ff30d1a1a2c75183da8047004400b90a9005d007e0018011002e008a00cc003149a005c6a680030022005c01580330f7e42a401787c10fae0074252874900fa007c186862b16c235d45508215042e0cf40e98018803f000c019801d00fa004400b802b0f7e42a401787c10fae12943a480350b122d846ba8e63042a085c1aa8011003a12940038ea50032007a01ac0030066215c00e8011002e00ac3df90a9005e1f043eb803505ce00e400e802b00fa) (ReplayFast.packedGroup 6 0x7e00180070aaa0514413801900022ec482080171bee1ea401e4015800e00140018009001a15540a28019002a123424c835520f5006e0038003001a00644138009001e004c7828555028a162442d801500420d7400d85c7003e0e7c19a83d321fe0d5200fc6550cb6376a00dc0030f821f5c0a2882700322ec400d8327074a247c32c8af91142007a00dc01901be03c400d40218006001c0068019104e007400485550b120054007885b264e18ac0098f050f821f5c0a28001166238d40108acf17aa2b942e384851a22075c124829906be0894193891f0cb22be400fc94304dd004e003800500061f043eb8555028a209c00c8ae1163e2d7c5c08ba1090a18ac2c4932720f6216c00a85c7004e17e2007c007001a006400e80090aaa05140078f0500262f945ef8a8116ce18ac2c49327002a00841ae801f20c100860018e79174a00240068145104e006471a8d59002e30b43d482eb129e17044c184ee8027000c0038005001a00644138009001e33642aa8145000219ac42e876300262d747028d8f1c7e1214688871b0042186c401842b085241ea010c0190d3217bc2e585c90cc60d5c33040138006001c002882710ba1d8c3aa866b001a006400e8009001e3c140088001215215543158589264e122c00a89db066235544c68d9111d6279c51a801309ae0d7421a847f046221a40bc8195014e008400d80f105d2168453940218006001c00c835d0aaa051441382471a222b945d28b2306ee007e6fb83d312860cd41b2401b8006001c2aa8145104e006437c8bb114de0c3c6fb8b21164a2a845d3834105d6005a009c00319b200240068145104e00645988e35165635645ea8c2f189a186c4d589e3169e004c48e89150b960c3c00b8af91746250c5df40138006001c2aa8145104e006414c85cb061e1a645d48b0515020d041c78df6801f001c00180050aaa0514413801915c22c7c5af8ba117b61214688862b264e19ac738885c801b003c002800700060004006400f803a001400480110002006401184c7131a14f40d9845f033e04aa006c57d01b60b143c58a47001d00260088ce68003001c0018a4d002235340038003000a0064079850f0f5a00346528285050233647828009003e00440098ce70002008400d842b085215341ae8241047a162421c8a8516ba2d946c78be1116e19ac8e686628037001c0018021003203cc28787ad001a32941428f050012007c008801319ce000400d842705ce068c1cf835f150a0cfc57d8b03154238fc5f08b610cd61624278861b103e0f2200dc003000e001400c80f30a1e1eb40068ca5050a0024009801b0aa2046c598401b8006001c004801f0042006c57c89430022339c80a80010032143c3d6858916ba2d845b28d8f15422f843358025067e4a5493c82e905b5006e0018007000a0064079850f0f5a0034652828500262ab456680770b3a006c0d6400d8022353400380030012000400c850f16be16242a6801119ce18ac5ed8afd003e03cc3d6866b004200345698ad9162e0094173839f078a0cfa012ce351656405457c8c2f128617244d58bbc801b000c003802117b61eb43358009003e0044673801901e6143c1408285001a069c0d1802506222a1457c823f1761009600c800d0022339c1738afd00020cfa006c0070042002400080190a1e2d7c2c4854d003e004467390150019008600180070022339c00c80f30a1e1eb43d48254801b001c0018005001a008400480010032143c5af85890a9a0044673862b166212bc07987ad050a2f6c3358afd004a1d8c8e48e9300ea0cf2012c007000a000c00e8d6b13d61eb400c850f01e60a04004800116be16242a680110026339c3158bdb163e4a5c42e84f10b46207409e80d5126a0f5a010c007000a000c00980010032143c0048b5f0b12152c3d680f3050208d414281950a9a004400e8ce70c562f6c58f801f04661d544319297109227a42d18a390b4e24d46c883d71106405200fc003000e0064079850f0f5a248c7e68326801b001c0028009000200642878b5f0b1215340088ce70c562bf402e8179014e39f2000c007000a000c00c8009002603cc28787ad0022122c673848d093200046a68015001a32947828cd905020a140ca82330eaa218c3d184390b461ec41cf854d047a0cd46da801f1cc63ab45ee866a801b000c00380111a9a0024673801901e6143c3d68b1f004215341ae800d050a2b5c56c87c717322c5c491839f123e0cd41e983d5027a20c2010c003000e00440048ce7093212345958c2f1c6a2f6c00c80f30a1e1eb433589ab001a0a145698ad917322c5c491802106921ea480a8af912860a3a010c003002a1d8c2ce9054801b001c001800517b61eb433580110916339c00a8001093206541198755252e473482a4001800e001400180110012339c24c801901e6143c3d6805d012a05e405380010a9a0d740068ca51e0a33641408285073e09041748335003e3ab41b3866a803f000c002801901e61eb43b1859d1b6a198c5c48a81116d00360018005000e002400c800106ba15340bc80a70022339c079850f0f5a2c7c0068ad917322c5c491839f123e0ba419a88ac801b001c0018005012a1eb45ed866b1702000402e801119ce126400c80f30a1e0a041428241239a41543b18ead1aaa0ba42fd88eb10361ea445040018006))) (q (q (ReplayFast.packedGroup 4 0x2ea45408e07128249ea00ac003000e1f0400c850909fa15540a2882700022b8458f8ba1090a344400d85c70029006e00187c10fae043c820907e8027000c0038019001e13f40068145104e000400986f72596171c5f28bdf15d22e942428d11002b1a640ec861f018a4002009c007000600340078019001213f42848013002a336400d8145104e00840348075125a084c2fa85f11c822172010c0070006003400780190a22002427e85090026005466c801b0aaa05144138021086216842cf802317522ba45828a811a223bfc122894123c1008e001861b028a209c38d801706ee1a6462489430b96278c8ec8b4e8043000c0028007001a003c00c8511001213f42848013002a336400d8555028a209c0008bb11b1a2f545538c23200206ac4c1830d003e005c5d48ba315d209643e38d111b7225044a191d8803f1ea417584ee8037000c00380190a1213f40a2882700021bd43b1859d10ba084c5f28bdf0c3e2ba45d28e791a2209245658acd22e6005c03a894e802b001c0018145104e00640008ae115fa2e845ed8d110e3619ac42e876310061a642f9829a8027161c003400f802235340018007001a00644138009028a003c3eb87c100263c1400d8b5d16c238146c78e3f1cc612146888015003e171c21781d90d32250c3298655076d) (ReplayFast.packedGroup 3 0xc00a800d001200046aa800f121200b4013802f002e1c044e487251d4d0006000802880070004001800501ed00be000839c805b0014431402b800a4b52013c001201500960008d82804700146b540218002054a00fc00102ad006e0028178803300141184017800a08ba00ac0011e1d004e0008158801f000431e4007800e2934001400b80021902004c6bb0003000c0038a4d0002002400e800a801b00446a6400b800a002c0e08059032206a46d1843510c603341018868801300446a68003000e006400785110012000428484fd001a15540a2882700261f343eb8015014a003400c8d591c6a30b44c1801f002e)) (q (ReplayFast.packedGroup 2 0x240058d54800b001c008801d23c6001400080210022009400e8003000e009c77081f6800b001c0088025003a0014001802b003227a40f84001800a00440128013000e003400e8003002a00246aa8001001e242402b802d0bd600ba002c011004a00740018007004627ac06a4001800e00440128013003a) (ReplayFast.packedGroup 0 0x30002001400f4003800e00440128013003a333c001801b02de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700168 : (runProg 6 (evenMask 217) (s700168,get4 s700168 0) p700168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  intro h16 h24 h40 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u128 := (R u64 Z3264 64)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u127 := (R Z3916 u63 63)
  have good : Claims4 f s700168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2368,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z573,(R u64 Z3170 64),Z573,Z573⟩,⟨Z1233,Z3791,Z1233,Z1233⟩,(R (R Z1844 u40 40) u52 52)⟩,⟨⟨Z173,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z173,Z173⟩,⟨(R Z695 u16 16),Z3339,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u89 Z1380 89),(R Z1975 u118 118)⟩,⟨⟨Z282,Z2705,Z282,Z282⟩,⟨Z927,Z3512,Z927,Z927⟩,Z1504,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z389,(R Z2968 u57 57),Z389,Z389⟩,⟨Z1083,Z3653,Z1083,Z1083⟩,Z1606,Z2257⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2386,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z600,(R u127 Z3248 127),Z600,Z600⟩,⟨Z1250,Z3832,Z1250,Z1250⟩,Z1879⟩,⟨⟨Z191,(R u49 Z2586 49),Z191,Z191⟩,⟨Z722,Z3395,Z722,Z722⟩,Z1409,Z2005⟩,⟨⟨Z298,Z2747,Z298,Z298⟩,⟨(R Z962 u17 17),Z3539,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1528,(R u105 Z2148 105)⟩,⟨⟨Z475,Z2999,Z475,Z475⟩,⟨(R Z1117 u24 24),Z3682,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1725,Z2273⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2417,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z628,(R u64 Z3277 64),Z628,Z628⟩,⟨(R u25 Z1293 25),Z3866,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1913⟩,⟨⟨(R u65 Z226 65),(R u116 Z2659 116),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z748 u16 16),Z3434,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1433,Z2057⟩,⟨⟨Z318,Z2803,Z318,Z318⟩,⟨(R (R Z1012 u24 24) u52 52),Z3577,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1547,(R u105 Z2197 105)⟩,⟨⟨(R Z507 u73 73),Z3062,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R Z1147 u118 118),Z3725,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R Z1762 u97 97),(R u105 Z2314 105)⟩⟩,⟨⟨⟨Z147,Z2463,Z147,Z147⟩,⟨(R Z669 u73 73),Z3320,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1341,Z3892,Z1341,Z1341⟩,(R Z1945 u40 40)⟩,⟨⟨Z258,(R u116 Z2676 116),Z258,Z258⟩,⟨(R Z775 u80 80),Z3462,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u25 Z1464 25),Z2073⟩,⟨⟨Z344,Z2829,Z344,Z344⟩,⟨Z1046,Z3616,Z1046,Z1046⟩,Z1582,Z2233⟩,⟨⟨Z543,(R (R Z3126 u57 57) u63 63),Z543,Z543⟩,⟨Z1177,Z3762,Z1177,Z1177⟩,Z1797,Z2343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z580,Z3176,Z580,Z580⟩,⟨Z1237,Z3813,Z1237,Z1237⟩,(R u116 Z1854 116)⟩,⟨⟨Z178,(R u49 Z2529 49),Z178,Z178⟩,⟨Z703,Z3347,Z703,Z703⟩,Z1392,Z1989⟩,⟨⟨Z286,(R u113 Z2724 113),Z286,Z286⟩,⟨(R Z933 u81 81),Z3521,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1511,(R u41 Z2120 41)⟩,⟨⟨Z398,Z2983,Z398,Z398⟩,⟨(R Z1094 u81 81),Z3660,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R (R Z1627 u16 16) u24 24),Z2261⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2397,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z612 u80 80),(R u127 Z3252 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u25 Z1257 25),Z3847,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1887⟩,⟨⟨(R u1 Z195 1),(R u49 Z2590 49),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z736,Z3413,Z736,Z736⟩,Z1413,Z2013⟩,⟨⟨Z303,Z2751,Z303,Z303⟩,⟨Z979,Z3553,Z979,Z979⟩,Z1535,(R u105 Z2152 105)⟩,⟨⟨(R Z480 u9 9),(R (R Z3021 u57 57) u63 63),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1121 u24 24),Z3688,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1730,(R u41 Z2283 41)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z2424 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z643 u9 9),(R u64 Z3281 64),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1314,Z3870,Z1314,Z1314⟩,(R Z1923 u97 97)⟩,⟨⟨(R u65 Z233 65),(R u116 Z2663 116),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z762,Z3441,Z762,Z762⟩,Z1437,Z2061⟩,⟨⟨Z328,(R Z2813 u63 63),Z328,Z328⟩,⟨Z1020,Z3589,Z1020,Z1020⟩,Z1552,(R u105 Z2207 105)⟩,⟨⟨Z517,(R u116 Z3080 116),Z517,Z517⟩,⟨Z1162,Z3737,Z1162,Z1162⟩,Z1771,(R u105 Z2321 105)⟩⟩,⟨⟨⟨Z151,(R Z2483 u80 80),Z151,Z151⟩,⟨Z677,Z3324,Z677,Z677⟩,⟨(R u25 Z1345 25),Z3898,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R Z1950 u40 40)⟩,⟨⟨Z262,(R u116 Z2680 116),Z262,Z262⟩,⟨Z895,Z3467,Z895,Z895⟩,(R u89 Z1479 89),Z2077⟩,⟨⟨Z349,(R u127 Z2833 127),Z349,Z349⟩,⟨Z1056,Z3620,Z1056,Z1056⟩,(R u127 Z1586 127),Z2237⟩,⟨⟨Z547,(R u127 Z3134 127),Z547,Z547⟩,⟨Z1190,Z3767,Z1190,Z1190⟩,(R Z1814 u97 97),Z2347⟩⟩⟩,⟨⟨⟨⟨Z35,Z2376,Z35,Z35⟩,⟨(R Z587 u16 16),Z3191,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1241,Z3823,Z1241,Z1241⟩,(R u116 Z1860 116)⟩,⟨⟨Z182,(R Z2548 u52 52),Z182,Z182⟩,⟨Z714,Z3366,Z714,Z714⟩,Z1401,Z1994⟩,⟨⟨Z290,Z2736,Z290,Z290⟩,⟨Z943,Z3527,Z943,Z943⟩,Z1515,(R u41 Z2125 41)⟩,⟨⟨(R Z404 u80 80),Z2988,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1102,Z3668,Z1102,Z1102⟩,(R Z1654 u128 128),Z2265⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2408 u63 63),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z616 u80 80),(R u127 Z3257 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u89 Z1273 89),Z3853,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1899⟩,⟨⟨(R u1 Z206 1),(R u116 (R u113 Z2603 113) 116),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z740,Z3420,Z740,Z740⟩,Z1425,Z2019⟩,⟨⟨Z307,Z2756,Z307,Z307⟩,⟨(R Z988 u81 81),Z3560,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1539,(R u41 Z2171 41)⟩,⟨⟨Z496,(R u127 Z3031 127),Z496,Z496⟩,⟨Z1129,Z3703,Z1129,Z1129⟩,(R Z1737 u33 33),(R u41 Z2293 41)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z2428 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z648,(R u64 (R Z3285 u63 63) 64),Z648,Z648⟩,⟨(R u89 Z1318 89),Z3875,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z1931⟩,⟨⟨Z244,(R u116 Z2667 116),Z244,Z244⟩,⟨Z767,Z3449,Z767,Z767⟩,Z1441,Z2065⟩,⟨⟨Z332,(R u127 Z2818 127),Z332,Z332⟩,⟨(R u116 Z1031 116),Z3598,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1558,(R u105 Z2212 105)⟩,⟨⟨Z521,(R u116 Z3087 116),Z521,Z521⟩,⟨Z1166,Z3753,Z1166,Z1166⟩,Z1775,Z2332⟩⟩,⟨⟨⟨Z155,(R (R Z2487 u80 80) u128 128),Z155,Z155⟩,⟨Z681,Z3328,Z681,Z681⟩,⟨(R u25 Z1357 25),Z3904,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z1959⟩,⟨⟨Z266,(R u49 Z2687 49),Z266,Z266⟩,⟨Z899,Z3496,Z899,Z899⟩,(R u89 Z1486 89),Z2082⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R (R Z2863 u24 24) u40 40) u52 52),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1068 u17 17),Z3639,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1593,Z2241⟩,⟨⟨Z557,Z3141,Z557,Z557⟩,⟨Z1198,Z3774,Z1198,Z1198⟩,Z1822,Z2357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2380,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z593,(R (R Z3206 u118 118) u128 128),Z593,Z593⟩,⟨Z1245,Z3828,Z1245,Z1245⟩,Z1871⟩,⟨⟨Z187,(R u113 Z2556 113),Z187,Z187⟩,⟨(R Z718 u80 80),Z3384,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1405,(R Z1999 u40 40)⟩,⟨⟨Z294,Z2743,Z294,Z294⟩,⟨Z954,Z3533,Z954,Z954⟩,Z1519,(R u105 Z2144 105)⟩,⟨⟨Z471,(R Z2993 u121 121),Z471,Z471⟩,⟨Z1113,Z3675,Z1113,Z1113⟩,(R (R Z1658 u80 80) u128 128),Z2269⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2413,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z621,(R (R u127 Z3261 127) u128 128),Z621,Z621⟩,⟨(R u25 Z1289 25),Z3857,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1906⟩,⟨⟨(R u1 Z213 1),(R u113 Z2613 113),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z744,Z3428,Z744,Z744⟩,Z1429,Z2026⟩,⟨⟨Z314,Z2791,Z314,Z314⟩,⟨Z997,Z3569,Z997,Z997⟩,Z1543,(R u41 Z2182 41)⟩,⟨⟨Z500,(R u127 Z3043 127),Z500,Z500⟩,⟨(R Z1143 u118 118),Z3712,(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z1753,(R u105 Z2307 105)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z2441 64),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z658,(R u64 (R Z3289 u63 63) 64),Z658,Z658⟩,⟨(R u89 Z1322 89),Z3888,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1941⟩,⟨⟨Z251,(R u116 Z2671 116),Z251,Z251⟩,⟨(R Z771 u80 80),Z3455,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u25 Z1452 25),Z2069⟩,⟨⟨Z336,(R u127 Z2822 127),Z336,Z336⟩,⟨Z1036,Z3611,Z1036,Z1036⟩,Z1570,Z2229⟩,⟨⟨Z531,(R u116 Z3098 116),Z531,Z531⟩,⟨(R Z1172 u24 24),Z3758,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1786 u33 33),Z2339⟩⟩,⟨⟨⟨Z159,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z159,Z159⟩,⟨Z691,Z3333,Z691,Z691⟩,⟨(R u89 Z1370 89),Z3910,(R u89 Z1370 89),(R u89 Z1370 89)⟩,(R Z1971 u118 118)⟩,⟨⟨Z275,(R u49 Z2694 49),Z275,Z275⟩,⟨Z920,Z3506,Z920,Z920⟩,Z1497,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R u116 Z2885 116),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1076,Z3647,Z1076,Z1076⟩,(R u127 Z1597 127),Z2246⟩,⟨⟨Z565,(R Z3156 u121 121),Z565,Z565⟩,⟨Z1229,Z3782,Z1229,Z1229⟩,(R Z1840 u40 40),Z2364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2369,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z574,(R u64 Z3172 64),Z574,Z574⟩,⟨Z1234,Z3801,Z1234,Z1234⟩,(R u116 Z1847 116)⟩,⟨⟨Z174,Z2522,Z174,Z174⟩,⟨Z696,Z3340,Z696,Z696⟩,(R u89 Z1381 89),(R Z1976 u118 118)⟩,⟨⟨Z283,(R u113 Z2718 113),Z283,Z283⟩,⟨Z928,Z3514,Z928,Z928⟩,Z1508,Z2117⟩,⟨⟨Z391,(R Z2969 u57 57),Z391,Z391⟩,⟨Z1084,Z3654,Z1084,Z1084⟩,(R u64 Z1610 64),Z2258⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2387,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z601,(R u127 Z3249 127),Z601,Z601⟩,⟨Z1252,Z3842,Z1252,Z1252⟩,Z1880⟩,⟨⟨Z192,(R u49 Z2587 49),Z192,Z192⟩,⟨(R Z723 u80 80),Z3397,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1410,Z2006⟩,⟨⟨Z299,Z2748,Z299,Z299⟩,⟨Z967,Z3540,Z967,Z967⟩,Z1529,(R u105 Z2149 105)⟩,⟨⟨Z476,Z3007,Z476,Z476⟩,⟨(R Z1118 u24 24),Z3683,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1726,Z2276⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z2418 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z632,(R u64 Z3278 64),Z632,Z632⟩,⟨(R u25 Z1294 25),Z3867,(R u25 Z1294 25),(R u25 Z1294 25)⟩,(R Z1918 u97 97)⟩,⟨⟨(R u65 Z227 65),(R u116 Z2660 116),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z749 u16 16),Z3436,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1434,Z2058⟩,⟨⟨Z319,Z2806,Z319,Z319⟩,⟨(R (R Z1014 u24 24) u52 52),Z3581,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1549,(R u105 Z2198 105)⟩,⟨⟨(R Z509 u73 73),(R u64 Z3064 64),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1148,Z3726,Z1148,Z1148⟩,(R Z1763 u97 97),(R u105 Z2315 105)⟩⟩,⟨⟨⟨Z148,Z2466,Z148,Z148⟩,⟨(R Z670 u73 73),Z3321,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u25 Z1342 25),Z3893,(R u25 Z1342 25),(R u25 Z1342 25)⟩,(R Z1946 u40 40)⟩,⟨⟨Z259,(R u116 Z2677 116),Z259,Z259⟩,⟨Z776,Z3463,Z776,Z776⟩,Z1471,Z2074⟩,⟨⟨Z346,(R u127 Z2830 127),Z346,Z346⟩,⟨Z1050,Z3617,Z1050,Z1050⟩,(R u127 Z1583 127),Z2234⟩,⟨⟨Z544,(R (R Z3127 u57 57) u63 63),Z544,Z544⟩,⟨Z1182,Z3763,Z1182,Z1182⟩,Z1798,Z2344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2373,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z581,Z3177,Z581,Z581⟩,⟨Z1238,Z3817,Z1238,Z1238⟩,Z1855⟩,⟨⟨Z179,(R u49 Z2530 49),Z179,Z179⟩,⟨Z704,Z3349,Z704,Z704⟩,Z1394,Z1991⟩,⟨⟨Z287,(R u113 Z2725 113),Z287,Z287⟩,⟨Z936,Z3522,Z936,Z936⟩,Z1512,(R u41 Z2121 41)⟩,⟨⟨(R Z400 u80 80),Z2984,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1095,Z3661,Z1095,Z1095⟩,Z1634,Z2262⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2400,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z613 u80 80),(R u127 Z3253 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u25 Z1261 25),Z3848,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R Z1892 u33 33)⟩,⟨⟨(R u1 Z199 1),(R u49 Z2591 49),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z737,Z3415,Z737,Z737⟩,Z1414,Z2015⟩,⟨⟨Z304,Z2752,Z304,Z304⟩,⟨Z980,Z3555,Z980,Z980⟩,Z1536,(R u105 Z2153 105)⟩,⟨⟨(R Z482 u9 9),(R (R Z3022 u57 57) u63 63),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1122,Z3697,Z1122,Z1122⟩,Z1731,(R u41 Z2287 41)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z2425 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z644 u9 9),(R u64 Z3282 64),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u89 Z1315 89),Z3871,(R u89 Z1315 89),(R u89 Z1315 89)⟩,Z1924⟩,⟨⟨(R u65 Z237 65),(R u116 Z2664 116),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z763,Z3445,Z763,Z763⟩,Z1438,Z2062⟩,⟨⟨Z329,(R u127 Z2815 127),Z329,Z329⟩,⟨(R u116 Z1024 116),Z3591,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1553,(R u105 Z2208 105)⟩,⟨⟨Z518,Z3081,Z518,Z518⟩,⟨Z1163,Z3741,Z1163,Z1163⟩,Z1772,Z2326⟩⟩,⟨⟨⟨Z152,(R (R Z2484 u80 80) u128 128),Z152,Z152⟩,⟨Z678,Z3325,Z678,Z678⟩,⟨(R u25 Z1352 25),Z3901,(R u25 Z1352 25),(R u25 Z1352 25)⟩,Z1952⟩,⟨⟨Z263,Z2681,Z263,Z263⟩,⟨Z896,Z3488,Z896,Z896⟩,(R u89 Z1480 89),Z2078⟩,⟨⟨Z352,Z2836,Z352,Z352⟩,⟨Z1057,Z3632,Z1057,Z1057⟩,Z1587,Z2238⟩,⟨⟨Z548,(R u127 Z3135 127),Z548,Z548⟩,⟨Z1195,Z3769,Z1195,Z1195⟩,(R Z1815 u97 97),Z2348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2377,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z588 u16 16),Z3194,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1242,Z3825,Z1242,Z1242⟩,(R u116 Z1861 116)⟩,⟨⟨Z184,(R u116 (R u113 Z2550 113) 116),Z184,Z184⟩,⟨Z715,Z3368,Z715,Z715⟩,Z1402,Z1995⟩,⟨⟨Z291,Z2737,Z291,Z291⟩,⟨Z944,Z3528,Z944,Z944⟩,Z1516,(R u41 Z2126 41)⟩,⟨⟨(R Z405 u80 80),Z2989,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1103,Z3670,Z1103,Z1103⟩,(R (R Z1655 u80 80) u128 128),Z2266⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2410,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z617 u80 80),(R (R u127 Z3258 127) u128 128),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u89 Z1277 89),Z3854,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1900⟩,⟨⟨(R u1 Z207 1),(R u116 (R u113 Z2604 113) 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z741,Z3422,Z741,Z741⟩,Z1426,Z2021⟩,⟨⟨Z308,Z2759,Z308,Z308⟩,⟨Z989,Z3561,Z989,Z989⟩,Z1540,(R u41 Z2172 41)⟩,⟨⟨Z497,(R u127 Z3032 127),Z497,Z497⟩,⟨Z1135,Z3704,Z1135,Z1135⟩,Z1749,(R u41 Z2294 41)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2430,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z652,(R u64 (R Z3286 u63 63) 64),Z652,Z652⟩,⟨(R u89 Z1319 89),Z3877,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z1932⟩,⟨⟨Z247,(R u116 Z2668 116),Z247,Z247⟩,⟨Z768,Z3451,Z768,Z768⟩,Z1442,Z2066⟩,⟨⟨Z333,Z2819,Z333,Z333⟩,⟨(R u116 Z1033 116),Z3601,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1559,Z2221⟩,⟨⟨Z522,Z3088,Z522,Z522⟩,⟨(R Z1169 u24 24),Z3754,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1782,Z2333⟩⟩,⟨⟨⟨Z156,(R u49 Z2490 49),Z156,Z156⟩,⟨Z688,Z3330,Z688,Z688⟩,⟨Z1366,Z3907,Z1366,Z1366⟩,Z1961⟩,⟨⟨Z267,(R u49 Z2688 49),Z267,Z267⟩,⟨Z901,Z3500,Z901,Z901⟩,(R u89 Z1490 89),(R u41 Z2085 41)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R u116 Z2872 116),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1070,Z3641,Z1070,Z1070⟩,(R u127 Z1594 127),Z2242⟩,⟨⟨(R Z560 u73 73),(R u127 Z3145 127),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1199,Z3776,Z1199,Z1199⟩,Z1827,Z2358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2381,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z594,(R Z3207 u128 128),Z594,Z594⟩,⟨Z1246,Z3829,Z1246,Z1246⟩,Z1873⟩,⟨⟨Z188,(R u113 Z2557 113),Z188,Z188⟩,⟨(R Z719 u80 80),Z3392,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1406,(R Z2000 u40 40)⟩,⟨⟨Z295,Z2744,Z295,Z295⟩,⟨Z955,Z3534,Z955,Z955⟩,Z1520,(R u105 Z2145 105)⟩,⟨⟨Z472,(R Z2994 u121 121),Z472,Z472⟩,⟨Z1114,Z3677,Z1114,Z1114⟩,Z1712,Z2270⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z2414 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z622,(R (R u127 Z3262 127) u128 128),Z622,Z622⟩,⟨(R u25 Z1290 25),Z3860,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1907⟩,⟨⟨Z218,(R u113 Z2614 113),Z218,Z218⟩,⟨(R Z745 u16 16),Z3430,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1430,Z2027⟩,⟨⟨Z315,Z2793,Z315,Z315⟩,⟨Z1003,Z3570,Z1003,Z1003⟩,Z1544,(R u41 Z2183 41)⟩,⟨⟨Z501,(R u127 Z3044 127),Z501,Z501⟩,⟨(R Z1144 u118 118),Z3716,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1755,(R u105 Z2308 105)⟩⟩,⟨⟨⟨Z139,(R u64 Z2447 64),Z139,Z139⟩,⟨Z659,Z3317,Z659,Z659⟩,⟨(R u89 Z1323 89),Z3889,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1942⟩,⟨⟨Z255,(R u116 Z2672 116),Z255,Z255⟩,⟨(R Z772 u80 80),Z3456,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u25 Z1453 25),Z2070⟩,⟨⟨Z340,Z2823,Z340,Z340⟩,⟨Z1042,Z3613,Z1042,Z1042⟩,(R Z1576 u63 63),Z2230⟩,⟨⟨(R Z535 u9 9),(R Z3101 u128 128),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R Z1173 u24 24),Z3759,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z1789 u33 33),Z2340⟩⟩,⟨⟨⟨Z160,(R u113 Z2506 113),Z160,Z160⟩,⟨(R Z692 u16 16),Z3335,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u89 Z1371 89),Z3911,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z1972⟩,⟨⟨Z276,(R u49 Z2698 49),Z276,Z276⟩,⟨Z921,Z3508,Z921,Z921⟩,Z1500,(R u105 Z2101 105)⟩,⟨⟨Z383,(R (R Z2890 u118 118) u128 128),Z383,Z383⟩,⟨Z1077,Z3649,Z1077,Z1077⟩,(R u127 Z1598 127),Z2254⟩,⟨⟨Z567,Z3158,Z567,Z567⟩,⟨Z1230,Z3783,Z1230,Z1230⟩,(R (R Z1841 u40 40) u52 52),Z2365⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2370,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z575,(R u64 Z3173 64),Z575,Z575⟩,⟨Z1235,Z3803,Z1235,Z1235⟩,Z1848⟩,⟨⟨Z175,(R u49 Z2527 49),Z175,Z175⟩,⟨(R Z697 u16 16),Z3341,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u89 Z1382 89),Z1977⟩,⟨⟨Z284,(R u113 Z2719 113),Z284,Z284⟩,⟨(R Z931 u81 81),Z3515,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1509,(R u41 Z2118 41)⟩,⟨⟨Z392,(R Z2970 u57 57),Z392,Z392⟩,⟨(R Z1089 u81 81),Z3656,(R Z1089 u81 81),(R Z1089 u81 81)⟩,(R u64 Z1613 64),Z2259⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2389,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z607,(R u127 Z3250 127),Z607,Z607⟩,⟨Z1253,Z3843,Z1253,Z1253⟩,Z1881⟩,⟨⟨Z193,(R u49 Z2588 49),Z193,Z193⟩,⟨Z724,Z3399,Z724,Z724⟩,Z1411,Z2009⟩,⟨⟨Z300,Z2749,Z300,Z300⟩,⟨Z968,Z3542,Z968,Z968⟩,Z1530,(R u105 Z2150 105)⟩,⟨⟨Z477,Z3019,Z477,Z477⟩,⟨(R Z1119 u24 24),Z3684,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1727,(R u41 Z2277 41)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z2422 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z633,(R u64 Z3279 64),Z633,Z633⟩,⟨(R u25 Z1296 25),Z3868,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R Z1920 u97 97)⟩,⟨⟨(R u65 Z231 65),(R u116 Z2661 116),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z750,Z3437,Z750,Z750⟩,Z1435,Z2059⟩,⟨⟨Z320,(R Z2808 u63 63),Z320,Z320⟩,⟨(R (R Z1015 u24 24) u52 52),Z3582,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1550,(R u105 Z2199 105)⟩,⟨⟨(R Z510 u73 73),(R u64 Z3071 64),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1159,Z3733,Z1159,Z1159⟩,Z1765,(R u105 Z2319 105)⟩⟩,⟨⟨⟨Z149,Z2472,Z149,Z149⟩,⟨Z671,Z3322,Z671,Z671⟩,⟨(R u25 Z1343 25),Z3896,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R Z1947 u40 40)⟩,⟨⟨Z260,(R u116 Z2678 116),Z260,Z260⟩,⟨Z883,Z3464,Z883,Z883⟩,(R u89 Z1474 89),Z2075⟩,⟨⟨Z347,(R u127 Z2831 127),Z347,Z347⟩,⟨Z1051,Z3618,Z1051,Z1051⟩,Z1584,Z2235⟩,⟨⟨Z545,(R (R Z3131 u57 57) u63 63),Z545,Z545⟩,⟨Z1184,Z3764,Z1184,Z1184⟩,Z1808,Z2345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2374,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z585,Z3183,Z585,Z585⟩,⟨Z1239,Z3821,Z1239,Z1239⟩,(R u116 Z1856 116)⟩,⟨⟨Z180,(R u49 Z2531 49),Z180,Z180⟩,⟨Z705,Z3361,Z705,Z705⟩,Z1399,Z1992⟩,⟨⟨Z288,(R u113 Z2726 113),Z288,Z288⟩,⟨Z941,Z3524,Z941,Z941⟩,Z1513,(R u41 Z2122 41)⟩,⟨⟨(R Z401 u80 80),Z2985,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1100,Z3665,Z1100,Z1100⟩,Z1637,Z2263⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2403 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z614 u80 80),(R u127 Z3254 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3849,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R Z1896 u33 33)⟩,⟨⟨(R u1 Z201 1),(R Z2600 u52 52),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z738,Z3417,Z738,Z738⟩,Z1417,Z2016⟩,⟨⟨Z305,Z2753,Z305,Z305⟩,⟨(R Z985 u81 81),Z3557,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1537,Z2169⟩,⟨⟨(R Z483 u9 9),(R (R Z3025 u57 57) u63 63),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1123,Z3699,Z1123,Z1123⟩,(R Z1733 u33 33),(R u41 Z2288 41)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2426,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z646,(R u64 Z3283 64),Z646,Z646⟩,⟨(R u89 Z1316 89),Z3872,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1929⟩,⟨⟨(R u65 Z238 65),(R u116 Z2665 116),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z765,Z3446,Z765,Z765⟩,Z1439,Z2063⟩,⟨⟨Z330,Z2816,Z330,Z330⟩,⟨Z1027,Z3594,Z1027,Z1027⟩,Z1555,(R u105 Z2209 105)⟩,⟨⟨Z519,Z3082,Z519,Z519⟩,⟨Z1164,Z3746,Z1164,Z1164⟩,Z1773,Z2329⟩⟩,⟨⟨⟨Z153,(R (R Z2485 u80 80) u128 128),Z153,Z153⟩,⟨Z679,Z3326,Z679,Z679⟩,⟨(R u25 Z1353 25),Z3902,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z1954⟩,⟨⟨Z264,(R u49 Z2682 49),Z264,Z264⟩,⟨Z897,Z3493,Z897,Z897⟩,(R u89 Z1484 89),Z2079⟩,⟨⟨Z353,Z2840,Z353,Z353⟩,⟨Z1058,Z3633,Z1058,Z1058⟩,(R u127 Z1588 127),Z2239⟩,⟨⟨Z555,Z3139,Z555,Z555⟩,⟨Z1196,Z3771,Z1196,Z1196⟩,Z1818,Z2349⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2378,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z590 u16 16),Z3203,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1243,Z3826,Z1243,Z1243⟩,(R u116 Z1863 116)⟩,⟨⟨Z185,(R u116 (R u113 Z2551 113) 116),Z185,Z185⟩,⟨Z716,Z3370,Z716,Z716⟩,Z1403,Z1997⟩,⟨⟨Z292,Z2738,Z292,Z292⟩,⟨Z945,Z3530,Z945,Z945⟩,Z1517,(R u41 Z2127 41)⟩,⟨⟨Z459,Z2990,Z459,Z459⟩,⟨Z1104,Z3672,Z1104,Z1104⟩,(R (R Z1656 u80 80) u128 128),Z2267⟩⟩,⟨⟨⟨Z87,(R u127 Z2411 127),Z87,Z87⟩,⟨Z618,(R (R u127 Z3259 127) u128 128),Z618,Z618⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3855,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1901⟩,⟨⟨(R u1 Z211 1),(R u116 (R u113 Z2605 113) 116),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z742,Z3424,Z742,Z742⟩,Z1427,Z2024⟩,⟨⟨Z309,Z2787,Z309,Z309⟩,⟨Z991,Z3566,Z991,Z991⟩,Z1541,(R u41 Z2174 41)⟩,⟨⟨Z498,Z3035,Z498,Z498⟩,⟨Z1138,Z3706,Z1138,Z1138⟩,Z1750,Z2300⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2435,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z653,(R u64 (R Z3287 u63 63) 64),Z653,Z653⟩,⟨(R u89 Z1320 89),Z3881,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1933⟩,⟨⟨Z249,(R u116 Z2669 116),Z249,Z249⟩,⟨Z769,Z3452,Z769,Z769⟩,Z1444,Z2067⟩,⟨⟨Z334,Z2820,Z334,Z334⟩,⟨(R u116 Z1034 116),Z3604,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1561,Z2223⟩,⟨⟨Z529,(R u116 Z3092 116),Z529,Z529⟩,⟨(R Z1170 u24 24),Z3756,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1783,Z2337⟩⟩,⟨⟨⟨Z157,(R u49 Z2491 49),Z157,Z157⟩,⟨Z689,Z3331,Z689,Z689⟩,⟨(R u89 Z1368 89),Z3908,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z1965⟩,⟨⟨Z269,(R u49 Z2692 49),Z269,Z269⟩,⟨(R Z907 u17 17),Z3503,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u89 Z1491 89),(R u41 Z2086 41)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R u116 Z2873 116),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1071,Z3642,Z1071,Z1071⟩,(R u127 Z1595 127),Z2243⟩,⟨⟨(R Z562 u73 73),(R u127 Z3146 127),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1200,Z3778,Z1200,Z1200⟩,Z1833,Z2359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2382,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z595,(R (R Z3208 u118 118) u128 128),Z595,Z595⟩,⟨Z1247,Z3830,Z1247,Z1247⟩,Z1874⟩,⟨⟨Z189,(R u113 Z2558 113),Z189,Z189⟩,⟨(R Z720 u80 80),Z3393,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1407,(R Z2001 u40 40)⟩,⟨⟨Z296,Z2745,Z296,Z296⟩,⟨Z956,Z3536,Z956,Z956⟩,Z1522,(R u105 Z2146 105)⟩,⟨⟨Z473,(R Z2996 u121 121),Z473,Z473⟩,⟨Z1115,Z3679,Z1115,Z1115⟩,Z1723,Z2271⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2415,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z626,(R u64 Z3275 64),Z626,Z626⟩,⟨(R u25 Z1291 25),Z3861,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1911⟩,⟨⟨(R u65 Z221 65),(R u113 Z2615 113),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z746 u16 16),Z3432,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1431,Z2028⟩,⟨⟨Z316,Z2794,Z316,Z316⟩,⟨(R Z1010 u24 24),Z3572,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1545,(R u41 Z2185 41)⟩,⟨⟨Z503,(R Z3049 u121 121),Z503,Z503⟩,⟨(R Z1145 u118 118),Z3718,(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z1756,(R u105 Z2309 105)⟩⟩,⟨⟨⟨Z141,(R (R Z2457 u16 16) u40 40),Z141,Z141⟩,⟨Z660,Z3318,Z660,Z660⟩,⟨(R u89 Z1324 89),Z3890,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1943⟩,⟨⟨Z256,(R u116 Z2673 116),Z256,Z256⟩,⟨(R Z773 u80 80),Z3458,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u25 Z1458 25),Z2071⟩,⟨⟨Z341,(R u127 Z2827 127),Z341,Z341⟩,⟨Z1044,Z3614,Z1044,Z1044⟩,(R Z1579 u63 63),Z2231⟩,⟨⟨(R Z536 u9 9),Z3105,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1174,Z3760,Z1174,Z1174⟩,(R Z1791 u33 33),Z2341⟩⟩,⟨⟨⟨Z161,(R u113 Z2507 113),Z161,Z161⟩,⟨(R Z693 u16 16),Z3337,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u89 Z1378 89),Z3914,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R Z1973 u118 118)⟩,⟨⟨Z277,(R u49 Z2699 49),Z277,Z277⟩,⟨Z922,Z3509,Z922,Z922⟩,Z1502,(R u105 Z2102 105)⟩,⟨⟨Z385,Z2946,Z385,Z385⟩,⟨Z1078,Z3651,Z1078,Z1078⟩,(R u127 Z1599 127),Z2255⟩,⟨⟨Z568,Z3167,Z568,Z568⟩,⟨Z1231,Z3784,Z1231,Z1231⟩,(R Z1842 u52 52),Z2366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2371,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z579,(R u64 Z3174 64),Z579,Z579⟩,⟨Z1236,Z3810,Z1236,Z1236⟩,(R u116 Z1852 116)⟩,⟨⟨Z176,(R u49 Z2528 49),Z176,Z176⟩,⟨Z702,Z3343,Z702,Z702⟩,(R u89 Z1383 89),Z1988⟩,⟨⟨Z285,(R u113 Z2720 113),Z285,Z285⟩,⟨(R Z932 u81 81),Z3517,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1510,(R u41 Z2119 41)⟩,⟨⟨Z395,(R Z2971 u57 57),Z395,Z395⟩,⟨(R Z1093 u81 81),Z3658,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u64 Z1619 64),Z2260⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2391,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z611,(R u127 Z3251 127),Z611,Z611⟩,⟨(R u25 Z1256 25),Z3845,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1886⟩,⟨⟨Z194,(R u49 Z2589 49),Z194,Z194⟩,⟨Z735,Z3412,Z735,Z735⟩,Z1412,Z2012⟩,⟨⟨Z302,Z2750,Z302,Z302⟩,⟨Z969,Z3543,Z969,Z969⟩,Z1534,(R u105 Z2151 105)⟩,⟨⟨Z478,(R (R Z3020 u57 57) u63 63),Z478,Z478⟩,⟨Z1120,Z3686,Z1120,Z1120⟩,Z1728,(R u41 Z2281 41)⟩⟩,⟨⟨⟨Z113,Z2423,Z113,Z113⟩,⟨Z634,(R u64 Z3280 64),Z634,Z634⟩,⟨(R u25 Z1298 25),Z3869,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R Z1922 u97 97)⟩,⟨⟨(R u65 Z232 65),(R u116 Z2662 116),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z761,Z3439,Z761,Z761⟩,Z1436,Z2060⟩,⟨⟨Z322,(R Z2809 u63 63),Z322,Z322⟩,⟨(R u116 Z1019 116),Z3586,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1551,(R u105 Z2200 105)⟩,⟨⟨Z512,(R Z3076 u52 52),Z512,Z512⟩,⟨Z1161,Z3735,Z1161,Z1161⟩,Z1770,(R u105 Z2320 105)⟩⟩,⟨⟨⟨Z150,(R Z2482 u128 128),Z150,Z150⟩,⟨Z676,Z3323,Z676,Z676⟩,⟨(R u25 Z1344 25),Z3897,(R u25 Z1344 25),(R u25 Z1344 25)⟩,(R Z1948 u40 40)⟩,⟨⟨Z261,(R u116 Z2679 116),Z261,Z261⟩,⟨Z894,Z3465,Z894,Z894⟩,(R u89 Z1478 89),Z2076⟩,⟨⟨Z348,Z2832,Z348,Z348⟩,⟨Z1052,Z3619,Z1052,Z1052⟩,Z1585,Z2236⟩,⟨⟨Z546,(R u127 Z3133 127),Z546,Z546⟩,⟨Z1186,Z3765,Z1186,Z1186⟩,Z1810,Z2346⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2375,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z586 u16 16),Z3190,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1240,Z3822,Z1240,Z1240⟩,(R u116 Z1858 116)⟩,⟨⟨Z181,(R u49 Z2532 49),Z181,Z181⟩,⟨Z707,Z3363,Z707,Z707⟩,Z1400,Z1993⟩,⟨⟨Z289,(R Z2731 u118 118),Z289,Z289⟩,⟨Z942,Z3525,Z942,Z942⟩,Z1514,(R u41 Z2124 41)⟩,⟨⟨(R Z403 u80 80),Z2986,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1101,Z3666,Z1101,Z1101⟩,Z1643,Z2264⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2405 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z615,(R u127 Z3256 127),Z615,Z615⟩,⟨(R u89 Z1272 89),Z3852,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R Z1897 u33 33)⟩,⟨⟨(R u1 Z205 1),(R u116 (R u113 Z2602 113) 116),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z739,Z3418,Z739,Z739⟩,Z1418,Z2018⟩,⟨⟨Z306,Z2754,Z306,Z306⟩,⟨(R Z986 u81 81),Z3559,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1538,Z2170⟩,⟨⟨(R Z484 u9 9),(R u127 Z3030 127),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1124,Z3701,Z1124,Z1124⟩,(R Z1736 u33 33),(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 Z2427 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z647,(R u64 Z3284 64),Z647,Z647⟩,⟨(R u89 Z1317 89),Z3874,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1930⟩,⟨⟨(R u65 Z239 65),(R u116 Z2666 116),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z766,Z3447,Z766,Z766⟩,Z1440,Z2064⟩,⟨⟨Z331,Z2817,Z331,Z331⟩,⟨(R u116 Z1030 116),Z3595,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1556,(R u105 Z2210 105)⟩,⟨⟨Z520,(R u116 Z3086 116),Z520,Z520⟩,⟨Z1165,Z3752,Z1165,Z1165⟩,Z1774,Z2331⟩⟩,⟨⟨⟨Z154,(R (R Z2486 u80 80) u128 128),Z154,Z154⟩,⟨Z680,Z3327,Z680,Z680⟩,⟨(R u25 Z1355 25),Z3903,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z1957⟩,⟨⟨Z265,(R u49 Z2686 49),Z265,Z265⟩,⟨Z898,Z3495,Z898,Z898⟩,(R u89 Z1485 89),Z2081⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R u64 Z2842 64),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1067 u17 17),Z3637,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R u127 Z1589 127),Z2240⟩,⟨⟨Z556,Z3140,Z556,Z556⟩,⟨Z1197,Z3773,Z1197,Z1197⟩,Z1820,Z2350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2379,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z591 u16 16),(R (R Z3205 u118 118) u128 128),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1244,Z3827,Z1244,Z1244⟩,Z1866⟩,⟨⟨Z186,(R u116 (R u113 Z2552 113) 116),Z186,Z186⟩,⟨Z717,Z3375,Z717,Z717⟩,Z1404,(R Z1998 u40 40)⟩,⟨⟨Z293,Z2742,Z293,Z293⟩,⟨Z946,Z3531,Z946,Z946⟩,Z1518,Z2143⟩,⟨⟨Z470,Z2991,Z470,Z470⟩,⟨Z1105,Z3674,Z1105,Z1105⟩,(R (R Z1657 u80 80) u128 128),Z2268⟩⟩,⟨⟨⟨Z88,Z2412,Z88,Z88⟩,⟨Z620,(R (R u127 Z3260 127) u128 128),Z620,Z620⟩,⟨Z1288,Z3856,Z1288,Z1288⟩,Z1905⟩,⟨⟨(R u1 Z212 1),(R u113 Z2612 113),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z743,Z3427,Z743,Z743⟩,Z1428,Z2025⟩,⟨⟨Z310,Z2790,Z310,Z310⟩,⟨Z992,Z3568,Z992,Z992⟩,Z1542,(R u41 Z2181 41)⟩,⟨⟨Z499,(R u127 Z3042 127),Z499,Z499⟩,⟨Z1142,Z3708,Z1142,Z1142⟩,Z1751,(R u105 Z2303 105)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u64 Z2438 64),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z654,(R u64 (R Z3288 u63 63) 64),Z654,Z654⟩,⟨(R u89 Z1321 89),Z3887,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1934⟩,⟨⟨Z250,(R u116 Z2670 116),Z250,Z250⟩,⟨Z770,Z3454,Z770,Z770⟩,Z1447,Z2068⟩,⟨⟨Z335,(R u127 Z2821 127),Z335,Z335⟩,⟨(R u116 Z1035 116),Z3608,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1567,Z2228⟩,⟨⟨Z530,(R u116 Z3093 116),Z530,Z530⟩,⟨(R Z1171 u24 24),Z3757,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1784,Z2338⟩⟩,⟨⟨⟨Z158,(R u49 Z2495 49),Z158,Z158⟩,⟨Z690,Z3332,Z690,Z690⟩,⟨(R u89 Z1369 89),Z3909,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z1968⟩,⟨⟨Z272,(R u49 Z2693 49),Z272,Z272⟩,⟨(R Z908 u17 17),Z3505,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u89 Z1492 89),(R u41 Z2090 41)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z2876,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1072,Z3644,Z1072,Z1072⟩,Z1596,Z2244⟩,⟨⟨(R Z564 u73 73),(R u127 Z3147 127),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1228,Z3780,Z1228,Z1228⟩,(R (R Z1839 u40 40) u52 52),Z2363⟩⟩⟩,⟨⟨⟨⟨Z61,Z2384,Z61,Z61⟩,⟨Z599,(R (R Z3210 u118 118) u128 128),Z599,Z599⟩,⟨Z1248,Z3831,Z1248,Z1248⟩,Z1875⟩,⟨⟨Z190,Z2575,Z190,Z190⟩,⟨(R Z721 u80 80),Z3394,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1408,(R Z2002 u40 40)⟩,⟨⟨Z297,Z2746,Z297,Z297⟩,⟨(R Z960 u17 17),Z3538,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1525,(R u105 Z2147 105)⟩,⟨⟨Z474,(R Z2997 u121 121),Z474,Z474⟩,⟨(R Z1116 u24 24),Z3680,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1724,Z2272⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 Z2416 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z627,(R u64 Z3276 64),Z627,Z627⟩,⟨(R u25 Z1292 25),Z3862,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1912⟩,⟨⟨(R u65 Z225 65),(R u113 Z2616 113),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z747 u16 16),Z3433,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1432,Z2029⟩,⟨⟨Z317,Z2797,Z317,Z317⟩,⟨(R (R Z1011 u24 24) u52 52),Z3575,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1546,Z2195⟩,⟨⟨(R Z506 u73 73),Z3052,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R Z1146 u118 118),Z3719,(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R Z1761 u97 97),(R u105 Z2313 105)⟩⟩,⟨⟨⟨Z146,Z2462,Z146,Z146⟩,⟨(R Z666 u73 73),Z3319,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1340,Z3891,Z1340,Z1340⟩,Z1944⟩,⟨⟨Z257,(R u116 Z2674 116),Z257,Z257⟩,⟨(R Z774 u80 80),Z3460,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u25 Z1459 25),Z2072⟩,⟨⟨Z343,(R u127 Z2828 127),Z343,Z343⟩,⟨Z1045,Z3615,Z1045,Z1045⟩,Z1581,Z2232⟩,⟨⟨(R Z538 u9 9),Z3125,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1176,Z3761,Z1176,Z1176⟩,Z1796,Z2342⟩⟩,⟨⟨⟨Z172,(R u113 Z2511 113),Z172,Z172⟩,⟨(R Z694 u16 16),Z3338,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u89 Z1379 89),Z3915,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R Z1974 u118 118)⟩,⟨⟨Z281,(R u49 Z2700 49),Z281,Z281⟩,⟨Z926,Z3510,Z926,Z926⟩,Z1503,(R u105 Z2106 105)⟩,⟨⟨Z386,(R Z2967 u57 57),Z386,Z386⟩,⟨Z1082,Z3652,Z1082,Z1082⟩,Z1600,Z2256⟩,⟨⟨Z569,Z3168,Z569,Z569⟩,⟨Z1232,Z3787,Z1232,Z1232⟩,(R (R Z1843 u40 40) u52 52),Z2367⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700168 ok700168)
