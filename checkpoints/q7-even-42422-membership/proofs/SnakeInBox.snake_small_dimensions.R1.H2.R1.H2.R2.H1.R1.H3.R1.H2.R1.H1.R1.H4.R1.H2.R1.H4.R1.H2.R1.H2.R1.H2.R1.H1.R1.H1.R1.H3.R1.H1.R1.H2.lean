import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s700083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 62129722712109) (lf 57349) (lf 57349)) (node (lf 10404369013426366930954) (lf 3326251) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1098979476296204436) (lf 8781650092566125297862)) (node (node (lf 92919001325703) (lf 132507124760752) (lf 92919001325703) (lf 92919001325703)) (node (lf 15100747921) (lf 3375437) (lf 15100747921) (lf 15100747921)) (lf 33539064438813) (lf 103367511432038939215052822)) (node (node (lf 112711552835717) (lf 139105000128732) (lf 112711552835717) (lf 112711552835717)) (node (lf 10920940888539839889416) (lf 3457393) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 55530505183301) (lf 105181121531399715726983244)) (node (node (lf 46732801155093) (lf 3391755) (lf 46732801155093) (lf 46732801155093)) (lf 11142328850567594852390) (lf 58829174317131) (lf 1925351))) (node (node (node (lf 78582687194285503361908741) (lf 110016824868412175078228012) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 51131384569877) (lf 3309875) (lf 51131384569877) (lf 51131384569877)) (lf 12819292311) (lf 132505178579145)) (node (node (lf 7379454317793767399556) (lf 1135041811574325428) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 55528894341157) (lf 3391829) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 53332287332377)) (node (node (lf 25840603750411) (lf 140204310388959) (lf 25840603750411) (lf 25840603750411)) (node (lf 58827026571307) (lf 3187075) (lf 58827026571307) (lf 58827026571307)) (lf 1026937276696404100) (lf 1826911)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (lf 8781505959233624260750) (lf 128656686538890) (lf 134155788124324))) (node (node (node (lf 2617434119) (lf 61029808201775) (lf 2617434119) (lf 2617434119)) (node (lf 52228882915351) (lf 3277117) (lf 52228882915351) (lf 52228882915351)) (lf 12953526455) (lf 745559)) (node (node (lf 13624270987) (lf 16577896633) (lf 13624270987) (lf 13624270987)) (node (lf 1368103) (lf 3211615) (lf 1368103) (lf 1368103)) (lf 69823216607263) (lf 14564368537)) (node (node (lf 113810124955787) (lf 8389402689) (lf 113810124955787) (lf 113810124955787)) (node (lf 129205167055019) (lf 3277185) (lf 129205167055019) (lf 129205167055019)) (lf 113812943986823) (lf 69825364353055)) (node (node (lf 963870386017198214) (lf 3375389) (lf 963870386017198214) (lf 963870386017198214)) (lf 132503030833297) (lf 121509793849541) (lf 16577781927))) (node (node (node (lf 40133315338247) (lf 140203773452495) (lf 40133315338247) (lf 40133315338247)) (node (lf 10671595665) (lf 3342661) (lf 10671595665) (lf 10671595665)) (lf 4094124059) (lf 14832804037)) (node (node (lf 42334217707533) (lf 139105067163835) (lf 42334217707533) (lf 42334217707533)) (node (lf 127005875314855) (lf 3342691) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833775) (lf 104576584825608357357895706)) (node (node (lf 149534722326536) (lf 3326211) (lf 149534722326536) (lf 149534722326536)) (node (lf 97318390292621) (lf 2064508) (lf 97318390292621) (lf 97318390292621)) (lf 57730333745221) (lf 1843297)) (node (node (lf 10330573028832560971784) (lf 3326245) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1532087) (lf 61028197556239) (lf 7315742763)))) (node (node (node (node (lf 1106053) (lf 68727060930661) (lf 1106053) (lf 1106053)) (node (lf 102815008776331) (lf 3506477) (lf 102815008776331) (lf 102815008776331)) (lf 3825655831) (lf 8781650092566125265038)) (node (node (lf 110510650499205) (lf 64328208916533) (lf 110510650499205) (lf 110510650499205)) (node (lf 1008893188419813520) (lf 3539277) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 35738221977629) (lf 14564384919)) (node (node (lf 7527046286980976582794) (lf 16980541660) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716705222821) (lf 3178869) (lf 101716705222821) (lf 101716705222821)) (lf 46734412128261) (lf 123709890928797)) (node (node (lf 46732801122309) (lf 3440913) (lf 46732801122309) (lf 46732801122309)) (lf 91277957943849737030778894) (lf 58829040082955) (lf 7852597349))) (node (node (node (lf 13221568645) (lf 62129856929839) (lf 13221568645) (lf 13221568645)) (node (lf 10478164998020038606868) (lf 3506485) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 9076653869361651826838) (lf 132505178579089)) (node (node (lf 2885787659) (lf 1684415537855905846) (lf 2885787659) (lf 2885787659)) (node (lf 10773348927599370608644) (lf 3408215) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 35738356211759) (lf 12691792317210438565912)) (node (node (lf 43432789794823) (lf 1148555360443678910) (lf 43432789794823) (lf 43432789794823)) (node (lf 32438747488267) (lf 3277179) (lf 32438747488267) (lf 32438747488267)) (lf 56630151028807) (lf 53332690001999)) (node (node (lf 30238247673863) (lf 3375385) (lf 30238247673863) (lf 30238247673863)) (lf 132503030849709) (lf 42336231399437) (lf 7047274567))) (node (node (node (lf 9597689991) (lf 140203907735787) (lf 9597689991) (lf 9597689991)) (node (lf 34636696838159) (lf 3326271) (lf 34636696838159) (lf 34636696838159)) (lf 106115288703145) (lf 1744981)) (node (node (lf 1155085) (lf 16510779576) (lf 1155085) (lf 1155085)) (node (lf 30239321546759) (lf 3375457) (lf 30239321546759) (lf 30239321546759)) (lf 106115691405471) (lf 14564270233)) (node (node (lf 6420178585566483398790) (lf 1729451534465105984) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 24741897609229) (lf 1245208) (lf 24741897609229) (lf 24741897609229)) (lf 127008023109831) (lf 123710025162959)) (node (node (lf 31337759301653) (lf 3490077) (lf 31337759301653) (lf 31337759301653)) (lf 132504104607889) (lf 121510062301325) (lf 62129454243881))) (node (node (node (lf 13745036271621) (lf 9372026984762366017742) (lf 13745036271621) (lf 13745036271621)) (node (lf 12953313433) (lf 3342663) (lf 12953313433) (lf 12953313433)) (lf 8254873627) (lf 14295802005)) (node (node (lf 42334217805837) (lf 2072701) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035927981128999046) (lf 3178857) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 9371806279240076607646) (lf 53332555816989)) (node (node (lf 11879456909) (lf 3424517) (lf 11879456909) (lf 11879456909)) (lf 96768634470564) (lf 12101532526851584983048) (lf 1585320401457348696)) (node (node (lf 7969822186296669536392) (lf 3326247) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825639461) (lf 12322848423038629232654) (lf 8255266891)))) (node (node (node (node (lf 1089541) (lf 68727060930605) (lf 1089541) (lf 1089541)) (node (lf 1286173) (lf 3440943) (lf 1286173) (lf 1286173)) (lf 7986470967) (lf 132505178595533)) (node (node (lf 92919001391241) (lf 16980549845) (lf 92919001391241) (lf 92919001391241)) (node (lf 1008911880117485712) (lf 3457359) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 68723839311901) (lf 16577650887)) (node (node (lf 25839664226315) (lf 8523604031) (lf 25839664226315) (lf 25839664226315)) (node (lf 828759099802173604) (lf 3211639) (lf 828759099802173604) (lf 828759099802173604)) (lf 125907840344261) (lf 139103053717709)) (node (node (lf 10182981059645553156100) (lf 3178773) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 131404458746027) (lf 12175328519691929477130) (lf 7315693637))) (node (node (node (lf 11074183301) (lf 69826572574799) (lf 11074183301) (lf 11074183301)) (node (lf 14832345243) (lf 3522871) (lf 14832345243) (lf 14832345243)) (lf 31339772715033) (lf 132506252353681)) (node (node (lf 2885902347) (lf 17114783959) (lf 2885902347) (lf 2885902347)) (node (lf 99517145063557) (lf 3342681) (lf 99517145063557) (lf 99517145063557)) (lf 69823350956079) (lf 14564384969)) (node (node (lf 96216999387275) (lf 8523849841) (lf 96216999387275) (lf 96216999387275)) (node (lf 10994736881380318601226) (lf 3416479) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 56630687948871) (lf 53332689936415)) (node (node (lf 47830836371463) (lf 3490073) (lf 47830836371463) (lf 47830836371463)) (lf 106114751783057) (lf 59929625468997) (lf 7449927719))) (node (node (node (lf 11208351879) (lf 132507192058063) (lf 11208351879) (lf 11208351879)) (node (lf 10551960982613777399830) (lf 3440961) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115288604825) (lf 7852499029)) (node (node (lf 24740957888523) (lf 2056315) (lf 24740957888523) (lf 24740957888523)) (node (lf 56628540203047) (lf 3490145) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117047) (lf 8255152219)) (node (node (lf 7600842271574581174406) (lf 3195139) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 59926403964941) (lf 1409068) (lf 59926403964941) (lf 59926403964941)) (lf 1035945575865442438) (lf 123710025097375)) (node (node (lf 48932092846103) (lf 3440927) (lf 48932092846103) (lf 48932092846103)) (lf 8855301943827497287824) (lf 990906280989769868) (lf 57731139051561))) (node (node (node (lf 40133852209157) (lf 7584211053) (lf 40133852209157) (lf 40133852209157)) (node (lf 15101075615) (lf 3457353) (lf 15101075615) (lf 15101075615)) (lf 16845889723) (lf 6376071255)) (node (node (lf 95118293049483) (lf 8389501021) (lf 95118293049483) (lf 95118293049483)) (node (lf 22542605918217) (lf 3244397) (lf 22542605918217) (lf 22542605918217)) (lf 4362575929) (lf 68725987057749)) (node (node (lf 14027202705) (lf 3514795) (lf 14027202705) (lf 14027202705)) (lf 96768634421388) (lf 972891882211819716) (lf 15101272273)) (node (node (lf 50029859676187) (lf 3457321) (lf 50029859676187) (lf 50029859676187)) (lf 4094074901) (lf 122609573945547) (lf 16040943819)))) (node (node (node (node (lf 1409392645) (lf 59930162339885) (lf 1409392645) (lf 1409392645)) (node (lf 33537051025421) (lf 3162419) (lf 33537051025421) (lf 33537051025421)) (lf 12416639143) (lf 132506252353743)) (node (node (lf 6198790635083801870468) (lf 16443416757) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528357437477) (lf 3227987) (lf 55528357437477) (lf 55528357437477)) (lf 68723570745373) (lf 53332287348809)) (node (node (lf 43431850270727) (lf 140204578889951) (lf 43431850270727) (lf 43431850270727)) (node (lf 828759099802157192) (lf 3309943) (lf 828759099802157192) (lf 828759099802157192)) (lf 125908377247941) (lf 1135030266232471756)) (node (node (lf 117110136348821) (lf 3293461) (lf 117110136348821) (lf 117110136348821)) (lf 8781505959783715651750) (lf 129206375243915) (lf 107598678076773038304034852))) (node (node (node (lf 1543577607) (lf 69826438324271) (lf 1543577607) (lf 1543577607)) (node (lf 990878240020267148) (lf 3391803) (lf 990878240020267148) (lf 990878240020267148)) (lf 35737953443865) (lf 8855446076609906933904)) (node (node (lf 9597722763) (lf 16577650871) (lf 9597722763) (lf 9597722763)) (node (lf 125905692565637) (lf 3539291) (lf 125905692565637) (lf 125905692565637)) (lf 69823216705567) (lf 15101272277)) (node (node (lf 113809185431687) (lf 8523751489) (lf 113809185431687) (lf 113809185431687)) (node (lf 102815948431499) (lf 3383707) (lf 102815948431499) (lf 102815948431499)) (lf 12027736550504451858438) (lf 69825364451359)) (node (node (lf 118208171548823) (lf 3244315) (lf 118208171548823) (lf 118208171548823)) (lf 97318390276241) (lf 12249052438445024641036) (lf 16577847527))) (node (node (node (lf 7305658333200028598407) (lf 132507191861423) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819095707) (lf 3547567) (lf 12819095707) (lf 12819095707)) (lf 7084382990303170461848) (lf 102762974726248130400518164)) (node (node (lf 24740152582149) (lf 13946297033705294348346) (lf 24740152582149) (lf 24740152582149)) (node (lf 100617059377319) (lf 3195235) (lf 100617059377319) (lf 100617059377319)) (lf 105015911243935) (lf 6376087579)) (node (node (lf 1224988445433233416) (lf 3260675) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11068532857727317475340) (lf 1671244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 40136939708425) (lf 140202699514015)) (node (node (lf 10330428896601853558792) (lf 3178789) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 483383) (lf 52232104534087) (lf 1925227))) (node (node (node (lf 40134926016521) (lf 132507191877809) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953297041) (lf 3244363) (lf 12953297041) (lf 12953297041)) (lf 1126004372998013082) (lf 7986733143)) (node (node (lf 112709673787525) (lf 68727329366077) (lf 112709673787525) (lf 112709673787525)) (node (lf 57728185999397) (lf 3342703) (lf 57728185999397) (lf 57728185999397)) (lf 12953526449) (lf 68725987057693)) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (lf 61026049810447) (lf 972891882211819656) (lf 876647)) (node (node (lf 50029859659787) (lf 3195179) (lf 50029859659787) (lf 50029859659787)) (lf 16443187381) (lf 131405532717255) (lf 15772246187))))) (node (node (node (node (node (lf 90117) (lf 68726792478797) (lf 90117) (lf 90117)) (node (lf 10404369013426501148682) (lf 3375405) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 1499191) (lf 8191291231262545068174)) (node (node (lf 110511187370119) (lf 132507124760752) (lf 110511187370119) (lf 110511187370119)) (node (lf 15101075609) (lf 3391821) (lf 15101075609) (lf 15101075609)) (lf 68723570860077) (lf 14967054551)) (node (node (lf 112711552966797) (lf 16980590836) (lf 112711552966797) (lf 112711552966797)) (node (lf 10920940896786378440712) (lf 3482023) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 42336097181701) (lf 105181121531399715726983196)) (node (node (lf 29139004465157) (lf 3244301) (lf 29139004465157) (lf 29139004465157)) (lf 11142328842320922066958) (lf 43435877294091) (lf 15705358564))) (node (node (node (lf 9463472261) (lf 1957999) (lf 9463472261) (lf 9463472261)) (node (lf 51131384569869) (lf 3326259) (lf 51131384569869) (lf 51131384569869)) (lf 16577454263) (lf 114912724066449)) (node (node (lf 1138699) (lf 2023543) (lf 1138699) (lf 1138699)) (node (lf 55528357404677) (lf 3424597) (lf 55528357404677) (lf 55528357404677)) (lf 35738356244527) (lf 48933972287513)) (node (node (lf 43432789794827) (lf 140204310388927) (lf 43432789794827) (lf 43432789794827)) (node (lf 32438613270539) (lf 3195259) (lf 32438613270539) (lf 32438613270539)) (lf 1026937276964839556) (lf 53332690034767)) (node (node (lf 17044108140551) (lf 3277079) (lf 17044108140551) (lf 17044108140551)) (lf 97318524526761) (lf 1679437) (lf 1892455))) (node (node (node (lf 4764917767) (lf 69826438094895) (lf 4764917767) (lf 4764917767)) (node (lf 34636696870927) (lf 3309885) (lf 34636696870927) (lf 34636696870927)) (lf 101717107875993) (lf 185823505596500)) (node (node (lf 11476885643) (lf 16577667257) (lf 11476885643) (lf 11476885643)) (node (lf 30239724216359) (lf 3244383) (lf 30239724216359) (lf 30239724216359)) (lf 96114251527134608856891422) (lf 15101272265)) (node (node (lf 113811198697611) (lf 7584096321) (lf 113811198697611) (lf 113811198697611)) (node (lf 1053944579064422538) (lf 3309953) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 127008023060679) (lf 105785658228184424664186958)) (node (node (lf 963870386419851398) (lf 3391773) (lf 963870386419851398) (lf 963870386419851398)) (lf 106114751733905) (lf 112713566560397) (lf 15503777959))) (node (node (node (lf 22541666164743) (lf 140203773452463) (lf 22541666164743) (lf 22541666164743)) (node (lf 12953313437) (lf 3211591) (lf 12953313437) (lf 12953313437)) (lf 4228341803) (lf 16443482325)) (node (node (lf 24740957888517) (lf 140204578791611) (lf 24740957888517) (lf 24740957888517)) (node (lf 127005875364007) (lf 3391845) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 1810525)) (node (node (lf 11879456911) (lf 3350935) (lf 11879456911) (lf 11879456911)) (node (lf 95119232770189) (lf 2080894) (lf 95119232770189) (lf 95119232770189)) (lf 57729259970569) (lf 6510338141)) (node (node (lf 12416393365) (lf 3211559) (lf 12416393365) (lf 12416393365)) (lf 12483739828) (lf 61029271330887) (lf 8255299691)))) (node (node (node (node (lf 1138821) (lf 62129722662989) (lf 1138821) (lf 1138821)) (node (lf 86871888846986) (lf 3522861) (lf 86871888846986) (lf 86871888846986)) (lf 7986421815) (lf 8781650092016033906830)) (node (node (lf 92919001325701) (lf 1675407238955302964) (lf 92919001325701) (lf 92919001325701)) (node (lf 1008911880251736216) (lf 3359055) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 68723839311925) (lf 14967038151)) (node (node (lf 7527046286980976582788) (lf 2089087) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716168319113) (lf 3195253) (lf 101716168319113) (lf 101716168319113)) (lf 11953940565910847266820) (lf 139103322218701)) (node (node (lf 10182836931263069331460) (lf 3457297) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 131403519221931) (lf 58829979639883) (lf 7047258181))) (node (node (node (lf 10000375941) (lf 69826572574823) (lf 10000375941) (lf 10000375941)) (node (lf 10478164998020038606860) (lf 3359031) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1515577) (lf 132506252353737)) (node (node (lf 5033271307) (lf 1684411688424226870) (lf 5033271307) (lf 5033271307)) (node (lf 99517413531813) (lf 3424599) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211743) (lf 12691760790363645214744)) (node (node (lf 43433863536647) (lf 1148555360443547838) (lf 43433863536647) (lf 43433863536647)) (node (lf 58827831894059) (lf 3309947) (lf 58827831894059) (lf 58827831894059)) (lf 43435608825863) (lf 69825498701911)) (node (node (lf 47830433718279) (lf 3408153) (lf 47830433718279) (lf 47830433718279)) (lf 106114751783081) (lf 59929625469003) (lf 7047274535))) (node (node (node (lf 10134560903) (lf 132507192090831) (lf 10134560903) (lf 10134560903)) (node (lf 52231030431767) (lf 3350935) (lf 52231030431767) (lf 52231030431767)) (lf 12953526453) (lf 5973385285)) (node (node (lf 15944059559947) (lf 135256306548920) (lf 15944059559947) (lf 15944059559947)) (node (lf 56628540153895) (lf 3408225) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117051) (lf 8265118743802991411352)) (node (node (lf 7600770206283894702214) (lf 1729451533659799616) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 59926403964965) (lf 1277980) (lf 59926403964965) (lf 59926403964965)) (lf 118211393151111) (lf 140202833862871)) (node (node (lf 48929945346069) (lf 3522845) (lf 48929945346069) (lf 48929945346069)) (lf 7084346957107568115856) (lf 121509793800333) (lf 57731273269289))) (node (node (node (lf 22541129293829) (lf 8855513644349823500462) (lf 22541129293829) (lf 22541129293829)) (node (lf 15100797081) (lf 3375433) (lf 15100797081) (lf 15100797081)) (lf 94905178124558541550600218) (lf 16443416725)) (node (node (lf 81000834017453136196747268) (lf 8389615725) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1035927981531652230) (lf 3211625) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1581121) (lf 51133398229021)) (node (node (lf 14026940557) (lf 3449251) (lf 14026940557) (lf 14026940557)) (lf 792728653582860428) (lf 12101532535098123534344) (lf 15101321437)) (node (node (lf 1269787) (lf 3375401) (lf 1269787) (lf 1269787)) (lf 3825639445) (lf 12322920480632667160590) (lf 8255266859)))) (node (node (node (node (lf 872488965) (lf 62129722466349) (lf 872488965) (lf 872488965)) (node (lf 15944730714125) (lf 3457327) (lf 15944730714125) (lf 15944730714125)) (lf 3691307031) (lf 123709085573321)) (node (node (lf 110511187435657) (lf 16980549813) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351717) (lf 3539279) (lf 1351717) (lf 1351717)) (lf 33538661785629) (lf 16577650839)) (node (node (lf 43431850270731) (lf 69827243663423) (lf 43431850270731) (lf 43431850270731)) (node (lf 792726454291169416) (lf 3228023) (lf 792726454291169416) (lf 792726454291169416)) (lf 112713432342661) (lf 121510330736797)) (node (node (lf 117108525703317) (lf 3195157) (lf 117108525703317) (lf 117108525703317)) (lf 131403384971407) (lf 12175328519692063694858) (lf 7315693605))) (node (node (node (lf 13221666949) (lf 69826572574767) (lf 13221666949) (lf 13221666949)) (node (lf 10537312397) (lf 3178809) (lf 10537312397) (lf 10537312397)) (lf 35737953542185) (lf 8265082710607389065360)) (node (node (lf 5033385995) (lf 17114783927) (lf 5033385995) (lf 5033385995)) (node (lf 125906229469349) (lf 3359067) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956063) (lf 119311441666201)) (node (node (lf 113809185431691) (lf 8523849825) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816082665643) (lf 3506557) (lf 102816082665643) (lf 102816082665643)) (lf 47834057990151) (lf 69825498701855)) (node (node (lf 47832447049751) (lf 3522841) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607919) (lf 51132458639373) (lf 7986798631))) (node (node (node (lf 13355835527) (lf 132507192058031) (lf 13355835527) (lf 13355835527)) (node (lf 10551960982613777399822) (lf 3473729) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12953526441) (lf 6241820693)) (node (node (lf 42333143932939) (lf 69827377979451) (lf 42333143932939) (lf 42333143932939)) (node (lf 56628003266567) (lf 3514795) (lf 56628003266567) (lf 56628003266567)) (lf 106115691307167) (lf 6241869851)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 59927477723173) (lf 1425454) (lf 59927477723173) (lf 59927477723173)) (lf 1646665) (lf 140202833862815)) (node (node (lf 31337759285257) (lf 3473695) (lf 31337759285257) (lf 31337759285257)) (lf 8855301943827363070096) (lf 990904631520952460) (lf 62129453998121))) (node (node (node (lf 40134925950981) (lf 7584211049) (lf 40134925950981) (lf 40134925950981)) (node (lf 10537345169) (lf 3490121) (lf 10537345169) (lf 10537345169)) (lf 12550758555) (lf 5973401671)) (node (node (lf 112710479093899) (lf 8389500989) (lf 112710479093899) (lf 112710479093899)) (node (lf 57727112241189) (lf 3342701) (lf 57727112241189) (lf 57727112241189)) (lf 1441187619047702584) (lf 53332555767837)) (node (node (lf 7674638247921714299016) (lf 3522821) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 7969930299079227113608) (lf 1013431976714764496)) (node (node (lf 32437539397643) (lf 3506473) (lf 32437539397643) (lf 32437539397643)) (lf 3557072917) (lf 131405666967755) (lf 16040943787)))) (node (node (node (node (lf 2483200005) (lf 68726792233005) (lf 2483200005) (lf 2483200005)) (node (lf 51131384569883) (lf 3195187) (lf 51131384569883) (lf 51131384569883)) (lf 12416639127) (lf 123709085573265)) (node (node (lf 7379382255801213173892) (lf 139104664461525) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 29139809902597) (lf 3277139) (lf 29139809902597) (lf 29139809902597)) (lf 95509714830349899919687724) (lf 53332287348761)) (node (node (lf 25840603766799) (lf 140204578889919) (lf 25840603766799) (lf 25840603766799)) (node (lf 1400875) (lf 3342711) (lf 1400875) (lf 1400875)) (lf 125907840311429) (lf 1008927826794610844)) (node (node (lf 954848893111279748) (lf 3326229) (lf 954848893111279748) (lf 954848893111279748)) (lf 8781442908838841073806) (lf 128656686547147) (lf 16443547845))) (node (node (node (lf 4764803079) (lf 61030076637231) (lf 4764803079) (lf 4764803079)) (node (lf 1302559) (lf 3506491) (lf 1302559) (lf 1302559)) (lf 11511056563710617616424) (lf 8855446076609772716176)) (node (node (lf 11476770955) (lf 135805189939383) (lf 11476770955) (lf 11476770955)) (node (lf 810742502202318980) (lf 3244381) (lf 810742502202318980) (lf 810742502202318980)) (lf 34638307647519) (lf 123709622493337)) (node (node (lf 113810124972175) (lf 8523620417) (lf 113810124972175) (lf 113810124972175)) (node (lf 129205167038635) (lf 3178881) (lf 129205167038635) (lf 129205167038635)) (lf 12027736550504854511622) (lf 69825364418639)) (node (node (lf 118207768879239) (lf 3277083) (lf 118207768879239) (lf 118207768879239)) (lf 132503030833321) (lf 12249124496039062568972) (lf 16040911047))) (node (node (node (lf 1122313) (lf 140203773485263) (lf 1122313) (lf 1122313)) (node (lf 14966579343) (lf 3178821) (lf 14966579343) (lf 14966579343)) (lf 1531963) (lf 14832836821)) (node (node (lf 42332338626565) (lf 13946306040904549089338) (lf 42332338626565) (lf 42332338626565)) (node (lf 96218610196615) (lf 3228003) (lf 96218610196615) (lf 96218610196615)) (lf 140200551866543) (lf 8255135819)) (node (node (lf 1224988445433233416) (lf 3285391) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11068532865973856059404) (lf 1687630) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 57730333745223) (lf 1008928926440472734)) (node (node (lf 10330573011789929414664) (lf 3227941) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 168229171806260) (lf 61028197556295) (lf 7449976939))) (node (node (node (lf 40134926082057) (lf 16175186128) (lf 40134926082057) (lf 40134926082057)) (node (lf 15100780689) (lf 3260747) (lf 15100780689) (lf 15100780689)) (lf 35738222026797) (lf 6376054807)) (node (node (lf 95118293082253) (lf 68727329235005) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112224777) (lf 3375473) (lf 57727112224777) (lf 57727112224777)) (lf 106115624272048) (lf 51132995575837)) (node (node (lf 46731190542357) (lf 3424519) (lf 46731190542357) (lf 46731190542357)) (lf 34637770711055) (lf 972891882211803272) (lf 194620672491620)) (node (node (lf 50031738740763) (lf 3244331) (lf 50031738740763) (lf 50031738740763)) (lf 12148056213) (lf 113813078204559) (lf 1126030764498567338))))) (node (node (node (node (node (lf 90119) (lf 68726792478765) (lf 90119) (lf 90119)) (node (lf 87421711769739) (lf 3391789) (lf 87421711769739) (lf 87421711769739)) (lf 4228325431) (lf 8781587041621250719886)) (node (node (lf 110512261111943) (lf 16174940336) (lf 110512261111943) (lf 110512261111943)) (node (lf 15101075601) (lf 3440973) (lf 15101075601) (lf 15101075601)) (lf 68723570860061) (lf 14564384967)) (node (node (lf 6346382602072256233604) (lf 139105000128732) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10920940896786378424328) (lf 3506545) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 55531042054213) (lf 123709890928845)) (node (node (lf 46731190509573) (lf 3375377) (lf 46731190509573) (lf 46731190509573)) (lf 11142328850567594852366) (lf 58829979623499) (lf 1876069))) (node (node (node (lf 10000343173) (lf 69826572574827) (lf 10000343173) (lf 10000343173)) (node (lf 10478020865789331144716) (lf 3391797) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 16577388711) (lf 132506252353741)) (node (node (lf 1006739467) (lf 65427854778423) (lf 1006739467) (lf 1006739467)) (node (lf 55528894275589) (lf 3473749) (lf 55528894275589) (lf 55528894275589)) (lf 35738356244511) (lf 53332287234073)) (node (node (lf 43433863536651) (lf 140204310257855) (lf 43433863536651) (lf 43433863536651)) (node (lf 58827831877675) (lf 3219847) (lf 58827831877675) (lf 58827831877675)) (lf 1630279) (lf 69825498701915)) (node (node (lf 30238650343447) (lf 3293463) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783085) (lf 51132458688581) (lf 7449944167))) (node (node (node (lf 4765048839) (lf 110621361578709332567834670) (lf 4765048839) (lf 4765048839)) (node (lf 52228882915343) (lf 3211583) (lf 52228882915343) (lf 52228882915343)) (lf 12416639145) (lf 1761493)) (node (node (lf 13624500363) (lf 16443449529) (lf 13624500363) (lf 13624500363)) (node (lf 25841275035655) (lf 3318163) (lf 25841275035655) (lf 25841275035655)) (lf 96114251522628260181950494) (lf 123709622395033)) (node (node (lf 113810124955783) (lf 1729451534465237088) (lf 113810124955783) (lf 113810124955783)) (node (lf 1417261) (lf 3342721) (lf 1417261) (lf 1417261)) (lf 118210990497927) (lf 105785658228184424664186910)) (node (node (lf 1253401) (lf 3440925) (lf 1253401) (lf 1253401)) (lf 132504104607913) (lf 121510062301381) (lf 1108016365720617126))) (node (node (node (lf 40133852209159) (lf 131407143362735) (lf 40133852209159) (lf 40133852209159)) (node (lf 15100797085) (lf 3260743) (lf 15100797085) (lf 15100797085)) (lf 4228341787) (lf 14832803989)) (node (node (lf 42333143932933) (lf 138555311341754) (lf 42333143932933) (lf 42333143932933)) (node (lf 127005875298439) (lf 3539301) (lf 127005875298439) (lf 127005875298439)) (lf 140200551768223) (lf 53332555817037)) (node (node (lf 14026940559) (lf 3391749) (lf 14026940559) (lf 14026940559)) (lf 97318390243469) (lf 12101532535098123534404) (lf 6510338137)) (node (node (lf 14563877013) (lf 3260711) (lf 14563877013) (lf 14563877013)) (lf 1482805) (lf 61029271330831) (lf 7449960523)))) (node (node (node (node (lf 1138823) (lf 62129722662957) (lf 1138823) (lf 1138823)) (node (lf 102265051635850) (lf 3359023) (lf 102265051635850) (lf 102265051635850)) (lf 4228309031) (lf 114912858317001)) (node (node (lf 110511187370117) (lf 1675403389523623988) (lf 110511187370117) (lf 110511187370117)) (node (lf 1008911880251736208) (lf 3408207) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 35738221912093) (lf 16577716439)) (node (node (lf 1171471) (lf 8523735135) (lf 1171471) (lf 1171471)) (node (lf 101716705222793) (lf 3277173) (lf 101716705222793) (lf 101716705222793)) (lf 11953940565911115702276) (lf 123709890863261)) (node (node (lf 10182981046451145187332) (lf 3490065) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 105015105904807) (lf 50033081278475) (lf 7047258149))) (node (node (node (lf 11074117765) (lf 62129856897103) (lf 11074117765) (lf 11074117765)) (node (lf 10478164998020038557708) (lf 3424567) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 35737953558569) (lf 123709085524113)) (node (node (lf 2885804043) (lf 13798732086115580952630) (lf 2885804043) (lf 2885804043)) (node (lf 95119098552453) (lf 3178841) (lf 95119098552453) (lf 95119098552453)) (lf 69823350956087) (lf 123709622509769)) (node (node (lf 43433863667727) (lf 1148555359906676926) (lf 43433863667727) (lf 43433863667727)) (node (lf 58827026554891) (lf 3342715) (lf 58827026554891) (lf 58827026554891)) (lf 56630687899719) (lf 53332690001951)) (node (node (lf 47832447000599) (lf 3424537) (lf 47832447000599) (lf 47832447000599)) (lf 97318524493969) (lf 51132458688525) (lf 7986864231))) (node (node (node (lf 11208302727) (lf 132507192090799) (lf 11208302727) (lf 11208302727)) (node (lf 10551816850382935736334) (lf 3375425) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12416622761) (lf 5973385237)) (node (node (lf 24740152582155) (lf 16510550200) (lf 24740152582155) (lf 24740152582155)) (node (lf 56627600613383) (lf 3440993) (lf 56627600613383) (lf 56627600613383)) (lf 106115691372719) (lf 6376104027)) (node (node (lf 7600842263877932630150) (lf 3162371) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538124898317) (lf 1294366) (lf 33538124898317) (lf 33538124898317)) (lf 127008023044231) (lf 123710025162911)) (node (node (lf 31337759301641) (lf 3359007) (lf 31337759301641) (lf 31337759301641)) (lf 8855234388183685070992) (lf 990906280989769924) (lf 62129454227529))) (node (node (node (lf 40133315338245) (lf 9372022478413690945710) (lf 40133315338245) (lf 40133315338245)) (node (lf 12953313425) (lf 3408201) (lf 12953313425) (lf 12953313425)) (lf 12819325099) (lf 9003002018649834291348)) (node (node (lf 95117487743115) (lf 8389615677) (lf 95117487743115) (lf 95117487743115)) (node (lf 1384489) (lf 3342697) (lf 1384489) (lf 1384489)) (lf 4362592317) (lf 68725718605853)) (node (node (lf 11879456905) (lf 3482023) (lf 11879456905) (lf 11879456905)) (lf 96768634470540) (lf 12101532535098123517960) (lf 15101305049)) (node (node (lf 17044376608779) (lf 3408169) (lf 17044376608779) (lf 17044376608779)) (lf 7852204085) (lf 12322920488879339945998) (lf 7181262891)))) (node (node (node (node (lf 2483101701) (lf 68726792429645) (lf 2483101701) (lf 2483101701)) (node (lf 33537051025429) (lf 3506479) (lf 33537051025429) (lf 33537051025429)) (lf 93696104730989123407757334) (lf 132505178595529)) (node (node (lf 110512261177481) (lf 16443547861) (lf 110512261177481) (lf 110512261177481)) (node (lf 29140078370853) (lf 3162451) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810925) (lf 9076798002144061472918)) (node (node (lf 17043571204103) (lf 115457101795695841518534718) (lf 17043571204103) (lf 17043571204103)) (node (lf 828755251310133384) (lf 3252619) (lf 828755251310133384) (lf 828755251310133384)) (lf 125908377215173) (lf 139103053717661)) (node (node (lf 117110136316053) (lf 3227925) (lf 117110136316053) (lf 117110136316053)) (lf 131404458746023) (lf 129206509478091) (lf 7852564517))) (node (node (node (lf 13221798021) (lf 62129856700463) (lf 13221798021) (lf 13221798021)) (node (lf 14832345237) (lf 3211577) (lf 14832345237) (lf 14832345237)) (lf 35737953542169) (lf 8855378520966094717072)) (node (node (lf 5033517067) (lf 16577781975) (lf 5033517067) (lf 5033517067)) (node (lf 99517413499013) (lf 3391835) (lf 99517413499013) (lf 99517413499013)) (lf 34638576082975) (lf 14564384921)) (node (node (lf 87420906365063) (lf 8523849793) (lf 87420906365063) (lf 87420906365063)) (node (lf 96218878664843) (lf 3539325) (lf 96218878664843) (lf 96218878664843)) (lf 56630151012359) (lf 69825364451407)) (node (node (lf 10256777044238889312262) (lf 3162395) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 132503030849681) (lf 59928551661581) (lf 6912794663))) (node (node (node (lf 11208417415) (lf 140203907735759) (lf 11208417415) (lf 11208417415)) (node (lf 10551960982613777367054) (lf 3506497) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12953526425) (lf 5704818709)) (node (node (lf 42334217674763) (lf 13946306041455445885018) (lf 42334217674763) (lf 42334217674763)) (node (lf 10847144912192706764806) (lf 3539297) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 140200686117039) (lf 6376087627)) (node (node (lf 9346855575561) (lf 3227907) (lf 9346855575561) (lf 9346855575561)) (node (lf 11068316684945203691532) (lf 1572928) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 48933166964805) (lf 140202699579599)) (node (node (lf 48929945329673) (lf 3490079) (lf 48929945329673) (lf 48929945329673)) (lf 450613) (lf 990906280989720716) (lf 13282160193960349040680))) (node (node (node (lf 22541666230281) (lf 7584194665) (lf 22541666230281) (lf 22541666230281)) (node (lf 12953297049) (lf 3539273) (lf 12953297049) (lf 12953297049)) (lf 16845856939) (lf 5973401623)) (node (node (lf 112711552835723) (lf 8389369917) (lf 112711552835723) (lf 112711552835723)) (node (lf 57728185999399) (lf 3244399) (lf 57728185999399) (lf 57728185999399)) (lf 12953575609) (lf 68725987057741)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (lf 61026049810471) (lf 936859236700815496) (lf 843877)) (node (node (lf 50029725442059) (lf 3522857) (lf 50029725442059) (lf 50029725442059)) (lf 93091568025198314593222676) (lf 131406606508239) (lf 16846250187)))) (node (node (node (node (lf 4630683653) (lf 110016824881924623630630988) (lf 4630683653) (lf 4630683653)) (node (lf 33537050976269) (lf 3227955) (lf 33537050976269) (lf 33537050976269)) (lf 16577405111) (lf 132505178595473)) (node (node (lf 7379454313395251101828) (lf 139104664461493) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 55528894308389) (lf 3293523) (lf 55528894308389) (lf 55528894308389)) (lf 95509714830349899919687708) (lf 48934106505241)) (node (node (lf 43432789811215) (lf 140204578824415) (lf 43432789811215) (lf 43432789811215)) (node (lf 32438747504683) (lf 3449251) (lf 32438747504683) (lf 32438747504683)) (lf 954875284611965060) (lf 1135030266232471708)) (node (node (lf 954862087250813060) (lf 3162391) (lf 954862087250813060) (lf 954862087250813060)) (lf 8781505959783715651726) (lf 113263389532298) (lf 16443547813))) (node (node (node (lf 1543626759) (lf 69826438291535) (lf 1543626759) (lf 1543626759)) (node (lf 17044242358287) (lf 3178813) (lf 17044242358287) (lf 17044242358287)) (lf 11511025036863824265240) (lf 712789)) (node (node (lf 13624254603) (lf 1144050110474928310) (lf 13624254603) (lf 13624254603)) (node (lf 1026919682362613892) (lf 3293533) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 69823216672815) (lf 14564368585)) (node (node (lf 113811198713999) (lf 8389533793) (lf 113811198713999) (lf 113811198713999)) (node (lf 129204227498123) (lf 3211649) (lf 129204227498123) (lf 129204227498123)) (lf 118211393167559) (lf 52232641437727)) (node (node (lf 118209782210711) (lf 3293467) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766673) (lf 12249124504285601153036) (lf 16040911015))) (node (node (node (lf 13745036271623) (lf 140203773485231) (lf 13745036271623) (lf 13745036271623)) (node (lf 8191210140077751713934) (lf 3260741) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4228358203) (lf 16443449557)) (node (node (lf 24740957921293) (lf 140204713140459) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005338443943) (lf 3260771) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 6107521051)) (node (node (lf 149534722342924) (lf 3293443) (lf 149534722342924) (lf 149534722342924)) (node (lf 11068532865973856010252) (lf 1835104) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 48933166964745) (lf 1144037465621381278)) (node (node (lf 10330573028832560988180) (lf 3260709) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1499317) (lf 61029271330891) (lf 8255283307))) (node (node (node (lf 92918464454791) (lf 16175186096) (lf 92918464454791) (lf 92918464454791)) (node (lf 15101075613) (lf 3293515) (lf 15101075613) (lf 15101075613)) (lf 35738222026781) (lf 5839052823)) (node (node (lf 112711552868493) (lf 114852565098911132447113276) (lf 112711552868493) (lf 112711552868493)) (node (lf 57728185999369) (lf 3408241) (lf 57728185999369) (lf 57728185999369)) (lf 1613893) (lf 68725718556701)) (node (node (lf 29138736029701) (lf 3490055) (lf 29138736029701) (lf 29138736029701)) (lf 61027123585063) (lf 1663051) (lf 1892581)) (node (node (lf 10404224882845128286218) (lf 3260715) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 16443154597) (lf 131406606491851) (lf 68727060930667))))) (node (node (node (node (node (lf 141837671120900) (lf 59930564993069) (lf 141837671120900) (lf 141837671120900)) (node (lf 102815008792731) (lf 3457325) (lf 102815008792731) (lf 102815008792731)) (lf 3825655847) (lf 8781650092566125297806)) (node (node (lf 92918464454789) (lf 2007157) (lf 92918464454789) (lf 92918464454789)) (node (lf 864778000343957648) (lf 3457357) (lf 864778000343957648) (lf 864778000343957648)) (lf 35738221977645) (lf 16577667287)) (node (node (lf 7526974222789667537028) (lf 16980590812) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 92919941079177) (lf 3539313) (lf 92919941079177) (lf 92919941079177)) (lf 46734143692805) (lf 139103322218709)) (node (node (lf 46732801187861) (lf 3408145) (lf 46732801187861) (lf 46732801187861)) (lf 11142328850567594819598) (lf 50032947060747) (lf 7315726437))) (node (node (node (lf 11074084997) (lf 62129856929871) (lf 11074084997) (lf 11074084997)) (node (lf 10478164980977407000588) (lf 3473717) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16577388695) (lf 123709085556881)) (node (node (lf 1812045835) (lf 1684415537855905878) (lf 1812045835) (lf 1812045835)) (node (lf 10773348927599102173188) (lf 3359063) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 69823350956091) (lf 12691792317210438565960)) (node (node (lf 25840603750407) (lf 1148555360443678942) (lf 25840603750407) (lf 25840603750407)) (node (lf 58826892337163) (lf 3244411) (lf 58826892337163) (lf 58826892337163)) (lf 47834058006599) (lf 53332690034719)) (node (node (lf 47830836387863) (lf 3326231) (lf 47830836387863) (lf 47830836387863)) (lf 97318524526737) (lf 59928551710789) (lf 7986815079))) (node (node (node (lf 79187223900077411688054791) (lf 110621361574202983892762670) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 52231030431771) (lf 3244351) (lf 52231030431771) (lf 52231030431771)) (lf 12416639129) (lf 1753300)) (node (node (lf 7453250302387237781643) (lf 16510779608) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 56628003282983) (lf 3342687) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 15101272217)) (node (node (lf 113811198697607) (lf 1729451534465237056) (lf 113811198697607) (lf 113811198697607)) (node (lf 33538124898341) (lf 1179664) (lf 33538124898341) (lf 33538124898341)) (lf 127007083520135) (lf 105785658223678075989245982)) (node (node (lf 13745439023113) (lf 3473693) (lf 13745439023113) (lf 13745439023113)) (lf 132503030800529) (lf 114912724033677) (lf 62129454243913))) (node (node (node (lf 40134925950983) (lf 140203773255855) (lf 40134925950983) (lf 40134925950983)) (node (lf 10671562897) (lf 3293511) (lf 10671562897) (lf 10671562897)) (lf 3959775259) (lf 16443416773)) (node (node (lf 42334217674757) (lf 139654822969530) (lf 42334217674757) (lf 42334217674757)) (node (lf 819750800968704134) (lf 3506535) (lf 819750800968704134) (lf 819750800968704134)) (lf 7084410014100092207262) (lf 68725987057755)) (node (node (lf 9731940489) (lf 3416479) (lf 9731940489) (lf 9731940489)) (lf 792728653582860428) (lf 12101460469257547055112) (lf 6510321753)) (node (node (lf 12416393353) (lf 3309863) (lf 12416393353) (lf 12416393353)) (lf 4094107701) (lf 12322920488879339946054) (lf 7449960491)))) (node (node (node (node (lf 9262121092) (lf 68727060930637) (lf 9262121092) (lf 9262121092)) (node (lf 102265185853578) (lf 3408175) (lf 102265185853578) (lf 102265185853578)) (lf 4228309015) (lf 123709085573325)) (node (node (lf 110512261111941) (lf 16980549861) (lf 110512261111941) (lf 110512261111941)) (node (lf 1008911880251703440) (lf 3440975) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 68723839311917) (lf 14967038103)) (node (node (lf 17043571204107) (lf 8523735103) (lf 17043571204107) (lf 17043571204107)) (node (lf 6789194545579406164104) (lf 3342709) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747322053) (lf 139103322218653)) (node (node (lf 10182981059645284720644) (lf 3522833) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 131403384971431) (lf 58829174300683) (lf 7852630117))) (node (node (node (lf 13221601413) (lf 62129856897071) (lf 13221601413) (lf 13221601413)) (node (lf 10537361549) (lf 3473719) (lf 10537361549) (lf 10537361549)) (lf 35737953558553) (lf 132505178546321)) (node (node (lf 5033287691) (lf 17114783975) (lf 5033287691) (lf 5033287691)) (node (lf 125905692598437) (lf 3211609) (lf 125905692598437) (lf 125905692598437)) (lf 35738356146207) (lf 15101272279)) (node (node (lf 87420906365067) (lf 1148553160883421374) (lf 87420906365067) (lf 87420906365067)) (node (lf 10994736881380184383498) (lf 3391869) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 56629748359175) (lf 69825498701903)) (node (node (lf 30238650327047) (lf 3473689) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849705) (lf 59928551710733) (lf 7449927751))) (node (node (node (lf 13355786375) (lf 140203907735783) (lf 13355786375) (lf 13355786375)) (node (lf 10551960965571011592206) (lf 3408193) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12416622745) (lf 6241820741)) (node (node (lf 42332338626571) (lf 16376332472) (lf 42332338626571) (lf 42332338626571)) (node (lf 30239724199943) (lf 3473761) (lf 30239724199943) (lf 30239724199943)) (lf 106115691372703) (lf 6241869899)) (node (node (lf 7600842271574581174410) (lf 3187075) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 59927477723179) (lf 1376296) (lf 59927477723179) (lf 59927477723179)) (lf 1035945575462789254) (lf 140202833862863)) (node (node (lf 48929945346057) (lf 3408159) (lf 48929945346057) (lf 48929945346057)) (lf 8855301943827497320592) (lf 936861435992506508) (lf 62129454227497))) (node (node (node (lf 22541666164741) (lf 1974385) (lf 22541666164741) (lf 22541666164741)) (node (lf 15100797073) (lf 3424585) (lf 15100797073) (lf 15100797073)) (lf 12819325083) (lf 1761367)) (node (node (lf 112709673787531) (lf 68727732019261) (lf 112709673787531) (lf 112709673787531)) (node (lf 31338833174565) (lf 3178861) (lf 31338833174565) (lf 31338833174565)) (lf 4362592313) (lf 53332555767885)) (node (node (lf 14026940553) (lf 3490053) (lf 14026940553) (lf 14026940553)) (lf 95119165653132) (lf 119310502109321) (lf 15101305041)) (node (node (lf 32437673631771) (lf 3424553) (lf 32437673631771) (lf 32437673631771)) (lf 4094074917) (lf 12322920488879339913230) (lf 16846282987)))) (node (node (node (node (lf 4630585349) (lf 68726792429613) (lf 4630585349) (lf 4630585349)) (node (lf 51129237069845) (lf 3522863) (lf 51129237069845) (lf 51129237069845)) (lf 12819308727) (lf 114912858284177)) (node (node (lf 110512261243017) (lf 16443547829) (lf 110512261243017) (lf 110512261243017)) (node (lf 24741763391493) (lf 3195219) (lf 24741763391493) (lf 24741763391493)) (lf 68723570810909) (lf 1777753)) (node (node (lf 25839664226311) (lf 140204578889967) (lf 25839664226311) (lf 25839664226311)) (node (lf 828759099802173576) (lf 3277175) (lf 828759099802173576) (lf 828759099802173576)) (lf 125907571875973) (lf 139103053652125)) (node (node (lf 117108525670533) (lf 3277077) (lf 117108525670533) (lf 117108525670533)) (lf 7010555477762724118670) (lf 113813212455051) (lf 6778560549))) (node (node (node (lf 1105927) (lf 69826438324303) (lf 1105927) (lf 1105927)) (node (lf 14832345229) (lf 3359035) (lf 14832345229) (lf 14832345229)) (lf 31339638497305) (lf 8855446076609906966672)) (node (node (lf 80396297311661228071944203) (lf 16577781943) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 125906229502117) (lf 3473755) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 123709622493385)) (node (node (lf 96216999387271) (lf 8523751521) (lf 96216999387271) (lf 96216999387271)) (node (lf 129204361732267) (lf 3359103) (lf 129204361732267) (lf 129204361732267)) (lf 12027736550504854519879) (lf 52232909873183)) (node (node (lf 10256777044239291965446) (lf 3195163) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 106114751766697) (lf 12249124504285601153092) (lf 108203214782563847118569510))) (node (node (node (lf 13356032135) (lf 140203907735727) (lf 13356032135) (lf 13356032135)) (node (lf 10671579279) (lf 3522881) (lf 10671579279) (lf 10671579279)) (lf 12416524441) (lf 7852433429)) (node (node (lf 15944059559941) (lf 13946306041455445884986) (lf 15944059559941) (lf 15944059559941)) (node (lf 10847144912193109417990) (lf 3162467) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 140200686117023) (lf 8255168603)) (node (node (lf 1224988445433233416) (lf 3252619) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11068532865973856059428) (lf 1638472) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 57729259987013) (lf 140202699579551)) (node (node (lf 48932092846101) (lf 3522847) (lf 48932092846101) (lf 48932092846101)) (lf 483381) (lf 1695823) (lf 13282128667113555558440))) (node (node (node (lf 40133852274697) (lf 1657386792662171752) (lf 40133852274697) (lf 40133852274697)) (node (lf 15100780697) (lf 3162443) (lf 15100780697) (lf 15100780697)) (lf 16845856923) (lf 6376054855)) (node (node (lf 95117487743109) (lf 68727329366109) (lf 95117487743109) (lf 95117487743109)) (node (lf 31338833158153) (lf 3285391) (lf 31338833158153) (lf 31338833158153)) (lf 12953575601) (lf 53332555702301)) (node (node (lf 15944596496389) (lf 3358983) (lf 15944596496389) (lf 15944596496389)) (lf 61027123585067) (lf 972888033719779464) (lf 876645)) (node (node (lf 32437673615371) (lf 3162411) (lf 32437673615371) (lf 32437673615371)) (lf 12416622757) (lf 131405666967695) (lf 16846250155)))) (node (node (node (node (lf 4630814725) (lf 110016824881924623630630956) (lf 4630814725) (lf 4630814725)) (node (lf 51129237020685) (lf 3277107) (lf 51129237020685) (lf 51129237020685)) (lf 12819292327) (lf 123709085556937)) (node (node (lf 7379454317793767399558) (lf 139104664330421) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 55528088969221) (lf 3342675) (lf 55528088969221) (lf 55528088969221)) (lf 95509714816837451367415836) (lf 53332287332425)) (node (node (lf 43433863553039) (lf 140204578693311) (lf 43433863553039) (lf 43433863553039)) (node (lf 25841543503883) (lf 3162491) (lf 25841543503883) (lf 25841543503883)) (lf 1026932878649892996) (lf 1135028616360984732)) (node (node (lf 954862087519248516) (lf 3211543) (lf 954862087519248516) (lf 954862087519248516)) (lf 8781505959783715618958) (lf 128656552321162) (lf 15369543845))) (node (node (node (lf 4764852231) (lf 69826438291503) (lf 4764852231) (lf 4764852231)) (node (lf 34636696870935) (lf 3244349) (lf 34636696870935) (lf 34636696870935)) (lf 106115288719529) (lf 745557)) (node (node (lf 11476787339) (lf 16577896665) (lf 11476787339) (lf 11476787339)) (node (lf 1026919682631049348) (lf 3342685) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823216672799) (lf 119311307448473)) (node (node (lf 96217938911371) (lf 8389533761) (lf 96217938911371) (lf 96217938911371)) (node (lf 102816082649227) (lf 3244417) (lf 102816082649227) (lf 102816082649227)) (lf 127007486189767) (lf 69825364418591)) (node (node (lf 819742003801809030) (lf 3326235) (lf 819742003801809030) (lf 819742003801809030)) (lf 132504104607917) (lf 12249124504285601103884) (lf 16577781959))) (node (node (node (lf 22541129293831) (lf 131407411798191) (lf 22541129293831) (lf 22541129293831)) (node (lf 10671595673) (lf 3293509) (lf 10671595673) (lf 10671595673)) (lf 4094124075) (lf 14564368533)) (node (node (lf 42333143965709) (lf 140204713140411) (lf 42333143965709) (lf 42333143965709)) (node (lf 100616656707719) (lf 3309923) (lf 100616656707719) (lf 100616656707719)) (lf 105015642808479) (lf 8255135771)) (node (node (lf 149534722342920) (lf 3318163) (lf 149534722342920) (lf 149534722342920)) (node (lf 97318390292645) (lf 1966192) (lf 97318390292645) (lf 97318390292645)) (lf 57729259986953) (lf 1144036915261587614)) (node (node (lf 10330573028832560988168) (lf 3309861) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1532085) (lf 52232104534031) (lf 7315742795))) (node (node (node (lf 110510650499207) (lf 132507124760752) (lf 110510650499207) (lf 110510650499207)) (node (lf 12953264273) (lf 3342667) (lf 12953264273) (lf 12953264273)) (lf 68723839311931) (lf 7986667543)) (node (node (lf 112710479093893) (lf 139105067245789) (lf 112710479093893) (lf 112710479093893)) (node (lf 10920724715757726105608) (lf 3441009) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 46734412161093) (lf 68725718491165)) (node (node (lf 46730922074117) (lf 3358987) (lf 46730922074117) (lf 46730922074117)) (lf 11142112669538808283150) (lf 50033081294923) (lf 1925349)) (node (node (lf 10404368998033204142090) (lf 3309867) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 16443154581) (lf 122609439694991) (lf 62129722712141))))))
set_option maxRecDepth 524288 in
private def p700083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13cc0038a5512aa25c44ab8ad113721da436c81fe8383084c5a58b4d04be2d7449d8b6312862d7c0b880a703d600640868c7303fa26e44ab8955000e00dc08b811916a62d6c27288570eb2097449784270d26070263bcbdd02ea07ac5a58c6f02be31c44c5896d159e1da436c81ff136a253c4c881910c9231d411c4bdd8ca61b4c0c88bdd03fd31ce00c80a704262d740b8894316be25040ba81eb16962d3424f825f16920f5c2328c6f02aa31dc2798c7314a21b644b581ff135a26e40ef8957007a31e64aa800698ef2d7449d8b6312822d844a18b5f019208e438a8c7598b2191a639c4f314a229544b58971135a2b440ef8769007a2e7c0034c6f8d421a940eb81d503222d5c4c8894f129a001c6378c7182be2fd65fa84f298df045c08c8b5316b62164636c61510f531ae4b6898b02bd31a6633845309f5319e26584d107c52e161c28b8506fd31965a782ab06e130862b685670f5214ea60cc6a107ae07ec0c88c211831312e003820118962552631c6df189d318643d8c5f909621443c149bf92c626fa62ec1a504aa10140ef449f96c2084c5a580a703d605d4064846107e208e40fe8717136a2d644a780e1147a127a62acb6104262d2c0f5801902ea032423083f10472062c38b899516b2255c0708a3f093d314658a8a98989306ac0ef417184262d2c0f58175019205c411c4c4795162ce45354b9f8da6194c4a68955129e255c4c889b9173d30e65d98857073d2fa642b8b52973f08041eb819082e3084c5a58b4704c22d3413c8b5504e62d245ae80a7003203243718943128224ec5af8b6116c61c543238c5518b230e4276846107e22fa41ed8403034a2e7c3718b8f02e218745648b5b12f21cc44e68c5c973f22c45a68b9f169e311c1da816d16a63124390873116b62154497892711be139a624c76915922b344bc896b139a26b412a81df025a01ec5ad8b570d623122623cc510e62311c5ad4c518ed22b24566897912d627344d6825503be04346284c5d84aa04b462dcc3716a5311634587c4987331643718c390ed22e3c3988241048e2e7c5ad84f3169e3114528853d12d62d5c4d6807b03bd30e6568897114aa13cc2578b53076a30e262cc8b108562edc46688c90d0623fc4938c57909e301a62ac8b116921a5c3528b570c5e2e7c46688c717ae0fe447f83e3110a2f640b6868b0af1314e5a88b4f055a0dc2628c05b02e5313e60c8201189b2a64625cb151371312629e8578988f21544414c458e421ccc5b188550c12058c4404c43887231065cf8b4e987f05b44424c3d96422c7a5f4c3f108c22fa261dc62f16ad30e62598b63186f215c43e4c3594320f6a619cb57186318bc4424c2f87b62fa650c8a1d129e255c4c889b917d20642616c99718572dfc0034c298d6215c24eac97113a9309e2558c25835e0952611c643184326445908a9490a72c8450c484d90a621343c14c1f97ba080260ecb211369025e04b8b4e98372c945604c198d361a843214c178342077a343c8c90d0e233a60acacf18272c0c4c54bf597ea262a52bc97514ad304603182c503be303e1818c0d935e27c658189f09817208c4964c09929e2a543214c0790921e0a602cb391419021e043800e980708041ed8c0193722ffe58a8a1c96032c0c5804bfd96b621545af4bfb94aa2fe65698ad097ef2c045facb0314a52fce5288bf1963a26b25f7c74b125624bc3f788e493eb25d44fa4bed9172233259bcb39166d2cbe5988b2e97d7062c0c683d717d318fc100408981122d5a5f3c92b16c52f9645c84470d6a232a5f1c2f90ad92f860488b4e97bf08040c88bdd936a2c844c84bdb8a2615ea5ecc41d082e24aa5ebc3df07c211625eac939127e2d8c5b0874b17952f4e3a78867027a186c304436786ce2d425e8c1c7039615b2270c8911126223c32383e310c61d2c45884e1125d2f3e482889317762ece26d8bb2979b1d2c5d44bcb8e0e191a5e4c74b178f22c44954bbb911e2eec43188b112512f1631686c30af12f0e3a78867125904de24681370552286459089d89783249c4318bbf911e231a5dec4db11be24aa5ddc8910c8d2ee63a7861b0ee52ede44788c890bb217446e8928974f1abc5d34bb5924e24bc46f8bb389c20f8a5d8c88f12112ebe0bb817b17012eb628184ff1703001c5c08642975723fc4634ba991621a525d3c6b90c8d04de244847d07b504c609b8131001d2e96194812107092e8e03a8b4f17430eec4424b9f878e22125cec8c10631218e42e88630f052e6e4e38a079606281a2a3c57b0af2144428987830a8e003a5ccc61f0d5a15ec2bc87730a1e2e5e3458646972b13545a94b938ed216fc5658b9196622a0a5c7c61d0ed21cc45ad4b8d91022d7a5c5c7310ed12e2656f877a970f0c741c24b858f620b523c7c78f0f2a0d725c1c00712be25725bacb75000e2e0654d8b7f95ee2562224c92716c510fe21f844907c52df64268b5296f72cc44e14b79939a2ce45644b7790ae2d8a45bc8cf119a224c45b83e28d6f113422283e28d5b1ab435b864696eb1ba4379864284df09bc5a34b738d861b1c5ab8b4900f607825b8c0ed066a0daa5b7c5950ba12db6252872703f60944129803d03690b765a782dd16a52dae30685130c022da62cb800e862b0c545a74b678a7a14543234b65969e2d4415783708183180430480c10b3d) (ReplayFast.packedGroup 6 0x2d241338b4697bf2d745aa8bdf1286250449d8b5f16c231d45b14337866e2d4a636cb2115ad31661e38629110930be62c8b6297db180c5ad4bdf885628e632d8663119d249e23589cf166228e2139cb4704272d2c1398b4883832d2c5a38261169904d609a800e810f01f4043415584262d2c0aa827d038118de5d3844117d907060e08b5502aa084c5a580a703d600640ba80c90c6e09945a68c6d04721dbc3b5870f0e1a1c245b08b590c8e24d449f80e116c62d7c5a888b11746249c5ef84a1095e2fa44974bdf98e2057c23083f1130a2624617897912d606944e689ad04aa077c36c864d17bd249e086811b023a2d4c5ad88570c0e24bc49384db0fea23925b7cb6f16b531b6064817503d6084c5a5815516aa10ac11c876d0e1e1c245b08647126a31565b188b1119931360af8385183f30144c24c19910a2d7a5f5c42b176e2f9662b887a97bb213c3c149b195a626c24decac513792eae03b815e936b04740af47198c562d5a31bc15504262d2c24fc277169107060aa8213031b2d2c13d8b4682e32ce44e6415584262d2c05381eb003205d40648b5d02e2063413a826316922d340e082390e2a1c5c5ac864701c22d440aa8b5f126e2d8c45889b50c6e13dc1d283b716a62d3c08d807502be127c4c283eb039210c44bc8c2f139a2834233846504aa0e143908823125d18de5a5817503d608e438a86470e2e2d741318b4d04ea2d240a9871900ee2d5c3588636936b2d2c0ba81eb04721c543238b5d16be24dc5b188b10e2e09d45a481530d2e1a945ab863709f22332349c979130918de45888cd118e13d42258453111e23fc49583710eaa1a2c15e8637006a15c20aac1710382084c5a58175019207ac0c682390e2e2d640708b51077e0db43718b5d04c62d3413a8b49014e006434989b516c61ccc3b48ac9159e25e44b689cd131605545d54bbf962222aa0aac07502aa071c5a7825508a6128427d4bab893e057c215811b09f62d4c23684cd066e239c1f18b9f9126240a4dac21302e206345a581c1019205d40f582390e2e2d640708b51077e0db438a864702a622c4442887d10aa1fcc42786330f061ac45df4719893e10ac27d8c6711261a1a349c3bf0d4a1d940ea8c19189e2d5c36e888510fa18544118b5b023a17b45458979130a057a26ac201084f313432141fb969e0b645a941c1884e084c5a58171031a09d45a48b5d16c224f45af893316c607ec0ba81c104c62d34053801909aa30bc1f5849f893e057c4c4898b12d625b44d68acf03be068c1208007173e1da224fc115047a001c0ef8b9f135a2c7424f44d5969607ec05381eb0192069411c86e3093e25ac4d681df085610142188407169e0f1427d84d516a6046c0af898512f22734506837f18ba0e1c3f387310e4e208c5ad8201110618444dd8b5912b603844fe832e893f2624566815f048a1da2213cb5d16c224f45af893316c605d40f58213169605c40c6876504c62d3413a8b490d4a2d5c0ff80a703f6070462786dd02be26144bc8a8b03fa1a5c064887d10f613e43108239119e198c38c41ff823604745a98b5b0766215c30a888283f7016c03a8077169e2d5c1e28453110a188418c8b5901c22d441558c6709f507065b081c10032084c5ae8b4b031a09d45a48263169a3064232846707ae05c405381fa83fb208c42a85ed16b507ee4998b63127a2d7c0af89851312262c4bc896b12da273450689ad14de2b3c0fd8007129a25445cf894f12a61da44c88a630e621cb40c88b5b0caa21546108c6d16ad07ee4998b63127a2d7c0d1825503be1cc42158b5b10aa07ec5a98ad1169e0f1443e41fb89aa0ecc27d41c18032084c5ae8b4b031a09d45a48263169a30641eb893d16be05c40538115023604740aa8245000e2d4c5ad894d12a22e7c1d9894f12a61da44c88a63159a06444b5863d0caa29bc6108b570c2a22120c6c17102a62d7410980a7003205d40648b551286250449d8b5f16c22d8c0e0823b051e071462a81fd000e045424f81c302be26144c5897912da273456781fb03fe0fac63882470ed2194c3698c1f031907fe0fe8007031630bc4c88c27129e1c9c4da820083f705d411d81c3038a0f5c0c589911326253c4a98a95146a07ea0e1c03700b6017c0308b4f16ae115c36488cd03d2109c34981c283f707ec232846707b20f5c08a81c502be31c44c2898b085610f44bc896d141a2b3c0ff87210e621cb45ad864310aa19245688b530c8e22c435a8bb51126232a568c2c506fd07fe0ff86530ed1127e0e281fd000e04544a18b5f12822d8449d8b6302ea07ac5a587650c9a06344c88993129e254c4da8a95146a2abc0ff82010c821aac030815f130a25e44e68c27185e0f941f58c71094212bc5a9885704721c5432388b11252237c47f8be507c507fe08a83d707b211940fd8643036209544e68979130a29340af84f300be10f20fec94d12aa253c4ab899113722faa0e0c17116ba250c5af894116c224ec5b180c903d6084c5a580a700322d3424f825f169207040ff81fd1372255c4aa8a99000e01740af8989131625ac4b689ad159e2b445d584ef03be103c0d58c2f0302190c36986d90ed12eae0ff81fd1372255c4aa800700ba31dc1f58c7095a305d434b81d718e2128411c87150c8e22c43ab8bab125507fe1eb846517ba31bc63b81d300ba)) (q (ReplayFast.packedGroup 6 0x1664102c20516a1166621c8b4f03ae10bc02d8b5907d6055400c80c9128224ec27784f116c628d45ad840516a6047c0af8985131625e44b68a37159e166431f872303221da44c886d1129e28641ed831d08d5166602d8b63080a2d4c08f815f130a25e451b8a0d163e253c4c881910caa1664003895512b2255c4ad8b27143e26722ccc05b006e264c5ab8621011e17542e8887b001e14442cc8bdc963f286458f899d87b60c7423583850fc62352202c3af186d087e5ac8b55043e2d342028c909307057c308cc850499101602d8b590c222d442028261169d10161f58155003210b44c18005019602940c5815f132226144a78979133a28644e6840504a6093439681b4930710b45ac83eb02aa006449d84ef16c628d45ad811d0e62321a075c01901d6260c0c5492f990a057a308c05b07d6055400c80c901ba03340c58991129e253450c8007080a00dc08a815f130a25e44e682530e6218445ad421f96922d5410f825f169603745a88261192118463088b6884c30eec43e894112762d845b1884f10922ec43c1421f96922d5400c80c904c22d4412f8b4b043e032c4978c9096d317542e8802916d124be5a7805b07d624bc1d48b5316da24ec2778b63146a2d6c08f815f130a26244c5897912d625b45068a6f159e1da4394872318fa19545bf862116ae322c2b382f50bc60e1a5bfc3eb10f617544118849109e0e1c3c182f50a22322c5ab4a3590aa28d25b6cb4f085a0fac21586970c9a063c4c8894f14320f6c22d8941127605be5b0816f16c528d6308887a925f2d3c02d815307d624ec2778b63110a18843088b5716b624bc5b68769159e25b44c58a3502bd2db61f587290e4631f432a8a3502be26144c4897912d62834537856d0ace0bd42f1887d070e2fa251ac11f18b5264e08c852b02be159c4a9cc95131124be326818f1322253c4a68007006e02740058029004e174c1b587f90b412206308888084c32d2406e825f1695022e5ae8b55007a054c5ef842b02aa00640ba80c901be033c0708b4b16a2022c13081c508722d3c1838c90887b24bc5b1430787760c5c18c82ad05560abc21e8307051d10f61dd82e105be1e0c007833d06d90c1e1f18207047109865a883eb031626444a7894d000e05d421583eb0316264c4a98a3504c22d3c4a0893b16c210f45b18c7f0806241c46f83e284c3017c130408b96ba2d54648803d01c22d4406f8b4b019e054c5ef842b16ba2d540aa801902ea032404581c508722d3c1478b5d040b320c1dd8c7f047221f4483836d06e2095c10382050fde239c1838c3906852a565bf83da8117016c5a583eb02ea2d240c58991129e2534003803704c22d3c1dd808b1946003a130c3eb031626444a78a95143226745a48b4b085610b41ed845b04be2d34202811502be26144c4897912d627345378253049a2db439980430c9a19545b1856716ae25043648b6102df233446788b311260f8a01ec16f16aa00f45a38b5d04c2324263fc89318e70aac2004c598ba231fc2cb85950d62151a603cc23032108260038c73032104d61048478825f04bc09a462f90be2d4a130c439169e074c0eb81c907d610ac5ae8155003231641e38b59062e0c64442862f0c3a2d5c5ad8261169a1cc449d84ef16c6094460389cd16a225e40748a6b159232345c749d792ea275a130c439169e10ac1e38319062e31645ac8b5d12762d8c6038b5101d20982603c2af10fa1ef46034961800e258c4b0416f968e2d5401e8b5d02de3242653c0070a5632962b3856b0f161432651c23901860db2430c86116c532864a98a62993f1ef43c144df89be0f8a64ec3db0ef6287c64bcaf715b9323632986e50b6606442b389910a4e302263fc5970b2a151c35e8646986325b4538426184c22d2a5bfc00716fe287a1cec39d16a505be21c8b4f078e05bc442403d96aa00f45b7c94316b92b7e4948b62932b25745628ade9307265458a898292031b04448866c84cf2dbc5ac403d96be325c5a38bdf16ba2d5401e8b59019218a42e8842b16aa21ec3f8893b12022d8a109c6870c8d02463608891119d00f65af8b4708562d740aa80190192099c5a68213043e034c0748b510782024401e8b4f062e21f418c87bd055e32343c1403d968e2d7c0748b510782034c10f83eb02aa00642168c3116ae21f401e888481230f045a483eb012602445ab8b4f10fa2214216803d8c3a2d6c3988b7718fe00f400389cd129a25e44a78ac913222e3c326818e96ef12cc2578b769937274c548cb03152131fe30e8b5b0e6204a42958253139a274c4bc896d15922a445c785e90afe31fa480c84f0f06223c48089171191325e64b8b5c9933193463e4c9796c225045aa4b6d96da0f6a133c2671691325658e8a6e880b101425283da978f128425784b1178e2d3216cc3a3073e0e7416c833307c5324e49d8b628e3b084438e4c9192862d7a5bbcb7716a5323e3088b5a991b1fcc1b648b191622d8a645c56d0ad619542958c8890a710f41ed885314653226616818e98e731cc4c84c8782be00f4642c1711309320e4a08b60978f2d8c3ab8bc699030f6c4b18a22807b0944129803d000e25344a8894f12a626444cf818f0c7a06d263fc64d0d3231f6611818e98f72b2463bcb39151531ce590894c96db12946398b6d0c8531d633d81b498e71cb40d8825098df) (q (ReplayFast.packedGroup 6 0xe6e2938b80846724145b0409d84660e6c35d849f0cda18ac312809f013a16740f382830ea22d52428ca21158a2a723a8c091119a233c44a889916c224d45b188b3115e0f8c3c1833b11c61fea356c049029519b624f887a8bab149c33a856a8a3f17545ac449f8736127c5aa8283077e027c26fc62b1109127e1cd86bb093e2d34135809f0c561dcc3a9818a893f13ac012823b050e079c237809116c111be49a8b6318ae0e8644a88ce873f0e7c5a9439b82da18c4442427b929a001a119c619187e186401286bb0ee61d441198287077e2212119c28316aa186435d87730e9e062e5b1818b126a2d8204ec00b001a0272012c27b0736009430c8ba110fd02865a984d909bd009601282330742028442843a196b60e6c012810316b2008c064827b0c92147c3c2879f074209945a68b47023a21f44118b5700b60da418d827d04ee30b40ac8b55013e2d8c4c28b77080a25e45a98a0d0709111e223844f07c50e861dd887e8737009405086450d5a18ac3b98265046619b428a8c6117ca1d7a19ec975131d009624f827b004a18ac0e2809f067a0c2c1dd8370867b02845d388ce811f023c042800e832f0e6c5a941938856233a012cba104f60cf435d80250326065c334809f001e013c2b84025804a09ec35d8b47067a028402d866d0052003c026888312562d6c3b9827d04ca1c845aa8b4d023a26d44c28979139a08e40f5820f04a611bc23984af16ee0e845a9492b8a2a3182441c27b10ff09dc04f46bb8d5a1aec04f4025867a0284024800f00520094428cba70cd90cf613d80f104ee00340058099067a0eec05f836c8b37095412981a318950dae0d281a315290cf6006800b0142026c04c836b067a166c3c182af0a2a1e822cdc00b001a026c04c86ad0c5602842cd87b9118d166e1dd887e86d70eec31586ad125603c4063836b0a1e14544ad859b0f062144441495b8fe221fa1b5c3bb0ae20dac43f82af0f761fc43c1492b818603c4006800b04f609dc6428098814309dc05048818ea624aa32ec95b110102864af866b0cba224411c827b04ca3234107800b001a026c31580a0991b09ec11c8473014218ac04f8c8587760db21d4cc8504a502865b0805b0ee60ea40508b5287530ea444240a18e4209945a6827d16aa09ec5a3823903d612bc08d8253139a25e44c289b516b624d43a78b62813f0284004809e991706dc643c643133e2c9454b49958ef626540034c83823e12c46384c2d823a1d0462d495f84ee008c078800f009e03ec32e866712be30b24f4c3fd0579257e4af802301e2003c026865d077627a4157827d16aa2244466887d16c21ee43c18849186f24d45b149e987760c424afc277004603c4007804f0092013407d865d0cce016c616830b186d25764af856712ba140c003496392c627a2636c3db036e286c592899e98b705644c28979151617bc2f6852918b3149c5b64c37877609f461b80fb168e0324132822f169a1adc5aa8895112223045b08c3916a6046c2578161130a24d44bc8b63141a24a423c88e30f06213c3e24929863611d41c28823125130e61998396986f0fe420b83e308da0da2616c0a10c5615c2605c4af04a52fae2f68be982b61a4e3498a8a97bf0ea45af4bdd85ae2dfe1ed89e3164a286a5b7c023001d2db62bf8581163f190c3bd8c9715352b763a9892c94df20d443b4a358e421d04511c92d16c5287e06480e114330dc45a8499d8f6a1eac2b54495903612541ae44bd858612f41c349998fa20c1225bc31d096e0e124c1c31f070925b63bd8c6d1675220656e877a8f7f2b6c3bd45998af615c4463804f0f7e1542075c5270bdd02362bf85831759022e3888646807b020c046800e80332d745aa803d01162d6407581d300322202183c95f133100665aa8b5d00323242102c53b000e298c592895080332d540758439169e081401e842b16ba006406e8b51077621f418c8317055e1ef43c18849192500665aa80eb08722d3c0e981d7085e0714102808b16b22d7401e815317be0fac2158155003205d40648b4b060e2d440668941127613bc2788b6116c6101451a8b5316b6047c0af8989131625ac4b68a6f159e260c3108b570b321da432981911322265c4a7895b129a29746534599823e057c4c28979146e28345b18b610e421c8c2cc8b1f07b6253c50f899112b606444ac86551326001a4c1cbeb10f6245c483459988b60c742358599070a23442718c0a81d72d540758b6f16bd0a361f1826184c22d820e1c60d18b106e65b0818b91222422075cb49040a022c5ac8b5d16aa00f40a98bdf07d605540ba81b9169a250449d84ef16c22d8c51a8b5b023a1cc412989cd12f226140af81c303160a340ba80c9169603ac0518239120e11dc107418b803203740668c2d03150a36108828c83732d242158175128206e45b0495780f2057a0dcc1b90d6a1b0432341b983d206e40488646843f047c5a983a9186d08160458b5916ba2d5401e8bdf00b6087c1028881969a220464849559446190c4b18a9e910310e45a781c902aa220427789829103046c08e8b5316b60ebc42c8880840b2d545ae8bdf007a022c102821e8da3287c1ed420596ba0814648459987c609864498908840b10e45a7842b02ea032413080cb019a08145a5426188722d3c2cc80dd04c22d422ccc439169e10ac0ba80c91696) (ReplayFast.packedGroup 6 0x2d745b18b4716a62f4c5ad451b8a362d62288cb590a222d5a5b5cb5916b62dac5ab45198a322d62287cb590a1e2d5a2e3c5c716b1144e5ac851316ad145628a8b568a2f145c5ab451d8b46154c28e431986322d3a0f4c1e916910a065a4828116b915de2bb8b56916f22dc5b045758aea2d5a2bdc57b16ad15e62bc8b56978b2d5c5a38bc516b915c62b88b5697972d8c5a98bcf16c10da61b48b5086df0dbc5a8490992122d82483c90716c10db61b68b5097632ec45b044fb89f62d5231ac5d710de154c2d181530c6918e63b081530bae21bc2a986388c671d840a985a30aa6175c319463b8ec221bc2a985a302a618ea042cb57010a2d3a04acb57168e02545a7430b86162d3a049cb57168e024c5a4408981122d1a04bc09716ad01f65a3807d169d05b60b68b4681330bb40e281530131027e17681c502a6154c04f43cd86e621bc0a982ed068a0f3215ec2ed05792dce5b98b5c8b8317045ac45c38b862d622cfc5a30b3d16862eb85a08b2f2d642cb8b5a820b08441a281530209052e2eb81530476052a0a4c3730476054c0a4414d86e6175c0a9814c829f0dcc11d81530bae053a12ec25d1699181e3038b5a8a47168c291419f8422067a0cec1c50339066e10881c5033514862a985208d631ac45ab46af8d5e2d720dec1bd16990d861b08b5086cb0d945a840fb81f62d2a07ecb59168e03f45a843b996a22d3c1dc8b4687472d4c5a883a3169d0efe5a88b55077e2d7a1decb55168e0ef45a843a596a22d541d28b5282032d440808b5881ef2d1c07b8b50874f2d445a383a716a516762eb85a30b391d7e2eb890b04761d7a0a8c3730476175c0a98150879f0dcc43784eb02a60d141e743cb86e613ac1768153068a0f2a1e8c37305da054c43784eb07a105ce0b98b4681ff2d6407f8b4a8c1f2d645ae860f16b503d65ac80f516a103be5ac80ef168d03e65ac80f9168d188e5ab8b470c462d62313cb5916ba189c5a3462196be2d5c3108b588c4b2d645af862516b918a65af8b470c522d625d3cba716b917162e28b588e2f1c5c5a545cb8b962d62383cb5d0e0e2d8238acb610e2a2d2a387cb4b16c21c3c5ae4b7196c22f2c5ae471396b21c4c5a5471196b21c445b045c98b922d6211bc23716951c2e5ac8b5d0e162d8238dc2110b461d8438d471d8ec223a438e470d96b22d2c3868b5c8eab2d8c3aa8b5a8e932d6c3a48b5c8e972d8c3a58b5c8eaf2d8c3ab8b4c8be317c45ad476b8ed62d723adc7610476175c3ad475d8bae1d84485823b0eb91d665ad8b630eb22d3212dc25b16991d4e5ae8b630ea62d323a6cb4d0e9a2d723b9c77316b921f65a98b4716e22d4243dc87b16bd219643e8b5e8e3f23a410885a30e3d0ece5a98b5507662d7a1d5c3ab16a90ec65aa8b4707622d4a138cb55169a09c45ae43c596aa2d7c1e28b4e87932d7c5a383c916a90a165a38b5d050a2d5242fc85f10ca1e0a07dcb4701f62d4261fc893119d1c5e5b0871716b130e60b0815d00ea046c1d54c378e1e1d3c4338bcf11be1adc2708ba71196246c4964c1b82c2057403a811f07572d3c1d58b528d8b1b145a4492d925a237c35b84e1119d300603b816097d3237442d892c97cb0fcc0c74b6f823a057254dc11f096d2a2e5f485ee94e7112c22083e29367043c4d94a17845207644e6c9c3166226aa4d9c0cb03da055c05b8985167225fa4c7c2c7058a26524bac975142d25e62598971823a1d0412a46038a7a180a4b5cad31319214642883da92cf02e45b747058e0a191a4afc17b12ab25541ed495b8236130462649598666131c1cc494f809202fc007494d862e0c4401382be88df0d6c1ae831d06420a5414c8c9c804b00943b7846e9137008c083488598722d4a441c975136511be237888490ff07bc0f68a9490ab069c43f45999536190a140c281168d11be1df8b55078200943228bcb16c216641dd809f0cb6079c237887a8b3300943228bcb16c216645ad888510f60efc5aa8855186d16662cc8024812f025c5a445998c8a198432d86630bae166226fc6ed03e208aa04dc00b01350dc64b88a7283170f6c6008202813b18645d04025974e02741dd887d110618945ac8025169618c45a380df0c322d6c04e84df16ae0eec324805b1046062c3c282af11362d4c2028b63185a2d3413583710046026c083489b813a062c157877f0efa220c411862516b200945a58631168e037c30c8b5b09be2d5c1dd805b06e6047c4368159121626144bc8a0d1136079c135828306222d345aa82c1095e0e1a44dcb4b168e037c08f8159131225ac4d6898712ce2a0c4e1898512f22a2c324878518b60abc3b0834510de2d241d08b55050e08ec44d894d0bd61b543a2869d0cf6077c44a8192929b14a429385d90ef61d1456b86d90d9a253c2de822b15de124440f489b8c9216042f585270e8a1b342de85b9100613f45b0889b0f411d16321874518362a5a1d0c4530741062e44188230c4a2d640128b4b0c622d1c06f861916b6027426f8b570c92016c62b8b63109a2d4c08f8159130e259c541818b16aa09c422988cf11222d345b08c2d0dfe24ae40a89058a0216fa441cba10139026e006809a89bf0eec26f487f8c862a6c57b81a312b2001a3a8c5ef188e15aa35dc5290a4e127c5b68a8d172216f2336c1f103da2eb2315cb9114d9127e2f68c590bdd)))) (q (q (ReplayFast.packedGroup 6 0x2f5e17681c509d62f5a5eacbd516b92e8e5af8ba316a121864308b5a909f2d7c4278b628c5f18bc5ad485b96b6216c5b14b7d96fa2d7a425cb5b10962d7a424cb6310922d7a471c8e316c523864708b60923b24745b148dd96c223745b1419983322d2a48bc91716c5246648c8b62924324845b1492392462d8a48dc91b16c522be4578b62840f2d2c1038b4c973b2e745a7489d913a2d82447c88f16c123fe47f8b60872f0e5c5a948b391662d8a449c89316c1227e44f8b60841f08ec1074195832a2d22221cb4f08862d222a1c54316ad14fe5ab853f16b515262a48b5a97772d8c5b08bbb16a5219e5ad8b5310ce2d8a270cb6316a62d742708b60923f247c5b14925924a2d8a46fcb6311be2d82271cb6309c62d32228cb4916aa11445a74445888a2d3a226c44d169d113e2278b4888af2d3c22b8b488897112c5aa444188822d5222acb4908aa2d52364cb570d922d2215cc2b916a10abe5a882af169d0ade15b8b5085670acc5a742b5856a2d42184c309169d15ce2b98b56976f2edc5b0431186222d3a189c313169d0c3e1878b4e85572d3c1558b50855b2d441568b4e862f0c5c5a742b185622d3a21fcb4f087e2d5235bc6b7169d2f865a48be1168d114e5a7845316a92ff65af8c41168d173e2e78b588ba7174c5ac45458a8a2d5a0ddc1bb169101fe5ab807f168d020e5ab8083169102065a48081169d17ee2fd8b5a82732d6c09c8b4682672d6c0998b468bef17dc5ad414796b6051c5a9414396a6050c5ad413f96a604fc5a6414596b605145a6425784ae2d320a0cb4d02822d6a384cb5d0e122d2a448c89116c11afe5ab86bf16911b063608b488e9f2d745b1874f16b514f65ad853d16ad16565ad859516b117e62fc8b5a8bfb17f45ad45ff8bfe2d6a2f9c5f316b52d9e5ad8b6716ad15065ab854116b5152e2a58b5a827b2d6c5a9813d168d2f7e5fe8b6290b32d6c5af885916a504ee5ad8b4702762d3242bcb6316a6215c5af430d861a2d3a0b1c163168d0eb65a98b4f075a2d1a1e0cb51168e0f045af43b796a22d541db8b4e97a72d445ef8b52875f2d4c5af83af169d0f1e5af8b4f078e2d1a1dacb5316be0ed45a343c396aa2d1c1e18b4e87772d445af83bb169d13e627c8b548ba317445ac45cd8b9a2d625cccb5916ba2e645ab4bb996ba2d8c5a38bb916b52ea65d48b628d8b2d5c3628b5c83cb07945a446b396921acc5ab46b58d6a2d222b7c56f16ad1b1e5ae86c716911af635e8b568d731ae45ae46c396ae1b0c5ae46cb8ec207142a986ca82072d2c5ac810316a10d8e1b18b5081e32d440788b4a81db2d440768b4682d305a45a340f396b203cc5a5487990f22d7a30bcb57168e185c5ad461396ba2d6c3098b568beb17d45ad460d96b22d5c3068b5a971f2d7c5c78b468c3f2d645ae861f16ad18b65ae8b570c5a2d1a38ccb5d0e322d7a30acb5f16ae18545ad490b96be323c5ac461996be2d7430c8b5a8c632d7c5ae8631168d186e5ae8b5b0c362d1a45ecb5f18762d1a30ecb5f168e18745ad426396aa2d341318b4a84db2d345a3826d16a909a65aa8b4d04d22d22135cb4d169209ac5ae486f98de2d32132cb4d169609945ae425f96962d3412f8b488edb1db45ae423184622d2a11ac235169509f65a58b5504fa2d7213acb4b169209d45aa427996962d1c13c8b5484ff2d1c5a4827f16a90a0e5a48b5505062d72137cb5d04de2d323b8c77116b9078e0f18b4882cf059c5a3422f845e2d2a0f3c1e7169109de5a58b4904ee2d720c6c18d16b905960b28b4682d705ac5a3476f8ede2d7215dc2ed068a0aea15fc345057d042e1a2821102a6168c08541078422168c0a9810682632d4c0988b4687a70d14176815310de13ac1e9410984220d142d1815302110a3e0e2876109d6054c11d828e851308443b081c50476054c144429184221d840a981c509d60a42434c5d710de242c434486b921622f22a7c5530a9d15462eb855086e70dcc43785d710d5218e5b1886316a5228647488a08c0b18145ad439987322d4a2a3cb570a8e2d62060c5a301822d6a472c8e911c921b61b985d7121621b2473c90b11cd2f265b18bc916b92f0e5b18b5316b62f0c5ae420d84220832105c23b0422082a145c76104220714275823b05152ed65b08b63176a2d4a5e0cb6316a62f045b0485d96a62d8442e8b62847308e45a5434186822d4a19dc33b16a10cde19b8b5087270e4c5a9438b87162d4a1afc35f16a10e461c88b52866b2d4419a8b52867f0cfc5a9433986722d421a1c3730685240e4818b60872b0e545a9438f871e2d4a1c6c38d16a50b6e5a982db169d0ba617682e885d70dcc17542e385c62d4a170c2e1169d0b7e16f8b4e89d30dcc11d890b09d10b9e1b982ed05cd06fe0e2823b037d2ece5b18bb316a511660e284eb05da1162199cb5306662d425decb6316c22ef45a944d196aa13445b144db96c6136c5a944cb96aa132c5b144c796a6131c5aa44cd96aa13345a9425984b22d3227bc4f716a913d627a8b5489cf0dcc275823b09cd13965b18b4d09ca2d4a26ecb6309ba2d3226ccb4d09b22d4a26bcb55169a135c5b14b9596aa2e545b144d396aa2d342698b52899f2d542678b4c89932d542648b4c850f084427581c502a608ec1434bcd96c62f345ae46018c022d6a304c60916b5182e3058b5a979f) (ReplayFast.packedGroup 6 0x2dec4c34d1185f20d725aac61916a9343e03a81569a1b2a24505ca591415342e1ad8d0998d2261a683c2c70605319663283849a0b1d343234d03825a127a680c57f0b06135267fc6c30af512561f4849499fb195400e819099f71b7436a824e8907120c67cc31d06b533de14a8494944328841ed4cf58ae215ec027855099e71b543988ce70b261424678c96114fd2cd619e8b3499df03840b04471889210f423888e4960718846744a8382f205ec44646bb8d7617ba538cacb159e2cc45818a8314e215ac2948527169933b62188302986b2c8461a427b964209ea675c4d7087933a6287857099cf1cc43968ce58b2631463218c5114f1338e46d8c3d1321338608d815c98cb0e1c1908c64899f13242674bff87b62ffc51f4cdf8dc61da266ec8af0891336e2de87690afa1c843004cd99192233444886ca899f133c1f14ccf8ae2333c2bc4cd78b7a16fc5b6829919ab1e2c1824cd3834e077a32dc65b0e35334616082fe999f00a42914ccd8e66130408d8252999707840ef87690ca6069c0d286e50c862a745628a2107b60fc414a835c99632b7c64bc89317dd27be160842b062d110e58e89ee811f110c64b808f0dc624ec6588b5e996b128425781bd04b932c650c8909055e0ae41764443992e110c37180bb197e241a656c6211831328e2bc857b0f761e7c3c14c979282023a509c79f0a41270e5818a128ff317b4334c57d0ba1110e371836906da00b464b844305da2422221c08f06d20abc49d8b5e85bf016c03b8443062d023e371866912121fe41b4836d005a0bb44328cad06d21b8c484836d005a0bb448383fd05be1bdc04742df887e0f8c08180f5001e0b7c65847f98dc619a44838909138632fc00580bb05da2862334c6e30dea1be464b836d1432270c65a866906861dfc3fc85d3006a328a334c00b018a030c2e885d3047218843cf86690a4132d61ef847306760ce411c82750062067415e85190a3e174c2d0890a995b270c371836d192e241c2388c9f88a613ea64bc6f50df2040a4e1c8650fe6327c37a86f90206286415787830f7a30643108c97087e0d0c4e18316992f114c64b4c9f8dc630644848907197e002c05d80c5195a286437b82af1969023e1b482af0fde306464f808e995b32fc06180f104720ffc13a408f86d20db415780f1038a18cc0478cac999316942b34cc7898e13341f14cc5972a0e7a661cbb10aa532de65b890899832df44324cbf8fee11d41a14cbd866e0db265dc33306c610fc18749678092259a65cc3450f3a0c4265bc865111e154a524ca4b149132d62e986211967199c2904cb189f60c5c238808107c60a242674caf887e133427d4cad88a60c5a655c0f5066a0db2654c10118a50bb63ce82ec994f168c27d4ca3857a0fec11c820f04c5321e64381b4992f040c1b6846d09f5270e04d8274929f0e644a7839e931704742f6436b82ae261c4c58b311606270c4e9822d045609540bc817703da0daa428c25304aa085c0f781a703c2190c21b885099271b242bc4c918f7a0ba2647c44b14e501660d082c100b132365a48578990b250c60c4c7f97be1822639c7590c0d31be5658c6996622812633c79f0af5319618f898e98c319a40cd4c5f8d8e233a62cc4fd0b7d03fe07f800e98af0f741ef88930d6e1a1c4648c5710d61ee4432498d931a0d745698a0898af224c1ef86b711922194621c917120530fe25084af0eb210f261cc56718b216ea28ec0290a3930de08f815c96c30aac5b04c1b86322fa602682ea97431c543234b778c2a30625b1c3f907fa0c425b0c33706d12d661ee83df11261adc4648b5906321a1c3e082b310d62d7e56e886496bb245c1194b5b923608ca5acc31307ee0c5a5abc55310c92d5642c8b8c95b71dec5788b1515b52d4e42b88648bcb09342f28250969b16fc27f8b4c8a97152c5e74b51938e2a1e5818a86969f239c4814a1b964a286c1ed4b4d8b7e16f42808b6c96971ee44354b498d621af4323466b838a21ea1ffc3ff0cd6067242fcb5b10be2d4a539cc3f16c127a661c8b54925b2d8c5b08b4b16ba2d3c5a98c3716b5226e60d8b54909b2d8c5a98b4f16c224b45ae460396b62d845f48b628b4729cc5aa42ed85da27a2012cb5f16a200945ae455396be21345a94447888e2d221d0cb4f07422d52047cb57011e2d3a108cb5b0c062d5a0e2cb5b18be2d7a0a9c21102a6168c44d409b838a054c2a9809a95bb2d8c62b8b5e91032d8c5ae8881169902860508b4c92b32d3c6398b50826b04d45a6494d96a62d544ac8b50910b22145a8492996be2d3c5d08b50813b2d7c5a88b4f16b602745ae4705969a2d7456e8b62807b2d5c01e8b48868b0d144a68b4e8d5b24a45b145d796b21c145ae423b82a608ec2eb86ac96d331945a8463796ba18dc5aa4901969224045b042d996a22d4c16c8b4e968f2d3c5b08c7f16a1087e5af8b63043e2d423b0cb7716bd13ae5ad8b6916b1021e5a38087169d070e5ac8b5703862d6a00cc76109d60062048cb6101222d22202cb5f16a62d8c2028b4e98672d7c6198b46973f2e7c5b0408b96b2022c5b0412f968e04bc5a64c2f96be30bc5b04c2998522d5a620cb5f18862d1a5edcb5917b62d5a5f7cb5518ce2d8a474cb6311d22fbc5ae41fd96c607f45af4c3b96aa2d8c6348b4e83ff2d545b18b5f03fe2d5a5eccbd916c5)) (q (ReplayFast.packedGroup 6 0x288452d81f3194a14ac4b04b758bde0e0c293831f16e936561aa8d93864219726c8c77f0efa21b2378c6f10dce190a6c7ca0d0b3136363688d8b93ba0a9a685c111019a0c7c685815c9b13001c4f14d878a4e2c7a6c2c7bb0aa1360e4f289a29b03038c6974d7f82f61bcc11646ab955e1aaa6bec2010a7229944dd4d7b824635e60f682529aef05ec37e822c9aeb05dc03881e09ae70c7c068835a9ae31be424c822b045a07c46b7c1ed175d35b60bc81e09ad730ac37886e70b3135a63148c189acf0a5c1ae4d6590820e126b1c32110760e126b0ca671631357e257825304aa07c40f681ef0b3227f41978ad106fe0b0c64348ad99022c6c4564c73827631ca6aec51115b9356e0088c649ab31d2c3234d57823a03240818b6f130a05c46028c7704a60e144c580b303e207bc3f6832f0b22355653e89fe9aa7258453f85908a6b1efc29a8aa69aa31a5c3528455119d353e45988cc9a9b143c3618d4b8c8e1d2c3b94869872e0e743de88689a93224444785209a7f1c2c3078b129a6728541c14cf1905e20a45c44caf91be241a63cc6f30dd2190a5edc60d0a22173207cc009001a0412077c0f901de003a5b5c29502f210dc4bd89f106092ce65058b0690c3218442d878296632a74592cb19115500860bb829700412c8e1ac835701a2120454a4b2184a609540f681ef163b069454a4af795ee241c58ac8df0b4504e61c3830308862842099c1390266003a589cba716171dcc3a48af58372191a423c8470f7e2bd257bc4fb192e2422573c65315392b965ca84fa95c716643218c2b134e043c0f6815d130a05c4129824f097e06d2570c8b10eaa112256cc7cd0f8e197215fc453119a323c4678ad7111e10943e082eb17d2002415f831895af2d8c467452d981214b452c40898112003a025c5d10096070a569c6c30ee517062e0856e8bff035c0bb81570bf7344c116456f969215c2025c5fd0bf21fc428f84eb0a22143c2b7804b0f06191c3dc86948ae717fc56985730c0214f42eb85d10b9a02e4017800e8ae72b4c2fd86c316d615ca569c05315ad17fe3a485ff15a52b5e36185788b87170c2a0853d15a602f400786c317b52b4e2eb8d3f0b99170e30285c31a65234e0f7848511a611aa562ca9d0b322e2414f8c2a957b2af430486070a8214f42cb800f0bae144c28f4abd8e92175c3238ab98a1e147a55bc6c90af52ad607a8101001d284e01a8a129567051c1cf80570c110ace159889708012aae35e8ce894970eac657499b9496266a4f0ca4b13c128065258a00934f292c4d34a9d958a2a72554cac5157929f65628a7c94cf2b145334a5f958a297a4d2cac5134929ee57b8a7a94cb2bdc53249dd95ee27724fecaf713f9279657b89e48f7f2c543df4a29962a28a21edcb1507b52a9e58a8c78954b2c5458949db962a276a54fcb25153d289e5928a26800f2c940034aa3964a2c8a54ccb25161526de59289b694b32c8454c441594b21052010ca590041272e52c89ca808f2b4c023496995a625a24e4cad313911a0658e868094572c745154981963a26024b9cb1d12e5254658e89508f332cc43cc46e196621b8232ccb310cb10fd659883f4816f2cc405b49659662259251bcb39146d28c659c8a30944b2ce4512497f967225fa4bbcb3912ed25be59c896e8f6f2b9c3db479995c61e62550cae50f311dee570877a953f2b643bd4a9995ae1dea370cab50dc12a5e55b86e094772ae43704a3795661b82340caab0d0128c65538680945f2aa4340465995421962516caa50cb128ae55186588c872a7c3214a299532190a513ca970c8511ae51d846a944b28dc23544159462105250eca2f08292606516841492ff28ac20a43f5944a0fd24beca2907e925ee51383f487b728741ed40b7930202da4bbc97f016d011e4be804692e725ec023496f92ee011a010c973004125964b2802092d325bc010495192d20082003c951000d05461dd8c56829f0544006814e8d5b11b435642b18efa0ac24c9c06113252a6e4218a9a971f2e3c3184b738d2e2dca673c0af19e132e636a8ce685bf01e416f4c3f896230fa5b0c3a316c1310645e8c4096c72d8c65c4caf87c232ba605c11b18152e9625a8ba4826f0fbc09b494d874a25325e6c6af1799351e5e98c1898c30ebc60c4b47889a2d1a43ec3a710f92f9600d8be497ab250c5ea4033806631826a2c4d3073933ae390872f19d5350e359857081ff03cc07f47138e26191a6a0c0050a752c0e53c85908d7f1afc5814d3f8a1e191a69ec8df046533e62408cf89a770a541824d39834e1cb412a4d3799fa308269ac1b104a930f628588db187a296a4fccb2513f134ce36185729a6308ac1298171138134be0bb822c9a5b14ac2b5494f8b7e18ae315856c868b077c0f081a5034605e40bb8a94811b16f404685be85630b741888317068a0ac44a749ad935a2c744e84d2b8b2206d453c89a1962a268253bcb2114ed305660a815c99431dec29c8ca115b1297616382c31939283657b8a5c940b343c4c3898516622ce45028a0d1a5312f42374cf1823a045467885929a4f01d40b04d2581ee003a54eca9d0c85348e5f784fa9a4316f42c185811329347e0d281de9a3b114418b4d1b974601dc38c4d198b7a16fc2c085830a02140c4ca4cd58f2e335268bc33307393456464868710d527de59089f69a27) (q (ReplayFast.packedGroup 6 0x362608f8741098217b42f7838712e2094c36e80b30a5214ac209859105aa258c53f4c27954e309c1ed45c39b120b522b9c5730b862af26f6c7490c8d02fe05f8625183137ae0518960837706ec0f447478e8e32b65148ac2817f02fc6564de9822630aa6f3c41f05d101461ce805107313796005800d0131378e36e8d529a3b025c68e4de1860a27d456a4ddf86aa0c7c6154ddd931e0c026edc30506060a644c74dd98cba2e242cc81f91705375e61a8991031d375614b82951529373e07f85410add109e21382029b9728a40c28aa69ad314f42fc808b17b532d61c385c79386274a2aec32107010b7e6bf8d81170102fe16f8b530aba0b7c43288230b8e2d7c447877f1ad23064485821f1b46240c2e4808b11be24741b68a190d0e0c6c1a182af056e168c2238459017e030c03c8cb51899171e16f8b5310ca35a42ae808f05be3064485821f15ba21246e5894100f2057c4c48c1317e2110c64a8acf0b8e28643ce8dcf1aa2374e5c582628b8f040c07a85c71b9e0da43d08343197e11b427d845511821a945f38dd18e421da26e7c2930f3a0adc6a88bef0ed213ec39887290e4609a421581e103be0bfc0bd82c31b81372e1578a1906d203d41a1846d1282327a6e1c0910c8d36e6199836c85bf24ec16f40a181420b6216fc2df0aba24cc60c88650aa60e442e48bb087230db41c88d5786da2d2e27d83330b450b7e49d8d69169601e416f4b4b9696210c3978d69023e1574047815f18262b3c3b486a504d213046ab895b06360db216fc55d126621945a588430e5e35a4229815109f612842678d5714320db4157831b0fe611b43c1895b09d21ef416f481d86da0c6c1c2455d903a2d4c49d855c9b4b1c5c484455d903a15745a94b5d8a5214ac5c48299060a0c0420382d68abb20745ae855d08aa21942a9888f0d0e32de04589088abb35a42ae881d00f22d2c5ae8da501ba05846098acf0e5e1a943b486e3196d369638b8cb696bb24cc5a9481d9ad2157403c8db9169624ec08f815f130e26144c48c1316f631dc5f88c95159e369406e848d1b96207435284391afe1da46e181de903b372c6dc8da5091a35a406e855d00f22d2c08f815f18262b3c4c28c77130e31a45bd893b12822d7434c869f0ece08b440e822a9b9b1d5c04586471a7b2244119481d96be21943c281fd0dba20725aec7690dc62d7c5ae888f1a7a111a6e5cdb91b4a12346b480dd0aba01e45a5811f02be262464a8985180a261c6348b7b127625043b287630e621ca4391822d0456372c21c817918e212a40f94dcb891a35a406e807916be21943c28823103a19540c381850ada319425484a303160c7c1c182f306a920765148c0915e226445f2835506ba0c8440e4dc398e212bc6e14dc7911e2d7a6e1cd6900f2047c6ce85270952370436781fd10c936966dc8941127636926e0cc8b181200042958a5b194936f64cf81b49b7335a42ae80791696047c6dc8dbd01ba05844c28989182605c463b8bf1159e37044a38b3d167e371c3528dc30e621ca439184d7145205ec0f08dc9885613ea6e3c45504d21cc46e186990d3e289c0f882531b8b128427d4dc38ed2367437986e90a4e289a6e0c55d1ad22d2c6dc8dbd00f203740b08c13159e262464a8bf1130e2dec08f86f9093208b41158dc10d4a36046bf81790ed21cc4394872303e6166451483d9086228344dc81df194a080c20785e3063e31326e0c55d1ad22d2c6dc8dbd1b7f01e406e8161130e2dec24c86f9045608b46098acf130a31dc634811f04d21cc426f81ed0ed21a6434f8599181229ec4c88be506aa0d7419088170b22197429485e89b7b047c03c827504c6057c3528731130a2624609817118ee2fc45678c5d0ed21b8c6ce8af71b77047c03c815f130e31a447888f51a1614a46b580d908dd36e66b48b4b023e157403c872f108636e406e816115162fac4c289891826149c2958171180a2fc45678a9b097a36ec352876918f232046b6c4371ad936ee6b4826912b61304666831f064209540f88d2a9b73210c397811f04ea098c0af86a512b62614609831f063a0c840b88c77159e33342f687690da616441008db7937e29fa6d2c7171b472ec45af4b5d96be2d74432455d9ad215746d2807708ae250449d8b5f1b46223c343808a9b6b028409f839c9b671b043234db18fde241a6d2c55d1b4a36b26d7c697119d36b649d84049b570fa41ab4da98a5625ba6d2cd690aba2d2c08f893b1b4a12344a08b5f111e368c045868708561adc6388da791be2f1a6d2c55d1276250438b8da396be2194447823311be245c6d0c6b711912d764478b5d176d345656b8c1b8efa233460d88ce96eb14a42f54b4b921630622aecd6908a63064432890b10462d2c02d807706320c5c16087bd04ea1574202855303f61e7468a455d81ba01b40308077023e05744c28c13180a31dc56782690e6217bc5ba855d0ed12d2e5a58a4b90ca154c2298a4b09f6131c1ca83e306220fec1594b4b90ca30644858d69023e2d2a60dc79d1166306a628cc510b212d2e411845309f612840af8985180a0e1c1608b6311921a1c491842316950d8e1b18312995732a4655800e9b3f137427183e29b3b365c2f74d839b0606d26cdcd8905ad36661578b5e9ad7149c2958d6a9b2f208c43241f39afe1d8c39487231b0208ac54e8c090c86) (ReplayFast.packedGroup 6 0x2f7c4118085019224d407740ff974e1dca077c3c504fa09c414180790932130408d8157130e26146098b7b18d2301440284b7097a0e1c63282c7052e05dc6c08a050ef623dc640843712f5021602c8625017e1b0c077816910f604142e589670e1617243b98085020603d448389090fde22442a38d05050e00f2042c70b02d21b0c1e580ff001a02146d8854681ff1b0c385877301fe2f6c1438d050e9a36145554bdb8e16025c5cc45cb80b2189443d80ef0d862b74427851119fe38d42b88773009e172c55a496780b2189405f80ef126a04122e5c0bf02d2016436186250e1a175c2e580f9185233fc3488023119a003c1868de503cd04160b486c3078a0a0c27c8bdb119a382c3dc85790d221542077c0590c4a0d940e28967020a03ba71ac74b0d8633d22e6c5a10b9938ce34b877297b70efc07c827c92cf071402c86250a82144436185708b2f045c108c1111855041607f8ab50a2233fc4b38023020a165c5ed85d70e92084202cc0bf00b205a2718c08b017938a60f78c809c4f1c5c71745c99986027a02cc0591c4e38a442b887b0b9238be48388df11ba2424622c8911126223c172864707c61e0c5da82e3188938b646f84471c3938ae21584391c3938a602c80bf12820eca713c0bf00b2389649d83b2962b21641b2c90b10f50b9645888b30c8e22641f1405980b20b9449d894106ca21ec2e48b151a8732bc35b4b1592122244449888f120e237c46e83e30f06191c45982e1116e1a143e24365817e2b744478909111e172c04587a106121a1a172c059017e0f2c4a0893b156a02fc1b28b1515ba21ec2e48261120e242446f88dd11220b941f14b15911e2ec42e587a08d7f15f42e6454d911e1e820a6c25503462c82079cbdf013f188443d4059819202fc1e2814d0d7e350c08f8d0f130a05c46028c7701e6027c58a871701fe241c484888f1122016446f88dd15ba0a34172c7830c8e22cc2a682e50f89016608f88430e5e17bc2928263029e13044b88059070d2c5635f80f30d4a032405f83c5077e350c08f8d0f18262b3c4c48bf1130a31dc602817100ea05346b687a310a22c526e6cdcd14452c5658a8e2290a301d46b6811f0e6231743b489470de61ba459e8851096a286a711cd5d09ae388648389091c2b237c449889107c6191c4598d618eae10f26aecbb115b92c5637185c901161da443d88b10e421cc456e84d7111e2f9c58a86868f47047c421872f153612f42f787691902149c63c40f39a8605343108e210e2e03cc3d18e151aba21ea3d1c14d1c421c5c48388d101fe00dc31080c90d7e02fc1e28d43023e343c4c28b3718ee30140b888430e5e12f42f7887b0fde21b43d18263098209540d389150a7235844554e218d7e02fc1e283bf1a8603e47058e210aeb18842ba887a9c4302fc1e286bf077e03e470586210192350c08f8d0f130a31dc421872f0bde14946464e1783be076c1f581771902288432185331705350e05f83c5077e0534373890b0116172c43d81c5111e1e84343802d07ee0aea35fc14d017e0f141df86bf1a86385c70dc4551c36387270fc88f15ba2b7a70ec9071212237c46e888f11221e0c32386b5116d386e22a808b1c331ad462a4e1784ea047c064807902b635ae4c28c77180a05c4695cd2b04d100be43d8d91005e17326a1c2750d7e047c0a680bf078a0efc064815d130a05c46028c7704d21cc4695862110f6208c56e81fd0bde14442be85250b9a350c0454d2b8e62047c42184c1199a262c25e85ef12e20e140f881ed0cfa010c1908d2a8d7f053448586bf04d238340648ce10e66304c567890b029a21ec6b581c50ed237de4478dcf8dc624226b5cd511ad321ec44781c4982f149430046e7921621ec5d881c48d7f242c43d890b038a35a46fb86bf0c8d053605f83c5077e03246e780791ad61a9469389871312304c5bd8bf1159e383c0a687311c2e1da407f80370dcd053649984d704c603246938c13159e262464a8bf1130e2dec3528079093203e437c822b029a08b43b481eb02f21c840f9825d0862305a70bc4990df2137c6bf822b045a1da40f781ed02f21cb41a28a9d08622882706cbdf10f535ae05f83c51b9e01e41df80c91c1e047c0ad8987130a304c5bd8c69180a31dc56782691c1a09d2373c079023e056c4c28c77130e31a447886e711ea0d746858805052e35ac6a985e89c1b1cc424c86f909be201411687690d321a7c3218599133629ec5f28e0d06ba205c32e4e1590f6173442485a09c1f242c7074e138eae191a6e7c621019221ec4118dcf0236384c3988ce1130a31dc2f7852512662b74288856e9c271884707c87b12662f7a6e7cdcf1c1e098a708c2c705fd383e05f862110f60f141df80f904d2382c499857595ba213c288857b0aea1ac42a84dcf8c4221ec05f83c5077e07142888dcf0a2203e41348e0b169215ea706c841058e17b41c180b50b2102f605e8646829b02e40a64e0b80460262359c0830d6615142bc4e0980da2592701ce031441381e41f8b888f330a643cc4805864220141ad4e0585320d72701c31f1705380661a82c904f537fe43f82249bfb00943234dfb8db208aa194c0070652286a6fcc5110ae137de29e85111a8502f628c85cd0a3e02f42d0402f805e14826facc69141d37ce29585ea9be325840d48c809bdf0c4c18c841905d5))))) (q (q (q (ReplayFast.packedGroup 6 0x261460287130d4a10e448581e103be35d40bd8ca504c2367c7104ceb99aa1432652c6e301161da43378dc1181222dc52d85e319491c4e38988b1011609847168d9f1b991c4e389808b04c238b46cf8ade8e271d5c3898e18956f214405f8099011202f40f9811f00f2057c6098acf131232545f88985180a05c4411887915ba21244478e310cde22c434388c708561a5c35a81e103be35b40bd88b712162a746e08a210e621732485c7230dd21da245bc4a905860e1a428c099011202f40f980bf078a0ecc70d8079023e1a940af89851312304c0b88bf1159e242c4288717120e24246ae88df11ba2244449888f0b460b943238bef0f0622dc341843c9217135c711808b11621d5c5f388df11fe168c34341f39216383205ec0bd03e618a443d41f3928207ca389c44f0823367c21e41f39c1e026405e8089005e02fc1df83c5076601e408f84110e261a940af89851312304c0b88c7717e2325456781f304c61cc462e87691b76159c38ec5e90df313f42be85d283e7047c03c815f18262b3c4c48c9517e22614602898716f61a9437c849901ba36046b687691afe07cc394872307b210c4161864303be37c4207831f06fd1c4e6df82748c430a541f583048823047c03c86e308221a940af8c13159e1da43988ceb11621c4c38e84f91471104622a8a390e3a386438940bd817e02f44a083c8817b2504044885717be047c04c8add0f0a02fc43c8823005e0efc1e28079017a057c4c28c770c4217442be81fd0e62098c37c84108c4301e408f815f18262b3c35286e30ed21cc4131841180f2047c0af8c13159e1a943b487230e52262464a8bf1130a30144c38c6916f625ac24c80dd1b0235fc6b6880518ca2a740f98b890586104429487cb0f6d02f605f808917be212456e887908aa386405e871308aa28e438e409381262ada04cc08901321884017887b15ba144428f808b111e22c4661cb49118d03ce56e887a8133250407980bf07920f140448621005e027c56e8849109e144428f85cf0b422d242e0800b001a33d42bd8691013211544664c5594461a3456f40f381e6022605f80891c4921b645c86468f47330c43d46f390b221ea373c12b058a0e1a289c8cd118e0fe44504089817e022449d80bf078a144c03c83bf12661b9c08f88430e5e00bc0af89851312304c6028c77192a2b3c2f6857d10da174c27e87a30d4a1da42b686cf0fa21bcc48482631a9213046ad47a384ea01e46b546f381ba1cbc08f884300f2057c4c28c770bde14a42938c13159e262464a8c05130e31a43b4856d0f461bcc3e88295092636542cc486d8dce047c39780bf078a144c03c815f130a31dc6098acf180a05c41df89330dc61c5c3b486a51a55144e05f83c50dce047c421872f005e188404f85130ba215f43f885ed10da2a4c3dd833d02be016c03a8c928a2700bc4998621017e0f141df86e7023e210c39786e30e2e022c06e8b490cde31540b08beb1516261c4c28c130afa14945bd8c05159e173c2bc8a9b097a1da42898e3701321a8401b858d045a089c24986dd12a916360bc817719022884321858d170538de49986210e2e1b9c05f83c5011631541df8d6b81ba35ac0b04df388f628823fccc770ff13156358805b00ea15e422a8691119904d609a83e28dcf315449986e69b63239c4834d8580c2045c0af408992760f2203fc07f0111315648580bf1266022c43d81c5111e1a1c49d84f897b7037413145f9921600bc04f81c50a22173c2fc85c096270af41b7497b836e322c4cf817f000d22ee53e8b8889d719743e5830484cf07c437041c38386147c13384eb009e143c2888783009a191c45a87c485c30b8445d87c492cf14fc3c148f7860a0c0c1628dd48edb224432346b98a4e1a742b545cd83de12d412945c98bae1dac0b4c8b10879041624c880509be2c7a02cc529151500be02c8625005e21ea042c43d094213ca017c08500b2189405f81050b921c2c2e68169005e35722e6c0f50202241c4848d490fde1732017c0590b921c2c661876d020a021402c8625017e172438588230192047c25883cb02ba26144c48171180a31dc64a8a9b070a0e1c1908d8904ca09ac2468077190610d421786d113ca00bc3b9819311223412017c0590b921c2c0828823010a189434b86b9133a00bc16a857d1be51db6082808500b2189405f85c90e16208c06483c5076609c403c811f0e8224245f588910afa00ba2e4c1051046021402c8625019202fc0b485c910ae047c0ae8c1314a61db41dd83bf020612445d38817085613cc25084af04d61d4c5eb87730bae22c4474476d817e041404281690192208c2e48857023e05746098a53130e2dec02c86250eda123c1e58ba7102e10ac35b845709e6116c03b84af095209943a987730dc6175c116822b0cde05e40bd8a21153a1b6436e8bea902f172c40b476d817e041404281690192208c2e48857023e05744c48c9517e22614602898718d22b743c280590c4a0f1413e8271050613e424c88050b961db434b88178ee62484466476d80f2047c6b6874d096a12ec640877b0a521f2c2b5474d989a0e1c18e8a5c8b97175c3b68c548b9302fc0b480590192172449a83c5076609f414180ef023e12643ba88171409041602c8625020a1c2c5894105817e2f7c08285c9926a0efa082c0bf00b205a40e2878510b2) (ReplayFast.packedGroup 6 0x145e23c893711bd10fe03a815e8143028421f8958882b06940d18bdc842336140708cef08f6057403682110da10d965f4831083e7145c007402d805a041a079c09f144102fe2c985bc813f297c285408585861052017c0850c4a21ec0428625013e03cc1b28281017e0f1c28d807b04de0ed40f9812d005e147c27e83c10792063424684af087213cc5268c0514aa208c56e86e7070a22dc3c2831f063a31946ea80e302ee25a228dc36501e621e21b2c0850c4a027c13780bf076a0d94096884301e62d6c1e484af078e0f0401785d10afa0a040c68439091a13cc526851998ee17b21b2c1f301e7021404f862501e60a042eb874b11621abc38580bf078e0f242e588c710f60fe45eb8459109223945ec40f3810a02fc04f8d2b079103be21c8304813f0214312887b06ca15d4042862501de027c28d811d01e601dc0af898518ee00bc2e8857d0b9e07f2079c0850c4a00bc077851f013e1b1c3b9874b0c8e14640794575813e03bc43c451b810a1894077809f0ea603fa04fc09f010a189428d80ef126a1e8a04fc0850c4a0d94077802f023e210c2ba87410bf2027c03b815f0ff2261204fc0850c4a03bc36187730bf215d41b2802f017e174404f87f117321d7c2d0868d1bca0c3446645f986ca15d43a08843023e021431280ef005e02fc36382770ee617442be875f0bf217b4549833d136a057403c80dd077517e604286250d8e00bc2e8851f013e14443f88b990f06079c45a88cc8aeb0d94421811f010a1894077802f0aea261463b85d10afa17b42e7c72101fd15d6042862501de09ac2ba8bab0d86143c68287728aeb021431280ef005e147a28dc36501de0214312802f017e0efc1e283b3023e210c2e8857d04fa09c414180dd0e8201d45f5436581de07ce042862501fe0214312802f0ba217f41b240ef810a189407781f306d7215c43d41f3810a02fc077870b126a0eca077c085017e07cc07784f90b9503be077851b017e021431281f3023e0dac03b815f130a31dc4c38c6916f6175c45886af0e1a1c2c371802f092215d41dd80dd0b9621ec463822d100a10ac35b882315ba05e4638845b0f0a1e6c25485cf0da215f45ba865c8aeb0214385870d09220dac28d807701de18940f985d71162047c357843918e212842e488e917ae205a28dc36b010a18940f980ef017e027c2e5851b15ba0c342888cfe86d702140f980ef023e175c386870b04d60a0c24884af06d615d4215845700f231c22bac0850b950dae04286250d6638640f3857483e703bc08f80850e1a1c2c37180bf1a9235841438741077e0f1403a849901ba13040ab836b12d60c7446940ef962a07cc042870b1aba356c04286250bf21c3438580bf050e0efc43d80dd104607143c280ee9ac302143858d5d926a09c2697c0d71a5d356e0f98d49810a1c2c49a82829a5724d43854b5b8e8209ba50bc0d103da08aa4afc79b15b9249e16a8201137a279a43cc02f010a18942834851997e0dba314c82310f5146e04286c30c4a00bc43d8add109214442e7857b1bca1682283cd4d0a3d138e2728d60841b135c6b040bd895e12342168433017a07c41298d31139e0064097cb7b045102f654e8b2b1442235418e81ef124e173204cc303060a0b1c14c8b88811321fc51085071539021604480bd010a18a443d8add111e36940428089017a18a443d8add111e242404c80bf010a0f1c31480bd011207cc43d884915ba00bc1e483c1076a223c71888b1118e1ad403d86830d121a5c343842b0cde1e1441186e3041a1d84097420d891a13cc5278a4d14a229545bd8c0517e22fe46c086e703c2242c6328125175d04be246868717ae01ec215866f0942128c2548bc711a204bc53a8c9511062b340f08d6d1216257a097c6e300f610ac271887909fa146c2b3812f0a5609740f5820d0146214431f872312162b2c5bd86e10b1a08a2428c85113562dec5d7822890f3173c3d085a100160aea428c1e103be05ec6e044e388560f941fb86d114361e844cf84fd0a36159c097852b04ba06dc0f5820d142e028c12cc1771855021604480bd03e6214404288571c4e0a44389844f088e2ecc46f8a2318aa1d6c6e6408590a2026404480bd04b2021438b88791aba0a3c5ad8c2f0eae112421e88df09c60a3243cc0bd0e2e022422b8e1c810b02fc12c83bb011202f40f9811f10a2123406e815d130e26146098b7b02e2294c43c8085095e1cc42e6825509e6302c215840903e21c4c6bf8d39086a2552652c8af0f05021605f83bb10a2123404480bd010a32944588757089210f446f8d9f0d6e224c3434ca5811202f455b8099185e2d6e7108b5b1126367a617cd4319b102160458c2f11621d5c042487983e602fc43c8add1092223c718868708561adc6d384f2956f115c389c0911c32191a12cc089017a07cc08f8851013200bc03c815f13122fc43898717120e2ec47158e2d15ba1a940f0817504720a3c12c8e208e27214404c808903e6047c03c815f13122fc44c281710e2612bc39885cd04a607b455b86a508720d1255bc851017e026404480bd03e61c4c1e58ab71c5a241a55bc731023e01e40af898502e212bc12981f10b9a304c5678c050dc6022c3b4866f1c321a7c54e842b1abe31c441d8489116e2882389cab710a2026404480bd03e6047c03c815f18262b3c4c48c9517e2)) (q (ReplayFast.packedGroup 6 0x102e1e48d5b18661cc4017855904f209fc35283890ed22b3c5488c31047a16343f18ad513ae220c5658b9116f62b2412484a11a32211420547e38a5236742b5812d0f96292a205c02f079230cc6ad87e30a4e069c2b381db03be28c4128850302f208542058bda908b2dec35284ff02f635fc47c86588fc72054401865d16da16640f88a3711de137a2c6c7310d4a1da45658b9116f62b24074881b1ae229c468c8527034e1e9c5184389849212841e48c331ab600bc02d807b08a617f418b882305820e541c485598dee09e21c4c12d00ca01c435287310ed22b545678acd13ae25d454882531a7209541c485ef0bda071c0d280b10ab214a42bf85810d8230ac4b0877b0b3222245154249879230cc124807b079209e46ad8c330e621a9401786f70ed22b3c11e824915222b544eb888315922b2c6b684fb0856168c6ba81df03c2116c0d281a702f6163464086d1068a21fc57c8643191a048c06986e11b3a17b44bb87e30a52244c1bb88449643149c0d38a3084930f2464f423d952232ea010c3c918661a946ad8731005e1bdc3b48ad501d208f403d8b790a06008211ecd5b0e620f2461986f7047a09fc352876915962b3c5c88a91049108f66ad8731079230cc37b8d2b1ab60f24619827f15aa275c4418acb16f61cc437b80e900f61a946b68d7503be2c8464681a5047a1b446a2c481045509266ad8731079230cc37b827f0d4a1da456a888315962dec39886f701d201ec3528d6d03be103c11f8249034e08ac6ce808d090214a4403881919392de6398842b1b8a35245bc8d449ab70f245d54d498dee03a46a28acb16f609fc218843716ba323424086d09a8b1bdc695c7691a4b1a9413f4cdf825a31925aec22b16ba08b265dc52b02523672646cb21024630aa636c11b02bd2f6e1df802f050a1bd45ed893304f209b413f887f0e621a943b48acb15aa2dec4eb82290392093c0968b5297bb0efc60c4bdb877e2eae30e8c18948f130c1ed8a4696c332d412a4b3990262ce25aec3eb10fd006603d8079003209fa59cc0e914de2ce41ae4a9590fe08a2076c0ed1a4928965bd8b91045a16e427f818e92d30c7470148e5995e0a323eeca1b000e0c8c06a83548d83119c0588a94832b12bc0b1c12d04a50066219842d05fa01e4033807300f6016c14088e512861b04140802f04e61bdc437887f085613c449d894109de006411589c1138e2dec0b88a8715962d6c0b18c7d16ba065422d8a2082c700bc34f86550ed22e3c2dc87210e62234c5c6857d02c6181a360c28104e621bc4a1802f0dee21fc360869f09fe13c411489c516f6325456585650ed22e3c29287210e62234c5c681630c111b0637b887f085613c449d894109de08a44e089c716f605c45438acb16b62d745958a2108b606543218c8712c225a412680af015a16f451287dd11a90656393864704a2224436081a1119607a4459819507c52d764d28a9d036a1c9c1284b5b8e5a1a643b44b158e4e2a724b4c251049a1cb40528b8091cb01e403d88e492b3272452a48e5850210ac49d8e1891a71ccc3988bde90f31ebc1828301080e011429d883505ad21a6366864f0c8521263f685931aaa0cc240bc10f185517f61e2886487272e541d584fa8717224446543418d722a744f38b5c840f194c0f04055884a1f04346886a8047134c1348393040e168c1388937004601541a088b105ca191c51c89088683232421e888f10c501563ab891919b1008e483802300aa0ec41c984d3040e168c138826904c6037460086a518262b3c49b86e314721da439085fd17cd081e02a83ab07261f4c1d884d304d2008c05088df0682081c06e8c01182625ac5678b05120e0e2c3f8cbc916e10e2e35288df0dc61da43908bbd144622c441187f101150d0646f84d304d20ec41d5847917b60d041c58adf14461c1445787210d4a1e0c693888f182608cc5678cde8ff31c2c48347f1902621da3d1c825100221da35ec413008231b2359c1df133a104c0208bdc8bfb17f41384625911e2d3a1c9c39300aa13e413885170bfb24dc2fcc8b10c8d145e35e8891119d0e4e02a84f91692233212dc8c70f8a223c3c140a1926e09c202ac4d304e20284653805504b6145c23a8393126e288a2fac3970c8d01562698ca7193e09a4011826d04c609c427d842b014201546a28475126e2b7c2e2c8c11205146e3718906872f1af444888c680ab03746938989088601d42e2851b08f20e5c46f88e10582015c02a804d10d20c0c12e85f50fa632322e2c3e119220e5c28dc475126e11ce431833f911e240a09fc3e107be003409f833f1b6a0cde64883968143134c0508ca684af01740348b828143095c26983e108e611dc1cb8d4509f609b4011827108a610ac160826301ba09a403a8d2719222624026805708860c0c3e98b490af215dc481890711221c6c2e2402384da008c1d284d30a36028419b83968aeb0a4c1b44337858209a427d807508560db4064816113120da409ac44305260bfa050c3a509a62d2a011c51b074a134c5a58023074a134c1cb8d4503f60b7416d800f00561e0c3f78b61026900ae157836880470e94156836909a60ab42fc80230bfa07ec2ba802b06660cdc1c783e30f06227405045fd874a32ec1cb45f9874a28622e7c7290ed115d616e83a50625146e1d284d3194e134c199827104ae) (q (ReplayFast.packedGroup 6 0x7c461a84bf04a2094c0d78816899b1a7c5ed8733045a089c24981ed03e228ac3218115190212fc612414f8376008406380bf111200bc06f86f7029e13325acc63d09fe3082515cc2b0d321a7c2cc81f10456089c1f88c88899b0efc4998455099a13ea0a7c0790e66046c63684c1130a304c0b88c05159e1734666876916b607b40f8869f15c616641628ad113fa0e1c41c832e818f06ec05f87331112008401780df0dee0004001806b1456031c281814f077e115427d84a1099a046c6368987130a304c5c88171180a2b3c2dc85bf199a09543b48b5b0fbe07c434f8599190e29ec57cc4bd1086164a266c3bf098e13341f1889319822d3a0a7c02f018e140c51581bb004201ac05f87331112037c37b8161052e261c4c28c1308aa25945c88171180a2b3c0c281830b7e1da45ad880710321a5c0a78ae98766244e27d84c7099a1d3664783e289d307c410a859906aa108e4fe8330829f046c2608ccd0e9a07c441f8b1e818f28ac0dd802100d6004405f8733111200bc06f86f712262614609817118ee2b3c3b4869708aa2334467809105da223c2918423021613a4432887b0766185408d84c1199a210c0a78c4d0bde07ac4c5831b0a4a15f406344e98e66208c0e2855313160474666895b029e15f42f781eb06361494063c0c7007a15da211c3bf10ca13ec1b48553084611b427449139226056408e8b76945724cc05f47898a0615b20ddc0bf126606ea228c1f103da037c33685991c1230aa0cfc3fb033d0e563e180570aa106ee4448451078a02fc2fe80910f12025c68e86c916b20c643de8395057e23341568425033e0bac0dd886a8f130f1460c85fd017e1ccc010802f01be1bdc31981c51456223c6098d510f110e561ca84fa9457338442c40bf91122be434b80bf08a235242acc3c50bfa2d7c68a8856817f2be44448021005e037c37b8d5d017e1964398811d16de261c4c28b7b18d22e445978c7717b615644c585bd0bd21f6c40d88190f5e2ba22acc69708aa233c443802f0dee15fc2c0855901221154017871b1c39156640d84990b7e08b41ae88fd0c96338c5f240bf8042357457c8889005e037c37b86990d3e01e40b08987130a26245bd8b91180a110c5ed8d61023628ac05f85590e4e12845f7864307ca32ec64082c306fe0c8465c8d6a945700846b0811b1aba00bc06f807902c2261463b8987172231a45bd8af90d3e1a6444486f70e6228ac2bf8643153a266c5a18947103612641168be506b928ae2f485550b7115660108d610236357401780df00f205844c48443130a30144c38b9116f62be434f869911121bdc5ef80bf0e421c9c21e8643115e266c2ac8cbb197216e46b585610a06340c5d68a2b15a2091c1134cbb8006001465d45599ac23574010802f01be01e40b0898718d22dec57c869f0d321de43bb87d9020a1e0c4478d50817f00846b0811b005e1bdc06f8d5d00f205844c38b7b17b626140b88b9118d22be434f8699017e07c411582530926126425d85589ad70c8418f85bd0b7220641a585610a0637726b0c88908aa0ecc5724849816a21226aec88908aa2be46a4c6971245351629d85010ad1269e4d381b5190207bc1264575863615d2491c3bf10ca233449184fa9977266c4b081ed0456089c249818e97b707bc6a24af9804200bc06f86f717b632ec1e283bf0766244c4c38989182631a45c88c95159e1da45ad87270e6201e401780df15f132ee65d8d2b97be2192681c4ff00f2037c182830317ca0b14336822699772f6c0108c8d805e18cc60c4bdb804200bc06f86f717b6306430a87310ed22b5419e8b6e97b7008401780df0dee244c6098acf0ed22de6398865895f302fc27f85bf0ada206c40c88070f962ba64b68946817f00bc06f8a9d14522d0c53c8947103612644028d0b017d28c6469886494570fac63e491399c20eca477c0df00da018413d8aa7132229e42c98a2491130a240104845844e09040ed47e38d4a19623c4cacf0ed11e062e681790396093c12a81f10976255232ccbdf0b1b185443d4559928e102e6408b4481770da450c8903017632fa1c4c065068909260bd865882c712840b18b94847b23444814021879200bc6ad8c330e621564010827f0d4a0e243b48acf152230c43f1402184fe00bc1e485591866356c13c87311a4a1da456a89d711062b3c1248389047a1284010842b08a6168c0ef8d751ada116c0d28c8d0da1008612484a10792356c6198731005e156413c840b0b1a34943b48acf047a0e240108c3115222b544eb8acb0f0204b469c825303da07c43368baf0ada1e1c60c886502d6208c50c85ed052616042d7896513291e065ca84cd098e0f8c4498261169e196c3c088cb0e3619144354021805e0f242ac8c331ab609e4398858d1a4a1da45678c311522201c40c8a5915d209fc1c4823d004217f43ea88230ada13fc6818a4a8b1b0f246198d2504f200bc2ac8d5b0e621da45658acf159a2e445488c310b1a0e2413f458d879230cc6ad802f1976346406480e501d2034c4b08c2b108a1e2413f440b84f200bc1e485591ab61cc4619827f0d4a0e243b48acb159e2b345c88a91186208f42c687e30816032407280d312c230ac40a88450f1314042b385b70ada149c2bf8789175e28ac2cc4845805e1dec2c085b710ca13fc4118d030721205640a88030ef5) (ReplayFast.packedGroup 6 0x4740b1c859018f0ecc4324027804e023c1d98a4a804f023c1d98027017e031c1ee83df02c613ec5ca893311260a3411a840082c7112c063c027011e02fc0108163018e0ecc663823716a50ae61d98b52846f0ecc13a802f1266287c27d8159085626246098443159e309448486e317421da433786a10d4a133460c88650f0a18544118a8b17d62db43da87a90605058e05f802100ea09d2013c1630042023c1d980bf04ea01d4063802f099a3064432877f0f3a1e7c30a882310ae0ae40ac898518ee17bc292893312122d3c1ef8b490aee08dc01382bb07210ae606480e10721058e04783b3004200bc60c88650c662162063c3b31461023e010802f02c603841df808f018e0ae4352807718da304c5678a310ed10ae60638021005e058c07080c9077e0db450c808f019e036c2348b770e620ae43b48ad5067a06ec6cc42b9877e2ddc3988021005e1a5c350869b16be219449182af0572208c2d18075067231b40078985006e31dc615898b0afe1662234c0c7004200bc0b180e101920efc1b6831b011e1ccc2608af9108621946c887f30f061ee42348ad50ed21a5c466845300ea256a234c975070906ee03a8c6c82c702fc010802f09ee058c31f86ef03761a7c27f846900ee09d2234c159130e26246098b91192a2b3c2dc85bf0ace15b43b487df0f0e1ea43988b8914fa299c6a08592837700bc27b81630dde008406386a1037611a45bc44f7817e1cb427b86210ed21a6c13a4621982a008227bc66f005e1b8c37a8af482c711a4010802f02c6031c27b862100ea01dc02e8069078a306430a88650de21664615858303fa322454946f1805e1b942bf876918f607f2310c4f702c611a4010802f02b2304c56787690dea1b945138b3d128d13de063816308d202fc01087210e4e1cc446985990c8617f44cd8a65005e01d46368987130a26246348c0517e2325425f84f7190212d431086590de215ac2b68cfd0a06076c0d18c2b0a761ebc5d246f185ea21941bf831d077d18860f081df19fa068c610865889ef00bc1f28bef087a21941df8cf709a912fe2188d1e82c702fc13a84bf0d2e11a405f8021005e1f8c3988ce1130e26144c4833d18d22e440b88c770886094c1278163097612d40e781d10c42320427b83bf10ca2d7c64f882303fa1e142f78b6d0f52341a27bc02f09ee114c2d18cf709aa237c70f88c68c4300bc5a286430dca15fc51d85bd11d6251a27bc02f0ab2233426a86f5103633dc2de8c810afe190a25fc69708d202fc010802f097e031c3f1873119c226144c4817118ee188422182550bfa219425d846500ea0efc68085e913161ebc1be883b111210ac21b88cd1902135437884f691130c0c17f878d052a3272310c02f02e231dc12a81fd08ca340227bc02f077e27a440d898718d22e4427b44bf804202fc234823f097e0904017862108a6168c22a807518da116c0d187e30d4a261c4c28d01172231dc2de85b90bd2262c3ed87910f5e3282310c2750d2e00bc3f181cf02b22334491898718d22e4426a881b09ef120c68085bc89ab22cc4588ba111c912fe0d0802f0dc61bd43728909195e057425f8985180a0dfc1608da30b46239417284f7085111a605f846904e912fe058846709a911a6310802108d205744c28171199a304c5678b37180a261c63484bf09821ccc05f8d3900ea22243b486970d4a233435588a3070a245423380b118c5222605f8021005e1b942cc8643137e023c444846701620802444c95b107220fc32e875d853220641ac408f877e023a310c021005e11a40ae898502e2333439984c104aa304c567898917e2261c63484bf017e10ac22a85a31a72069403a845b0c421da40f086e50c8626fc64084f904020fc41f9808f01620d52310c4c1004200bc0ae898502e233342d1845b017e1ccc12a8455034231dc602898717221a5c3528767126618845d086ab070a02c462786dd0b72262c27e86150a7a30a2355c82310861632310c5a3120e242447088c1111e22443c184f90c8e21942a181c50eba1a52234c4bf09821ccc0108621130a304c0b88c0518ee2cdc5678ccd04aa114c1e284c1017e11a42fe8823070e0b045b1868712662e844844469878a130439980bf004200bc04787690d2e19d42fe82751046233435288a316ee24544c584691a0118866708020897f1ccc010802f0dde031c35081bb8ed22b540a7c33d19c1031e13a80bf804200bc37b80df111202fc39981bb018e053c310863d0c7e12fc5ab86ab098233340ae825503da261c4c28c1316f62e446028acf0ed21934325822d0b7216fc3ef8ae9058a2b441c3834f10862be61df8b7695d330ac4b089a314fe2be40da44bf829e12fc0104621829e008431084bf823604741d984be8c43053c05f87331112008401780df0dee2d5c3108c1515d1322619e815c95d31da434b893308aa2ba2612c88f0999188639984c1199a057412a81f118262b3c3104b57804200bc06f89d31457304c0ae4817822a205a355c14f017e222422a86c9119e1334499888e8c431da433a8a270d5513361d98b56897f216430a8b8c829f031c0dd80bf0e662224010802f01be1bdc03c814f02c2261c4c2898918262dec634817108862b3c5ed876916b61a7c26684bf09260a541f5862104560d7417f87d103da201c4c784e8897f063c63e8991132e)))) (q (q (ReplayFast.packedGroup 6 0x18463908671050601d40f783d707b2116c017827b000e27644f186a712ae1f4c4c4844306060c14154877505ae12d430846a78b4615ca308c07512ae1f4c4c2898912d605c42218c95160a09341818305034e0aa44048cd514de08142b4412f98f60a0c06f8c7b0e4219c404180d70196184413d8aa712c2296c5568ac3025d19c608e811b1852183c5ca85c901fd04be03a87210ce2187c56986e30bae19bc36283450d4e18fc326874303b226d4120812f130d19c603a802f12ae1f4c4c48bf1088632541a283030ce21a8c3218737040a33ac2b4461180ea037c0178c7b01ae037406580c9022a068c1fd8985131205c45f88443192a07640ef817b02aa05e412686110fa60c0c0228e010ad2296c6754611894219c43538aaf143612ec44e43fb822a10fa041cc7b01be035c06e80c90432087404182830c220fea362cc6b135d184630883a5034604543628c4f049914866808520913b0e946ab46c580ba045449745218a42338a308c02f034604541628611098220cc65a824c8c230b140d1805d022a06ec4c2898912d605c44b78bf108862c1412781d903b610ac1f3824d0d2e1c8401784a1096a12ec1ed8c350da228fc4ec849b0c221f4c295835f0c1e21dc3b988230b91184639085738c3e172c56943fb8106032406f80dd18f608641418115006e0fec22983b7034613ec250824d13a6270c57483b7005e20cc40e43fb876e32aa1afc8090ffa3274166865c810731ec14180cb01ae2e0c06480df01ba31ec0418ce31a06121455389fb043206941af811b097609344e989c307220b0c1db836c87230dfc1c387e7065d0d7e06480dd01060ad61d2836c8107032406f80dd18f6032c06b8b831966087410c85211a0600bc041828300ee069415a811b0976184463642b580ee0e941998a1907c60a4c15587d308620c1460681d88107227c18d808307c60ccc236811b09760ad450c889d076d0ad618d835f09f610ac22a84bb0c3e00bc0d2824d13a627444e18bf1070a0764411883500b615ca041c61f1476343c1d28a19056a0fec1fb800f1b8a020c1418075086207644d48171049a043408e83911579020e0d286c50342069404181e89a1f0c6c08d84bb1139227e18d83350672046c25d83e314762276161837f142a275412681a5050514863858909120e11d41f183fd113e227450c83a5197e002c06285d10ba6148430f4cb38806340c3858d010f3724244838ce3197e002c06285d10ba6187c3cd8cb299c71c2c483890906da0dbc1db82ed001600d42e9851f0fea338a681c485092e2882680c3dd198e0e941f08ca699c716843074ccd88fa12245104b03927a00ba29ac535160533061d182db195532ee129840f049d31ee06f802f127a31ea64ec30306020fa41544c93972a32261d284fa98fb22cc56f4c7b81be00bc4a1893716f20a24631c4551c31313e2508d569853047408d8866984b010c2f74bbf911e231a5bcc08b15e92d9e3f0832e96c727743684b5784320932102c7b5008a081257cc8b311be0f8a574ca3b17dd2b9e22983b716d2348a525cbaf03b528ee1db8b6893d306d412646c1870e0e1416182c50d820ca46de824c911b08b411581f103da07bc2cc8187030a1b444c786bf89760e1a329c8310e8217ba0d8c655003a31f20c7c4390d8d006608e848d01ba006421c8bf51a1d006606e848d023a063c0ae8943130e304c4b58c6914a62c1446984f300322004688895a831f0374246811d005e05744c3898518262dec6348b9102e2294c279818f0d7e094c12a81f103da07bc64086d1144227f44d2888d036219f46ea823515160d5440c87db06622104329488d805e05746098acf131232544c38b7b0c8606d437d8043045a2a2c32a864d10461da42b387dd8e3221ea35fc02f0e621d0439b873d05ee07bc6408b450c86251437d881b0b7e195411642f78456093411286fb190e000463e418f81ba04740ae898502e2261c634806b00be0bdc43f87dd04a609344cf873d0369006606e848d023a057449f8987130a304c4b586c716f631a40b88a53160a063c32984f30f9221dc409870b0d7e0064035805f0c3e21fc3b9872104a51afe08e893f01ba05744b58b05130e2dec2468c69031e26140b886530f9221dc409870b0d8e24e4446861f0ee61c845f58d4d0d7d256e400882710ed234e4068e04911b04740af8989192a26140b8898718d22dec3e9848d01ba063c3298529151615ac2b487370e7a192c5138aaf0d51194e5c4865d0da207bc5ed8253044a1cdc39e8ae6831f20b44388b890cba0d6c1ae83070da2119c14b8bdb044a194c0c747ad8a52361a044c1ef011119e633c87ad163d1cce399873110cd16364ad858d038a223446986c90c2a324c2b8879b03ce317a012c025005d234e30a853d1bfa234a4adc3bf111a16345ef81c5109624d444786c3119e23ae5eb8b4e91a71b0c5b3857a804b15e40128cce911b185443d83bf12762f7a3f9c4871be51f8e2cc8a0d0a151ee60d281dc808f068c03182c5024e011a3c7cd7319f2080a3bfc9330cb11bc620e886a8c432dc43b944f79b6e164a014c579005215c2234c1a5034e286c5df43df80ce34b201fc5e70bda00fc29c40f786d203dc15e42bb83de2a7459588da846f33dc3c7888c846b28846ea8b8301ce0d72013c0cf1705008601380210236) (q (ReplayFast.packedGroup 6 0x183c1418ad30ee601a45d787d30d2e08940f082d508be0f9c5bf43ff80060ffc23b87ed19c9175620987e1127224c469f80db102609f4001800108ee28a464389fb175e0cbc22f822488ef061437d8226857b083c12084c1023620cc0098985180a0e1423387410e721cfc390898917e2261c5c88003126e24e449882bd08ee036419085d507fe164c53c8a7f145226fc28482010df616fa2eac00300021c2c141860f00d21dcc34b8a4b04f911de00183a9018634fc1ffc5bb0b7a140c371861315a50ea63f6832f1aaa164a15ec46700061f8469f80db10260cbc4fd89ff145229f44de85090b26080437d85b8841f20cc08d84c1002626146028387070a25ac5828b3702e2261c5bd8989000624dc12a82530826119c49c8931041e21dc3f082bd04fa035c1d4891511b22c9c5948b2b07b627f45548183065e204c1a7834b045a1c043278651050625440e6897c87531f84209867f0f6622ac58889f9153e2034197420f8982004c4c2811b02e2094c498893904aa24dc43a820f057b07c413e420f9066261460283870f560e14233841313122fc459b80030002083c3f589150cfe2cc44558b1116322c5c4db8a1b134a27941008183036a0b5406b80751ada0bcc3258950841f20cc4c28c05070e1eac1c28467166e261c6348001041e1f343e786c305aa114c4f188cd1546228c46c8914841f119c00180011066197454f87bf13761b444f189fb04020b5419780d7092634a2009c11b02ba004c63641e5815202c41d4815c8187032c06189370e1d030e06481e5120e242423b80c3041e2244146836d06de002c32382ed11720edc35b88cd12861aba11cc11d0ca5079615e80c9019608e41308bb1120e242444883ff03c607942e9c86d11990ffe14783ff0baa002c0188850857b032c064823904ee241c48483ff001600c41b787f708ea32fc47384e084eb25d454940c38186083a0e1c0cb0192070c13a819d8e2e09845d88907121222442e98783057a11d423b85f106de08e4323836d06120ab445a88cd033a1ad22e9c7f50fee174c509836e8be311d423b836f0df208e215ec7171b6109d613a80cb0e2e032447283e107ba2ec4483890911ba17c415e8863188917ce34784288be30f744a18c4e857b0f4450c836d057a002c65f42758386032c38b80c90a4209842ea811b126e09d426a8af717de01dc35283b702be1f4c4c48c950ada13f428f85d30c7217c42f9843c8bab0e946638d568387032c06485d5038624dc29041c3819624e42ea404b8c1a012c0e1486d95721e0c470886d07c51be601882bc8bab1c5c47284d51762241c48488dd11221e0c5a48647119a150c20c841b04b6141e48e86948197032406f802f18f6020c49c893f0e16032c282c61f0a0d032e06480df01ba31ec0178083127e34fc08e89390e16098406b80cb19121f4c03c8957130a2624609896b02e2301463b8443192a294c5828c930a0a12ac27783030baa1be438ec52b0a52366a2eacbb3005e208c4168a350baa14ac6cd45d58e3a15a2282c261176600bc3e98aef1046209c4168a3504a609540f8821903de17542798433085a320443f86430ef614ac2828568946b1c8451a8af908792bbe01787d3019221dc577852b0df317ac37c856895df09ec00389d915de278c6558b5705ae1dd43bc882096af10b42098b5709e532ae18087931939324e3e984af106a22dc1c2838714de1b9c16387e1154e2e0c1af89fb199a1e4419784f30ad20f5c21c85270d81322606f8c7b005e020c49f89390e1631ae1308907189f237c5d386b7188f353c1f14ae99792191a573c9071587237c2708908957b187c017851f0ba215f46a68aad90622ab255cc8b50c8d2abe25284ab0da12ab63a0898a8ddb1bb437e8a9c9477068c12a492f9862274a44fcc470bd5227639e85270ea118de31b85d68ce3114c66083b706220aac6638c9e8107032406f80dd18f6148404186708f370e141c3832f13f61efc1698aa68daf280432146c58346170a353c9e305a919c6017852112622b9a290c70b0f3614822e0c6e30ee515ce15483fb93c21dea041c0df005e24c4041412f8a7a1702041cc7b01ae037406580df0192020c1fd874f0e96191c2eb86710ae6047401789570fa601e44c2898912d605c42218b051926173409782828ce300bc21584550b4601d422d89b5131225ac2218b050ae61f4c18282930d8a04be0978a6e8ae7187c55c43fb87f6187c2b98ad30d4e13e427a85d7179211d41b643fb8ce200bc4ab87d300f226244b58443160a0fec21584550b460c0c182845b05261b1416282c3025e2e0c61586d110ee0a7467846c5874a1846199836687f7324c017867112ae25ac5828989088626140b880790fa61734141812f14de183c2e580fe86bf29644c789d9193904be40487fd131e0c0c64e8431086e2d8a041cc7b01be020c06b80dd019604bc141802f0e4210ac2b987d30ce201d421884370c22286c61a8a210da22b044ec8b8303460fec4c38989165e110c1af86c5058a324a362c44312e619dc2958301193a1d0c3ca86d70dda23f2308c42b0e4219c422d81ef192612d430889570d4d18464c3898516f605c412681a3034e07244b082290d9a1bf4321412f81be037463d87210ce2035c065812f08b607bc2d182830c22068c1fd898502e2093425084b51911) (ReplayFast.packedGroup 6 0x114442a8a9d054a2882347cb91019600bc306878d0f0e114437d8d188c1b2a7c57587d487ff2e0c4ff420f8e32040a061c6ff045902a62498a1a80d7046c26080c3019605744c2817101ae304c5298c77180a261c5c8819d000200bc1ff825304aa17340f6806b0152210c4c585ef070a0e1c2c080430cfa083a035c0c30236032c0ae898502e21304000819d130e2e446028c1314a6035c1ff825303da173412a8c7718d200bc0358843131617bc1c38581008619f43da8413194214e440c8a63000e286c15185c189260d72035c0c30236032c0ae898502e21304000819d130e2e446028c1314a6035c1ff825303da173412a8c6916f6262438c802f0b82040c43d86ab097a07141c283870f0a0c8402082c718ca1dec6ea806b1902060c249822d12a216c469445c18186032c08d815d1826294c000819d0e32130449a848d0d8613cc215850f9ad2233a1ffc719005e1304390874101520ffc49a848d0d8613cc3b9842b0e0e2dc4467853d111e333a1ffc7410e7e1c6401784c1020621ec35581c5070a0e1c3c2831f06420b1c4c78b8914fa2a742c986fb0a1216e215ec2c306ea37541aa420f8f6a0cbc29c8a6713fd067600080cc8187000406180cd92760082061c001005e130408d871901861d0442180cd02061b0c49a870f04ee1dcc15e819d02be26140b88c0518ee09541c3898b0bde010c33e87b50b0214946508785199d0676017805b174615e4070852502ba1a4c2f74103878a3062066c0c310861d04000802f0982033403a8276819b046c6368c4d130a07940b88c0518ee094c12a86e7070e262c2f78467058e15fc33e8d7c8187030c38780010e321b0c58540c3926a09f2054c09d0b1a2dda041c24d041e0952025c24d02aa0762000c0011066130408d83ff01062c1c19e897514ae0e141c382c10186068c0d2804b02ba06ec63680cf01c2170c02d81cd0eea1de43cd845b08be1adc27983b7062d012e1ff80c3034a068c419811b0982020c5838975070e0e1457d8c77067a000449b815d0192032c054870d037631b42e180770f6a194c02540c39066046c2608083160e25d41c289d7067a0ffc000824d04aa119c05887390236057463680cb00ba312a041c3ff000220cc260811b1262020c066860d02ba261c4c28b9102e230141c283870206067406b850f049a095439f80c28a1f215434786fb0fc21fb42de40c38982046c419893712620ffc306815d130a30141c28467070e020c0668103033a05c406b87ab13122fc44c38b91000225c412a87210a1e17043f087ed018616ec2de80770ac21be610b81da8b831efc5c4879b14f22a7440985930df616f2287c80b0f9a1e2c36186130b8216fa0cec833023613040ae8985180a0e1c3d5838518ee05c44c38b91000224dc0ce850f0e7e1ce431c868f049a119c10089b913761efc53d880b0f16164c2dd468f8f56068c0d28b830b8619fe3e78b888c731f843f685bb0b7a193c5148abb0e05143e3d5825304aa119c0d181a50b3618e44b085c30c7e1b4c36e877714c21f4c0e1c50b0b71067600084c102361d0455682530fda119c31c4103926e24c408d860d02ba261463b870b0386143c081819d157a34fa287c931038624dc38580831066046c26083ff0c1a05744c28c05070e1eac59b8171019a000449c8521120e2ad4468803717062c6428787411a7d143e0a68255122a0f540d388aa8387020c419811b098224dc49883ff0c1a05744c28c05070e1eac1c2898917e205c406680010642070c06b850f029a09541ea8493034621d450285c28a1f1c2c3d587210e7e1d04287860f00ee1f3456c87731712166434b8b8302f601040ed41c3926e070a31cc7ab04a609542cd81a3034e069431f85c30f9e3762306c9370196070e49c827c819b24c441984c1023618341c28a1512d6057406780cd038518361ff811b0162130449b8931015228ac4e982530e8209340d28d3f01520cb405a8005010624c449b88330982046c0f2815d0e421d044c38985172230141c387ab01861f343e985f1953e1a9a061c6c30c262b4c3718b710b7214f427e8570810724dc49883ff000220cc260811b010621dc49c87ff1026202c061815d130e26145bd8171180a0e141c3863903ca02c45d287210e7e1ce43a0824d0be2104c3098ad304fa1834328c17b02f2255231cc4c1070a1e6c233845f04fa093411580d70df621522f8c0771066046c260815d130a30141c38385131232540b8898716f6202c3ff8937000a0794058873f0e7209342f886a30396166432e87b504fa15a42d882268c1b1b8c113870e8be326742b58a9f14c614ea041c93712620ffc41984c10236020c03b887718da31344c287e102e2301463b8d3f000220cc260811b0e82362455681e504a61b9c6f14083926e24c438583ff000220cc260811b0d86187c3b987210a1e21dc49c827d01062dbc4c28171180a31dc4b880d704a60e1455681a303da1f846a9450f8e16187c36187730e9237b4287856f0a2e0e5c29f86f08bab1e343d58a9f15d61f5a1ffc939126e0a0a15ec6450ebd083e39c820081af07c439c82528027101c20981d8800324dc41984c10236004c4c38985131225ac5bd8b9102e230145f88b05070a0e1c10787210e7e1ce43a082bd049a104c2ea8877127224c413e80d70f56000c00083ff0e16))) (q (ReplayFast.packedGroup 6 0x7b437d8b590c9a089a2cdc73f04a609540f686750cfa2572102c0d7000a214439f8d3483ef0a6c035806100f20004017811b02be262464a8bf1130a30140b884c103ee1cfc39c87d7040a26f43a48a9d15a2068c3518701053f05ec0ed42058fae07dc39c873f0e420004035806100f2067414d8619005e046c0af8989192a110c4c28c0502e2261c5c884c10b3631341c382c5058e2eb414f87e10fda16dc2dd86e301b61dcc10286970acd0a7e4ff8b89065e1b7c3e8829f08ce15b418281d104991f5e0fb87390e7e0a6c035806100f20004017811b02be262464a8443130a301426080050e92166c6268387174a0cb41638b890fa21d7c25e8a208ebf10dc14e83048b3724340fbc29b00d6018403c8001005e046c0af8989192a110c4c28171130e2e44260825304aa06940d181a70b3620e441f878b0dbe033c0fb875f14422e2421b829d13311e2e0d381a3192a01e406d85030ebe2e243e8829f17a2254236fcb8312c22e2453487d11a89166e260811b00d6018403c8001005e057c4c2817104aa069c0d181a504a60a6c4c48c95166e30144c38b91189a01b41c38467058e0ea42cd86d30dbe24543c5875f0b7a27fc5b3478b81b62e0c592459b84a60ea42338255034e068c3a48bad13fe0cbc3f085bb0196036c2cd43a988ce1b741d4429b80d6018403c8001005e046c0af898518ee30140b8898909821d0442189710dce262c2f78253189a01b425e857f0b02149c2338bad065e27ec4d08a2907b62a9c0da817f0536036c4a841af908601e4070815b17d62a2c4c3898513120cf42c1857f0b0214ac293852918d22e446028c77175a2a6c25e8dd501061f4440c8d29169a2a840c4c6e3110e23ec484408398ca127c3bd895103123202030c001019a0182036c11b03ca033c1c28c1f02b90186030806b010601dc13b406180d6020c030807700da0004260811b019606740ae8987130a2dec5c88171180a31dc06b878b04a609540f68b8313ce1fdc0d787d68fef210c2f783870a52104c16a47d7800200bc035819d010601dc3eb86ff115637b4448845718bd1f5e000819d00d6020c030806d0236032c0ae898502e2130403b898716f62e446098a5301ae1e2c12a87d703662d7445c47d781960004017806b023605744c38b7b045a26140b884c104a607b406b8b9100c201dc0368ae30cda061c2df85b90fbe23ba3c5c02f0e421cfc3a088ab035e08ac0f6866d12c216fc2dc8a7f0fed06be141848d0139020e000802f00d6130408d8083019606740af8987130a26245bd8171180a325406b81af07b20f5c0f785cd049a1cfc3a0878b05ee11f4141478b8c3207bc01781a30e9209042cc8a650f1630840e5822508fa040a3c5c501175a2e94152c8391c0d090637d817b044d06be08d84c101060004017806b02be26140b880d713123254602898717222dec0ce80cb0fae0a940d7878b0e7e090412681a3034a28843a4ca670e91090639f87210c322fc401784c103da09044288a21116a21b4280866d059e25cc1c3852f10722e22436c02f10da16fa45ac6e3042e38cc0ed478b84a609540f681a5034e214451041af8002020c0ce82a50fae046c260802f00d6057c4c2817101ae304c5298989192a30144c38b9116f6032c3c588b504a609540f68409036606bc2098851175a0e1c1bf89ff107220fc1978b89103216fc10d88b989e60a0a45ac02f192a1e2c26080d70e421cfc45588b50482104c115822706fe06c42df85b9069e02d41d448b5805e32543c584c101ae09340f688b50b7a16fc27f866d0b320b3c53d83871072164a45ac02f03da21444ff886d0cda06c4167822d06fe0d3c1c8486d805e16e43ef886c9157186437186c70ee521b630c802f0afa164c2d58a7910da0b3c1c389731046305a436caa71b9608b44a883530139214653e8a9d0df613fc2df85b90fef1f7c2c9478b8982035c5108c810da229f44d289e513fa1e2c39f8a9d0df613fc2df85b90fbe164c00281ed13d11e2e26080d704a609540f6878b070e0e4441c883f0b261dec3f5c501103216ea3c5c04105aa06d433a899c854b046c2608083000201ac0af898502e2035c6028741108625c41298387054a104c3c547d782361304041800100d6057c4c2817101ae0f543eb8741108625c43c582a504a51f5e2608001033a046c0af8c1314a602743eb8787078a11423ebc001033a0f543c5861908a20f1449a84571ad2317a3c5c06b0236057c4c28c77180a05c42608741108625c42f78387008614a416a85271b05114630c8c1881070004017806b0982046c0af8987130a26246098b9102e230145f88c9514a611440ce8619020624a413b80e10f0e1e2c390873f0e721f5c0418a21085e06940ef89350d2e1c3c3b94083937a299c54e84ff0d46159c61080050086020a3ebc90d096d1e2e260825304aa068c0d281a70ebe279c510831d096e0dfc41f82d48f0f10d424384f28ebf299c0fc8749953a1a8c5ac41f983f21b4c36e8b830a0616e2380c24d08ce020a349c7ab0f6a15a2347c4670dba1fb427b820088a30004017806b0236057c4c28c77180a05c42608741108625c44c585ef04a631341c385830afe14ac29484670826249a152c02f019605644c28c770bde149c29581ed175a14a44c58581131232544c381a5175e1a3c2b686a318b6) (q (ReplayFast.packedGroup 6 0x301463b82550dce0e1c4cc85ef1baa0b1c33e8b390fa61f3c6504531825a1cc407486f7097612bc05f8813106a1a6463b85ed0bde23ec33985310ed231bc23748fb8c86320414a8b390f9e1f245b6469994062bec23787c914dd02f6096873101d21bdc12a89cf13a605c45bd8c6918262a4458089c3149a2b2411689990ed2024c409883514de0d741798386812703a461b812d0e621bdc010893b09e61f5c4a98941085610e405e8dd70d32004447d88bd0a2e223c29180928ceb04b439880e90dee08fc04183871086210441a802103660a6440c835d141231a45fc8a4f12821da42798675017906ce32e877b0b3206cc33a8c810ed22fec3eb408381d21bdc5078a15180a2dec6348bf9149a08b43b486750396190c54e899b01062f9405f881306b92686372857f0b7909d6190899904ea0dfa4ccc581107617b24bec4ff0f59173e34c85ce92bb1b6436e81fc92af12a42798407070d254e21684a909e525463e5877a924f08b41158203031626e40c38a28923b0a4c1a58c590f4123ee21588cf0d92074c6778c40864b29641928c3491ef07bc4aa48e799f20c8456c86d0862b01dc67789530ad5015e2a7804f00ae0c5241ec8e7107923be5fb84f291cf20e43fb8ba691c31f4c6d048d992161eb245dc8350a4e1ca42f748b5852a22d241cc839107921b61618431181e12fa41cc83910da168c464486d91be132c119886d17cd22e616281a3060227cc4d881da916b10dc6b68c0d060922ae4b48b2290db1a0c045483f91be132c56f483d918e20e64588cb6906f114c46747f7928600ba3c5c753082106d601081b48e131b3c36e82268d6b30ac2c7865c80bb045402e81588d1f0d641ad83ef054d166e11584c197360d7225bc331093b28043bd44778012003408342a58756244a14dc937004108f646782e5119907de35a8db2835f208c1cc41838e12191a066cbdb0dc61dcc0488dec80bf038408e805f02ba261c5c881f680bf033408e80e100c2060c0da807902b6261c5c8805f035e206c68c81e58dfe09f20d7c0e10306018406681b5023a01e40ad833d130e31a45c88189130a31dc0d78b8900be0ecc3a081e5052e2e0c2c18d9713150796070811d00f2056c19e898718d22e440c483b31b2e1efc4fd865d14822e24070811d00f2056c4c28c77130e31a44c4849f1316160c1988b8306aa06741f88185093906be3a088370b02262a0c4c7d10a020a6440c8aa10b7e06241ae4183819a0474070815d130e2e440c1811d01c205744c2817112f2261c63480cd09661d0403081af0eee0a6440c875d06ba0794243848d066227ec13b81a507b506be08e80e102ba26140b8897918ee261c5c8874100be06bc411898b0bde160433e8ca083ef03343a0811d01c2018441e8059036a12cc0d7815d126a154c4c286c3177e223c59b88a3047a245202cc07900b106d61d981f680bf033408e80e100c2017c0ad8985036a038408e805f02b6261463b81710e8206bc4bc8823184906d61d981b503ef1c6460c41b5876631dc3a0852b1b3906be06687dd030704743a084b301c205744c2817104a625c46098a5313122fc403c818309e6121c2468277034a068c0d383db144232044dc81f90402190c2c184ff0d46081c2dc419d852e140c4a84183886610b421c801904ed020e3eb84f3085a2882036c85900d7186443d406182360004035806100f2057c0ce8985180a06d40418619030601b431484bc8307186431484b680db0004035806100f206740418619023613040da806d063e18a4626406d800201ac0308079033a020c30c806d005e046c26081b501c2057c4c48c9517e226146028171130e2e445bd81830e421cfc39c81af0fd60a6c2dc86e305061dcc34b827d1ada081451041af83061ce439f8721000201ac0308079033a020c30c806d005e046c26081b501c2057c4c48c950886261460289870afa06bc14d81f70f9621ec4118c4d064222ec2c941f783ee23da14dc50309fe319454e82a483ef15a42b685250c02208c141838718ca075c1778964835f00bc3c287d10a02071460b8568830700040ce80830c3218a4260811b00d6018403c8001005e057c4c2817104aa094c04181b501c2262464a8c05130e2e445bd8c4d070e0c8416282c71baa060c3f58c6517121e2c10281f683072e445bd86dd0d1e164c1028a7914422e24553850103062592041c001005e046c260806b00c206d43a081ae80db0004017811b098201ac0308079033a06d4070815f1312110c4c28c77180a261c63483cb08a21d0442186e7131617bc54d806d097a37542bf85810a4e14a45d680830fa2206447b84f11a5107de0ce8276836b0a6c035806100f20004017811b02be304c5298989192a26146028171130e2e445bd819d098207dc13b80cb01ae08144ff8477036a001456882c50e020e441eb845f08ce0bda23bc2770c32130439f82550b9a06cc51084770fae2f720dac4c1005e09dc10289ff01ae18642cd8701036a07bc510847705061f5e21984f288ef122414141b5849a06d4643899f08ee001a380c3d905860e422cdc4c1040a035c00181ed04a60934390859b0e02289c6438a63097a308441c883f0a022e22380c4ff0df62d642b685b914c61f2c3e88589153d166e34b877305061b8c115822709123262102c0d714ce08142cd8851153a) (ReplayFast.packedGroup 6 0x19c4b74c5989aa223c0fb88c69897127c39e8c438e6e2a72620c3c9186530961e08c328b1b2ddc2c683ba983722c43c54c17894212c43ac84d517be10f25f4c88f18862efa5b5c311063210945f4409788ae0eec2c8802f183221945af8bdf055e0c4404b8c1b0c661b1a4bec33306d1025e22b8097063113a60aa84e88217089c0bd822b07e22552084c1090016042a442c12312f9062654481888423121c10843e187c222122accbd310c906762498b6a80e701cc0ce436388a615621b0c36106c5304671a874e96df187c6a649f9878e27e23a6c6fb0e991aae41986aa89b3032c5b740bd8f1a02f21d4c9431b5904fe26c813e85671134159420f81620ea20cfc021041d00c6018819e981f14043e8856c97f716042dd4885910a32441ce4591850216441e08bfb08aa111c49d894111be371c481497d81a6160c2f685eb0b721cdc4be4c0d8b8a2f9a5fdc28104fe24ec5fbc9410e252f460fb88cc97570f045d54b9b895e04b412a4a2d845a08a4053820293f318c460c4925845a08ac0598bae920b202c482474d89fe1a8c0bd8a2c8427242451c8212808324944a180411126223c5f7841e8083250c0208cc31166240c46f8b490e9922b625d82c3115a287245fc3f70f4115265d08232808324940208893111e152420fc861087a180c65240419286349445f841f124a010441c46658cca10024cdc50109fe266a209ccf917362f6a020c0e90dee204c4678c8f0856168c22a845308b6237c03d87d313f222d44a7882309fe21dc57e8b0715fe2dec5c8888313ea32542de81df060615ac33e84130082096245fc41f124a20e445f8b678cb62422577c8df17cd22fe449888f117e218421e854992862fba20fc92515de224c447889110c2135421e8449176a2fbc6cf88dd11be139c3c18647083e2d9a210c861087a11245da88dd11be139c3c1864708421522577c92515de17e45fb88df17a22322315c62b0b6d2fde5f388c917a2250c2654bd19286168a577c715121124964a187590e4220e413f8279124a2bbc5e88bed969221844908bbe924b1d54323889108a60f0c464892509f52f4641c87550c8e224413c875904fe1c845778b49166224644814047824e011c1628d329747018c09381a3058a25ba530c493146f05e411641d581d22f6c50589d713ea17040428c81165a190c0ea88d703e216fc1138a810f0228dc0938258810b12ec21881a501090756530864303e2089c0bb81d703aa2e4e66a850a8b830a542e0425999021b4432187090b0e096250ec4bb086206941618a1c9673016c03f80a306892cc641f85a311952bbe692807b0fa6204c37b80e9116a1da44a78acb15aa2b3c2808b7b1722220c5808c3117b616f425f88770ad632043f287af0ef520e60178aef128620e22a4c5490d2920e6577883916622ce25bfcb5717dd2d9e2a487c496af224c41e4b39805e24dc41e8abd1126191c5f781698eaa05a2598cb0315dd2cae49b802e964b1d543b6883c96471a8c0bd81e096171d3c07f4af98d3a334a577cd3f050a2bae49f802e883f107c212843c95c725a42e1837e95a3068c0ef45f58f9a17d2564c7c3062506fe20d81be85c32b8446e88df0f060f8c2a482e0957b224441e45918b220a0253dc387070a0b1c6c94839805e20e4142893910c200bc49c8a7a8ae70c0c18282c707e6006c2b94abb995a1d0a55cc1f112a92aa649f870a9543292c4304839805e24f449b89431072223c43040498092013c5f64a7b805e24fc525c88f107929061d68312946b0dc45824a2b8f92341a50ac493144122ae0718493115528163e7875e93f32fbc51149e983463042260c29701c613046c049d584a226de10a81dc857707c415d49b18a7a18024cdca9d19e123ee0bc81dc915b270c1c046e999022cb234cc1f10dd208aa33ac8df088d17d63e38b888b23250c13f45319196246c48142bd9126232a13ac7ed063e16420d9c69d1539061e1ae8d0d0b7d061616182c7115902fe3ab85f4817b0be41f48d8c803b00741f987971b19024e1d788648107114c1c94019825a1cc407486f7003212ec25784b5017e204c41a869918ee17b42bf8531010608b44e38b7b150e2b2c2df864b0ed1020e326865517250066096873101d21bdc69881ef003202f412a89cf02e22dec564822d0c9a1da200cc6f701d21cc40968d3103e207bc00c80831ac61bdc0748187045a00644cd8731025a34c40f681ef030a0b146ea82c711f600840f881b310320d745048c6912d62fe452780930ed1061e00c8185058e266c47d80210dee03a4398812d1a6207c40f789c1138e31dc503899908de20640d94019830a0b14163899b11f61bdc0748731025a34c40f681ef0c7a006411689c1138e2dec63b8a071596266423782bd0ed220642f7869f194106164cd88fb00421bdc0748731025a34c40f881ef04ea19d400c822d1382271c5bd8c05140e293c1c387d710821b4423788190cb9006601087310dee061c3268655030a00643b4887f15aa2b3c021803912ea30c42b386e7117a18a24cdc8fb00421bdc0748731025a34c40f881ef0586254c13a8a4f149a29545bd817117f208b412a87690c9a19d247dc6f701d21cc40968d3103da07c40f78813106a23ec1618387141e28545bd8b9113aa08b42df82550caa020a47dc835102604b4074869902e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fa3bfc3a512250e5618b83950aed1df649b813e8d770edc27d88cd172a2fbc45782ab16d51aae49e813e884f04fc49e86a5027e1a5c28b8937192104fe34b813f0d56109c35d836312660afc15244278042248c49984268d771a946208075027e1aac60c8615005e008413180df0d2e05844c38c691722206c213cc8f099e13ea09fc6a5084e1dfc21389330d7500b609f833300591aee3be8785005e109c37a86a51882114c03a842b0d421a6c47180df0f1621944118857023e30dc4c38985131231a45c88c0518ee110c40d86bb100615d416382c516da32842f5457585fe15d41c146bb8b7e16f435d8b6d003e38423c5c02f0d4a310406f877d0f0a109c37a84530d421a6c1df889b05da12644c384c117221aea3bec02f084e00843528c4108a601d4266811f02be261c6348b9112662d7c1df80e11101109e35286970a32109c33545198882168c010802f0efa2efc44789091206237c43586450e36098a213c5a308b61a94620845300ea008401786a10d36133408f815f130e26145bd8c050f1621945af826310461bdc06f8519097a160c2bf842702151e2e3c588e38042098a355c6a5188200bc1df80e1078a349c4c28c05130e2dec1d980210d361a5c47186ab1266103c13186f70cd6047c54d8519097a160c2bf810b124e124c0c5466b8c2a19aa471c6a50d2e310401783bf01c20f146938987172231a401086590fc62206131881b8dee1a94350869b05da1264260835d05321aea3f1c8cd1162145c323478b877e00bc37b86a51882037c44d8987172232244c48443130a31dc1e280750766047c350869b0856168c22d827f0f16237c40d478b8e5e210c2f785ed0f52335c40c8b6c8d7726843f185be892b296c285427f994a0c1413f830286ef2a2c5f585810f59013602682ed005e0384247811f02ba261c4c28c1316f631a45c88c0514a620141ae848306ee1bfc116809712560fcc00d8957054e21041fd4377805e0ddc37a826486ef0134247802f01c20bb408f815d130e2e446098a5318d20d74241892b0b7e140c1bb84f31282125413582a7085e2d8a1bbc02f009a0bb4070811f02ba261c5c885bd0afe16fc27f85031256123c4c48bf118d20d74241835b192a261463b84b109520ddc00e86bb128209ac3a280770d721a7405e81e0812f1bfc116801d0b7d013608f802f0776238c24880df0dfe05744c3898518262dec5c88c7714a608b41158935183218cc04b8179009a10ac22686b709e6116c254878b11822d7c43282af0f42257427e818b0b0616e23c5cd9f07761e2c4408add08ea00aa026c02f07763064319889906220c6402680f70ee22332471c94104c922661dd8d98912f297c4ff43c987921f0649e82848793185c1e48c18884b039c06a8b8285d71a8434d8a9c81ef10943e082ea81db03b45a4889681db0ef430b8c19197e03dc5a48839077a185c27d88cf17de22641fe8ccf14321504076489781ee0ef430b8c19197e13ec467889717dd07ce04a8167855e0c6207bc3bd0c2e30641428279107213d422985a3089632fc5a4881101ee059c19c807f0af215ec2a081f282cf0db41b4816718cd03de30b88e3115e1e0c19d80f706d9238e43088c715be228433388e312ce15c2408caf71982237c4084cc195ee168c51c871a997f24dc1424cb7834e094265ac7c90f9e1dea659c38708c60e0a656cb87194a32b42188c80970f12d45c34cad860a0c0c14c829705863194655c4b51901329621b8d3a992715fc39b85ec84ff0a6452e426984d209fa141c283066103ae39e80ea98c7011416a4455816a0cba141ca01165909a60fb828304d2008449b8ca508aa324c63187551b85318e649828304d2008449b8c630eb5324e649828304d2008449b8b95194a11542078863087a288c45788dd0f0532961348283193324f401047f58fea1802649c45504d20a0c0108061127a1c4a648c5f91199260e190882907091bf608a810f17050ad619982b48a1b126426f82ed0fa6256c43b882d14b21efc52d89fb0a1a2f6c50b83308a1b1bfc37e87ad0a1a15a2057c0af13051466397811f186e14644c24c7b823e056a1f0c33307c113262648833106a237c3ac8a4698df31dc5404b818afe160c5c04a49931e2a9c1c189fb065d291e41188331445206e01789071023240c331871a85db206c408802e82030404176402d805e0db4016836887ff0ffc19844f789ee1e3a328cbdb045608b40f886508bf7047403b8c2d02b205ec2fd41af858206ba48ecded0987184c3b9403983ba078401c81b686930d241a585be88bb0c742518384881f223c467417d805e2f7c56e878510ae208c1e483bf00420f146378b7b18d22e4463d89851312304c6028bf108862b3c207826917be215c017802115ba208c6fb8075172231a408f80e10f0a321c644817d063a31341c1845d08ca0b1416383550ef60a5c4b08583016d05f603a878502fa0e0c5238437123905f616282c7058629745c4877b086e269452481b7098607640be8c649913201c2c085bc948f0e1c1c1891d0862291a48ec07501c20bfc447891c881f301408f80e110361bd42418cf7134216f42c0858314ba0e1c1348075081e098a643c7290d361da2207c499045635fc0c582030862103c4dc81df0d3628a263dc02f01c230da637c02f01c2261c61b40678a56) (ReplayFast.packedGroup 6 0x1bd449e85fd04c609b406f822d138e304c4998857186e2f7a00bc269086e0fb41f383eb07ae0f940f28c99011e331c13e828501be08b44e389c918262a1c599819f101e23f402e85bf0b7a24c446887e90db62f0c46d811d0b062ca40ac80171855067e1d5827d01be09a42fe819f16aa1014411892b0bf5023e64c828507ce07941f5811b0f8624f404747c3823609f406f822d138e304c3e148118ee2248a3e1c0df02b91eae1ae8d0902b9079637a81e488bb00bc0708161131232545f8898518ee30144c38b91023e117462d87c30a0620443d5857f0db217ac29585290ef6258442ec31f016d1eae63b8c05005e1eb42f5858310ba1ae434e867b03be10d421c842f0da2183461587ab12dd21763a28b6d170212c416983869023047c0708161130a31dc4c38b911912160419086cd0bd6313429384b10e891f0e40087c3100e2fea400c57f0d9a16e23e1c7ad0ace17ac2b4869d16da1eac3a284b1070d1e262f38beb0a5637a23c0c52b0ad11a965d388c6840f1a8c103469b992a110c3e58693060101ce07380728b172dec5c8822b0b721b74101451580e21e22283c85d10c62b7c46f8c4489c7047408f886309c5109e37188e481b701fc4a1807f1276036a049c5530125036e06d86a50d2e141c5df8397119a231c56e8893084e237c46e864707c61e0c2a1841904b5109e06d86970a0e231c4498bbf15ba109c03f8adf051e367a283c0db11621db406d88af116622c43528697119e141c46f88dd0f01141e06d8902884f036c352858b084e1a6c45e887b067e2b72213c0db0b161a9434b88df11ba05bc2138397177e231c32387831126150c1f184190836141c3e244278d2e036c2c586a511ba109c45788b10f06191c28a869b117a33d23c0c7830c8e0f8c28a88be8efb218c48b8bbe8ecf22bc460841c8de30cfc4318b9f176631f41f1439995be01441cc88af11660ba2355c89112051a8600482ad159237ba34dc94300fd1826062836e8b1724ec03f40db928201fa013c0db004d16165e98b528a9b10d42178c808a8f0364151898d02c1131641a8384892b286c52284c488e70ccc1c786b7062d0b665d982d8889720b4413865c884f01fc352813e883b237446f878302de231c20e86b708b222c413083f70c8e19843d043f590c22b821e4c2af0a990d5e35b816e8387197452c859914b61b540e1434d873a065c30487c31bcd0cee449888f1b3e107a19cc3f708b10bae5bd8c69172208ac6c0835d0b7e16f43cb850b0dba363a118c0950af5075629e853f0cb219ac20786f1177d073e0738d66827f24ec4a18658820320e401788610002217a05fc36d02020da203fc0d1084e01fc11885a3089604fc3528937127a2fbc46f883d11822f9c14480be81a3109c229807f00ea04fc11886a50d421a6c34b86ab01a106163f6858506b2302414b849481a3114c06f816112d62c144c484430b46112c21580d1126e2fbc46f8085181a24843908bed177e218c515811f17d62db43e7880b10ed03464118937010b168c46f85c50a6901fe09f893d084e168c3528697010a0ef4068862301fa0db419d833900fe151a068c231010a0ef409f893710210216213826d0792168c225877d17de237c3ad8473010a109c225826d07921df45f785a311be1d6c41184530e6208c422d812d0032124c0688c9305d628840d282c309762d82068c3c904da1cc43b38085046203a409681cf084e114c00c849301a2112c3be8bef0b46237c3ad882308b61a94350869b151a2a4c5bd8b9113ae25d40ea85bd0f02061435f834c839f32246378998810b03443b38427089609b41e4877d17de168c46f875b1046114c09f87310462116c21586a50d421a6c525883d10c6221c09680850642073c5468a9318ee31a44ba8afb07060b14161835705e621da1abc35711560d620e7c3210ef20f24136812d084e114c39882310b46116c21586a50d421a6c2f785ed0b160bac5138b1914c6229c29c88ad058a28841c18179052a124c1fa8a0e810b04b40e787c90f9e32d454f8b8916222a7445381f1010a2a4c2f78ca1008a068c1278b6113a612ec4f88063111102164e589d7010a1e0464084930451073e0e7887681a31d9c213844b04da0f243be8bef0b46237c3ad8453027e1cc4118845b08561a9434b88751026200448389031496188c04588871182218c5f3868b0af215c402d84fd04fe03444f5475b944631543ad43c9827e1a9407683c9126e0102435c8b117cd08c611882628f3324f401146ad91be2e84435875717cd08c63be842708962fbc22085a308a604fc35286a10d361a5c13c80750d56237c3cc88231852057c44089851312218c4308c0518ee110c39885ed0bde21ac356847904622392356c45b06361ab41c184bb058e0b1429c8a63144e286c2c58a05153d21ae460886a9103223c5df886b916215223ccc5a311be112c5f7853518aa23042a4453599622cc20e7c12d160e2bec4eb89f518ee17b42e681cf06a1034609688350d421a6c0b88c0518ee17343c085ef0bda03441a881a5039e0d344e489f286a3093c67d81ed18a1073e0e881cf04fd0d3634d87090ca20bac50a40d1825a20d406880e306a229bc57e8b7b0f32038c068812d0a6a263c0f88383069a08a21a8c80d06a2263c1c1481b89ae1d64301478b905a209c5c4467f8f92)) (q (ReplayFast.packedGroup 6 0xbc4a182648a1b2d5c6cf8832897309ac017894301110d0655e8a4b107a139470988631c2a288a071cb831baa038c1ae40ad815617b4052c0ad014a0d6a055c0ab016a0d6a106c02f127e02220cec443192a3274180801f0ad10226044826900f600bc3e98341041a20e425c850d04f214ec41e8887033a0a14134812d106a01ec3e9807f0e6221b444e87510a52194c4ad8877101a197436885c78b9a171c5c34653960e2c144fa897517f232b463c87688a7732fc017450d841a09b2263c5a311822bba25cc20d107200bc044826900f61f4c07e83bd0a42286403f829304da24dc3988b7f15ee13ec371842b1bc21da2106c341011200bc106870b04c2241c138800116f2237c35785a3188d08360178341011209a403d87d300fe083400081bb16fe26144c48c1312d631dc64a8acf160a15b42b58833106a1cc4537898b0ed21e443ef864f0d9e1eb2106c341011200bc44c893709ae2d5c5bc88b10eae08345f387ef06e61ef446f85a307c606f4214434181120d0441c83b109720a12200c4c7198e168c4498400897300bc0118937172a292c4318ca711be1d6a1a0c089005e008c134807b0fa614340658161130a26244b5817117e2110c64a8b050a761c2c05f8ca51a7e04744ad87fd10621d041a0887700b231742b687910cba1b441a8c1ef0972094a1a0c6a3005e1f4c03d80cb02c225ac582895b1312325435c811d0886261463b8171130e2dec556865306a20d040e587088ffb2e5441e863f977617ce46f84e0817f24241d28261017e331c5a5453b805e022401182690512143613e808905c71c5c0178023113224dc5ca8abd14962d5c431875b11ba237c32384d511ca1e0c2d18bb505c617ca044cb03050a2c0c017808904d21f4c28682ed04e206ec4b58b050a7621da286cb03005e0224134807b0fa625bc0dd8987131225ac5bd8443192a2c144b3853b10ee23cc47887fd101209f40658d2f045608b40f6857306be075c5ae852f0ad502265818285160625bc134807b005e02241768931172a09f406584991802261c4c4896b16f631a464a8b0506b60d7446982970a1a27e2044c96f005e2c0c134807b0fa609f40658c01130e2624609896b16f62fc42218c95160a27ac25f8d6d0ada15ac4988b9513f20f7c35c8a0510ee21e431f864f0caa022411348798bb6178c41380cb0fa623b426f8a9d0b321eb44f38a650f2e21e2476c8f511da340c54e81f1152d281647988f1124127e65d3898c93d709a44b78b0304fa032c0178c0112d62c144c48443130e2dec1d2807b0fa61a743518931172a26c443b88231b9227aa4f8c94d194d27ae18184fb058225342d149b191e623c426f8921045a121454e82c902f228824c6c60f0e9e219c2e4877292df2c0c1384967858633b2450c02f0e1624c404143fd87fa1e74450495d950623f2164c43105920c0a490c22b045a137c6b74825904a20ac32e454f915e22c42a7491381be30023aac0db01d21bdc246876915962b545bd8883142e2f6c1a246ab8eaa191c0fb88910d56246446346ab8eaa1aac32348ef97be288c45fc8df1173111c0b740a7845a08a405384650db2062a455c3b7193d226e0bc83e903c11e664a187989133250c49b893d11132dfc419cb251496107a3a1c3f30036301a32bccfd0caa308a2bdc2c500c60c0a0abc0750196055a0a4c253049a069c3a14085906620d44118269079a01043a7828500ea032c08d8157130e2e44042853b101e1bfc2de85bf0afa13f432b86130d86181c3008541029237942bd4657879a20d402082850196021413480750236055c4c38b7b13122fc464a853b0dfe12145c8880f0b7e16f44c2882f10521f4c49585030ef633c432b85550f2b35b425f8c808caf2e8c2b589610d3a161c3a440538c0e18042928053174637ac0a4453b906620d43a788230c1e2e9c3b985c909ea172a097c60f15a6175c09789b081ff183c07f40859066010404288b109932dc457a4085906620d43a78823087a2fbc5d388931661010649e84c9106620d404284a1008220d426488390dee09a403f83cd105e20a407687d300f614ec3b48b5b10e21c9c4cd894f0c5615b407280d314ea30c465c859313ea1d3432b8a7906be1e5445c8aa68a7701ec3e9882f105220d456a8acf13ae27d46188515181e15ac1af8cf1000a04845338d390a75021641a84c91066208c0208889077a20fc27d88c30109222602085a3077a13ea332c8df194d13261348289079b09b444082b7906620d43ac84d70992208c21e833b083e05a42d188b30c8e0f8c27d83cd17620adc3324881927a09c2242c48510bf07bc115476d8856217c570876d0325130e5b884c290bf237c11e47e9849a0944094873d175d1f0e5bd8c69044a0d740bb82a68db71f4c21c88ef10ed0fe6142874f0c361dcc1378b710e0e22c446388cd07f2223c2104615891205e421a81dd17e613ca1f6c73d0bd90d96510818b060e160c51241e588ce02c40c541d58c2a07542bc40f786ca0c62047c6d90c8502061dd8899011e2334188808101ed023e1dd88990631005e00b8941011e24fc00b408f802e10d40478276833f0bb407087aa811f005c21989f9011e0fa41f383eb01be030c4e38c13140e067c176835c833f10cc4fc84d90139023e00b843504d6250400bc3e707d609a421b801704e2) (q (ReplayFast.packedGroup 6 0x2a442f78525167215e213ac08901422c0c11c423b820a09a4581820d051204140508b7f107a2af40448e13098e08e65a487e2841b2c0c38b810501422d5c5258abd01122de435888e5120e11042e941058142022408286230fee1b0c5758abd041904160828239050e0284017894301121b0c30f870d0ee61d2c323893f157908e601780a101121b2449f8abd1286187c106c70b1a9506f6429840708122d82082c02f12860284044802f0c3e1b0c55480f481f306f41f140d9812a2f12050c0a11656168414240a1809e00bc03085a1014101565c1867e809f022406c81050c3e1b0c2838269047201545ca87fd131a013c2eb86370b9222c40418bc910c623a446684750a2215bc27c8cff0a8a379411d8336809f0414283808900aa1b0c5ca898d047209f4134861f15a61d2c5b78647009e083413a80f91c162e6213ac10501120154282420d972a114c1d583a119ea218c158404f820a0154044861f16de147c55a8055020a022430f8ad30e96191c3618b99009e33a205fc4530d75015608280890a0e09f406c8239019609a4361861f005e183c3858ad30e4202fc02a807504ea37b408e88311516149410680f91c1615e2106c50704d208e430780bf00aa01d406c8105011209f4017861f0e162b4c13a8ded01961c841064275820a1c2c0dc40bf820a1c2c28383a5017e174211cc507020a0a1202ac1050a0e0224361861f08a60eac45088cd15ae0154569420d823a20c43348bea827327ec1984105805e1fdc08283b1127a24dc5ca8a4b107a13ec6538863118220fa082c7f704d2036414487f7005e24f417140ff8cde191a06cc20d01b209c207ac7530ee50366017893f12720d02045cc810ef614bc3da80fe811314ec06c82390116022403082848113041406c853b01122af45ab8b7f0271036629d810516560224229888916fe03641e184fa81b3022c3988239005e20d4096853b04d201fc07a808900ee31b44c389851312304c4b58c6902e2301463b8bf1192a2b3c5828c5d170e262c2f787690a5214ac36782e510ea09d4190858f0706170c16a80d913c60d641ad83ef143509d601787cd0d9e03d411c853b04d217d456c87ad14fa1b44103827507ce36aa172c56d0c9e0b9211cc53b04720a1429d808908a62cac1c942398116193408e80890a7618fc082827d04d200bc0658c01130a2cdc63b81710e160eac3fe88310e8208e42948c9f04d21284663825504a60f9444981ef046611a446889148c9b18fc0828d3e8c7f14ec134808b0512041438b853b01120eac2e8cc9f04c2331a290cb830f15041629d810516060a12082c0f505da14ec134808b005e01dc290811b18da261c4c2896b16f631a463b8b050c7e29bc41a87cd0f8e03ac2e880cb093235dc082463f9606194c290c60f0a76022404140fd8d46156c54e85eb0fda17d207ac53b011200bc1db80f501fa18fc2908b69126e30ea31fc0f5005e14ec3e0460f926200ba07ac53b011200bc045826900ee18fc63680f5130a301408d8001076e327c2508bef098a0aac2cac31b06d103d6326802f011618fc000874f0c1e14ec134807718da2614602811b01120edc2298c9f0942132c5f782ab14320da455a80f506360d0c1bf85950582012418746538a760224229860f005e022c00085cb1615193644c802e8c7f14ec04486708c4f2e5464f4609851209a22e8c53b160609f229dc08915d616845ab87f70a75141e57585070b4324e4017429f853e385a29dcc4f0ff1141e55e8a4b107a2d5c5d986471162141a0f4c69703d1022e045826d01161fdc1374373915e1ef421e419b80ca34b2045c08b033609c2177c5270ac9066e0458089005e24fc49c8abd16ae367c09ccc4f15d1037603b826a811700bc10687f704d201dc03f81390116022449e88990336047c41a80dd02be261c4c28989182625ac5bd8c6918ee32545678b051afe22ec485859905ca21d456c832106b50b9643b856b12b620343d6420d8f3200ba09cc53b04c5022e1068271041a02240178453127a24dc55e883d16ae292c26b8e130272022c47f886a8273241c46e88df1c421e0c323835707c60b943de8138833709a41db8c9f1952133c5a382610e22066a106c53b09221fdc3858089005e09844838939189d063e414882f0ef504e6344842881ff25a41c14089805e02243e9837301fe20e449f893912862af441e8b570e16189c140818d097210e403d812d095e20d409c82c7031e1b6c2798a4d14a2301422184c501de1f841a5879315b620820c7c839091a03f4483851f0ba2237450986090b4103fe1b9802f01121f4c03c820d1272250c41e8b57097231b408d8987130a2624609896b02e2301463b8443192a294c58280ff10ee1434257895309e61f5c62683870872063c3f082c705de0b1431f80eb0d8209dc06589a715621dec3c8856d12ca1934354463f95421db2286c4ed09e20c1418183ef189a1e4c3f0845f14b903fe017820d011224e44a1883d16ae12e43858835164a03fa25ccbb30c7d0f4623086d312a90dce044802f06e6250c1374373805e022425c84390ca601ec49f89390a1a0d0408f815f1826294c1e888350fa6262422180ef05261abc27989430ea62d5c55e8ba70c8e22c45e38c1b11ba237c1b987bb119a0f8c20d8ba88d5f13b4246836906363132329c0890a77) (ReplayFast.packedGroup 6 0x84450d86d112d226144f18597180a2e12263c04d0476131c4a08445805e12c42508c1709aa18cc43d8add176e111435b84f78d5a2392263c25f005e013403b89411276055c6778c1314a613cc21584d5176e33644648add0eae0cec319887a88d300bc36889dd06ba0d6c19084690ada145428082a688d300bc3c680bd0c1a140c3d4856682af0eec5b28b5e809b08ec026826509ee13b4019c26b005e12c43a984a30952128406f80771802261c4c2898916f631dc5f88c95127e13bc591846910e2202c40987ff10ea131c3688c810cba141419d841f1206055c6278033168d14160178077023e1ae429486430afe17aa263c3e502f2313c28d822c88d300bc06f8c0112d62c144c48c95130e2e4403b875308d2320451081b30f9a1f1c43984c709f3047c06e4469805e01dc06f8c0113122fc4591896b160a261463b898716f61d4c1f28179189e11a4112822d03c20764382887703d61b4c37186970d3a0684645855b04ba1d1407a81170bde17da27bc02f04ca037c026823b06821244244847d04d601dc6008987130a262449c84f11722301463b8bf1192a1d4c591837710e2202c43a83e787ce131e19d89031212313c5b8844d0d0d0f9e0178077023e1ae41c38c5b0d7a1d140ef857f100215542f54377805e037c1a0848908fa24e43a98c0113122fc42788077092212341bb833b07ce11345a381751b5e07821f3c7530676313c4814377805e037c600896b160a26245f88985180a261c5c88077106a047c53783870f9a1f1c06e8c8100260b3c1108d18868309ac01780df12721d4c49f8c011826294c279842b06ee21c440588130ffe21d41f3802f01be30046098a5309e6262464a898518ee30144c38b7b00ee24e408f84c50d7211d4233822b04821bac1a04475885e10d42a686d10ef627f429484550bd50dde01780df1802304c52984f3085e10d421589390ea624fc1bb83e786760f9a234c753189e367c523445d885e10d42a68a21036700bc43b818f120a140437586fb036615b21bbc02f01be30044b58b05131232544c28c77180a261c5c88b7b00ee20d408f84c514de0e1c3e687c701ba258c64082d508b6119c2958357045609042f586970b4a30e206ec02f130a31dc4c38b910ef616044cc85bb0b7a17ac33b8868809b08ec02680dd0c3209ac1328377096238321bbc09d0546304c529848d09e610ac5d386190a1d0376017804d0476099406f8c37130e26245bd8bf101ba128425884a909460ddc246845d08560ffc22b445d974e23342078add07410ffe017807701be2c8c4a28b3d1686286c0bc8225045a078436981b286ef0eec0a88c4f1b8e1fc411940dd84760994026837704d600bc06f8c371826294c24684f3085610bc1f38887111e224c448874d1a0a037456e8d9f087a0e864588b711c4103760178c371826294c3c38077131232544c28c05130e2e444218a9b01ba11741d08a2087cf2e9c46743a18d3a1fac2bf8a9c86ef00bc11d826501be30dc4c28c05023e0eec432882310390376017811f10862a6c1c2838714361b4419089e3133a197416a850113250136017823b009a027413280e105da123c37f8d0b01ba33bc4c38b7b18d22e4411588050b7a1b7427b43418e8a0dda194c385070e0ca435342dd805e140427f8b1e847708ec16e888100450b76017827105ba17f2171c4e50ea6218c19b423b84760ebc49f82e285bb21643198c60847708ec16e82e39272250c272875305ca0cdc1718862866f2e9c42642e5805e1d4c272844d0d6e313c5de8bc91786230c5b8863501e90b8e5d3840e85bb08ec432855307523184447876f121108ee49f823a85b702ac198423b84762192151c02f00ee33ba11dc93510ad08360ac802f130e26245c88bf1169a312468c4157855e1e820a3c51d005d0516031806f170504be0bc8224820b0d6c1ae82a3096d04060f680cb10aa25ca065c1ef03da0ffa050c47d0912286a044cc9b0bd9011616d82dd0aa100ee532865d0a721f8401d804502be307c1c1404f828e01840a2402f811200bc02780a1020a09a4106861f04e209f4142811b019608ec0428157130e26144b58c69180a2c14080812f05c62e1c176849914de170440288d30f92297435f846e825f0224106861f014204bc171c70b16f20ac63a58ad2825f083408280890c3e0a14080802f009e09a413e8271023608ec0ab898518ee261c5bd8075010a032c361812f0fb20ac42928ba30bd62a2c36a87ed0b1e1c8439e8c4d0ee62ebc12386e3044d0ac6044820d0d86187c0508571155614443c188af0a2504be017820d020a0284044828504fa013c134827104760214080811b02ae2614602898716f6304c065812f0f9e1f2433f8cb50cba280458b82750e7a1bb44538485111a287424b8c8084eb046c0ab898917e22614602817100ea032c5458beb0b9a11541c182c514ba32843398d6c825f046c0ab896b160a2624221898716f6261403a80cb12ce21dc47988f1101234bc116817b0ae626c45ae853317450406082820d04e20224361861f01421d3c3b9812f0bae040429e8df884770284044820d0c3e1b0c0828453119a172c4578ad316de3042106c23b1072013c04480a1020a2c0c41e826d025a1cc4134820d005e20d4311807f04ea10ac2d188c508b6237c158851b0ed10ac656a8acf1106)))) (q (q (ReplayFast.packedGroup 6 0xa613e86c30c2600a23cec0e101922f4c2ac8cbd1b72188c2a9879d169d1fe65d8841e8c5f114c4558c970c5d1fd606f827c88e31b0c3a786130ee6060c29e88b115c21fd423847dd8d861f745f48adc8d931b2445f477d90c61df419f47eb889e29ca317c5170bf317e446444c591622f243be843c84eb01d40b0898518ee20d408f8711180a261c5bd82750e7a2a7412081ef048e07b419784c4899f093c12a821b08ca07b4198835a898716943768bdb0a8a15bc33f8cb50f2a160c3258a5f096e1fe4285439d8d861d3c30984c30a7a22c45df886107ea237406042138a2e148a0dcc7eb04e1024e207809282a305442678c9e80a3114c64f8cc71126084a027c1b9123900a61d287ff04d21dfc22085a309ea0ccc014862f06da0da423b8e0b194500a619983a5129a0e74028804f05d214fc01447ff88a60a923fec7eb04c50e56247835c80d32e7403483948ebb1d3c0b481830ee51c7e38c8d468a730ebc5aa43fd8e3e261a1f6ca390c9d050e115875d045901a633383fc80bb000c3fe850a809f050c027800e800f1de4413811d0b0215145448a81067a272c63b805d02b21c443fb83ed00d214e45318007144e1ff60f682408ff3007c1ac46618cc2193a3fbc8270b0217aa3f8c6f5059a18da3f5c061036903ce1768c6902720d7435381cf0f2e03ca09cc2ed18d22e44353835b0b1e0f6c055858102711f6632285228f8304743a084b302e231dc4bc82530bd206942bf858318051ef60138a208f6b1b7c2a2858304011e4e1df8b5316ee037c61b47918e3224a23aec17910fd1d6e15482fe8eab0eec56e884f055e37ba089c113023230aa16bc9e705ad1d4606d807503c11d3606d81de8e930d542dc83308e8f16f42db8b888e8b15cc0f04735863e1a3a38fcb910add03762db85448077037c61b898518ee047c244847d0da2320432e80dd0b021b2c2f5867700751c6e2d282990f1621da239c4fd0add117e38c8c60871f12d422f851a80570e8c1c7802a833f0e8c1c6836882a715642a984730055026e04d8152805f067c0174017802e00ba38bc755005d030e061802e804f009c0174425884a00ba04bc097005d0d961b2802e8b17162c01742eb85d600ba0e1c1c3005d01ce039802e830b06140174711992600ba28ac515005d1c36489802e839f073c017462b8c5600ba1a4c349005d1c2e607802e8dff241401746fb933600ba37bc74d005d1bd65c0802e8ddf312c017425984b200ba376cc89005d11de23b802e8213042401746eb910a00ba2fdc5fb005d1b963ae802e83f307e401746df934200ba120c241005d1b6e3a4802e8da71fac01746cf8dbe00ba365c999005d0816102802e8d7f21440174189831200ba0c3c187005d006600c802e862b0c54017405f80be00ba11bc237005d08d611a802e8d772d6401746b1925600ba17bc2f7005d18e631c802e8d5f205401746ad99e600ba354ca71005d1a9e67b802e8cfb33bc017467399b600ba32dc65b005d0236046802e8ce3332c017466d9a4200ba334cccf005d197e68c802e8ca7253c017459f8b3e00ba083c107005d054e0a9802e8c7718ec01746358c6a00ba319c633005d193e38f802e8c9b2d34017463f8cda00ba31bcb6d005d127e24f802e8c47287c017461f98b600ba307cc2d005d16a62d4802e8b6b16d401740df81be00ba070c0e1005d16c62d8802e8b5b16b401745b38b6600ba2fbc6fb005d13fe27f802e8baf1bbc01745ab8b5600ba2d3c5a7005d16be2d7802e8aff15fc01745d38dd600ba2e8c6e5005d035606a802e81a7034c01745878b0e00ba2c1c583005d033e067802e8a03140401745898b1200ba2c0c581005d039e073802e81cb039401745038a0600ba284c509005d03a6074802e8b971bd401745c98dee00ba2dfc819005d16f6405802e8b77200c01745b9900e00ba2dbc7ff005d1696409802e8b4316dc017459d8b7200ba2c7c5bb005d15be2df802e8aa31bfc01740c1818200ba2a2c5bd005d14ee5d6802e8a47148c017452f8b3a00ba213c80f005d0f1638d802e86c300bc08483bb10ca00bc08483bb0aa600ac19a838f02a60d82159c02f0afe1cd45f5415b805e056c4c2898918ee325466485e8816f00bc5278a4d172202dc63b87eb064e1eb42f5423b8a4e1cec54540d1805e08ec0268269084e034413180df0dee0f1449e89371802114c26b8987130a304c4b58b9118ee2b3c58287690e4222ac40985bd0b7e1b5427f851f10ee1f1c297841f0e8e2edc207866f1166196c36589070cbe237c15983e28a5f00bc08f88bb16990fee1ae835b11360a9c19083fa8a3f00bc439899b0cee0c521e2c02f009a109c13183c50bfa114c60c863317be0714499888f16ce103a28ec2a713b626e2213c271009b01344a184268a37047c262451380ee036c0f04427809a109c288c94112760a4455b44c7805e0eec60c88650c662f7a213c02f009a08ec2638941127613c40ab80e1090e097c03b80db04220a8c2018987130a26246098b9117e2325456781e103be06b40d484270ed2143c2818cfd0cae26444cb86d50db209ec2cb831f12ed143e01785bf0ada159c40388190f521832108c02f00ee11ec2438211186a286c4c48991133e2fc464a80db03c2077c2878cfd036e010c2b3450f83c2077c67e867d0acd141e017847b090e) (q (ReplayFast.packedGroup 6 0x2f5c186409f977e0e5c5cb86688053004c49a80070e321b0c014870716e200943488903111e19a2012c013126a2dc43838025091a037c00387190d862efc4668669085614f443d8553186e12c45fa4029802624d4483402581be001c00987190d86163438f80611086047c61b84b1183221ec1358987130a0eec6c88d1b16f6301463b84390dce00941598c4d116e320c292848908fa17bc2f581e50e76090412c40138372001e00980070052027c4a1826900fe02fc0708b490296241c3718ba111622efc29a83f510c630dc6098acf0ed21c8439884d717cd02fe01480070026027c4a1826900fe18bc03a8b4902960cfc05f86e3174222c41fa84e302be304c5678dd2817f2d2400380290026027c4a1814b120d027e38786c3176200ec46f88dd0f0608f44578397118e191c449854307c6106c5e6403b8e1e241a009c09f01be02fc003802912860e7461b896b160a304c5298985180a261c6348835023e1b0c00985a5079e123453787ab12ae00ec0df88df06ae1f2423741bf978e03e65b8890680770e1c27982c105e610ac56b4013817e250c3618007005203e45b888b1002623fc4634013805202fc4a1800701f21c1c5748013173e367a009c09f000e00a405f8943073a20d406f8c37130a301407c8b71178e146c33780131c32047c06f8c37130a30141c38c1314a605c4215844708ae13cc22d88b7058e1224368803b0d8227f43bb8003065d004e05f8943000e03e45b8802911621b0c466809f01be02fc003802912860e7461b898518ee047c41a8711180a03e45b88bc70a360c6c1c3870715d219bc5ea8c1314a626245f8842b17b213cc2738489071e2f5c0e1830906de11dc0df8bcd0a4a1fdc2f584550b06004a0e1c00701f200a405f894316e222c4361809f01be0e7461b8c1314a610ac2798489130a301428d831b106a047c1c38bbf0cde1c1c4c48bf118ee0da41b682ad0616041c29180a30aee14943fb85eb08aa004e4fd89ff07b628a412b817b002503e605f89430d86001c0148bb103861d4c48388df11ba1e0c4578397118e191c449854301f22ea20e1c007120e02fc4a186c3000e00a414388be817f001c0148b490fc602fc2d282690052001c144807f0b92027c06f842b08a601d469389871312304c6348b9117e2110c56785450ade1d440ef8a2b0ed233540bd81770cf606140e140bf80520aec26b80071692052c134828900fe172406f80bf00ea05846098acf0ed21c8460687e2857700a4003860905131b0c0a58275920e2dc44588bc909962fbc2d182bc8297237c2d1816e813f001c014809f0f32008c13584e50ea61b0c3be8a23087a17cc457841c813f001c014809f02860a1c3648bca8287250c3618bd516e222c45de84e1118d04162d284a5155e112c02a41019ab20e5c056c919120d027e003802904d20a245ca86c315ce2dc43b584c480d30d6c19884b7020a27ec1508c2680ab04744c585ef015a21dc2c087a90f1a12da024c22d003a15ba003c93f127a001c13e400f8f9e20d42c08cb5131e28041c18cb308a9001e003893f04d2109c06f8551001e126402480851a4e13044c3896b16f631a45c88b05045a2014469856f10ee05ec04f867e809324f4361893f106e221c138800f093224fc134855101be001c21380290236338420987ab130e2dec6348b91165e08b469784df100a15bc47e817b0f2e30f2007c93f127a09c449e86c3005224fc05f800704d2021421380df00ea05844b58b0510ee1f3c3e48551130e2e442a2800f0b0213e433f8a0104e9003e49f800704d2021421380df00ea05844b58b0510ee1f3c2a88987172215bc27e85450afa261449e86c300521d3c3098cff0ae237940248525001e2e8c00880690fda02d402a40698aa2037c03a8161130e2dec242811b130a301462683830976050c24b8d0314ba16245c14007927a24fc003827c809f195432581e0800f013c070893f04d2109c2a884990296001c69384c1130e2dec6348b91045a08ac1ad88d30ade1bb40bd846701620cc444b850a800f052c0278499127e09a42a880e1127a1b0c213802908a609c41d58837119a2b5c26c811d000e221c45882c1130e26240348b7b18d22cbc02d8d2f045a08ac26f835b11fa05ec08080cb0a660aea0a5c04f093224fc134855101c200a449e86c3084e1d3c309877304e2193c33188371a4e261c5bd8c691722121426f835b10921512027c029127e24f413e80df084e154436180bf04d201d40b08987172215142be804f04e20e945ca814a817302e42d1404f8d8602fc1d28b9510ce1d3c3098601087a2acc29f88b305d227c2014c937127200a40308270805324e449b87f5127209a449889370d861ffc03a802302c2261c4c2898912d62dec6348b9102e231dc5f88b050052169402788310e82047455688770566160413e8cb514021f3c3e4865d0b4a130c2fb8599034e133a027c029127224c449b86c30ffe09a403a8161130e2e442d286c307c22dc402743e18c26191429e891d0ae21b8c2394029927224c401189370d861ffc134807502c2261463b8171130e2dec13e802910621d0408e8aad0e22160c1f084a1198e25c412983e5034a068c0d381ef07b609645d78a3f0bee126c11643e1926224dc49c8029074a09f436187ff0046052e65380b99b7211dc1f080b90295) (ReplayFast.packedGroup 6 0x1c06f86ff04d201dc0f381ef0da2288461a8825040a28f424d85fa83cf089c0e4824c82eb001c3e980df0aa21ac421384850a8a15bc43b86d11902140c3f289dd0ef61ec464e40b984fa037c1d28013000e09a403b817516aa04740ac8985131205c45f88b2305721d0405c84fb0942331c4b880d704a60f940d281a711ed02e61d284f50171031e00380df04d201dc08e8159130e2e442a886b10c1e208c063417584fa037c1d28013000e09a403b87d3180226245f88443060a0a4c0f381ff09f610040ba8b730efd07fe1d2897d0b45079e00380770fa6037c600898908860c0c5f88b2312d62c144c38b910aa21ac421381e70a8a15bc43b89310d3a140c3d887e50fe2211a009c453076e004c138806104b6001c13e826900ee037c0098271023605644c28c05130e2dec0308239041e22ac2508bef07ca224c5a381751b9e08b411381ed03de07fc24d8407147a27dc1c8420f800e09a403b80df023605644c28c0502e2261c5c88b7b0aa2005c21384850a8a07fc0d284bb080e09341bf8387106a083a11cc013076e114c13e80df000e09a403b8061023605644c48bf104ae08e412dc8111831095e229826911562fbc4498b4702ea078434b82751236232a11cc00700ee037c08d815912d62c144c28171130e2e445bd8551084e079c2a2856f0d3a158443b86fb0e12072c67d4013802609f20ffcc35146610ea009c3b70026327a0f3c55101be001c03b898713122dec5c88bf1090a15140f08b2303be05e40d281a3034e09620e1c5d3191506fe5e98b54837312bc08d8c0b18ea09320dac67b05ed060e39e864282fb1a4c16a414f81c22f4c2a982af0c45052e281856e81eb0b742b640f1800e13fc2818269092228846eb86fd0186344c0ac407583de094a01ec6d11902197435780258b02151200fc00700ee05844c4896b17e2110c64a8b0503c21c2c43b88290ae5004e1348007198e13d41558b69033e026c18740098f5e211a003c0070026007c03a8b4909aa2efc463839715ba224c00580091199002e709841080132d2400f8013000e2efc463839715ba224c00488df11ba0f8c32387830832150c3e24009803e001c5a488c71126004c5df8add072e00943ee813f00ea03cc56f841717660f8c2368b5f120e1b8c5d0868b01ea115c1e5800b007a14bc2bb87fb0a46096c00482e68017002c0788b1281eb00940098007003e1f7409f873101b611643b483bb15aa03840a74075803e004c0038b4900ea001c009801f0fba0a4401240f38b8a112205fc893118d027e5cf8bd907c501fe5df8767067d01d636488b90fba32bc027c9030cc60f12012c013000e007c3ee802109ae08e422085a309ee004c003801f0fba17242d188df1206231403f401f8026001c012809f12821b0c38c80bf003e233446788b1115e060c67a87730cce356200fc007004a027c4a08265002602fc08e871904ee10ac00f80e105da123c0ae89871312304c6348bf114a60d6c2798463095e1d842558b8d075e01d409c804f01e502fe5ef8470803f10ac0038025013e2504132871904ee1b0c2c6871f0f22346c08e81bb095e261c4c2898918e22e44602844308fe122c47988f5003e21ec41188b70dce1ef200fcc050a8a15bc2c1858109fa33542b88a5d0a4a0e4417f8ba313fe007c5c1409f804a001c471827c804b004c00380df0aa22d2401289410e32027c46688cf116222bc05f82ed01ea196467a84d909fa0ff207ac71907da03d205fc58d19ea257c43d409f804a2504248842b013e09ac05f82ed088e116c22b855101be052c4c38c1316f631a45c88a53045a073c353856f09e619542558dd6829700944a08013000e027c13584d90cb102fe003858d0e3e13642578bf4813f15440128941092210ac04f82ed01be02fc4c38c1316f631a45c88a531b0208b4115835d06b615142b784f302f205ec3cb80b108ce1fb436e850b14b628344fb8c1d155e1e3c19840bf804a2504003871901be004c693815d18320ebc08f8658813f001c06f858d0e3e346c3c88c7b023e31c44c389890bfe128c25784a916f6110c116817902f60f6c61a89b914b62e4c014cb910b16160c2ce4025804a004c00382691692154406f809f110e01fc468802912460bb424c80bf06c500a62a88b49004a027c03f88d1110e09a406f842b08a6168c22d802905da126405fcd27166a23f203fc013000e008426b826900fe037c05f88c1124613ec1b18d2702fa304c5118acf1ba102fe56f8be715ba2254709409f804a004c003865904d22d242a880df106e233c21585a308b600a417684991a4e261c6098b7b159e35fc64382ea805309a403a807f000e00840098659077e1e4c10f8865130a2624609882310ae30145f88443159e35b40ef8575190e1af2012c013000e09a42a880df12961c641388b3f17ba21ec08181b503fe3384176849910462b744c287ab0982104c3c28c05052a319425d83da8027001c009893b0ffa004c49d8933000e2d240128519081d009600985c901be24ec134807f000e19ac266872f023e30543b44013800e1c64012826500c21bcc0098025000e09dc132806108be10e403a871f0966047402f847b18e100960098935000e1c643618029013e2dc401288ff183221ec34886870fde15e405f8b4e813f1c643618773013e1a3457a40bf83ce))) (q (ReplayFast.packedGroup 6 0x9c400985a5005a001c13480770cfa25ac582800100a61f4c43b882300ce021413e4067974e09d42f98b3111622dc4484405384fa00b400080830236004c003826900ee19f44c28c05130e31a42d280e119f2014c190898312920d6c25d80a91679014e01680010106004c003826900ee19f44c48c9517e2261c63480e100ce174c2fb80c100a625242808b3d0ada1a7451340c18bee174c2d287cd0f8e17d454e869d034e076c0bb822107f5019e009800704d201dc33e898701c200b4000808317221bfc0298ad916822522029c0010026001c13480770cfa25ac58285a5005a21dc4a4882f12d901462d287c70bea1dec53e89e10e6a164a000c27d000e0004009826900ee19f44b58b0513122fc44c28171130e2e4463485a501c201443e985c10f4621dc418890d121e014c2e985f700ce234c37286d309022122033c82b104a02cc2cc81ef196d014e009800704d201dc33e896b160a169402887d310ee243c41588310f46262464a898502e2261c5c88b7b01c21bfc2b78b890a061bf41024051800200b41d58050805b00b4029806681672e243bd8a9d19021a7425f4053927a014a033c8e300a709f4016c01305da0384003826900ee042424c8551005a030406381610982261c4c48b7b18d22e445f8822d04560d6c353854502f602cc23386dd00a600840c58203086226e43a68a2903562a9a029c27100260384176810904d2126401680c1018e001c03b8161130e31a41ad8551172215143f68b7b04561b7423380b3045a05ec353833d0312262464a898518ee130442a8ce702a2014c033843103cd014e2be86190e9e2f7c2c9805314fd05463f686dd08ce02cc42484b701961eb41668972818f004c003836301a2040c0108770818300b42a88013093209a417680e1000e01dc33e8987131225ac5bd8c6917222cbc64a8b051b0208b4115835d06b61ac42a2817b02f202cc23386dd0fda03044ec8b09054e08dc3e988fd10ee236c04282828183001c03b8a7714b230242c987c70d7100b649885510026126413482ed01c2001c03b802d02c213044c38989067a2dec6348b910886062411586a706b6151405984670dba1fb4060818b040626e43df8aa70f960b22060c05f00c22122016c9310026042400380d10bfa018406388588027066413181b7033209a400980db000e01dc06f85c9005a135c0ff88ab004630043e983cd130e2624609896b172232545678b050dfe15b42b5887709fe16dc46c8007036e00b40ff819909ae22ac3e980130046037c1348c0101b601dc4c48c950ad617246098acf0ed21c84292819d085618ec40d833b1212240c060865b122e232a016c0130b92037c0db826901b6001c03b81bb077e05440168c01130e26144c48c1316f62e446028bf1192a2b3c6b6870b0ed2244448687250e5e1cac10782390222045c35f8baf148608b41138461093508e60038077070a0e1c3f082c7058a08be36d8b88841f001c2b785450a0613fc2cc8597070a0e1c05a87ed131d05461df81b7033205420ddc937002506de0db81bb03ff004c00383bf183218cc69541bb927a004a0dbc933002500b60cc84d309f600b42d1419984d2004c06d800700ee00840db81ff041e06643e9822f047206ec4c48c1312d632545678b050ada16d42d988770ed22d6c39386fa847308bc064820f074a2e546ab422f800e004c01081b703fe083c0cc87d304d2036c03b81611312304c5f88443192a2b3c25f870b0ada145427f822f033a10dc0c785b70b621da45ad87270b320b744ee82c71939063e08d800701b601dc0b08989192a15ac292856d12d62c146098acf130a05c44c38b9110ee08e40c78cab1a7108e6003863b14de21dc41186fb0ba219ca0cec00700ee05844c48c9501b61c2c2218bf10fa6067400f422f874a2e54653833311be11e411782b48333114c4558bef168e224c0cc85f8841f0a6c00941ff9932004a0dbc6090025067628985b70ae5004e009827082eb16dc2de87d312ce28ac2bd85730e8e07840ec89a50d3a06da009c01304f902e600387d3037625ac5828877105220bc5378989088626140b889871722046c03080770dfe15142b78a9f0a062b041af80b30b0e0522009c269000e004c05c81bb12d62c144c48443130a30144c38b9116f6046c030807701be05d41df8c190c3207fc2a886b100ce121421884370da200f44ee87cb058e14a40ce41ff877e30643b78da280cf001c0dd898917e201dc59180df192a261463b898717222dec08d8551090a019c0f38179092e08b20f3c0070d62320401e87cb10821412033c55102e2069425d82c3097e019c0ec824d0d3a08544904175800e09a403b80850fa621dc4b385bd084e16dc4a48b3d153e28ac16384371966286a05cc013000e09a403b83a504fa037c05c842b086e05d45aa82b9023a1d040ac8987130a26240b88c9509f612844b88253029a068c0d381c903a218fc5f18964818f001c134807701be04740ac898717222dec6098551018e13fc0bd86f70ade23e4116417584d2004c05c8437086210ac13e80df074a001c03b87d31802261c4c2898912d62dec5c8817108863254582817509f612845ca8cc71126373c06f800704d201dc0f38115021e07fc0f7822703ae07242b5856d04a219dc39c853a83ff09a43688c35102e28f424d8d2e83cf) (q (ReplayFast.packedGroup 6 0x1e6a0a3c059003e1612025cc71091611fc0254103803e0164033c6191c19016602c800100c2007c49a879c80b3067400f802b000e01e403389b5130a31dc4c38b910e82047403085591046154c02c823b17d61c443c2888f0b021efc48482dd15e21b8c40f856e8103156420785528057007c00383bb020632340158457003e1b1c0a380810b09051e00f802b08ae1b1c030819d0125012e0a3804a8057000400f810300561614257800700ee04741dd814f10c90566003807702b2261c5c8800118e223d4326869d0419053e1dd882315ba313415785948057007c1dd80610056053c4324147834a068c3de402b80c2001c03b8103003e0eec0ce85591046154c0158785055e0f2430783130c92051a0cec935000106662a884911241040e00f83bb1a56019e00f806110b21562013c93b0001007e0008943000e019c03c8001020626d44b58b051312110c00f80df005a008c3e9870f04ee10e45738a2b0af629bc01387468207040c0c5c9430001040e00f80df005a008c000874f0e1e031c5d888610f06107c457844911be2e9c08184e707ba105c1c5842082071d3c45781030891019e000894300cd02e60d286c480cf008c00f80df005a014a00fc0011286019c000800700f205844b58b05005a007c6098a531312110c4c28c0502e2008c05c84af031e20d40c5418f800212bc08d80070fa601e445b8877070a0e1c2de85b70a1a0b1c162865d0fae268c36884670371062e063874f0d8e001c3e980790002208c414876d06060c1427983ef03161e145d88a5d08fa1c3a0c5c6c7117e33743c140b9803e1b1c0118067000e01e40b0896b160a00b44c48c95130e2e4405c818b031e1c1c5b88d59116222fc5e0418f8b7a047400386350d8e01e43b987211ab21924438861e8317001c31a802d0fa601e443b882d02c613f40c586e316e219bc326418b8d8e1dcc6ac890103c6030205cc867031205a45b880b883131b1c5d9844f112614c205cc74f0ff1007e00089430002001c033807902c2262422187d301de10e44b58b051826294c5f8898502e2008c0c4811b095e259c27983ef031602e400f82070d3a0f4460586cd14de2aea0c5c0070fa601e400088710a190626011802d00a21c3c5734163800e05462c781178bb615a2081c5f30d49034620a8a5903b227640bb82a880cf00044a1802300ce115c01680c0818f237442d8ae10991030636388b91c3202a646f80f881171b1c62f8a730971020e3df865d13f61b4419781a503da0932035c74f10ce0cda033c023005a0144029c70f18d501461438000805b24fc000402392720002009c3a306cd0006028826300260384003826900ee00040338161067a008c016898718d206246098acf131232542218bf116f6014c06d85c91ada1da44a38b3d16762d0454c888b0dee01ac2dc865d0f96267418a83010a5a0d4c6fd406b80260384003826900ee0004033816118260cf4011802d130e31a40c480db13122fc46b68053159e17244a38b3d1532222c37b8b3b0ed22e442a286d5144e19ec33b874d062a10c417c87cb064a0d62011c06700a200b4009800704d201dc2d280230cfa25ac58287d3056e21da033c0510026001c068810904c5014602982690002036c016801301c2001c03b80210b4a18ec33e89871312304c4b58b9117e2110c64a8acf160a01443e984bf0e1621dc65283151046063c29280670dc638ba033c7690e6219ca028c013000e00041348077004219f44c38b9101c2019c37186ff00a1019e229802d00ce00040298269000e241c46f88dd12120a341ab84d5111e134466c87830d121a0c1b9842880a3114c02983930026001c000826900ee008433e896b160a304c5678987172231a42d280db01c21da42b7854516b61cc4393850309fe147c604887713b20144190868e80cf1824000405380a6098c02982690002036c00980e1000e01dc08485c901a205844c389851312304c19e8b7b18d22e446028c95159e06243b48911121a1c94397872b00ce083c2dc82390222045c35f82df0a762e241a9869a80cf000413485c901b6001c00980e100ee05846098acf0ed21cbc0b189370001014e14d800184e209f4016800100a6019c08d801301c2001c13480770106058419e898718d206244c48c95088626146028b7b00d616e404587cb058e259c1818301052e0d4c1a583830f5e2e8c2b485b116b9022e00980e1000e09a403b816113122fc44b5802d17121dec32e8b290116174c2fb8a9d11aa1a743ca84b5063a07bc240846a8117004c070800704d201dc0b0898917e2261c5bd8c1317b62984054406b805a000402980670236004c070800704d201dc0418161067a261c6348189130a301467c808b06420d6414b806b18ca0e0c25d82c51baa16244d9406b904620ec035408b80260384003826900ee05844c38c6919f2170408d898908862fc44c28c05182600b452e80a90f96259c1808c35052e2c2444586f701162e8c0608dd512d226ca045c7af01150306134801301c2001c03b81611312110c4b3898718d233e42e08b7b130a2e8c18a869d04b102a600380770ef619746408795162e287434e88a680cf215c033408386c61dc40814053800200b400980e1000e09a403b8061076609f45aa811d0e8205644c2817100a60d4402f405388a631843b882a48003) (ReplayFast.packedGroup 6 0x5846098a53096613cc21687d7131232544c28171130e2e446348b7b07b628844fd8205022a043c0718dd50e9100f600d801f0002123413b403b803e00ac070800700f205844b58b051826294c4c48c950886261c5c88c6916f6006c36380170002169401187d310ee09dc24685c106ba0d6c46987e700761c6c416816308960c1c3bd84ff155e2f942798225085a38a201dc8230eda211c3d883028057006c363801708ae024c011808a8037005c000801f000e01dc15189871312304c4b58b7b18d22fc42218a53160a006c21c802b09e6128425284b3095600bc3b08ba707fe135456f85f3118d00be00080e1000e16943e983d306b60c0c43b831b035d00ae00d8017003e0004246847b0e1e00bc01d805f005500ee036802f802e007c000848d0e1e008c015cac30075006e003801f00020a8c6098a53130a05c44c38c69002e038400d8051005610141d78c570a7212cc3a0811d09e6094c215802f08b6119c1f1835503f60a4c188402f800212cc003801f054626140b8811d0e82094c4bc81d1034e068c0d28c1314a61e1c4c48c95130e2e4403b80e10a9a1f041ed8a2115da14a44dc81f90402190c2c184ff0da61f542b6402b80a2006c003801f00020a8c4c48c95130a05c44c38b9118d201dc00b80e10b4a0d6c49c892d023a00ac277802f08ce0c8c12682530346069c39b853b0b1e17640e88566805f001c00f80010546261c634801b005613bc21a842f00a2005c49c892d01c216941ad8b910a9a0f6c4fd808f005e1cdc39e88690c720b6c2c7402f823a007c0708001130e31a42d2835b06ba25ac582898518ee05c402a8253105a209c05880688057000449c8051002e00ac1f28c4f007500ae0008007003e0a8c6098a53003613cc25584a500a2005c4b58b05130e31a403b8939125a03842d2835b06ba26245f8898518ee2e445578c8113fa2afc04782070e061cdc2bf86d30209006e00084f1000e007c00082a3131232545f8898502e2261c5c8807701c2006c2028539096625e43a0811d034a068c0d382530fe607e454e84ff0d46081c287401b803e000424680170046014a00bc001003e038400382ed091e00ac00d811b19c212bc017898718262dec6348b9114a60d6c279801700ae01e44a9803c80af000400d84af003e123c00380e119c2304c52984f3002e10ac176898718d2120c4c28c0502e22e4408d802f052624fc030802b0d8e214c70c8277119a10244ab8551115e0954411854500ae1c842be85dd0c32180200dc02b0002007c24782ed01c2001c00d807902c2261c6098b7b18d22e44529839506b61a9c02d84f3085a00f613b801f01c21544242803c80b7006c015805b04ed023e1ad85450dda0b6a02dc0010956129400f80e1000e01e40b0898718d21a9c176848f06b60e545c88551007b03c41a4401b8056115c3638001003e123c17680e1000e023c01683af16aa2b5c08e82c1005e05741498987130a0c645bd8c691722016c1ad82770aa200f4061822b0dda102400d8da90195023e0158001003e123c17680e1005a0ebc5aa811d005e05744c38c1316f62e4452984f3094a12ac04b82768057000400f848f05da03840038077127e0a8c4c389851312304c6348171192a294c015811b095e120c63887870a9a10bc21c846903a21a8c34e8255011e0932015c02b0002007c17680e1000e0a8c4c38c69072a304c529898917e2261463b8077091e10e435381cf053213cc25284ab155e30d41ed881713222c2459380c1027213fc0818cfd03b207840d181a70496155437a85e88207001c0ce801f00020a8c4c38b2f17222dec24782ed01c2154426f80590dda236a060c01f01c2001c00082a3130e31a43538c1314a6123c21c84f30956129461a8b0909420bb41ca8299127e067442b8b2f16f618645e188d100b22e9c3ae40598aa22574061403d8aa21214024402b800224fc0ce8404803f040c00f8059018200ac06f803d01e7001c62c80f315ba053e319887a828f1afc510402b8056040c00f8059018203ca015c103003e030401e8059000e18cc43d802b18b22b72015c007005601e40008161130a31dc00f80590b0a046c01e87310d96040c6098acf180a05c42e48b5b0ed21a7c6af40f397be1aac0fb88b911be32bc57080f31472191a081c001051e00f2060c03d00972504000403d80b2007c01e80df009613543878bb111ca242456e88911ab22e9c21e84171199012e01e80df04ee00f4000802b000e01e408189b513122fc44c28171023a10e40a384af009500f602c801f029e00f436380c11172237c481888f11222b746ac80f2807b00040158159086610b42158147029e1b1c0038079020626d44c38b9116f625ac13b88cd0aa2121445186b1007a1f2c16388410a521eda0acc001028e12bc0a7802b000e01e4081811d18e2124413b414f800200ac0038079020626d44c28c05023a016400f8439029e051c2578c71128a2cf459f8b45154a05640d584d50e1e24244728caf112235645d3843d082e08f20d5c11d000e00040158079087212bc63889b513122fc44c28c051826016423e80a10f2a22dc50e869d1082229a0acc00110462b7445b8bb101421c3a0a7c001005610e40038079020626d44c28c05130e2e4408e8147095e31c447988f508fe056435885450ade1de442085830a06))))) (q (q (q (ReplayFast.packedGroup 6 0xce06f8001000e30044c4844300f210e44c28c7717e22c8c015869d005a0c0c00b86d119021af432181d90afe05dc3c4402d800e1f2c3e8855b0c6e179a015c0010872001c03c80df180226245f88b23192a1c2c6ba8d6d0c3e044c3684023802e099400f8001003612445d38585000202042ac8bd70aa62df4312401f802e09ac00d8007002e007c011802b0e1a0992015c0010872001c3e98079002e2624609896b17e2110c5298b0502ea0c0c279837d10ed008e00f801b002e09940008439000e1f4c03c801701be3004244847d130e26244b58b9117e2110c64a8b0502ea259c6668c810365007e00b82650002006c21c80070fa601e400b80df127e30044c3898918262dec2218a53060603bc00f802309e61d4c206802b0c6a2e9c3b986e3045608b423283f3092900ae00b84e50ea6219c0b4841f16e22ec200fc0070fa6000403c80df1802262422180ef08720c0c64a8bf1130e2e4400b848908fa1acc34e86bd03b205dc11086ff055204dc4ec89e105920b2c13d877b0b12037200dc01704d6005c132801b013a0eec000800700ee007c00b804d0192026c23b802b023e31ec4c28865180a208c3aa84b1190627bc1c3402b8776054a00dc01704ca00040038017009a007c011809b005a006c0198340803f005c135801704ca00040038017009a032403b801f02c226245f88985180a122404d847708fa00ac1dd809d023e2194411875504760acc2588c4d070e0c6c16086bd06d20c5c156842b020e2c8c0ec80a30c862ebc1678c8080570004248847d0912001c00b804d019201dc00f8161131232545f8898518ee30144c38b91127213c4276875316460ddc2de887510e20f9a00fc01704ca00040038017009a124404d8361000224e400dc3a3002e001c17182e502cd005e000801f01c200ac0308ce1095e304c529803d0096006c279842b00a2005c003802b003e000401d83cb01c2006c6428633095e33846098a530fae254c567898717222dec2e4869917b6285c5ad81468037006c025802b00c200ec01e801f00020f2c00b8007091a1354642863317be1aac02886750891014626a8bd0809700ac00f800100760f2c003807901c233846098a53131232545f8898502e212bc08d801701b610e469c8787097e3214289874d09e61fcc31981a3091a0c1c5338d36807700ac0008061002e00ec22b8bf68077007c00380e1005633846098a53130a05c44c38b7b000212bc08d8061002e34e401d84f31282250c215842f009613545db88c919b22b74449814f05c1012e2e486508077000400f800701c200ac6708c1314a612bc3c38017023626140b88d3901b601dc4c48c9517e2261c5c8847b003613c4289874d034a068c2838c810a0605fc28785d10c8500ae00d803b007a014c025801f003600ac00b80e1000e01e40b0803b007a014c0288c13159e294c4c38b9116f600042e4869917b6285c5ad805509e61f5c2168a21153a1afc34f8b8a80ab007c070802b000e01e40b0898716f6006c00b803b007a014c02885c90456304c5678b5b045a285c5ed869918d2000425582470ed21a7c6048643132232045f285c10b7213a2028c0510001014e00f802b01c2001c03c816118262b3c5298989192a2fc44c38c69002e000406d84390e16077c0f081a700a613cc252824b0ed219c438b85d70ba216e42d887430b321a6c32e4053800e00ac03c80010872007c070816113122fc400b80db03be069c0d181e1192a1c2c25f8443130e2e44246847b090e1fcc36886b3060e299c18182ff19fa1f2c1a9829718421ad42c74051891a012e26a804b1766113c389404b90ae2b7c46f81f7117100f602580168077009c00b402b802e0ea4000401b8316005e01e827700a200ac00f80e1003633846098a53130e31a45bd896b000212bc0308017091a254c3eb8945167a2a8c01d8a1a80a300f4363802b003e001c070801b19c225ac5828c1314a626242218985180a05c400084af00c2005c2d287d3031e09dc5378823091a1db4279403d8036007c000802b0796001c03c80e119c2304c52989890886261460284af0236018400b843909e6123423d870f1b461f4c4c1827e8057006c030801700a6007c070801b19c2304c529898718d22dec4b58001095e018400b848d09e610ac0158945167a2d14551803b0a9a1c4a01dc31d17b633e40f7846b0ba616e446a402b803e038400d8ce11826294c00084af091a13cc215896b160a262464a8987172231a408d80610b4a0f3c3d58cf905260fa401586c710a6100c46688af01ed00ae07080010b4a33e4246835b000e01dc21788e708b9006e00d8277007a007c01580e1000e01e40b0898502e2261c5bd801b0002014408e803b07b20f5c2528bdb03de174c12681b504a500ee00b802b0076014402a803d003e0384003807902c2304c529800100be1f5c279842d0816251202fc017005600ec0288055003e0384003807902c22624221898718d2006c00084ab00b610ac045405b800e01e40708945167a2d0450d85c1052a16e42df84ea80af1f2c32e4055823a007c070800700f205844c28171000212cc02f874100e9014601d801b0d8e005c028874f031223ba028c03b0c3200f400f802b01c2001c03c81611826294c4c38b7b00361b1c00b8001096613cc21580cd0002007c070800700f2) (ReplayFast.packedGroup 6 0xb43b2870b0e46304c56785c90b9e037c4a189410c6626146028027130e2e44244847d199a320454e8af309fe15bc2ce87df103d00b6003801b003e00040268079127600cc08f815f18262b3c2e4894100161da434b802d08b622e2016c001009a00b4219801b000e01e449d8033003e047c0af898716f6037c2e4803b045a304c56787690d3e00ba016c03b00360004026800700f224ec019801f023e057c6098a53005a13ca01dc01b000e00040268079127600cc00f811f02be304c56785c90ed21a7c4c28c770d96173c06f8943128218cc6028027130e2e44244847d199a320454e8af30dbe15fc025881e805b006c0038001009a01e449d8033003e047c0af8c13159e17243b4869f0b9e037c4c48443130a31dc4c38b7b09da08b401d83f305fe0c141be802c8077006c000804d000e01e449d8033003e047c0af898716f6037c2e484ed045a128c017c9430c66261460280270016005c5108dd7137a140c01440278c5222da00fc00b03ee006c000893b001625043558943002e23bc3f58d9e8017006c0008007004e00f400582a31826294c01d802f003e10e41e58043128613cc64284d50c662f7c61f4043800e01dc00d800100160a8c4c48bf1003e10e43a68513007a0f2c0178c950886261460280db002e11ec243821109520b0c0d482ff190a0a5c1a3863306fe04442cb8df1132e29a435d8190803f001c00582a3130a31dc4c38b9101c200f400d80db00ee007c2eb85d10ec60144021811f02b61b2c293852b0f5a16fc36985470de9010e028801b0002250c01380170eb2010a028c01b003e1b8c01780070002002c01d803d004e005c27882110806239200fc02f0036036c003800100160a8c6098acf0076262464a8985180a261c5c880e1007a01dc00b876912861c84287801f0086173c376811f0e460b74420899d088a0e1a021c02f004e001c000800b0546304c01d84d514a600f400b8bdf067630fc464842b09e5007e0038503005e000400582a313122fc44c380e1007a01dc00d8017090e13c410885130e9a06b40d48cfd0cae26444cb86d90daa09ec2cb885c8017000401e80270036036c0038077002e013421c803b128600bc02886e31742010c33780cf0016047c00f843f1312304c5f88443159e144c3a687690e4625ec162899305fe0fcc32b400b804e00ec00d8001128600bc02886e30086032400b8ba10eae1c5426a803d17be0cec21e84490016137446e88c9118e0fdc342836f068603140a0860a80a3135400b8909176209844488add0015010e0038077003600040268439007a05844c48bf10e9a144c6098acf14a6110c017803b1286036c00b87690cf6010c1ea83f307e2060417f87d7058a305c3918c8a8087001c03b801b0002013421c816113122fc43a680db18262b3c3b4867b0a2632544c38b91005e010c39186570b3a17642b34043800e01dc00d8001009a10e40b0898917e21d3406d8c13159e1da433d8721192a1c2c2898443130e2e444a18027007600bc26a801717be0cec21e84491212367c46e8ba10d0e231c1fb868500a215bc2ce85670ada1f7c36a80430f9608ba028c4fd0a0633f43d089970f0627743e282a919a1013600080270036001c4a184c6807b009c00d8007002e139401d802f0f32215c26a843d029e1d6201dc0011282006a019c01b002e1e642c24027804e006a017c0010522006e00b801b04d500ae17683948037005c1328007003600041518c1314a62624221898718d201dc070801702121234026843909e600ac4a984a3096200bc02d85a5145611ba017c2ed100a11bc3e5827e8057000400d848d000e0a8c6098a53002e0424026843909e612844b58b051312110c4c38c6900ee00bc015875310ae10f438288d10742000424680070546304c52980170212013421c84f3130e2cbc5c88c6916f6038417685510d620d6c02c822b0a8a02c42318b090fda27dc198402b8002001c00d82a313122fc403b80170212013421c8b23091a304c52984f30886261463b84ad094e2444487803b005600cc34e802d194900ee00d8001091a001c1518c1314a6005c084804d087213cc2508077130e31a44c4844312d62c14017806c8037005c00d826a8047160c5c1401b802e006c132401f800e000408f843f1312110c4c28c0500f212a44b388b70e021f2c3e8883b0939006e000801b0872008c00f800701be30044c3898918262dec5f88a53007600f42798953094612c41ff403d803e00ec000803d00a2028459e894480a300ec00f8067043e037c000801b000e30044c48443130a3014011807912ce22dc3e587d1107625b44a2403d800211f4244801b0872001c03c80df180226245f88b23130a3014011803d023e210c45b82b30476255201ecba7003e00ec00d86190079012e280859c807b000443d81c51096223c475840e8077000400d8439000e01e406f8c0113122fc45918c1314a63254221898518ee261c5978b9116f6008c00f80170922154449a80c309e6254c69786b102f2128425181e70da232045ef89dd161e1c141548a8311a20bfc47e85bb14b9008e00b826b002e09940118001003610e400f8017037e001c03c80df1802261c4c2898918262dec63b8bf10886294c59184f30b0a243c25684a7122200ac34e802d01de00cc14e81790c3e076411681190385)) (q (ReplayFast.packedGroup 6 0x4a437740b781d212344e58a0b044a0d740bc81771b162aba052c0e9149e29446348b9117e20d6c05881ed0156029405b40b1896e1604084858e811f03a424685a5030202f443b8afd160e2bec5bd8c691722295c63b822b011e02c4279418181d212342528bdb12b213ca05ec7cd0f8e03a424685a5017a26ac52784f3095606046408179023e062c4e38a87022502f66348b910dda02d201ac19d006a02f406e4035807e00d41ce40bd807e001c217819d004e12340cf874f014600cc43386070afa02f40d5c6e3174e017a05ec0e90b4a15145448b911396282c57e8d8117b60d7405e8876833f001c277819d004e03a424685a50262174c2fb819f10ee2bf45838aff16f631a44eb8c9506b606a40f7832302d608920d4c42f086a153451086430e7a1ae4044801a833f00fc003819d004e04c42fb85d309de12343e387cd0236052e22d8ba706ad046e21784350a9a190c34e811a826310bc074848d0b4a052c43b8afd16f631a45c88bdb0261052e217843501d212342d287c70f9a06044f0854d03de2f6c2cd89c7054e2a1c0a54181807e03a458d877b11521bb45448a85139604643284027807e05cc0c086b709b60ccc46f8479004e2f245dd820b0a91067649f8006832308a411f81d8831f184435b418d800a034c32f41138f9a1f1c0c685630036044c2d0418d868a1a7432680d316460d1431b85610b41046639e811883170014069822d16a2197a0c4c2470486127a0c0c17300ee0c64013807882e700fc15682af0556018443182d882d707243f4411b8e7a046a09ec1db045a08a40d180e510fd04262b18561068902c612180ea802b0d1400a8b83054e068c30a40578e2203ac3d686f50bd500fe02b803f104624344878109127224d404d80cd171a056402580751086002c05880d701b904260038057927624dc084403f80ae05cc0038939019a12cc3a08181007e037404d8159019a002c06bc439091a03a42798a4f149a29446348171088601cc0b0816a807f03740c080071272033402b809b02b204b40b9800b0e82171c074848d096610e42798a4f149a2dec6348171180a31dc09e813901ae095425e83871baa069c163835d0ca216fc2fb803e8303001c49c81758136041a0b9c0071272038e04d804280af038c0ba8173127224d400580dd00da03cc066848d01d210e425884f3149e29345288c6902e22fc42218161016201ec591807302d61cfc39c8a9d0b3202643e8805682d701ec09e813902d6376a039c17700e505fe03d8439034a12fc4b388b703b21a743e58121024e05dc36740b188a21b0c05881d482eb038c0b9893900ea11420b9c00701c724ec49b80e282db155c2c741258bde179c0928581132905ae3e887cb1329059e2e9857f0a89013e027805282cb0d5418e831f0405058e04986f282c30c842dc835a82bf122451b415d88fa217a0adc7750b7e11ba0acc051183100962db802482a735b44e6811e822b0454510414f97fe126a0a3c17b0071050609c8d75027a275423e8489163903de062809501ee0c64156828b0142084c67f413d824235e209dcc31135d04e60938a3a826700141c4404f809e241a01fc6370b32299401f413180920d7208fc0e914c1047603b8453193e331c1558027033e01e4187410f8b06043a08dc1a70a4e02243688a210cba006c2c085e7151a2a4c5bd888313ae076c12a825102ee085c0aa812916b90466293869d034e1a02044c5831af6048c044411580360d144d78c31033614545c141138b0217d2047c08f0ade15144fd84ff0afe28a201ac09500ee0284215800119fe0c5c18c879f008a00d43ec411181aa0c7c1ad410f824617b2084c02100cd02d61ad8545016a12da083c04b183103665d181ed1705000600080d881db0004076410580020fe2081c001046103ee0008c2481ef00040f940f380022eaa078c0010b2103be0008a4081c700046ad40e1800204ca06fc00118e503760008280819f000409d40cd800209ba064c00101f5031600083b8818700041d340c180020f0a03ec00100f902560008094816300040b640a38002186a050c0010c5902760008616813700043184097800222f2049c0010c39022e000816a810f00045e7408180022f8203cc001010d01de00083ac80eb00041e3406980020ef2033c00104d90186000813080bf00045dc405b800230ca02cc00104e5015600081c080a7000413c405180020ed2026c001171d012e00083c0808700045fe403d8002152a01dc001076100ce000813c805f00040b2402d800205ca013c00110f9007e27f86a30ad9006e03880651705005e000886e801700040c64007850a000600d8007003e18cc0008c85004e002c00b802d0796144412f402d8002006c49d8943000e007c319836a804f002c00d80011282250c49d80f30002013400380790036250c49d8033003e18cc08f815f130a30144c4802718262b3c64a898716f6002c00b80df0b92173c01687650e4600bc115822d007610cc27781e503620dfc17a856c8077006c000804d000e01e449d8033003e047c0af898716f6037c2e4802f045a08ac016872318262b3c2e789430c66261460289890886009c5298c771722002c00b84f30946249c001858306ca16741f982ff060a0df42ab85ea805f001c026801b000201e449d8033003e047c0af8989192a) (q (ReplayFast.packedGroup 6 0x1c001893f006a2f5c01f8ba700921d2c6ac8b71112202b44634049807e2e9c04f88dd00ae22c45b8804880af00fc21e88c7111e224c448878307c6191c3dd841b0d29012601f88dd115e2ec43c14035807e2e9c466816f116202a2001c003019900564b085290ef5000e071800b007e005436180a10206000c1ce866100bd000e00a803501d2001c24685a5000612bc0968077127e007421584f3149e29345298c69180a2c041ae83870baa21da00ec03f01421b0c28b88cd1ab222c43104015807e00d40748007091a169400184af127e00742798a4f149a29445298c69172231dc5f88b01022205841ae8cf910ee17d43e387cd14b2276402480dd020a1a5c00a4049825a03ac32685f70ddd0076003803500061694074848d095e0374217801d03de0c7467c8057140628246348121024e30144e48afd0702089443b81770f8e170a00ec007006a000c2d2801d01ba10bc21a80e9091a12bc2a68a210da229fc0248121024e2e0c281807d16f631a45c88d8102c2163c2e9859280fb27942d28a0f15fa21dc3e38ad905aa1572024c03f000e00d400185a5003a03742a68ac7085e10d43688a2101d21234257807715b221dc57e8b0715fe2dec6348b911106275c64a811106ba006c024801f0ba6190c0a4869d034e1be200ec007006a000c00e80dc80ef260c6fa8160803b16940968057091a04c42e985f70039015e0748cf91bea2e1a00ec4af003a29bc51a81a8806b00fc003800301e203140ce80350d860284000809501ee040c1ab86a100fe148c46f87071a7900d60018007033a01ac01a805680d700fc035405781e212bc09680570b7a16dc03b83d907ae11f42798a4f149a2dec0558c7701622dd203bc0570b6e16f409680f1095e01dc244807d15262a3c54889d712ea0e141c3808305a21ecc3688c35190204644fe8b09065e222c04486f70e6e190a03ec5b70b7a04b407880eb00fa023c3e385290bd6169c05b8a11192a15942b486a300e2019437a40b7870a02dc1c3408f8cba023a03ec12d139e283c1c28387016e020a03bc12d095e13cc5278a4d14a22dec0b88c0518ee2fc41c283870e2203ac03b852905a617ac2d585af124901de2db85bd0e8e020c54f8a9d07aa278c351813305a9015e09680f1095e015c1ec83d703de11f42798a4d14a2294c0b88c0518ee2fc4580824d070a1c440758877034603f43e38d750651015e09680f1095e01f45c8805714de2c1c57d89d712ea295c63b8385070e13cc38880eb091201dc05b82dd017215bc2c785f70dae115205cc0e501a6086405c824c816f0b4429486d10bd627f422a40778b021fdc196852b0a7601da02bc0f100fa2e4409684af0f8e1f3402b84f3091202dc549888313ae25d41c2838701060cb42c081130436088c126858f0a0602e205bc7cd0f8e2e4405b8ad9011f023c586888a816f16043fb855700ef1684111858e80af1f340968a4d14a2301463b8bf1070a1c4407580fd026635d403b879b00ae17dc3754077825a01da03ec12d095e26ac4e78a0f149e2a3457e838509e61c44075887709121f1c3e680fd010601de3fb832d0abe0d1201ac03f033a00d4035cba7020900d600380f1085e10d4001819d00d616f42db80350da22b6403b4035825a10bc21a84af03de00d45bd80ab0a5202c42f58a93151e275c4ba8c950b9a09341c38ba50e7a1cdc03e40b18b5616bc0ae40ab807e04b45c4865d161a2c5c44588a9011e2a4c5478a9113ae046437b8c430b99023e5c4871101d61bbc16e86a30bee092201ac12d139e283c5368a8d006a09341c38ba50e2203ac03ec1a3039a14ec3494077807e04b40788435095e15345968b0f0ef6235c445852900ee01f42e985f70b56227c0d4407d886a10bc36889fd144204b4257807d15262a3c5488975192a1bdc1c281a908aa1cdc133407d8e2203ac2f58a9d0b4e1a8c1244077941e2a3423a838480d7001c2788003025a001c078842f086a12bc0358a6f15fa2c1c57d8aff16f6275c4ba8c77192a0e1c38880eb00ee06a432181ef174a258c12681a3039a14ec0be40778d4617dc0bd819b0a2a2a52035c03f0006001c078819d0296007201ac9cf141e09341c28cb303460cac2f8401d8f9a1f1c096842f086a12bc2a686d10ef627942c0801d172200d42e985f7023500d63e687c70a9a1dec2c08435085e288409684af004a168407280d309fe2e0c377811b15261cdc4eb8138803b283c546838718c617aa001c00b003a000c06e401d807e067400386c306ae237c0a18bca800700fc01a819d004e03a4003848d0b4a01dc001806b010e12845d984db09e6224c2268a4f14a631a4580835d10ee0a4c470831900fa153a001c48d0b4a023c2e985f7000621dc57e8b0715f631a45c88a5718ee13cc05280b7003a091c12185290bdd029624680e906b6118c1ae877705421b4c55780ab084500760c480b6800703a424685a50f8e1f3400183d907ae12940f784f3149e31a43e1835b064a2762001c7cd0f8e03a424685a5014a13cc25580bd16f631a45c8835d06b60074001800503da048c19380b71526015a00ec0b1096e26bc2c08a910b1e062400e8224817b1f343e380e90b4a26ac5468189016e2a2405e8003000a048c2c1805702da1fda05ec189095603a424680b106b628244e4822502f205dc5578a211856) (ReplayFast.packedGroup 6 0x1c442f7810f0f0a14ec2948b890c1a006c2b64007800232644a08000800b03140b980050192001c0098319066a01e2003c0c902e603140c74005807e031431380038516000606680dd0016000400f80050021000601f801d003e001c000809b000a010c00187dd108203a42468439095e13cc5278c6902c229445f88b9101ae01ec2ee873d0e6e2c8c3698b1e800b002c01f801d000e123c176801f095e000c0748551004e104c260802b087213cc5278a4d14a22dec634817109be047c1168a1702c20d6c1ae817b10aa0dd41bc829904aa19e455d867713020014510402b8aa20bb424c84c101d204b4420883b095e10e42798a4f149a2dec634817109be047c1168a1706b60d74237814d02f621541ba82990cf225fa013c00101c5007e01f800101360daa00ec1750003037400080cc800b08b4115817701b10006005819d000a0004008cba7007e001c001882300be2dc4458816915c2237c47f84e7082e232a000c03f033a00141ce800701461d3c0008003104600cc04386070afa00440d5803f091a03a42d285250872208c0c080270a8a12842558a89087a007c01b854e802300fc01980a30e9e000c41180c7174e030c02f8b7100ee05a401e838d0699001601f80030002067441a80070022123407485a5003a001405086c30286011200fc9cb1416285c08f8234803b07c42e9816716a208aa008c003106a00040ce8011007e1b0c003801d17ae1bc42f98767118d004601f8001033a000c41a800700221b8c573400588721f4c03d801f105a209c41a8005172221c421c807b003e00ac03f8a5114ea13cc44189f5094a12ac01a8af9153900d65c4875f144100ae03d8443192a0c1435c807f01a600d2002c07b087227b45278a6d06060c1427986b9006a12ac54e800505ad0046438803f106a030c008848908fa10e44138057172200ac39b81f10afe1b842d088d70a02112c594402b8fa601ec00f882d104e20d40308a75110627d405983030dfe10540154057891211f403d87d3087220b441388351356273c4f68a6d06060c14068841509da14040ec8569042a01ca008c07b0fa610e44168827106a208c438801116f62e4402b84a5095601b40c6806a80db00fc5bd873703e215fc11486e102f21ba446b406b803e018453a888303220d140bc869d12a9018635c82dd022e168200fcb230276007a02bc827105a21c403d87d3087213cc5268a5102e22fc42218c9516460c1435c864d01ca034c01a873703e215fc11482510396015a01ac2dd0f022b12008c07b087226ac4f68a4f14da2a34591830309e61ae416084a1094a12ac1cf810d00c2004401a864d1512272c0af8ab9045500d6069871d0ad216a416e87370bd100060ce800100d5009e24680e90b4a15145448a851396295c64a822d09e6075c43981d30ad500060ce8003106a209c4168007004e1694074848d00021b8c2e985f700da21cc03e8b7b18d22e441ad8035094a029422584b7155e07b40974035891a03a401a8a4d14a205c464a807f00e201940658225038e179203fc6b905ba054201ac48d01d213cc3c3842f006a01c403281d31bfd00d624680e9006a15340c1807e806b03a40f78323044a075c0b5892f006901fe01f842f0a9a01fc58d864314d622a434e8b2080fb00fc0018835104e20b40ce8007004e0004371806d10e617dc2e9848d01d216944118a6d00fa128425284ab066e1c8403f807100ca020c28080890d3a0bba044ca9d0dea288436982a11512282c1ae4083807e20b4413878b08961eb454e8b170d3a069c4548a2e80ff1ae454e82dd171228842b482a10bb60d7468686d280fb293c4e7848d09e61e1c217807d00e201940e6887f0bc901f653689cf0d7200d454e82dd03a228842b481ef00e7178c128406d807e1b0c050804582021dca000c03f033a000c41a8007004e123407485a500da1b0c0508001012a040c0a184fd0562061c022829301dd01b601f800310e6067441a8007004e12342d2882d104e208c03989cf149e29b403f84a109de1294255833700fa1c8431e864100da1ae203fc48d09e61e1c217807d0d3a069c39e8515033621fc128407d81d219445a8864c80e703a42d28b7b18d22e445ed86ff016901b603280711356273c03e896100da01ca03ec1ed0246062c0e3824e80e7215447d811480db1a7432140578c56066c2808520806b1ae407a400380060332015c21d03b1000e06e803f000e00d402b806d095e1d3c04d8107001612340748003087213cc5278a4d14a22dec6348c0517e2110c64a816100560e740bf8ba70ee61b8c5b8866f0ca100ae24680e9087212bc2798a4f18d205845268c0516f62944176855109be00ac3538483039e35cc1168299131e05ec6328855024e06645c18235171222944c0405781ba00fc01a809b020e001c005848d01d2000c21c807d0fba056403d84af025a13cc5278a4d14a231a4602844300e6058402b8b870fa209fa03ec107091e0bb421c855101d213040ac84af025a13cc5278a4d16f6301408f822b0dce22dc43f4035806a037203bc03f018600cc43381970c0e0cd42cf4057895e337a024cc0518ee0e1c2f58583131d00d601f8035000e24fc024874b1ab2247c5b88d3c809300fc01a8007000624fc5d3804917ae105c04f8459123602fa024c03f119a22c448d80f8806b)))) (q (q (ReplayFast.packedGroup 6 0x1c010800b0872000c25780db0ed22b2c56a8acf1722220c4eb897514ae2a44002825304aa1e1c27986cb034a123423d87f3137a109400e85bf069e29741bf401d8f6a000200dc001002204b439880070042002c21c8003095e036c03d801b0bae174400e802d153a00ac43687f309e6293c5288c690886058404c402b8fa21f2c015402d8002001c010800b0872004425780db034e34e44d681de805700042e885d7153a16645c486cb1076009e549897514f5006e000800b00f600440968731000e008421c8003095e036c3b48acb15aa2b3c5c8888313ae27d452b8a91186200140f082531a721e1c27986cb0e160554046847b06a6297417f400b807e001c03a8d2b000200fc00380750006036c015801b05da3064005804d0dc6009a005c001000600ac00d800700ea21942dc8011025a28c401084af15aa2b3c4eb8a91186204e469c800a8057001c03a805a803700fc0008011000e01d4518801b0dc6172c013c5c909aa350c012c03f00ea371c464401d800217442eb812d000e008400180d501ce16b442a8b9b13a62a442f4852b0735006e000812d000e008400184af01b61da45658ad51722275c4ba8a5704aa04e469c8787034a023406a80e715c625a46b24011807e001c007c85700a22192004c001000e250401040078026014c00080110006001c00985a501b617240748041082600243b48ad5159e220c580887700360c7c190867f196a05143ca40098002000c00380110b4a172407484130026010400487270e5a003c43b8afd160e2dec6348b91110625d42b78545003a009403186ad03da02bc25d810a804b00043968727000603a42e480db0f2a211400fc17b0c85007600080030b92047c39680e908261de43bb83210b1206141ac801d04820bc400f400f800200fc39687270e62000c00380110b4a172407484130026010400487c90f9e003c3bd867f153e29f452f8b11114e00942b785450b260c7c02e88ad138e320450385c0804b00042e4800315122a1c4e58a1d023e3202007c001000e1f3c3e4872d0e4e000c00885a50b9203a420980130082002406d8321001e124c00d8a890ade15142c48025003a01bc03182fd18562ebc3dc86d0804b000400183210e5a03a44d589af16f631a44e18359030a0bcc120801f848e0e0200ec0010e5a1c9c39880db097e1e545108a690c8614dc28480471705006e00080030b9203a420980db1106282c4ba835905e60be417d838302420d12008c001007e002400380130006169401d80530b9203a40088acb172215142be801b013a00cc4338cc50c0a150429f82e908822b9200dc001007e004c02985c900061694074801115962e442a28b7b17b6047c5678b0115aa275c4418c69172a00ec0038731004a006c49e8877104620b42f0801d0dca0c6c3328398803b000400180e90b92169406d877b016a320421881a5136e32ea00dc0010026014c2e480030b4a03a40088acb172215142c1802515aa220c6348b7b0012001c3e487cf0986051433f4011800200fc00980530b922e5401d80db0ed224f439087330035002600380130012014c00087d300f6036c001886d002616942e480e9116a0104329841310ee13fc5108b0517f21da45ad8b148013000401f800700f61f4c00180130b4a036c01d8b9500a61724074893d0ca61404008886700361c843b48acb159e2e445808c310a8a21dc2b587e50011006e01f866514450046000800301d217242d280db0e621aa43b440078002004c060805308a624f40038003057e196c01f80c115ed003e00080e90b9205845018a09180a27241158247048a260a003c03f0725000e000803f000e000c06d800f0042012c60c80f301f6161421c873100f612bc0968011019228646d182930dc6013456a8acf1106275c4fa8a57152230c40f0819505fe13cc365870b07e2118452e4011800212bc06d85c90ed22b5444189d714ae0504279400f8002001c00180db0026014c2e4801101da1cc43b48acb15aa2b3c5bd888313ae25d45488b01003604b404286cb0b9a17bc2f68711021e003c53785bd003a01bc0318a48803b00042e480070006036c6b684bf068a053c14f81c90279003e00080db0b921cc43b48ad513ae04b42e68acf15221b2c0018975110632d4007806f0f29006e000803f00d22e5465388df009d004601f8001002601a402980070006036c3e9807b0022006c042801f15aa2b3c44189f5160230c443b870b0b6e1d1457b842b0cb6007200fc001007e001c009806900a6172406d87690e42007c32d8af6803f00fc034801d0b4613d446f8c0c803b00fc27d84cb02dd006e01f8069172a00cc4338d17194d0046000803f000601ec3e9801300a6172406d87310ed22b2c56a8acf16f6220c4eb8c311ada12fc28a83df10fe00442508b95025a0532008c0010006036c25f806900a635b42e48007194e13ec22d842b029e0d14069822a800b000406d806315a1000e0038003007e047406288ab17de224c15580ba8007031400280030192004404a809d005a314c0704011800200fc0028007018a000c0648b6510c213545b482e1174230ba002c03f000a03240098156800b00043988005025a031425780db0b921da456a8acf13ae2a4461881391a721b2c00989290022025a009c94300010046432800b800200fc06d882315ba) (q (ReplayFast.packedGroup 5 0x2fc42218c951aea2c8c0ef870b1916190c16289e10eb5004600085c901b61da43908c871216001c03d8003002205e46b689ab13522dec0af8229145a039406981eb137630ac12e82c5025606846d44011800e10e400e8a2116f6004200ac2c312a6294409a8a18802300042e48003137a2a740bd8a2c8017004c01f800e800f000c0038066801300042e480031902288400487230e52006a004c5ef0bda14ac0114007800e004c01f80751a55001e0058007091a0042003c00300aa0004003800b002601d400487290e46000c06d85c901d225046428097002a007c1ea8179023e27144e38bf1150e35d40f081dd007201944d18c2b1916160c27f859c803f000407485c9000600745bd8c69172236046bf822b153a190c00f89df137e16fc1538164803b000400180db1356293c27984a30952286c640899f028e190a00ac03f000201d462b842b004a22cc1f188df1b8e08cc32d81928013002c001800900060154000803f01b6001c005801300ea1724074876915962b3c5bd8c6917222a446c0822b02c2321404b801d0afe07d43698865104607f42f3812b0029007600085c901d2036c3b48acb16f608ac1168d81023e2b3c6188a91172231a4566807500060074293801f0b7e219441185e70bde169c095850f0aca04940e387a70d01007e00080e90b920d742b7878f0f2e147200ec00101d2036c2e48769159631a40b08b7b045635fc5678a9100ea000c32189bf0f1e16fc43287ad104617bc2f3812b1249006e00f80a68017000400380131282002a008c00300a9002e01f80c51b8e2d7c15780ba8013123402a400787520002001c03f000e000c5ef809310f5001609f80008007000401f800b000e008400884af00061cc4096801b012e00742eb85d10012166400285bf0b5621ec411802703f90026000803f0036002400e85c909aa0e5c07f4005800200fc00880db000e0084001800b087200144f4801d0ba2175c0968731095e289c2cc8a9d162200ac3f981a505862e6c5b089d1108200ca002c001000a00742e485d7002204b40038021001610e400184af01b600d40d38d39005a273c4e8817100de018c17d8c6917e229341ac81dd0f0e0c7c1044035800200742e885d70e62001c010800b0872000c00884af0b322a7401a87f309e600ac5268171027100d6000803f003a175c2e88a27162200440968731000e00840058439095e06941618b9b16c227443d28033914e2602015c4f3149e31a408881cf18550016000801d0ba217242eb8731000e008400584390006004425780db01aa039c42a8b9b13a205c45f88a4d000a07743c38208803b0004008812d0e62) (ReplayFast.packedGroup 4 0x24246804b1b46196c244847d0016172406d890b190e190c640801588062d7c0258007111e103c19c80ba8023000401f894100260024246804b1b4619241e240098002001c00585c90872000c00480e9002200545658ad516f631a452b8d81023e35fc27989530946288452f89bd0052056c2854015800203a400385c90872000c06d890b190e00544d58a4f003a254c0bc811f052a054c01c89c700de018c4d18a071bbd005600085c9190e036c4858769002203a4003843900062dec6348b911b0235fc0b082eb0c862a742cc85bf137e2e2450688410a1600a42ce84a30bb2177c27980491499004600080e9000e172421c80db00f6054c0088acb15aa2b3c63489f514ae30c40b084f312a61c2c2518c8112a209fa008c001000e172406d807b02a603a421c80031216321c00e8b7b18d235fc11581610c862a742cc89bf0f1e16fc32e87ad0f9602642b5837113e50026000803f1282000c0048d9f04c22e7c449865b1236231a004c00b002603ec0048107005e0042004c001000e01ec21c80db15962b545678b7b110627d452b8a91186235d46b684f312a61c2c25186d113ba0aa417f837d06f60022008c007002603ec03d81070096002c21c801101160052008c0010b92321c06d890b000e01ec21c800300220f5c25184f314a2))) (q (ReplayFast.packedGroup 3 0x3c2003c013000b09a4001c00300ce000c02a800100120014246894301e5001601f80010012000c2e4801317be024c06f857d019e1d6463f8525000e03cc074843901b62504002816300f6002c25084f3149e294452a8b7b18d22e445f88c9517f208ac0b0859d03be15ac3b486d90cf61f2c16e400b807e10f4301854f001a167a004c001007e004c4a0800b001212340258da30cb600540008009000e10e4009848d01f601ec06d801115aa220c0f0821d159e30c438581df1aea2a444fa8acb1722122423e800b0b92000c368813705fe0b1c16286bd14ba1ad433687290a4e1f6c2f34011800200fc00889410026) (q (ReplayFast.packedGroup 2 0xc5c160800b09e629346028d97070d002e0008003000a0024074848d0b92003400c8457000e01d4040831900160244018800f045a12bc398812d1a6207bc1f58d970379003e002800100060024246801901021cc42e489c116f605c45658b9b0ed206840f4400d807e001c007400b8002250400240098006) (ReplayFast.packedGroup 1 0x1c000800310f50006000803f17bd000e04980018006016400180170002000c0028009091a001c006812d095e0064040845700ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700083 : (runProg 6 (evenMask 217) (s700083,get4 s700083 0) p700083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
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
  intro h24 h40 h60 h64 h80 h94 h109 h116 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u124 := (R Z3914 u60 60)
  have good : Claims4 f s700083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2738,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z643 u9 9),Z3525,(R Z643 u9 9),(R Z643 u9 9)⟩,(R Z1340 u94 94),Z2024⟩,⟨⟨Z175,(R (R Z2890 u118 118) u128 128),Z175,Z175⟩,⟨(R u80 Z821 80),Z3671,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1508,Z2195⟩,⟨⟨Z292,(R (R Z3205 u118 118) u128 128),Z292,Z292⟩,⟨(R Z1012 u24 24),Z3829,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1724,Z2350⟩,⟨⟨Z475,Z3363,Z475,Z475⟩,(R Z1170 u24 24),Z1874,(R u113 Z2511 113)⟩⟩,⟨⟨⟨Z61,Z2759,Z61,Z61⟩,⟨Z690,Z3560,Z690,Z690⟩,(R u89 Z1379 89),Z2068⟩,⟨⟨Z193,(R Z2997 u121 121),Z193,Z193⟩,⟨Z901,Z3708,Z901,Z901⟩,Z1553,Z2236⟩,⟨⟨Z314,Z3254,Z314,Z314⟩,⟨Z1046,Z3866,Z1046,Z1046⟩,(R Z1762 u97 97),Z2382⟩,⟨⟨Z512,Z3425,Z512,Z512⟩,Z1200,(R (R Z1923 u97 97) u109 109),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2806,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z737,Z3602,Z737,Z737⟩,(R u124 Z1427 124),(R u41 Z2090 41)⟩,⟨⟨(R u65 Z233 65),(R u124 Z3082 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z936,Z3752,Z936,Z936⟩,Z1573,(R u124 Z2265 124)⟩,⟨⟨Z341,(R u64 Z3280 64),Z341,Z341⟩,⟨Z1083,Z3890,Z1083,Z1083⟩,Z1798,Z2402⟩,⟨⟨(R Z562 u73 73),Z3451,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1243,Z1955,(R u113 Z2616 113)⟩⟩,⟨⟨⟨Z148,Z2830,Z148,Z148⟩,⟨(R u80 Z805 80),Z3641,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u25 Z1453 25),(R u105 Z2148 105)⟩,⟨⟨Z263,Z3140,Z263,Z263⟩,⟨Z971,Z3774,Z971,Z971⟩,Z1597,Z2300⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3327,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1124,Z3915,Z1124,Z1124⟩,Z1832,Z2435⟩,⟨⟨(R Z591 u16 16),Z3496,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u89 Z1277 89),Z1993,(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z658,Z3533,Z658,Z658⟩,(R u25 Z1344 25),Z2028⟩,⟨⟨Z180,Z2966,Z180,Z180⟩,⟨(R u80 Z825 80),Z3679,(R u80 Z825 80),(R u80 Z825 80)⟩,Z1512,(R u105 Z2200 105)⟩,⟨⟨Z297,(R (R (R Z3210 u94 94) u118 118) u128 128),Z297,Z297⟩,⟨Z1026,Z3842,Z1026,Z1026⟩,Z1730,Z2368⟩,⟨⟨Z479,Z3394,Z479,Z479⟩,Z1174,Z1881,(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2791,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z694 u16 16),Z3569,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1392,Z2072⟩,⟨⟨(R u1 Z200 1),(R (R Z3021 u57 57) u60 60),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z908 u17 17),Z3718,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1558,(R Z2246 u60 60)⟩,⟨⟨Z318,(R Z3259 u128 128),Z318,Z318⟩,⟨Z1056,Z3870,Z1056,Z1056⟩,Z1771,Z2387⟩,⟨⟨Z520,Z3432,Z520,Z520⟩,Z1231,Z1931,(R u49 Z2578 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2815,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z741,Z3612,Z741,Z741⟩,Z1431,Z2117⟩,⟨⟨Z247,(R (R u124 (R Z3100 u116 116) 124) u128 128),Z247,Z247⟩,⟨Z944,Z3758,Z944,Z944⟩,Z1582,(R u124 Z2269 124)⟩,⟨⟨Z347,(R u64 (R Z3287 u60 60) 64),Z347,Z347⟩,⟨Z1101,Z3896,Z1101,Z1101⟩,Z1808,Z2413⟩,⟨⟨Z568,Z3456,Z568,Z568⟩,Z1247,Z1965,Z2635⟩⟩,⟨⟨⟨Z152,Z2834,Z152,Z152⟩,⟨(R u80 Z809 80),Z3651,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u25 Z1466 25),(R u105 Z2152 105)⟩,⟨⟨Z267,Z3158,Z267,Z267⟩,⟨(R Z986 u81 81),Z3793,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1605,Z2333⟩,⟨⟨(R u80 Z393 80),Z3332,(R u80 Z393 80),(R u80 Z393 80)⟩,(R (R Z1143 u94 94) u118 118),(R Z1841 u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z615,Z3506,Z615,Z615⟩,(R u25 Z1290 25),(R Z1999 u40 40),(R u49 Z2698 49)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2749,Z35,Z35⟩,⟨Z671,Z3539,Z671,Z671⟩,(R u25 Z1354 25),Z2059⟩,⟨⟨Z184,(R u124 Z2984 124),Z184,Z184⟩,⟨(R u80 Z829 80),Z3684,(R u80 Z829 80),(R u80 Z829 80)⟩,Z1516,(R u105 Z2210 105)⟩,⟨⟨Z303,(R u64 Z3221 64),Z303,Z303⟩,⟨(R Z1037 u116 116),Z3852,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1750,Z2372⟩,⟨⟨(R Z484 u9 9),Z3412,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1189,(R Z1896 u33 33),(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u80 Z701 80),Z3579,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1402,Z2076⟩,⟨⟨(R u1 Z211 1),(R u124 Z3031 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z923,Z3732,Z923,Z923⟩,Z1562,(R u124 Z2257 124)⟩,⟨⟨Z329,(R u64 Z3266 64),Z329,Z329⟩,⟨(R Z1068 u17 17),Z3875,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1782,Z2391⟩,⟨⟨Z530,Z3437,Z530,Z530⟩,Z1235,Z1941,(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2819,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z747 u16 16),Z3616,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1437,(R u41 Z2123 41)⟩,⟨⟨Z255,Z3105,Z255,Z255⟩,⟨Z954,Z3762,Z954,Z954⟩,Z1586,(R u41 Z2282 41)⟩,⟨⟨Z351,Z3319,Z351,Z351⟩,⟨Z1105,Z3902,Z1105,Z1105⟩,(R Z1817 u97 97),Z2417⟩,⟨⟨Z575,Z3463,Z575,Z575⟩,Z1252,(R Z1974 u118 118),Z2644⟩⟩,⟨⟨⟨Z156,(R u64 Z2842 64),Z156,Z156⟩,⟨(R u80 Z813 80),Z3656,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u89 Z1486 89),(R u41 Z2171 41)⟩,⟨⟨Z281,(R u64 Z3172 64),Z281,Z281⟩,⟨Z992,Z3813,Z992,Z992⟩,(R u64 Z1619 64),Z2341⟩,⟨⟨(R u80 Z399 80),Z3337,(R u80 Z399 80),(R u80 Z399 80)⟩,(R (R Z1147 u94 94) u118 118),(R Z1865 u116 116),(R u80 Z2479 80)⟩,⟨⟨Z622,Z3512,Z622,Z622⟩,(R u25 Z1294 25),Z2005,(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2753,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z679,Z3553,Z679,Z679⟩,(R u89 Z1369 89),Z2064⟩,⟨⟨Z188,(R u124 Z2988 124),Z188,Z188⟩,⟨Z896,Z3701,Z896,Z896⟩,Z1520,Z2228⟩,⟨⟨Z307,Z3249,Z307,Z307⟩,⟨(R Z1041 u116 116),Z3856,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1755,(R Z2376 u109 109)⟩,⟨⟨Z504,Z3418,Z504,Z504⟩,Z1196,Z1907,Z2548⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2802,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z722 u94 94),Z3591,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1411,Z2081⟩,⟨⟨(R u65 Z221 65),(R u124 Z3035 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z928,Z3741,Z928,Z928⟩,Z1569,(R u124 Z2261 124)⟩,⟨⟨Z333,(R u64 Z3273 64),Z333,Z333⟩,⟨Z1076,Z3881,Z1076,Z1076⟩,(R Z1789 u33 33),Z2398⟩,⟨⟨Z545,Z3445,Z545,Z545⟩,Z1239,(R Z1946 u40 40),(R u113 Z2612 113)⟩⟩,⟨⟨⟨Z139,Z2823,Z139,Z139⟩,⟨(R u80 Z753 80),Z3620,(R u80 Z753 80),(R u80 Z753 80)⟩,Z1441,Z2143⟩,⟨⟨Z259,(R Z3130 u57 57),Z259,Z259⟩,⟨Z967,Z3767,Z967,Z967⟩,Z1593,(R u41 Z2289 41)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3323,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1118 u24 24),Z3908,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1822,Z2428⟩,⟨⟨(R Z586 u16 16),Z3488,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1261 25),Z1988,Z2681⟩⟩,⟨⟨⟨Z160,Z2876,Z160,Z160⟩,⟨(R u80 Z817 80),Z3665,(R u80 Z817 80),(R u80 Z817 80)⟩,(R Z1497 u94 94),(R u41 Z2182 41)⟩,⟨⟨Z286,Z3176,Z286,Z286⟩,⟨Z1004,Z3825,Z1004,Z1004⟩,(R u80 Z1649 80),Z2345⟩,⟨⟨Z471,Z3341,Z471,Z471⟩,Z1164,(R Z1869 u116 116),(R u49 Z2495 49)⟩,⟨⟨Z633,Z3519,Z633,Z633⟩,(R u89 Z1318 89),Z2015,(R u113 Z2726 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2742,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z644 u9 9),Z3527,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1341,Z2025⟩,⟨⟨Z176,(R (R Z2891 u116 116) u128 128),Z176,Z176⟩,⟨(R u80 Z822 80),Z3672,(R u80 Z822 80),(R u80 Z822 80)⟩,Z1509,(R u105 Z2197 105)⟩,⟨⟨Z293,(R (R (R Z3206 u94 94) u118 118) u128 128),Z293,Z293⟩,⟨(R Z1014 u24 24),Z3830,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1725,Z2352⟩,⟨⟨Z476,Z3375,Z476,Z476⟩,(R Z1171 u24 24),Z1875,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2787,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z691,Z3561,Z691,Z691⟩,(R u89 Z1380 89),Z2069⟩,⟨⟨Z194,Z2999,Z194,Z194⟩,⟨Z902,Z3710,Z902,Z902⟩,Z1555,Z2238⟩,⟨⟨Z315,Z3255,Z315,Z315⟩,⟨Z1050,Z3867,Z1050,Z1050⟩,(R Z1763 u97 97),Z2384⟩,⟨⟨Z517,Z3427,Z517,Z517⟩,Z1228,Z1924,Z2575⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2807,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z738,Z3603,Z738,Z738⟩,Z1428,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u65 Z237 65),(R u124 Z3088 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z941,Z3753,Z941,Z941⟩,Z1576,(R u124 Z2266 124)⟩,⟨⟨Z342,(R u64 Z3284 64),Z342,Z342⟩,⟨(R Z1094 u81 81),Z3891,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1799,Z2403⟩,⟨⟨(R Z564 u73 73),Z3452,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1244,Z1957,(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z149,Z2831,Z149,Z149⟩,⟨(R u80 Z806 80),Z3644,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u25 Z1458 25),(R u105 Z2149 105)⟩,⟨⟨Z264,Z3146,Z264,Z264⟩,⟨Z980,Z3776,Z980,Z980⟩,Z1598,Z2329⟩,⟨⟨(R u80 Z387 80),Z3328,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1127,Z3916,Z1127,Z1127⟩,Z1834,(R u64 Z2438 64)⟩,⟨⟨(R u80 Z603 80),Z3500,(R u80 Z603 80),(R u80 Z603 80)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1994,(R u49 Z2692 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z666 u73 73) u109 109),Z3534,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u25 Z1345 25),Z2029⟩,⟨⟨Z181,(R (R Z2968 u57 57) u60 60),Z181,Z181⟩,⟨(R u80 Z826 80),Z3680,(R u80 Z826 80),(R u80 Z826 80)⟩,Z1513,(R u105 Z2207 105)⟩,⟨⟨Z299,Z3211,Z299,Z299⟩,⟨Z1029,Z3843,Z1029,Z1029⟩,(R Z1736 u33 33),Z2369⟩,⟨⟨(R Z480 u9 9),Z3395,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1178,Z1885,(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2792,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z695 u16 16),Z3572,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1394,Z2073⟩,⟨⟨(R u1 Z201 1),(R (R Z3023 u57 57) u60 60),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z920,Z3719,Z920,Z920⟩,Z1559,(R Z2247 u60 60)⟩,⟨⟨Z319,(R Z3260 u128 128),Z319,Z319⟩,⟨Z1057,Z3871,Z1057,Z1057⟩,Z1772,Z2388⟩,⟨⟨Z521,Z3433,Z521,Z521⟩,Z1232,Z1932,(R u49 Z2579 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z743,Z3613,Z743,Z743⟩,(R u124 Z1433 124),(R u41 Z2119 41)⟩,⟨⟨Z249,(R (R u124 Z3101 124) u128 128),Z249,Z249⟩,⟨Z945,Z3759,Z945,Z945⟩,Z1583,Z2271⟩,⟨⟨Z348,(R u64 (R Z3289 u60 60) 64),Z348,Z348⟩,⟨Z1102,Z3897,Z1102,Z1102⟩,Z1809,Z2414⟩,⟨⟨Z569,Z3458,Z569,Z569⟩,Z1248,Z1968,Z2638⟩⟩,⟨⟨⟨Z153,Z2836,Z153,Z153⟩,⟨(R u80 Z810 80),Z3652,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1471,(R u105 Z2153 105)⟩,⟨⟨Z272,(R u64 Z3160 64),Z272,Z272⟩,⟨(R Z988 u81 81),Z3794,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1606,Z2338⟩,⟨⟨(R u80 Z394 80),Z3333,(R u80 Z394 80),(R u80 Z394 80)⟩,(R Z1144 u118 118),(R Z1843 u40 40),(R u80 Z2465 80)⟩,⟨⟨Z618,Z3508,Z618,Z618⟩,(R u25 Z1291 25),(R Z2000 u40 40),(R u49 Z2699 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2750,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z676,Z3540,Z676,Z676⟩,(R u25 Z1355 25),Z2061⟩,⟨⟨Z185,(R u124 Z2985 124),Z185,Z185⟩,⟨Z883,Z3688,Z883,Z883⟩,Z1517,(R u105 Z2212 105)⟩,⟨⟨Z304,Z3226,Z304,Z304⟩,⟨(R Z1038 u116 116),Z3853,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1751,Z2373⟩,⟨⟨Z498,Z3413,Z498,Z498⟩,Z1190,(R Z1897 u33 33),(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2796,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u80 Z708 80),Z3581,(R u80 Z708 80),(R u80 Z708 80)⟩,Z1405,Z2078⟩,⟨⟨(R u1 Z212 1),(R u124 Z3032 124),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z924,Z3733,Z924,Z924⟩,Z1563,Z2258⟩,⟨⟨Z330,(R u64 Z3267 64),Z330,Z330⟩,⟨Z1070,Z3878,Z1070,Z1070⟩,Z1783,Z2392⟩,⟨⟨Z531,Z3439,Z531,Z531⟩,Z1236,Z1942,(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2820,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z748 u16 16),Z3617,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u124 Z1438 124),(R u41 Z2124 41)⟩,⟨⟨Z256,Z3109,Z256,Z256⟩,⟨Z955,Z3763,Z955,Z955⟩,Z1587,(R u41 Z2283 41)⟩,⟨⟨Z353,Z3320,Z353,Z353⟩,⟨Z1113,Z3903,Z1113,Z1113⟩,Z1818,Z2418⟩,⟨⟨Z579,Z3464,Z579,Z579⟩,Z1253,(R Z1975 u118 118),Z2647⟩⟩,⟨⟨⟨Z157,(R u64 Z2845 64),Z157,Z157⟩,⟨(R u80 Z814 80),Z3658,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u89 Z1490 89),(R u41 Z2172 41)⟩,⟨⟨Z282,(R u64 Z3173 64),Z282,Z282⟩,⟨Z993,Z3817,Z993,Z993⟩,(R (R Z1627 u16 16) u24 24),Z2342⟩,⟨⟨Z402,Z3338,Z402,Z402⟩,Z1148,Z1866,(R Z2482 u128 128)⟩,⟨⟨Z626,Z3514,Z626,Z626⟩,(R u25 Z1296 25),Z2006,(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2754,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z681,Z3555,Z681,Z681⟩,(R u89 Z1370 89),Z2065⟩,⟨⟨Z189,Z2989,Z189,Z189⟩,⟨Z897,Z3703,Z897,Z897⟩,Z1522,Z2230⟩,⟨⟨Z308,Z3250,Z308,Z308⟩,⟨Z1042,Z3857,Z1042,Z1042⟩,Z1757,(R Z2377 u109 109)⟩,⟨⟨(R Z507 u73 73),Z3420,(R Z507 u73 73),(R Z507 u73 73)⟩,Z1197,(R (R Z1918 u97 97) u109 109),(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2803,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z724,Z3595,Z724,Z724⟩,(R Z1416 u60 60),Z2082⟩,⟨⟨(R u65 Z226 65),Z3045,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z930 u81 81),Z3745,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1570,Z2262⟩,⟨⟨Z335,(R u64 Z3274 64),Z335,Z335⟩,⟨Z1077,Z3887,Z1077,Z1077⟩,(R Z1791 u33 33),Z2399⟩,⟨⟨Z547,Z3446,Z547,Z547⟩,Z1240,(R Z1947 u40 40),(R u113 Z2613 113)⟩⟩,⟨⟨⟨Z141,Z2827,Z141,Z141⟩,⟨(R u80 Z759 80),Z3632,(R u80 Z759 80),(R u80 Z759 80)⟩,Z1447,(R u105 Z2144 105)⟩,⟨⟨Z260,(R Z3131 u57 57),Z260,Z260⟩,⟨Z968,Z3769,Z968,Z968⟩,Z1594,(R u41 Z2293 41)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3324,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1119 u24 24),Z3909,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1826,(R Z2430 u109 109)⟩,⟨⟨(R Z587 u16 16),Z3491,(R Z587 u16 16),(R Z587 u16 16)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1989,(R u49 Z2682 49)⟩⟩,⟨⟨⟨Z161,(R (R (R Z2887 u116 116) u118 118) u128 128),Z161,Z161⟩,⟨(R u80 Z818 80),Z3666,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1502,(R u41 Z2183 41)⟩,⟨⟨Z287,Z3177,Z287,Z287⟩,⟨Z1005,Z3826,Z1005,Z1005⟩,(R (R Z1654 u94 94) u128 128),Z2347⟩,⟨⟨Z472,Z3343,Z472,Z472⟩,Z1165,(R Z1870 u116 116),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z634,Z3521,Z634,Z634⟩,(R u89 Z1322 89),Z2016,(R Z2731 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2743,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z646,Z3528,Z646,Z646⟩,(R u25 Z1342 25),Z2026⟩,⟨⟨Z177,(R (R (R Z2892 u116 116) u118 118) u128 128),Z177,Z177⟩,⟨(R u80 Z823 80),Z3674,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1510,(R u105 Z2198 105)⟩,⟨⟨Z294,(R (R Z3207 u94 94) u128 128),Z294,Z294⟩,⟨(R Z1015 u24 24),Z3831,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1726,Z2366⟩,⟨⟨Z477,Z3392,Z477,Z477⟩,(R Z1172 u24 24),Z1879,Z2522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2789,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z692 u16 16),Z3564,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u89 Z1382 89),Z2070⟩,⟨⟨(R u1 Z195 1),Z3019,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z903,Z3712,Z903,Z903⟩,Z1556,Z2241⟩,⟨⟨Z316,Z3256,Z316,Z316⟩,⟨Z1051,Z3868,Z1051,Z1051⟩,Z1765,Z2385⟩,⟨⟨Z518,Z3428,Z518,Z518⟩,Z1229,Z1929,(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2809,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z739,Z3608,Z739,Z739⟩,(R u124 Z1429 124),(R u105 Z2101 105)⟩,⟨⟨(R u65 Z239 65),(R u124 Z3094 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z942,Z3756,Z942,Z942⟩,Z1579,Z2267⟩,⟨⟨Z344,(R u64 (R Z3285 u60 60) 64),Z344,Z344⟩,⟨Z1095,Z3892,Z1095,Z1095⟩,Z1800,Z2405⟩,⟨⟨Z565,Z3454,Z565,Z565⟩,Z1245,Z1961,(R Z2626 u116 116)⟩⟩,⟨⟨⟨Z150,Z2832,Z150,Z150⟩,⟨(R u80 Z807 80),Z3647,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u25 Z1459 25),(R u105 Z2150 105)⟩,⟨⟨Z265,(R (R Z3156 u109 109) u121 121),Z265,Z265⟩,⟨Z982,Z3783,Z982,Z982⟩,Z1599,Z2331⟩,⟨⟨(R u80 Z388 80),Z3330,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1133,(R Z1839 u40 40),(R u64 Z2441 64)⟩,⟨⟨(R u80 Z604 80),Z3503,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1288,Z1997,(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2747,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3536,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u25 Z1352 25),Z2057⟩,⟨⟨Z182,(R (R Z2970 u57 57) u60 60),Z182,Z182⟩,⟨(R u80 Z827 80),Z3682,(R u80 Z827 80),(R u80 Z827 80)⟩,Z1514,(R u105 Z2208 105)⟩,⟨⟨Z300,(R u64 Z3219 64),Z300,Z300⟩,⟨Z1032,Z3847,Z1032,Z1032⟩,(R Z1737 u33 33),Z2370⟩,⟨⟨(R Z481 u9 9),Z3397,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1185,Z1886,(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z697 u16 16),Z3575,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1399,Z2074⟩,⟨⟨(R u1 Z206 1),(R Z3025 u57 57),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z921,Z3725,Z921,Z921⟩,Z1560,Z2254⟩,⟨⟨Z320,(R Z3261 u128 128),Z320,Z320⟩,⟨Z1058,Z3872,Z1058,Z1058⟩,Z1773,Z2389⟩,⟨⟨Z522,Z3434,Z522,Z522⟩,Z1233,Z1933,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z745 u16 16),Z3614,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u124 Z1435 124),(R u41 Z2121 41)⟩,⟨⟨Z250,(R (R u124 (R Z3103 u116 116) 124) u128 128),Z250,Z250⟩,⟨Z946,Z3760,Z946,Z946⟩,Z1584,(R u41 Z2277 41)⟩,⟨⟨Z349,Z3317,Z349,Z349⟩,⟨Z1103,Z3898,Z1103,Z1103⟩,Z1811,Z2415⟩,⟨⟨Z573,Z3460,Z573,Z573⟩,Z1250,(R Z1971 u118 118),Z2640⟩⟩,⟨⟨⟨Z154,Z2839,Z154,Z154⟩,⟨(R u80 Z811 80),Z3653,(R u80 Z811 80),(R u80 Z811 80)⟩,(R u89 Z1484 89),Z2169⟩,⟨⟨Z276,(R u64 Z3162 64),Z276,Z276⟩,⟨Z989,Z3800,Z989,Z989⟩,(R u64 Z1610 64),Z2339⟩,⟨⟨(R u80 Z396 80),Z3335,(R u80 Z396 80),(R u80 Z396 80)⟩,(R (R Z1145 u94 94) u118 118),(R Z1844 u40 40),(R u80 Z2474 80)⟩,⟨⟨Z620,Z3509,Z620,Z620⟩,(R u25 Z1292 25),(R Z2001 u40 40),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2751,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z677,Z3542,Z677,Z677⟩,Z1366,Z2062⟩,⟨⟨Z186,(R u124 Z2986 124),Z186,Z186⟩,⟨Z894,Z3697,Z894,Z894⟩,Z1518,Z2221⟩,⟨⟨Z305,Z3237,Z305,Z305⟩,⟨(R Z1039 u116 116),Z3854,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1752,Z2374⟩,⟨⟨Z501,Z3415,Z501,Z501⟩,Z1192,Z1900,(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u80 Z710 80),Z3582,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1406,Z2079⟩,⟨⟨(R u1 Z213 1),(R u124 Z3033 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z926,Z3735,Z926,Z926⟩,Z1567,(R u124 Z2259 124)⟩,⟨⟨Z331,(R u64 Z3268 64),Z331,Z331⟩,⟨Z1071,Z3879,Z1071,Z1071⟩,Z1784,Z2396⟩,⟨⟨(R Z536 u9 9),Z3441,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1237,Z1943,(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2821,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z749 u16 16),Z3618,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u124 Z1439 124),(R u41 Z2126 41)⟩,⟨⟨Z257,(R Z3126 u57 57),Z257,Z257⟩,⟨(R Z960 u17 17),Z3764,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1588,(R u41 Z2287 41)⟩,⟨⟨Z354,Z3321,Z354,Z354⟩,⟨(R Z1116 u24 24),Z3904,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1820,Z2425⟩,⟨⟨Z580,Z3465,Z580,Z580⟩,(R u25 Z1256 25),(R Z1976 u118 118),(R Z2650 u60 60)⟩⟩,⟨⟨⟨Z158,(R u64 Z2851 64),Z158,Z158⟩,⟨(R u80 Z815 80),Z3660,(R u80 Z815 80),(R u80 Z815 80)⟩,(R u89 Z1491 89),(R u41 Z2174 41)⟩,⟨⟨Z283,(R u64 Z3174 64),Z283,Z283⟩,⟨Z998,Z3821,Z998,Z998⟩,(R u80 Z1638 80),Z2343⟩,⟨⟨Z459,Z3339,Z459,Z459⟩,Z1161,(R Z1867 u116 116),(R u49 Z2490 49)⟩,⟨⟨Z627,Z3515,Z627,Z627⟩,Z1314,Z2011,(R u113 Z2724 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2755,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z688,Z3557,Z688,Z688⟩,(R u89 Z1371 89),Z2066⟩,⟨⟨Z190,Z2990,Z190,Z190⟩,⟨Z898,Z3704,Z898,Z898⟩,Z1523,Z2232⟩,⟨⟨Z309,Z3251,Z309,Z309⟩,⟨Z1044,Z3861,Z1044,Z1044⟩,(R Z1760 u97 97),(R Z2378 u109 109)⟩,⟨⟨(R Z509 u73 73),Z3422,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1198,(R (R Z1919 u97 97) u109 109),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2804,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z735,Z3598,Z735,Z735⟩,(R Z1418 u60 60),(R u41 Z2085 41)⟩,⟨⟨(R u65 Z227 65),(R Z3051 u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z933 u81 81),Z3747,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1571,(R u124 Z2263 124)⟩,⟨⟨Z336,(R u64 Z3278 64),Z336,Z336⟩,⟨Z1078,Z3888,Z1078,Z1078⟩,Z1796,Z2400⟩,⟨⟨Z557,Z3447,Z557,Z557⟩,Z1241,(R Z1948 u40 40),(R u113 Z2614 113)⟩⟩,⟨⟨⟨Z146,Z2828,Z146,Z146⟩,⟨Z776,Z3637,Z776,Z776⟩,(R u25 Z1448 25),(R u105 Z2146 105)⟩,⟨⟨Z261,Z3133,Z261,Z261⟩,⟨Z969,Z3771,Z969,Z969⟩,Z1595,(R u41 Z2294 41)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3325,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1121 u24 24),Z3910,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1827,(R Z2432 u109 109)⟩,⟨⟨(R Z588 u16 16),Z3493,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u89 Z1272 89),Z1991,(R u49 Z2686 49)⟩⟩,⟨⟨⟨Z173,(R (R (R Z2888 u116 116) u118 118) u128 128),Z173,Z173⟩,⟨(R u80 Z819 80),Z3668,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1503,(R u41 Z2185 41)⟩,⟨⟨Z289,Z3183,Z289,Z289⟩,⟨Z1009,Z3827,Z1009,Z1009⟩,Z1712,Z2348⟩,⟨⟨Z473,Z3347,Z473,Z473⟩,Z1166,Z1871,(R u113 Z2506 113)⟩,⟨⟨(R Z639 u9 9),Z3522,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u89 Z1323 89),Z2017,Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2744,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z647,Z3531,Z647,Z647⟩,(R u25 Z1343 25),Z2027⟩,⟨⟨Z179,Z2946,Z179,Z179⟩,⟨(R u80 Z824 80),Z3675,(R u80 Z824 80),(R u80 Z824 80)⟩,Z1511,(R u105 Z2199 105)⟩,⟨⟨Z295,(R (R (R Z3208 u94 94) u118 118) u128 128),Z295,Z295⟩,⟨Z1018,Z3832,Z1018,Z1018⟩,Z1727,Z2367⟩,⟨⟨Z478,Z3393,Z478,Z478⟩,(R Z1173 u24 24),Z1880,(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2790,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z693 u16 16),Z3568,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u89 Z1383 89),Z2071⟩,⟨⟨(R u1 Z199 1),(R (R Z3020 u57 57) u60 60),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z907 u17 17),Z3716,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1557,(R Z2244 u60 60)⟩,⟨⟨Z317,(R Z3258 u128 128),Z317,Z317⟩,⟨Z1052,Z3869,Z1052,Z1052⟩,Z1770,Z2386⟩,⟨⟨Z519,Z3430,Z519,Z519⟩,Z1230,Z1930,(R u49 Z2577 49)⟩⟩,⟨⟨⟨Z113,Z2813,Z113,Z113⟩,⟨Z740,Z3609,Z740,Z740⟩,(R u124 Z1430 124),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z244,(R (R u124 (R Z3099 u116 116) 124) u128 128),Z244,Z244⟩,⟨Z943,Z3757,Z943,Z943⟩,Z1581,(R u124 Z2268 124)⟩,⟨⟨Z345,(R u64 (R Z3286 u60 60) 64),Z345,Z345⟩,⟨Z1100,Z3893,Z1100,Z1100⟩,Z1801,Z2408⟩,⟨⟨Z567,Z3455,Z567,Z567⟩,Z1246,Z1963,Z2634⟩⟩,⟨⟨⟨Z151,Z2833,Z151,Z151⟩,⟨(R u80 Z808 80),Z3649,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u25 Z1464 25),(R u105 Z2151 105)⟩,⟨⟨Z266,(R (R Z3157 u109 109) u121 121),Z266,Z266⟩,⟨(R Z983 u81 81),Z3791,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1600,Z2332⟩,⟨⟨(R u80 Z390 80),Z3331,(R u80 Z390 80),(R u80 Z390 80)⟩,(R Z1142 u94 94),(R Z1840 u40 40),(R u64 Z2447 64)⟩,⟨⟨(R u80 Z608 80),Z3505,(R u80 Z608 80),(R u80 Z608 80)⟩,(R u25 Z1289 25),(R Z1998 u40 40),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2748,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R (R Z670 u73 73) u109 109),Z3538,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u25 Z1353 25),Z2058⟩,⟨⟨Z183,(R u124 Z2983 124),Z183,Z183⟩,⟨(R u80 Z828 80),Z3683,(R u80 Z828 80),(R u80 Z828 80)⟩,Z1515,(R u105 Z2209 105)⟩,⟨⟨Z302,(R u64 Z3220 64),Z302,Z302⟩,⟨Z1036,Z3849,Z1036,Z1036⟩,Z1749,Z2371⟩,⟨⟨(R Z483 u9 9),Z3399,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1187,Z1887,(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u80 Z699 80),Z3577,(R u80 Z699 80),(R u80 Z699 80)⟩,Z1400,Z2075⟩,⟨⟨(R u1 Z207 1),(R u124 Z3030 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z922,Z3726,Z922,Z922⟩,Z1561,(R u124 Z2255 124)⟩,⟨⟨Z328,(R Z3262 u128 128),Z328,Z328⟩,⟨(R Z1067 u17 17),Z3874,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1775,Z2390⟩,⟨⟨Z529,Z3436,Z529,Z529⟩,Z1234,Z1934,(R u49 Z2587 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2818,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z746 u16 16),Z3615,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u124 Z1436 124),(R u41 Z2122 41)⟩,⟨⟨Z251,(R (R u124 (R Z3104 u116 116) 124) u128 128),Z251,Z251⟩,⟨Z953,Z3761,Z953,Z953⟩,Z1585,(R u41 Z2281 41)⟩,⟨⟨Z350,Z3318,Z350,Z350⟩,⟨Z1104,Z3901,Z1104,Z1104⟩,(R Z1815 u97 97),Z2416⟩,⟨⟨Z574,Z3462,Z574,Z574⟩,Z1251,(R Z1973 u118 118),Z2641⟩⟩,⟨⟨⟨Z155,Z2840,Z155,Z155⟩,⟨(R u80 Z812 80),Z3654,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u89 Z1485 89),Z2170⟩,⟨⟨Z277,Z3167,Z277,Z277⟩,⟨Z991,Z3810,Z991,Z991⟩,(R u64 Z1613 64),Z2340⟩,⟨⟨(R u80 Z397 80),Z3336,(R u80 Z397 80),(R u80 Z397 80)⟩,(R (R Z1146 u94 94) u118 118),Z1859,(R u80 Z2476 80)⟩,⟨⟨Z621,Z3510,Z621,Z621⟩,(R u25 Z1293 25),(R Z2002 u40 40),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2752,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z678,Z3543,Z678,Z678⟩,(R u89 Z1368 89),Z2063⟩,⟨⟨Z187,(R u124 Z2987 124),Z187,Z187⟩,⟨Z895,Z3699,Z895,Z895⟩,Z1519,Z2223⟩,⟨⟨Z306,Z3248,Z306,Z306⟩,⟨(R Z1040 u116 116),Z3855,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1754,Z2375⟩,⟨⟨Z503,Z3417,Z503,Z503⟩,Z1195,Z1901,(R u49 Z2532 49)⟩⟩,⟨⟨⟨Z88,Z2801,Z88,Z88⟩,⟨(R u80 Z712 80),Z3589,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1408,Z2080⟩,⟨⟨Z218,(R u124 Z3034 124),Z218,Z218⟩,⟨Z927,Z3738,Z927,Z927⟩,Z1568,Z2260⟩,⟨⟨Z332,(R u64 Z3272 64),Z332,Z332⟩,⟨Z1072,Z3880,Z1072,Z1072⟩,(R Z1786 u33 33),Z2397⟩,⟨⟨(R Z538 u9 9),Z3443,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1238,(R Z1945 u40 40),Z2600⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2822,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 Z752 80),Z3619,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u124 Z1440 124),(R u41 Z2127 41)⟩,⟨⟨Z258,(R Z3127 u57 57),Z258,Z258⟩,⟨(R Z962 u17 17),Z3765,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1589,(R u41 Z2288 41)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3322,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1117 u24 24),Z3907,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1821,Z2427⟩,⟨⟨Z581,Z3467,Z581,Z581⟩,(R u25 Z1257 25),Z1977,(R Z2652 u60 60)⟩⟩,⟨⟨⟨Z159,(R (R Z2863 u24 24) u40 40),Z159,Z159⟩,⟨(R u80 Z816 80),Z3661,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u89 Z1492 89),(R u41 Z2181 41)⟩,⟨⟨Z285,Z3175,Z285,Z285⟩,⟨Z1003,Z3823,Z1003,Z1003⟩,(R u80 Z1640 80),Z2344⟩,⟨⟨Z470,Z3340,Z470,Z470⟩,Z1163,(R Z1868 u116 116),(R u49 Z2491 49)⟩,⟨⟨Z632,Z3517,Z632,Z632⟩,(R u89 Z1316 89),Z2013,(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z689,Z3559,Z689,Z689⟩,(R u89 Z1378 89),Z2067⟩,⟨⟨Z192,Z2991,Z192,Z192⟩,⟨Z899,Z3706,Z899,Z899⟩,Z1525,Z2234⟩,⟨⟨Z310,Z3253,Z310,Z310⟩,⟨Z1045,Z3865,Z1045,Z1045⟩,(R Z1761 u97 97),(R Z2380 u109 109)⟩,⟨⟨(R Z510 u73 73),Z3424,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1199,(R (R Z1922 u97 97) u109 109),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2805,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z736,Z3601,Z736,Z736⟩,Z1425,(R u41 Z2086 41)⟩,⟨⟨(R u65 Z232 65),(R u124 Z3081 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z934 u81 81),Z3749,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1572,Z2264⟩,⟨⟨Z340,(R u64 Z3279 64),Z340,Z340⟩,⟨Z1082,Z3889,Z1082,Z1082⟩,Z1797,Z2401⟩,⟨⟨(R Z559 u73 73),Z3449,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1242,(R Z1950 u40 40),(R u113 Z2615 113)⟩⟩,⟨⟨⟨Z147,Z2829,Z147,Z147⟩,⟨(R u80 Z804 80),Z3639,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u25 Z1452 25),(R u105 Z2147 105)⟩,⟨⟨Z262,Z3135,Z262,Z262⟩,⟨Z970,Z3773,Z970,Z970⟩,Z1596,(R u41 Z2295 41)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3326,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1122,Z3911,Z1122,Z1122⟩,Z1828,(R Z2434 u109 109)⟩,⟨⟨(R Z590 u16 16),Z3495,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u89 Z1273 89),Z1992,(R u49 Z2687 49)⟩⟩,⟨⟨⟨Z174,(R (R Z2889 u116 116) u118 118),Z174,Z174⟩,⟨(R u80 Z820 80),Z3670,(R u80 Z820 80),(R u80 Z820 80)⟩,Z1504,(R u41 Z2186 41)⟩,⟨⟨Z291,Z3190,Z291,Z291⟩,⟨(R Z1010 u24 24),Z3828,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1723,Z2349⟩,⟨⟨Z474,Z3361,Z474,Z474⟩,(R Z1169 u24 24),Z1873,(R u113 Z2507 113)⟩,⟨⟨(R Z640 u9 9),Z3524,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u89 Z1324 89),Z2018,Z2737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700083 ok700083)
