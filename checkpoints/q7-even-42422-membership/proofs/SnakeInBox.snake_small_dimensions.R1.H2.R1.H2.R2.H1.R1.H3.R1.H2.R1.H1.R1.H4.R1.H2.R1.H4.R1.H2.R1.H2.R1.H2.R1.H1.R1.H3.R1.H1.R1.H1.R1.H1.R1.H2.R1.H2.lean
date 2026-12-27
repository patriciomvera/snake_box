import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s700027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358969585) (lf 57349) (lf 57349)) (lf 10551816850382935736334) (lf 136901614297241) (lf 69825364418591)) (node (node (lf 40134925950981) (lf 3424537) (lf 40134925950981) (lf 40134925950981)) (lf 127004935774343) (lf 69823216672799) (lf 15503777959)) (node (node (lf 112711552868493) (lf 3473729) (lf 112711552868493) (lf 112711552868493)) (lf 792728653582860428) (lf 15503794375) (lf 140203907735783)) (node (node (lf 47830433718279) (lf 3211631) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 16175079569) (lf 13872496542763149099064))) (node (node (node (lf 2483200005) (lf 9482770506747171569856) (lf 2483200005) (lf 2483200005)) (lf 8191210140077751713934) (lf 4094124075) (lf 23623114846)) (node (node (lf 92919001391241) (lf 3473695) (lf 92919001391241) (lf 92919001391241)) (lf 10920940896786378440740) (lf 140200551833775) (lf 108807751456828358694338600)) (node (node (lf 9961448981879698046982) (lf 3539273) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 11142328850567594852366) (lf 12101532535098123517960) (lf 1657386792662171752)) (node (node (lf 48932092846101) (lf 3342709) (lf 48932092846101) (lf 48932092846101)) (lf 16443154581) (lf 6376054807) (lf 1702428837122228282))) (node (node (node (lf 1006706695) (lf 3391749) (lf 1006706695) (lf 1006706695)) (lf 29140078370853) (lf 35738222026797) (lf 1925351)) (node (node (lf 80396297311661228071944203) (lf 3244331) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 25841543503883) (lf 141300197744817) (lf 1126030764498567338)) (node (node (lf 11745353871) (lf 3473749) (lf 11745353871) (lf 11745353871)) (lf 8781505959783715651726) (lf 1495254455082893380) (lf 139104933028069)) (node (node (lf 7969822190145161576596) (lf 3244411) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416639127) (lf 66526426865689) (lf 1153060609606975708))) (node (node (node (lf 11208351879) (lf 3408145) (lf 11208351879) (lf 11208351879)) (lf 1026919682362613892) (lf 95509714830349899919687724) (lf 134155788124324)) (node (node (lf 42334217674763) (lf 3309875) (lf 42334217674763) (lf 42334217674763)) (lf 1053944578930204810) (lf 55531042086981) (lf 68726792233005)) (node (node (lf 6493974569610265067656) (lf 3514795) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 1071978770662473870) (lf 136905775440055)) (node (node (lf 1279055281267048460) (lf 1376296) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 66524816023605) (lf 1827019) (lf 141304358985951)))) (node (node (node (node (lf 1106053) (lf 141304358772929) (lf 1106053) (lf 1106053)) (lf 10551960982613777367054) (lf 101716973658265) (lf 17114603743)) (node (node (lf 40134926082057) (lf 3162395) (lf 40134926082057) (lf 40134926082057)) (lf 1035927981128999046) (lf 106115691405471) (lf 62129454243881)) (node (node (lf 918828891447050372) (lf 3178821) (lf 918828891447050372) (lf 918828891447050372)) (lf 95119165653132) (lf 1646665) (lf 140203907735727)) (node (node (lf 10256777044239291965446) (lf 3375473) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 7852204085) (lf 5973385285) (lf 141303956283609))) (node (node (node (lf 9463472261) (lf 3162371) (lf 9463472261) (lf 9463472261)) (lf 106113677910161) (lf 4228341787) (lf 15101305049)) (node (node (lf 7379382255801213173892) (lf 3260709) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101716168335525) (lf 9371810785588751548590) (lf 7315742795)) (node (node (lf 87420906365063) (lf 3293515) (lf 87420906365063) (lf 87420906365063)) (lf 131403519221927) (lf 1663051) (lf 202317723697256)) (node (node (lf 10330573028832560988168) (lf 3277175) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 3825655847) (lf 1777753) (lf 140204713140411))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (lf 10773348927599370633253) (lf 68723570860077) (lf 7852597349)) (node (node (lf 13624254603) (lf 3391789) (lf 13624254603) (lf 13624254603)) (lf 10994736881380318601226) (lf 141300197695649) (lf 68726792478797)) (node (node (lf 1224988445433233416) (lf 3211609) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 106114751783085) (lf 1495254455082844172) (lf 136355885383860)) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (lf 16577388711) (lf 66526426767385) (lf 2089087))) (node (node (node (lf 7305658333200028598407) (lf 3522833) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 25841275035655) (lf 69823350956091) (lf 7047274567)) (node (node (lf 3020038157) (lf 3178809) (lf 3020038157) (lf 3020038157)) (lf 33538124898317) (lf 11953940565910847266820) (lf 69826572574827)) (node (node (lf 5704458261) (lf 3228003) (lf 5704458261) (lf 5704458261)) (lf 132503030800529) (lf 1679505) (lf 139654554501302)) (node (node (lf 1279055281267048460) (lf 1638472) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 35737953443865) (lf 1663131) (lf 140204310388927)))) (node (node (node (node (lf 1089541) (lf 141304224686305) (lf 1089541) (lf 1089541)) (lf 105014031999119) (lf 136902151184553) (lf 2089183)) (node (node (lf 92919001325703) (lf 3293467) (lf 92919001325703) (lf 92919001325703)) (lf 31338833174537) (lf 140200686117047) (lf 62129454227529)) (node (node (lf 25839664226315) (lf 3342661) (lf 25839664226315) (lf 25839664226315)) (lf 61027123585067) (lf 57730333745221) (lf 16040943791)) (node (node (lf 100065759912070) (lf 3482023) (lf 100065759912070) (lf 100065759912070)) (lf 3557072917) (lf 5704818709) (lf 9445854497302812229816))) (node (node (node (lf 10000375941) (lf 3227907) (lf 10000375941) (lf 10000375941)) (lf 123708011454617) (lf 8254873627) (lf 15101272225)) (node (node (lf 1812045835) (lf 3260711) (lf 1812045835) (lf 1812045835)) (lf 6789194545579406164104) (lf 35738356260921) (lf 7449960491)) (node (node (lf 10671497359) (lf 3490125) (lf 10671497359) (lf 10671497359)) (lf 131403384971431) (lf 13758980235) (lf 68727597867109)) (node (node (lf 119307280507029) (lf 3424633) (lf 119307280507029) (lf 119307280507029)) (lf 4228309015) (lf 66526426882121) (lf 17114816747))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (lf 95119098552453) (lf 68723839311925) (lf 7315693637)) (node (node (lf 13624500363) (lf 3359023) (lf 13624500363) (lf 13624500363)) (lf 102815948431499) (lf 1153027620231053472) (lf 62129722662989)) (node (node (lf 149534722326536) (lf 3293535) (lf 149534722326536) (lf 149534722326536)) (lf 97318524493969) (lf 1958091) (lf 69827109511255)) (node (node (lf 102815008776331) (lf 3539325) (lf 102815008776331) (lf 102815008776331)) (lf 35737953558569) (lf 136904298930329) (lf 69826975227967))) (node (node (node (lf 40133315338247) (lf 3293461) (lf 40133315338247) (lf 40133315338247)) (lf 56628003266567) (lf 35738356146207) (lf 7449927719)) (node (node (lf 5167489029) (lf 3244349) (lf 5167489029) (lf 5167489029)) (lf 11068532865973856059428) (lf 125907840311429) (lf 69826572574767)) (node (node (lf 10182981059645284720644) (lf 3391845) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 450613) (lf 1974497) (lf 66528306077785)) (node (node (lf 34636696870935) (lf 2031736) (lf 34636696870935) (lf 34636696870935)) (lf 94300641436780481776877608) (lf 16980386013) (lf 9445881521099733975230)))) (node (node (node (node (lf 4630585349) (lf 141303956250817) (lf 4630585349) (lf 4630585349)) (lf 8191075032088930599054) (lf 9150449853405433594008) (lf 1843297)) (node (node (lf 92918464454789) (lf 3473693) (lf 92918464454789) (lf 92918464454789)) (lf 57728185999397) (lf 105015911243935) (lf 66528037642313)) (node (node (lf 25840603750411) (lf 3342663) (lf 25840603750411) (lf 25840603750411)) (lf 61027123585039) (lf 12101532535098123534404) (lf 17114718383)) (node (node (lf 31337759301653) (lf 3195253) (lf 31337759301653) (lf 31337759301653)) (lf 12416622741) (lf 5973401623) (lf 2056315))) (node (node (node (lf 13221666949) (lf 3293443) (lf 13221666949) (lf 13221666949)) (lf 1008911880453079192) (lf 12550758555) (lf 876647)) (node (node (lf 5033287691) (lf 3457321) (lf 5033287691) (lf 5033287691)) (lf 828759099802173576) (lf 175926223028280) (lf 109412288176133265261412394)) (node (node (lf 11745222795) (lf 3227987) (lf 11745222795) (lf 11745222795)) (lf 131403384938639) (lf 15772246155) (lf 68727329169461)) (node (node (lf 119307817394325) (lf 3539321) (lf 119307817394325) (lf 119307817394325)) (lf 7986405399) (lf 66526963769429) (lf 1711436586065756220))) (node (node (node (lf 10134560903) (lf 3211535) (lf 10134560903) (lf 10134560903)) (lf 125905424130181) (lf 4094074925) (lf 6778560549)) (node (node (lf 24740152582155) (lf 3162419) (lf 24740152582155) (lf 24740152582155)) (lf 129205167055019) (lf 46734412161093) (lf 62129722466349)) (node (node (lf 10805715085) (lf 3408225) (lf 10805715085) (lf 10805715085)) (lf 132503030849681) (lf 1630351) (lf 13798705064517816729654)) (node (node (lf 1812111373) (lf 3539327) (lf 1812111373) (lf 1812111373)) (lf 66524279136297) (lf 1827037) (lf 14093884496544902529086))) (node (node (node (lf 13745036271621) (lf 3277079) (lf 13745036271621) (lf 13745036271621)) (lf 96218610196615) (lf 69823216705583) (lf 108203214782563847118569510)) (node (node (lf 112709673787531) (lf 3350935) (lf 112709673787531) (lf 112709673787531)) (lf 11068532865973856010252) (lf 125358017388676) (lf 13503584176538450182190)) (node (node (lf 1237015) (lf 3309929) (lf 1237015) (lf 1237015)) (lf 1499317) (lf 13758963857) (lf 13872496543863466164312)) (node (lf 34636696838159) (lf 106115288719513) (lf 1826911) (lf 141304359002361))))) (node (node (node (node (node (lf 90117) (lf 141304358969569) (lf 90117) (lf 90117)) (lf 10551960965571011592206) (lf 106115288703145) (lf 1576329145255452758)) (node (node (lf 22541666230281) (lf 3473689) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360903) (lf 69823216607263) (lf 1108016365720617126)) (node (node (lf 112711552835717) (lf 3506497) (lf 112711552835717) (lf 112711552835717)) (lf 96768634470564) (lf 13490512007) (lf 16175194343)) (node (node (lf 30238650327047) (lf 3244399) (lf 30238650327047) (lf 30238650327047)) (lf 4094107701) (lf 1080987069563076752) (lf 136905775554777))) (node (node (node (lf 4630683653) (lf 9482770506746634698944) (lf 4630683653) (lf 4630683653)) (lf 88521357598865) (lf 4094124059) (lf 193520556818520)) (node (node (lf 110511187435657) (lf 3522847) (lf 110511187435657) (lf 110511187435657)) (lf 10920940888539839889416) (lf 140200551833759) (lf 1925227)) (node (node (lf 87420906365067) (lf 3162443) (lf 87420906365067) (lf 87420906365067)) (lf 11142328850567594819598) (lf 13490512069) (lf 1657386792662171752)) (node (node (lf 48932092846089) (lf 3211639) (lf 48932092846089) (lf 48932092846089)) (lf 1098979476296204436) (lf 7986667591) (lf 1702429936633856058))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (lf 24741763391493) (lf 4362575931) (lf 15705358564)) (node (node (lf 9597722763) (lf 3260715) (lf 9597722763) (lf 9597722763)) (lf 58827026571307) (lf 141300197744801) (lf 68727060930667)) (node (node (lf 1187857) (lf 3359063) (lf 1187857) (lf 1187857)) (lf 8781505959783715618958) (lf 1495237412451287052) (lf 139104933028021)) (node (node (lf 7969822186296669536392) (lf 3277179) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819292311) (lf 66526963769417) (lf 140754468946140))) (node (node (node (lf 11208417415) (lf 3440913) (lf 11208417415) (lf 11208417415)) (lf 1026919682631049348) (lf 1564735) (lf 1892455)) (node (node (lf 1140957189) (lf 3326259) (lf 1140957189) (lf 1140957189)) (lf 1053944579064422538) (lf 46734412128261) (lf 110016382146554406048989228)) (node (node (lf 1220629) (lf 3539297) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 1679561) (lf 139654621749478)) (node (node (lf 156132396138508) (lf 1409068) (lf 156132396138508) (lf 156132396138508)) (lf 31339638497305) (lf 2056415) (lf 141304358887647)))) (node (node (node (node (lf 1138821) (lf 141304224751857) (lf 1138821) (lf 1138821)) (lf 88521357615247) (lf 136901614280873) (lf 15101321375)) (node (node (lf 79791760605869319544422404) (lf 3195163) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1035927981531652230) (lf 140200686117051) (lf 66527500755017)) (node (node (lf 918828891648401540) (lf 3227973) (lf 918828891648401540) (lf 918828891648401540)) (lf 96768634421388) (lf 48933166964805) (lf 16175194287)) (node (node (lf 87421443301511) (lf 3408241) (lf 87421443301511) (lf 87421443301511)) (lf 4094074917) (lf 7852466261) (lf 136905641107641))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 123708011454623) (lf 8254906427) (lf 141302345474265)) (node (node (lf 7379454313395251101828) (lf 3309861) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 92919941079177) (lf 9371810785588751548574) (lf 7315742763)) (node (node (lf 96216999387271) (lf 3342667) (lf 96216999387271) (lf 96216999387271)) (lf 131404458762415) (lf 58829040082955) (lf 17248952559)) (node (node (lf 10330573028832560971784) (lf 3309943) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 3825655831) (lf 53332287348809) (lf 16980599019))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (lf 10773348927599102173188) (lf 8389107771) (lf 7047258181)) (node (node (lf 10403045515) (lf 3457325) (lf 10403045515) (lf 10403045515)) (lf 102816082665643) (lf 869299194036617376) (lf 68726792478765)) (node (node (lf 1224988445433233416) (lf 3293529) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 97318524526737) (lf 13758931085) (lf 138554908639412)) (node (node (lf 2080595979) (lf 3416479) (lf 2080595979) (lf 2080595979)) (lf 16577388695) (lf 103972048106303450790821912) (lf 69827243663455))) (node (node (node (lf 1122313) (lf 3178773) (lf 1122313) (lf 1122313)) (lf 56628003282983) (lf 35738356211759) (lf 7047274535)) (node (node (lf 5167521805) (lf 3211577) (lf 5167521805) (lf 5167521805)) (lf 59927477723179) (lf 11953940565911115702276) (lf 62129856929839)) (node (node (lf 46730922074117) (lf 3260771) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607889) (lf 1843401) (lf 2039929)) (node (node (lf 156134677839884) (lf 1671244) (lf 156134677839884) (lf 156134677839884)) (lf 66524816023593) (lf 2056347) (lf 140204310257855)))) (node (node (node (node (lf 872488965) (lf 141304224686273) (lf 872488965) (lf 872488965)) (lf 122606218043535) (lf 136902151184537) (lf 1826975)) (node (node (lf 110511187370119) (lf 3326235) (lf 110511187370119) (lf 110511187370119)) (lf 57728185999399) (lf 106115691307167) (lf 62129454227497)) (node (node (lf 17043571204103) (lf 3211591) (lf 17043571204103) (lf 17043571204103)) (lf 61026049810447) (lf 48933166948361) (lf 17114718439)) (node (node (lf 100066162565254) (lf 3506545) (lf 100066162565254) (lf 100066162565254)) (lf 7852171301) (lf 7852433429) (lf 1121531563521802424))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 123708011454609) (lf 12819325099) (lf 9445746397716005191840)) (node (node (lf 2885787659) (lf 3326247) (lf 2885787659) (lf 2885787659)) (lf 828759099802173604) (lf 1441187619047702584) (lf 8255266891)) (node (node (lf 11745239183) (lf 3539277) (lf 11745239183) (lf 11745239183)) (lf 131404458746027) (lf 129206375243915) (lf 68727597867093)) (node (node (lf 101715094462601) (lf 3449251) (lf 101715094462601) (lf 101715094462601)) (lf 7986470967) (lf 48934106505241) (lf 17114816699))) (node (node (node (lf 4765048839) (lf 3178761) (lf 4765048839) (lf 4765048839)) (lf 125905692598437) (lf 4362575917) (lf 7315693605)) (node (node (lf 7453250302387237781643) (lf 3457327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167038635) (lf 9445602264933327044768) (lf 62129722662957)) (node (node (lf 9731956873) (lf 3318163) (lf 9731956873) (lf 9731956873)) (lf 132503030849705) (lf 1663119) (lf 69827109511223)) (node (node (lf 10671579275) (lf 3359103) (lf 10671579275) (lf 10671579275)) (lf 35737953558553) (lf 136903761928345) (lf 69826975096895))) (node (node (node (lf 22541666164743) (lf 3326229) (lf 22541666164743) (lf 22541666164743)) (lf 10847144912192706764806) (lf 69823350956079) (lf 7986798663)) (node (node (lf 42334217674757) (lf 3277117) (lf 42334217674757) (lf 42334217674757)) (lf 11068532857727317475340) (lf 125358017413317) (lf 69826438324271)) (node (node (lf 99516071190661) (lf 3424613) (lf 99516071190661) (lf 99516071190661)) (lf 483381) (lf 1843345) (lf 66528306077753)) (node (node (lf 34636696870927) (lf 2064508) (lf 34636696870927) (lf 34636696870927)) (lf 94300641436780481776877592) (lf 16980353229) (lf 9445881521099197104318)))) (node (node (node (node (lf 1409392645) (lf 141303956119745) (lf 1409392645) (lf 1409392645)) (lf 8191210140627843104918) (lf 9150418326558640242840) (lf 193520556818520)) (node (node (lf 92919001325701) (lf 3490077) (lf 92919001325701) (lf 92919001325701)) (lf 57727112224777) (lf 140200551866543) (lf 66528037642281)) (node (node (lf 25840603750407) (lf 3408201) (lf 25840603750407) (lf 25840603750407)) (lf 11142112669538808283150) (lf 12101460469257547055112) (lf 1974385)) (node (node (lf 31337759301641) (lf 3228021) (lf 31337759301641) (lf 31337759301641)) (lf 16443187381) (lf 52232775720983) (lf 69827377979499))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (lf 1008911880453079184) (lf 16845856939) (lf 194620672491620)) (node (node (lf 2885902347) (lf 3506473) (lf 2885902347) (lf 2885902347)) (lf 828759099802157192) (lf 175926223011896) (lf 16846282987)) (node (node (lf 96217938911367) (lf 3277139) (lf 96217938911367) (lf 96217938911367)) (lf 7010555477762724118670) (lf 1679437) (lf 13724936103172250435636)) (node (node (lf 119307817394313) (lf 3162491) (lf 119307817394313) (lf 119307817394313)) (lf 93696104730989123407757334) (lf 53332287332377) (lf 1711436586065690684))) (node (node (node (lf 11208302727) (lf 3244303) (lf 11208302727) (lf 11208302727)) (lf 99517413499013) (lf 68723570810925) (lf 107598678076773038304034852)) (node (node (lf 42332338626571) (lf 3195187) (lf 42332338626571) (lf 42332338626571)) (lf 129204361715851) (lf 55530505183301) (lf 68726792429645)) (node (node (lf 11879456909) (lf 3440993) (lf 11879456909) (lf 11879456909)) (lf 106114751766697) (lf 1958111) (lf 13798732086115580952630)) (node (node (lf 4093861909) (lf 1179664) (lf 4093861909) (lf 4093861909)) (lf 66524279136281) (lf 1810635) (lf 14093884496544902398014))) (node (node (node (lf 22541129293829) (lf 3293463) (lf 22541129293829) (lf 22541129293829)) (lf 127005338443943) (lf 69823216705567) (lf 16577847527)) (node (node (lf 112711552835723) (lf 3375425) (lf 112711552835723) (lf 112711552835723)) (lf 97318390292645) (lf 56630687899719) (lf 140203907735787)) (node (node (lf 17044108140551) (lf 3391851) (lf 17044108140551) (lf 17044108140551)) (lf 1532085) (lf 15101173905) (lf 13872496543863466164280)) (node (lf 52228882882575) (lf 136902151184567) (lf 69825498701911) (lf 141304359002353))))) (node (node (node (node (node (lf 90119) (lf 141304358969537) (lf 90119) (lf 90119)) (lf 10551960982613777399830) (lf 106115288703129) (lf 1576312652513853470)) (node (node (lf 40133852274697) (lf 3490073) (lf 40133852274697) (lf 40133852274697)) (lf 127005875364007) (lf 96114251522628260181950494) (lf 66528037642343)) (node (node (lf 918813498284261508) (lf 3522881) (lf 918813498284261508) (lf 918813498284261508)) (lf 792728653582860428) (lf 15503777927) (lf 132507192058031)) (node (node (lf 47830836371463) (lf 3285391) (lf 47830836371463) (lf 47830836371463)) (lf 3825639461) (lf 712789) (lf 136905775554745))) (node (node (node (lf 4630814725) (lf 9482770504547611443392) (lf 4630814725) (lf 4630814725)) (lf 106113677910169) (lf 8254890043) (lf 23623114840)) (node (node (lf 110512261177481) (lf 3178789) (lf 110512261177481) (lf 110512261177481)) (lf 10920940896786378440712) (lf 140200551768223) (lf 7449976939)) (node (node (lf 96216999387275) (lf 3244363) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510351) (lf 13490512009) (lf 202317723713644)) (node (node (lf 10330428896601853558792) (lf 3228023) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1499191) (lf 5839052823) (lf 140204713140459))) (node (node (node (lf 2617319431) (lf 3424517) (lf 2617319431) (lf 2617319431)) (lf 55528357437477) (lf 68723839311931) (lf 1876069)) (node (node (lf 10403029131) (lf 3309867) (lf 10403029131) (lf 10403029131)) (lf 58827026554891) (lf 106115288670369) (lf 62129722712141)) (node (node (lf 9346855575561) (lf 3490135) (lf 9346855575561) (lf 9346855575561)) (lf 8781505959233624260750) (lf 12249124496039062568972) (lf 136905641205941)) (node (node (lf 7969822190145161576584) (lf 3309947) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16577454263) (lf 53332287234073) (lf 139105000128732))) (node (node (node (lf 13355901063) (lf 3457297) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 35738356244527) (lf 7449944167)) (node (node (lf 24740152582149) (lf 3424567) (lf 24740152582149) (lf 24740152582149)) (lf 1417261) (lf 55530505150469) (lf 110016824868412175078228012)) (node (node (lf 1677893637) (lf 3162467) (lf 1677893637) (lf 1677893637)) (lf 106114751733905) (lf 1843405) (lf 139654621749430)) (node (node (lf 156134677889044) (lf 1425454) (lf 156134677889044) (lf 156134677889044)) (lf 66524279119913) (lf 1826971) (lf 140204578889967)))) (node (node (node (node (lf 1138823) (lf 141304224751841) (lf 1138823) (lf 1138823)) (lf 87421577519247) (lf 136901614280857) (lf 17114603743)) (node (node (lf 84122371432583) (lf 3244315) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 106115691372719) (lf 57731273269289)) (node (node (lf 1171471) (lf 3260741) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 57730333745223) (lf 17114718443)) (node (node (lf 100615985504407) (lf 3441009) (lf 100615985504407) (lf 100615985504407)) (lf 4094074901) (lf 5973385237) (lf 1153058410315284696))) (node (node (node (lf 11074084997) (lf 3195139) (lf 11074084997) (lf 11074084997)) (lf 106113677861009) (lf 3959775259) (lf 17248821469)) (node (node (lf 1138699) (lf 3326245) (lf 1138699) (lf 1138699)) (lf 97318121824393) (lf 9371806279240076607646) (lf 8255299691)) (node (node (lf 9731956871) (lf 3391821) (lf 9731956871) (lf 9731956871)) (lf 105015105904807) (lf 181426532737034) (lf 140753663541424)) (node (node (lf 84122774184073) (lf 3342711) (lf 84122774184073) (lf 84122774184073)) (lf 7986421815) (lf 66526963769431) (lf 139105067163835))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (lf 10773348927599370608644) (lf 35738221977645) (lf 7047258149)) (node (node (lf 11476787339) (lf 3506477) (lf 11476787339) (lf 11476787339)) (lf 96218878664843) (lf 1153027620231119024) (lf 59930564993069)) (node (node (lf 149534722342924) (lf 3211615) (lf 149534722342924) (lf 149534722342924)) (lf 132503030849709) (lf 990904631520952460) (lf 2023543)) (node (node (lf 3959676955) (lf 3473789) (lf 3959676955) (lf 3959676955)) (lf 9076653869361651826838) (lf 136904298930377) (lf 69827243663423))) (node (node (node (lf 13745036271623) (lf 3195157) (lf 13745036271623) (lf 13745036271623)) (lf 30239321546759) (lf 35738356211743) (lf 7986864231)) (node (node (lf 42334217707533) (lf 3277113) (lf 42334217707533) (lf 42334217707533)) (lf 59927477723173) (lf 112713432342661) (lf 69826572574823)) (node (node (lf 5704425477) (lf 3309923) (lf 5704425477) (lf 5704425477)) (lf 8855234388183685070992) (lf 1974473) (lf 66528440295513)) (node (node (lf 1302559) (lf 1835104) (lf 1302559) (lf 1302559)) (lf 66524816023577) (lf 1126021967398912154) (lf 9445881521099734106334)))) (node (node (node (node (lf 1409359877) (lf 141304224555201) (lf 1409359877) (lf 1409359877)) (lf 122608365592727) (lf 136901614182553) (lf 17114587295)) (node (node (lf 110512261111943) (lf 3375389) (lf 110512261111943) (lf 110512261111943)) (lf 57727112241161) (lf 140200686117039) (lf 66527500738633)) (node (node (lf 25839664226311) (lf 3260743) (lf 25839664226311) (lf 25839664226311)) (lf 61027123585063) (lf 57729259970569) (lf 140203773452463)) (node (node (lf 1253401) (lf 3539313) (lf 1253401) (lf 1253401)) (lf 7852171285) (lf 12544308436063486509076) (lf 1153058410315055288))) (node (node (node (lf 13221601413) (lf 3260675) (lf 13221601413) (lf 13221601413)) (lf 864779649745617040) (lf 12819325083) (lf 843877)) (node (node (lf 1812062219) (lf 3408169) (lf 1812062219) (lf 1812062219)) (lf 792726454291169416) (lf 1441187619047702584) (lf 8255266859)) (node (node (lf 96217938911371) (lf 3162451) (lf 96217938911371) (lf 96217938911371)) (lf 131403384971407) (lf 1925323) (lf 68727597867061)) (node (node (lf 119307280507017) (lf 3473785) (lf 119307280507017) (lf 119307280507017)) (lf 3691307031) (lf 66526426882073) (lf 2072701))) (node (node (node (lf 79187223900077411688054791) (lf 3358987) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 99517145063557) (lf 68723839311917) (lf 7852564549)) (node (node (lf 1155085) (lf 3506479) (lf 1155085) (lf 1155085)) (lf 129204227498123) (lf 1153027619828400288) (lf 68727060930637)) (node (node (lf 11879456911) (lf 3342687) (lf 11879456911) (lf 11879456911)) (lf 106114751783057) (lf 1827015) (lf 69826975162455)) (node (node (lf 12550660251) (lf 3383707) (lf 12550660251) (lf 12550660251)) (lf 66524816023607) (lf 136354476007624) (lf 69826438225983))) (node (node (node (lf 40133852209159) (lf 3162391) (lf 40133852209159) (lf 40133852209159)) (lf 10847144912193109417990) (lf 69823350956063) (lf 7986798631)) (node (node (lf 5167751181) (lf 3211583) (lf 5167751181) (lf 5167751181)) (lf 11068532865973856059404) (lf 112163609419908) (lf 69826438291503)) (node (node (lf 10201768068) (lf 3424615) (lf 10201768068) (lf 10201768068)) (lf 483383) (lf 1974417) (lf 66528305946681)) (node (node (lf 52228882915343) (lf 2080894) (lf 52228882915343) (lf 52228882915343)) (lf 94300641405253634983526424) (lf 139103322218701) (lf 9445881518900173848766)))) (node (node (node (node (lf 2483134469) (lf 141303419248833) (lf 2483134469) (lf 2483134469)) (lf 8191210140627843104910) (lf 1531963) (lf 193520556818520)) (node (node (lf 110511187370117) (lf 3522845) (lf 110511187370117) (lf 110511187370117)) (lf 57728185999369) (lf 140200551866527) (lf 62129453998121)) (node (node (lf 9961376916589078724614) (lf 3424585) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 11142328850567594852390) (lf 12101532526851584983048) (lf 62129856946281)) (node (node (lf 31337759285257) (lf 3277173) (lf 31337759285257) (lf 31337759285257)) (lf 12148056213) (lf 6376054855) (lf 69827377979451))) (node (node (node (lf 7231862348606289805445) (lf 3326211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1008911880453030032) (lf 16845856923) (lf 1892581)) (node (node (lf 5033385995) (lf 3522857) (lf 5033385995) (lf 5033385995)) (lf 1400875) (lf 106115691389089) (lf 16040943787)) (node (node (lf 10671480967) (lf 3293523) (lf 10671480967) (lf 10671480967)) (lf 8781505959783715651750) (lf 42336231399437) (lf 13724918087123332661300)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308727) (lf 66526426865737) (lf 1711436585663037500))) (node (node (node (lf 13355786375) (lf 3293455) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 8389107765) (lf 16443547845)) (node (node (lf 3020005387) (lf 3227955) (lf 3020005387) (lf 3020005387)) (lf 837765199746654346) (lf 42336097181701) (lf 68726792429613)) (node (node (lf 10805715081) (lf 3473761) (lf 10805715081) (lf 10805715081)) (lf 97318390276241) (lf 1958031) (lf 140204444672231)) (node (node (lf 4093861901) (lf 1245208) (lf 4093861901) (lf 4093861901)) (lf 35737953542185) (lf 2056413) (lf 14093884496544365527102))) (node (node (node (lf 40133315338245) (lf 3326231) (lf 40133315338245) (lf 40133315338245)) (lf 100616656707719) (lf 34638307647519) (lf 16040911015)) (node (node (lf 95117487743109) (lf 3408193) (lf 95117487743109) (lf 95117487743109)) (lf 97318390292621) (lf 47833655336967) (lf 16175194347)) (node (node (lf 30238650343447) (lf 3178861) (lf 30238650343447) (lf 30238650343447)) (lf 1532087) (lf 16174915729) (lf 13872496543863466033208)) (node (lf 52231030431767) (lf 101717107875993) (lf 53332690001951) (lf 141304359002337))))) (node (node (node (node (node (lf 141837671120900) (lf 141304358904001) (lf 141837671120900) (lf 141837671120900)) (lf 10551960982613777399822) (lf 136902151184565) (lf 1576329145188270110)) (node (node (lf 40134926016521) (lf 3522841) (lf 40134926016521) (lf 40134926016521)) (lf 127005338427527) (lf 106115691405487) (lf 62129454243913)) (node (node (lf 918828891648401546) (lf 3547567) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768634470540) (lf 126457260597382) (lf 17114734831)) (node (node (lf 10256777044238889312262) (lf 3309935) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 3825639445) (lf 22683500628) (lf 136905775325369))) (node (node (node (lf 78582687194285503361908741) (lf 9482761497348356702400) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123705863954585) (lf 4228341803) (lf 15101321437)) (node (node (lf 110512261243017) (lf 3227941) (lf 110512261243017) (lf 110512261243017)) (lf 10920940896786378424328) (lf 7084410014100092207262) (lf 8255283307)) (node (node (lf 9731956875) (lf 3260747) (lf 9731956875) (lf 9731956875)) (lf 97318524477583) (lf 972888033719779464) (lf 202317723713640)) (node (node (lf 10330573011789929414664) (lf 3252619) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 4228325431) (lf 103367511432038939215052822) (lf 17114833147))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (lf 55528894341157) (lf 4094124077) (lf 7315726437)) (node (node (lf 11476770955) (lf 3326251) (lf 11476770955) (lf 11476770955)) (lf 10994736881380184383498) (lf 141300197695665) (lf 62129722712109)) (node (node (lf 1224988445433233416) (lf 3178841) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 97318524526761) (lf 1495254455082893324) (lf 139104664461493)) (node (node (lf 7969822190145161560200) (lf 3342715) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12282290327) (lf 66526963769369) (lf 140754468896988))) (node (node (node (lf 13356032135) (lf 3490065) (lf 13356032135) (lf 13356032135)) (lf 30239724216359) (lf 35738356244511) (lf 7986815079)) (node (node (lf 42332338626565) (lf 3506487) (lf 42332338626565) (lf 42332338626565)) (lf 59926403964965) (lf 55531042021381) (lf 1957999)) (node (node (lf 3556974613) (lf 3195235) (lf 3556974613) (lf 3556974613)) (lf 132504104607913) (lf 1974477) (lf 136356019617974)) (node (node (lf 156134677889036) (lf 1572928) (lf 156134677889036) (lf 156134677889036)) (lf 66524279119897) (lf 2056395) (lf 140204578889919)))) (node (node (node (node (lf 9262121092) (lf 141304224751809) (lf 9262121092) (lf 9262121092)) (lf 105014032031895) (lf 106115288604825) (lf 140202833862815)) (node (node (lf 92918464454791) (lf 3277083) (lf 92918464454791) (lf 92918464454791)) (lf 57727112241189) (lf 106115691372703) (lf 66528037642341)) (node (node (lf 17043571204107) (lf 3293509) (lf 17043571204107) (lf 17043571204107)) (lf 34637770743847) (lf 57729259986953) (lf 140203773485231)) (node (node (lf 100615985488007) (lf 3457393) (lf 100615985488007) (lf 100615985488007)) (lf 7852236853) (lf 7852433477) (lf 1153058410315284664))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 123705863905425) (lf 8254873643) (lf 17248821465)) (node (node (lf 1006739467) (lf 3211559) (lf 1006739467) (lf 1006739467)) (lf 101716168335497) (lf 1581121) (lf 7449960523)) (node (node (lf 96217938927759) (lf 3457357) (lf 96217938927759) (lf 96217938927759)) (lf 96218744414351) (lf 1679563) (lf 2007157)) (node (node (lf 101715094462613) (lf 3408249) (lf 101715094462613) (lf 101715094462613)) (lf 4228309031) (lf 53332287348761) (lf 16980598971))) (node (node (node (lf 2617434119) (lf 3358983) (lf 2617434119) (lf 2617434119)) (lf 99517413531813) (lf 4362575925) (lf 7852630117)) (node (node (lf 11476885643) (lf 3522861) (lf 11476885643) (lf 11476885643)) (lf 129204361732267) (lf 1153027620231119008) (lf 68727060930661)) (node (node (lf 149534722342920) (lf 3244383) (lf 149534722342920) (lf 149534722342920)) (lf 106114751783081) (lf 1663175) (lf 69827109511271)) (node (node (lf 1270046982769172490) (lf 3506557) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 1515577) (lf 123709622395033) (lf 69827243532351))) (node (node (node (lf 22541129293831) (lf 3277077) (lf 22541129293831) (lf 22541129293831)) (lf 56628540153895) (lf 69823350956087) (lf 7449927751)) (node (node (lf 3020005381) (lf 3178813) (lf 3020005381) (lf 3020005381)) (lf 11068316684945203691532) (lf 125907571875973) (lf 62129856897071)) (node (node (lf 5704687637) (lf 3342691) (lf 5704687637) (lf 5704687637)) (lf 8855301943827497320592) (lf 1646737) (lf 66528440295481)) (node (node (lf 17044242358287) (lf 1966192) (lf 17044242358287) (lf 17044242358287)) (lf 66524279021593) (lf 15101305037) (lf 9445881521099734106302)))) (node (node (node (node (lf 2483101701) (lf 141303956250849) (lf 2483101701) (lf 2483101701)) (lf 7010483411371519295630) (lf 7084382990303170461848) (lf 17114587295)) (node (node (lf 84122371432581) (lf 3391773) (lf 84122371432581) (lf 84122371432581)) (lf 31338833158153) (lf 140200686117023) (lf 57731139051561)) (node (node (lf 25840603766799) (lf 3293511) (lf 25840603766799) (lf 25840603766799)) (lf 61026049777679) (lf 57730333745161) (lf 16040911023)) (node (node (lf 13745439023113) (lf 3178869) (lf 13745439023113) (lf 13745439023113)) (lf 12416622757) (lf 6376071255) (lf 1153058410180837560))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (lf 1008894837821472912) (lf 16845889723) (lf 876645)) (node (node (lf 2885804043) (lf 3424553) (lf 2885804043) (lf 2885804043)) (lf 828755251310133384) (lf 175926223028284) (lf 7181262891)) (node (node (lf 10671480971) (lf 3195219) (lf 10671480971) (lf 10671480971)) (lf 131404458746023) (lf 1663115) (lf 66528306045013)) (node (node (lf 119309428007063) (lf 3506553) (lf 119309428007063) (lf 119309428007063)) (lf 7986405415) (lf 53332287332425) (lf 1711436586065756268))) (node (node (node (lf 9597689991) (lf 3391755) (lf 9597689991) (lf 9597689991)) (lf 125906229469349) (lf 8389140541) (lf 7852564517)) (node (node (lf 1140957195) (lf 3522863) (lf 1140957195) (lf 1140957195)) (lf 102816082649227) (lf 1613893) (lf 68727060930605)) (node (node (lf 9731940489) (lf 3375457) (lf 9731940489) (lf 9731940489)) (lf 132504104607919) (lf 1958087) (lf 69826975031351)) (node (node (lf 12550627467) (lf 3473791) (lf 12550627467) (lf 12550627467)) (lf 31339772715033) (lf 123159866572952) (lf 14093884496544902529118))) (node (node (node (lf 40134925950983) (lf 3211543) (lf 40134925950983) (lf 40134925950983)) (lf 100617059377319) (lf 34638576082975) (lf 6912794663)) (node (node (lf 95117487743115) (lf 3244351) (lf 95117487743115) (lf 95117487743115)) (lf 90673421238057828838834188) (lf 125357748953220) (lf 13503521126143666995246)) (node (node (lf 12080816260) (lf 3211625) (lf 12080816260) (lf 12080816260)) (lf 168229171806260) (lf 15101173961) (lf 66527500640313)) (node (lf 52231030431771) (lf 106115288719529) (lf 138553499295948) (lf 9408965512754617893054)))) (node (node (node (node (lf 4630618117) (lf 9482770506747171700960) (lf 4630618117) (lf 4630618117)) (lf 8191210140627843072142) (lf 4228358203) (lf 193520556818520)) (node (node (lf 110512261111941) (lf 3359007) (lf 110512261111941) (lf 110512261111941)) (lf 10920724715757726105608) (lf 105015642808479) (lf 66527500509225)) (node (node (lf 9961448974183116652550) (lf 3457353) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 11142328842320922066958) (lf 12101532535098123534344) (lf 1657386792662171752)) (node (node (lf 48929945329673) (lf 3309941) (lf 48929945329673) (lf 48929945329673)) (lf 16443154597) (lf 7986733143) (lf 68727732002875))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (lf 1351717) (lf 1126004372998013082) (lf 1925349)) (node (node (lf 5033517067) (lf 3162411) (lf 5033517067) (lf 5033517067)) (lf 32438747504683) (lf 106115691323553) (lf 16846250155)) (node (node (lf 11745222791) (lf 3342675) (lf 11745222791) (lf 11745222791)) (lf 8781442908838841073806) (lf 59928551661581) (lf 13724936101521842143284)) (node (node (lf 7969714099905612644488) (lf 3219847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416639143) (lf 48933972287513) (lf 140754468946164))) (node (node (node (lf 10134610055) (lf 3375377) (lf 10134610055) (lf 10134610055)) (lf 125905692565637) (lf 8389107757) (lf 16443547813)) (node (node (lf 5167489035) (lf 3277107) (lf 5167489035) (lf 5167489035)) (lf 1053944579064430763) (lf 55531042054213) (lf 59930162339885)) (node (node (lf 11879456905) (lf 3490145) (lf 11879456905) (lf 11879456905)) (lf 132503030833321) (lf 13624729743) (lf 140204444672183)) (node (node (lf 4093812749) (lf 1294366) (lf 4093812749) (lf 4093812749)) (lf 35737953542169) (lf 1810587) (lf 14093884494345342271550))) (node (node (node (lf 40133852209157) (lf 3408153) (lf 40133852209157) (lf 40133852209157)) (lf 127005875314855) (lf 69823216672815) (lf 16577781927)) (node (node (lf 112709673787525) (lf 3440961) (lf 112709673787525) (lf 112709673787525)) (lf 95119232770189) (lf 1468229559387742214) (lf 132507192090799)) (node (node (lf 47830836387863) (lf 3244397) (lf 47830836387863) (lf 47830836387863)) (lf 12483739828) (lf 16174882961) (lf 13872496543862660726840)) (node (lf 52231030431759) (lf 136901614297257) (lf 69825498701855) (lf 141304359002305))))))
set_option maxRecDepth 524288 in
private def p700027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc161e789e703b2276c0ef8305032a0fb40cc83e9034227c44f087f113be0f1c2f989ed079e2c744fa80d513d603d44f185d90bba2c4c1ae846308e21e543f989e50bae1c54052825305750f1e4f68b1d13ea27cc2fb857d13de17642ee83c713c62c4c1ae846308e21fcc4f2871504a60aec50580988fe3279c5a185f30fe12d061bf849f067521d631d84eb12ca26f448447f193da03544f580f513c60d74312895f1096240c2ec85dd0bbe12dc23187950bae029415c887513ca11cc3f889f490eb04bc13b827910e91fc63f887830f7d1e5623187970f2a2d143a089e5060e11cc4fa87f30eba2d025a2c7970e820c1c16782cb1426190a5a0c6bd0c8529ae1bb883f11c50f1e2bc83c690eb064411043c78dae27b43128959108627243de872f0bae1e5a182c9e714d6276c4ee887513c202844ef83cf01aa2d142ec85dd0be627ac07a89e306ba0f1c231847508e227d44f287f30e2a094c158833106090f1e4f080f513c60d744ee80a103be27b44f08b1313ba0f3c0b185a91682070c1e382b8968b276c5a1c5690bed2d064ee83cf02c616a40e1819300c60ae259fc58d0b5a2b2259cc41d06fd21d643a89de966f16342d58ac9959205c22cdc1df0b3521d62ee85d913da2cdc1e881df070e166e25b89031096257c31281df096e23ec428889f03b2006c2c68171160a21ac00280af105621d42cd4b0582e221ac415882911b224d4003837708ce2ce458284b6967b275447d4b3988ce2ce42c34b3b8b42061a2cdc201040e166c0c34b398bfa06141024b3788c62cd623a847114a327d452889e4963717fc23a8b1b0c412cce0e08a8107961e52598c7430f7d2c5607a89e306ba05840918b1505752cbe3128b2394e21c92535c9db03be27b44f38b230bb2177c312895f1096240c25b89dd0446118c5354b2d8d3a2cae3938b2994e21892593c849131e1ca2592c463096d2c8e0b183cf13ba276c111838713da006c2d4858d038e05c4051886b13d220ac2d58a9c96430b3c4f24b1f937a259258ec5ff08ea187c58dca15040929a60468a6896331bc43924b178252003a04cc08f01312c56128800e96272b7425b4b119096257c3124a078fe21fcc33d8a06961f23444ea8988961b0d541b5836513ca27bc4f086f10d361c82585c14f06422c2654a885e910b26dc4b08884960f254c4484b0591f62c0e4ea889e9603268c3ac4aff93c209dc4f24afd8c921cf257dc79503860f2c0c94af984d20c6a57bc7f515eb0f2c0c848319062001a579c7090e592bc60a78a7909652bbe042856d8ada27a2576caeb099a104450e87490f521efa575c48b09220dfa574c24f061519a6290851b0cd213fa573c6a70f452b8657088308dfb1bf43818642956f2adc3114893907e224a572c17d04120e9c0d44ae3934e24e2543ca870c491bee38086fa94af278c52b89e095c3269c44649bb937a26ea56fc4b915bb29fc3124adb8c422b6653f84b895af2584481457f8afe27a256ac8d906ed2a0e54184ba95a71894568ca190f792b3e4378acd9442001a565c18304112b262c3886b137a24d2563c9bd11b12b1638286ff0c8522264de88889587029c4f04ac194f212da55fca7b0e512af625b8a79029d2aee2c987b89573189455bc14f156b2574559c99110c92ac625d8a7994f22192557c963155b12dc555c84d12092aa6039826903522a9e1528aa5910622e64c888b895471e544f84aa19516189254fc82b153b24d42c34a2f92be28bc3dd4a9b8db22a663928a9794e2188237dc6fb0c852a564ea88d0813302640074a93920a1884426896295232234547c9a711b92a363108a8b94e21ca2544c991131d2a1e0d4888112b51bde3cd86f68e0f1c1c4f74a85872a1ef2541ca650f792a060e081c700b2064a400c80113e129fe4818a7d92c2257a53dc98f14f3264448048819366220245ec84d117929de4ea89d294eb272c4e44a738c3629c64c7899112b929be3f889f4943328644e44a6d8bf229ae098821c94d3025c0074a678fb61f74336875894cb27244e588fc94c702844f04a618f721eec327873c94bf22244de886a94bb1a743944a5b88ae12da52cc4d109aa1224247840706fd295e128830a81ff03f407f89e30db227aa52ac30113c5294e37381330681128624d84a0949b1e9c526460d8c1a294638c87f2949f114c51f824d11b226f44524a4d8c121fca0cbc17902c6065c525c1bd13b929263a0878e948f27a404389e0894312841bf4a458e821f1a521c16502d2288a520c4dd09b2288e0038a230b0d28fe227844306ed04960958125001d1c5638787150c8528f6398878094770bd451cc899119726444654495892a279251bc61d146b1524519c9591463272c4964a2f92c2273a516c2bd05e928ae4b6863a945326f44cb4a278c9e195c17c4a25800e20ec41c4a23927628864c28834943f1fb44fa4a1d87ee100c1bf4a1b942e189250cc9cb12b1285e4ac88979396225a50ac89f13aa255a509c7970f2a1d0c3b0837e9423102c1ff837e941f1a643c04a0d8b9a17444f489dd011206aa505c0f7059a0c12504c6850d1e18ea503c3cb0ecd281613f824f06fd280e4f0827b13c9280636886c50c750ade15b89e093ff1a642e1851893fb27844f18253061527ee2a9854c93f31b6439449f78f021de41d6875a808f148428c804709fd) (ReplayFast.packedGroup 6 0x211c424891d10ca2b3c2b1c56313d12b3e34e8ace966f158c59b4b7b96a6218a59bcb3713d12de6075808e96c71fd44fa483394420dda047c08f16791eb60ef8b128aeb1d0c29fc24f074502861a88b62811f279c4f689db014220cc047857507d227841f689f103420f4c0ca80d50f5a277c07a89e306ba077c11c81610a7e04cc4f24b7786261c923d6c9ed0f5a27ba5afc1d1087d2c5e0918b168f5b0e1c1e7813103be03d431289e312ba257c1ae88491096263c481856f13d20ae415d824f04a61eb4373867d16ee190c451c71113c91eb657d89e516ee228c25b86f104fa0a0423189f506fe190c30b87ad0fe52bee13b8b5109320dfa451c30d16ee12dc378846313ea185c3fa87f30f522bea41ec84d114515a6003883f1079023e4ed808f0ad12c7628d851f0c9613aa389c191042d023e4f389ed13b602842ba89ef07d2278404c81a10332076406a808f13be049c0ef80f5163a278c4fa835d0a7e279438c8b5e8a7f11c458943018e2627d2047c3e913c202944f48099011e0fb44f881a107a606541c380d50246077c07a862513c625744af835d1092212c4c7890302ba14fc4f282cd16f20c0229fcb77096e1b9c378846313ea185c29f87f496830aac1278b40893f127c1bf4b798e221c5c321825314152dde25b87270e4a119434886870d8a2dd61bb863b11be2dce4c2896a96bf0b34180c33f05560c02419c833167b15a44ed4a2994522362582cb3d11a1247e424891e90672c144f789ed13ce27cc05083e913c206841e983ed13b61b543128959108627244198b5e96db02bc258820096bf27c41c383cf03be03d43de87bb13c61cbc1ae878f05720aec1e4867f049e094c3b4837f0c861f2420e86a306ee2d7c46e483393da279c4f980a103422c144f7862512ba21244c786d507d227841f683d313b6026441989df03be03d44f1835d024e2c4c392846308e21b9c4f282cd068120ce04c80ad011e27b40d089ef0c4a256442189c9125a1b544f88195070e0f3c09181df02d203d43de87bb13c61cbc3c78af506ba05744194b1f8e7a18ec58f8996906727bc36a89f1106627d430b8b61043e127457d48338f3a1e6c1bb88d911ba20ac4198997124a1cf429686550a812d862528617043d28860038a2111bd2c561a089e4960b15d44ed4afb8eba1d7c145837f049e0aca29fc75f0322087a050c9e716b6276c4f6853f13c202842b44a0194021c9a050c9dd01420e1c1e7801b02c62bec4ef81df01ea278c1ae82bb049e09441298b6b08c611d423889f513ca1c540928b5095f7028406a8223037a062c58a4a018ef219b44fb47ef81420d445b2459b8fde27d229fc9db16da15a41f589f107a227741c383cf03b2006c0b18a010446277c0ef859b01be15f458288df0b1a20dc41a8007007e2bec2e989e90d3a14fa500c3eb13e227741e7816316c2071c2d485d313d214fe00d80df0c4a256c4ae8847109224744c7872714ba14fc290851900ee19bc0038a0116e320e44a9896c96db276c2b489dd014627a434e806b070e006c5b64b6f908e24742904b6d966e18944ad895d108e212448e898f0a4214fc52e4b6b955e2a725b4c5910a352d9e59b862496cb088c5b1c12f02c115a62b489ea96c30f3c1f5869d13e227a405185d3038d2d7e41989c10f452d6e5ad89da96bb0e1c59b4b5b8aea27ba5acc3870afa11d423388d911ba20ac419886b138205c42c685930c4a256442189c915cf1ee457387bc96af256c5a9c9b312392d3e1c38b4e93331634564457d874e119c1bb4305860a26642be4b51868e0d0c1a0827705960dfa59ac6e70e4915f64f689e7060a15f40ce81a10c4a25744248865029e04344af884b120606540a189f314b608f423185d90bba177c10e8b3513bd17de12986428afb279c182857d0bee266607585f313d517de4f68387003627cc0ef85f713320f545a88b570c4a25644ae895f1086212442589c9131e240c52d8b5306ee236446e88df105620cc41b886b138225ac0b885930f7a1ee435387a314121f343934b5393e610ac3dc877316a61c9a5abc9ed16ab0e1c59f4b5388c61b9c233846913be27d430b85dd0fe52d462b389ee933327b44f9828d070e26641d38a5b169f240c425895f153b1894310858d02e221ac4158597153926661c383f511d223ac415882f11b221b44cc837702e20f1c5a6c58d0c492d2e1d38b4987ea2b1e1bb8ac711d12d1e038851f009a053a2bec30513ce006c07480eb03be035c4f585f30af92d1631a86f89687053c3f8cab50c4115f64f083d107d627b41c389f30fe215f4312895912ba257c4218849109627244c78903096e1b8c0b885930f7a1ee435386cf08560ddc46e88df106620dc4e0896b0f4618ec3e689358d121c9a371c86b10e220ac41d88d9133e24d22bec9ed13e60fac1e883870afa164c312895912b6257c42188471096272445b89030f7a1ee425b86a708560ddc46c88dd11be20ac419883712fa270441a86e30f46001c32386530f9e01bc151804b156d15f60b8886b10e220ac41d88d9133e15f41bb4acf8a42147c0a78591009a2aee5678170926b0f1c1bb47f193da27cc4f083eb07a20e1c2c6817110d621c4415883b11b224d44cf8377078e161c2cb86208f2b2c0c42f457d8c4a0f1e222895912be210c42589c9120612dc2158abb14c1)) (q (ReplayFast.packedGroup 6 0x1e0242ac0d70396051c060885f13aa215246bc26b04d222ca426c84d11ad2ea60b481ea837f06fc4ee4ba7829a2e964c9886792c2219a44fc0c3113d2e8e3898063042d1eb63d683769743171c3114b9f8596121c19e4b9d80ae03340074b9b85720acc016826297330fac25c4b978fe2054213bc3f904ed2e5610b89de972700a40824b91826a074424c821c923b24744f244d189aa287424584d0910f21344434b8f839a072c4194b8d82fe272249dc93b0b0d086610c89de8437086c4ef4b8988ea296a561cac313b92b3e0bf85b503511bfe36d8ace859f1bfc1674ab1956205425c2cac102a12e06382815095af2b5c0e74b7f878a1a0a5b8c00b16e12df6497899113992a463cd8850867f0ddc54881ce859f0b3c19f4b798db62dce26d854896e3003405449c98b0e24ec4c2817b106a001a48dc1cb1481210e518891a8687210c4e487bc8427084c10a8342880b13542028aeb09a11f063e089f296d71eb451f4b5986862792414c829000d127e4f28499093d2d5626889e688031004206837e8e0b213443445f786be0cfc37f87050bee0c0a5a7c09f012a003a59bc37906fa0ef45a882e295f70cfc4f244f1908613c2570c79713e10d161a289e495af2b840034acf8e621ef241bc6830c850d0641b8340953b0624523c58710ee26fc49b48b38c762dc4003483b88e61fd2130c39f04c120e641d851b10721374003483f907e22ca504c3770312236c4df887692d71f743ef879b12bf1d443a78850923b0b2c19d47f58fea054246cc471040d0d361a689ee91a309d41bb88af137e236a0e0c1c1038e016444fc029001d026e048809b001d21b60e089dc90a3161c31d8b731275212e038807d000d212611584d2908f183c3f9482f8fe627d2415c45709751fd64338ad709711b8e06a80ed06170c2c4f146178cee19ac28f445b8dc2116c17c457d84ce11fc191453385820c82278c92d0a910f1e26a84d1091228721a0c96b0c7509ee4b4863a84ef10141bf41bd8912133a04ec7250e521ef43dd86650d5a192458f408f81260274007401b93da279c04781bd0342067400d8b7c814f20ec438401b93ce06f41f489e1033a06841e980a716f227ac4f6808f070e0f3c00d80d501d2077c06b89e30c4a25744af884910962194481814f096e043459b89e5068e0aec15c8251049e094c13d827715f609e4198800f0c860dfc29981d101a50c1627f8007122626fc41641bd814e27b44f3808f02860e1c1e781d90036058c4ee830513be077c11d8a9d16d6071c0de895708c62d6423a84710b5205e442889f313ea27942be889f04061c642fc8b84860b023c5c480a716f20c1400d80d501d2077c06b834113ce27bc4f689eb070e0f1c1ea861712ae256c4ae895f10a2211c424884b11a226c4432898f1206053c25b86e313ca13c41bb88df106e20d400380710ac513c61f589e113c6050427846e388e611941bb88d911b6237c415882f106e21ac4d1883512d605c400385850b1a164c0228a0114121bac39286ab063d185e1c38b3f0c490f1e4ee8387079e058c4f8861708c60e9c1e3895912ba210c42489c910ca053c3fa8377083a11a4215846513ea279437181710b261ee44f98b7f06fe06343af81c3079a174c13b8a468dc721ac436882b105e20a447586e28feb236446f882b106e23a441a86e387ea01bc0034617957a12dc481884b12be1894310858d0b2e05c4435886d105620bc4148949000e01c42e54341811e035418280a701d2278c06b81df171227bc4f68b7913d6006c0a283c712b6211c48e89e7070e27b45a784b7074e2cdc37189f113ce0fac4f089e5074e04340b181ed070e27b45aa8341105621ac0b8859109e20ddc46d882f10b20484026851b0ac513c61a3846308d227d438c8ae916a10d061a38463105223640038377007e11a44fa86170e321fd45a883410686093c16682cf0cfe003c32184f100791b8e4ae884910ca256c423891d0ed61b8c567856296d32dfc4f94acf870e2b3c5b483f48dc71dac4ee8387079e058c2d4858d038605c40c6886b0dc620ac4f988d906ee10745c04b8b93e627d43d387c297132de42b3c56713d52e1e043814e970b1e9c3f943c7870e2a72053cb7913da279c047830500d6029c0d083c716fb277c2be8ab895ef219442488e392ba18923d6c8e30b0e20fc49f457d870e006c0578113000e20d441b88df0afa1eb21e3c9e713da0c140478b79014e0fa44f081a107a60fb40ca806b13d6050c1c3801b01d2077c06b8169047a278c312895b12ba257c4238849109624744328903029e12dc0868b3713ca0f1c1bb88d911be20ac41b8909106a001c0268b1d0ac50f1e1a384630c4a27c41c383cf02c6107423489f515ee20ac4cb83c713e615d45be837e95ef20a4003803f0c2e2d8438c8af69707237c1bb4b8186fe2dfe3a187c696fb1d7c13b8a490e2a0d0a5aec007024220b44df8858966f0454232883295e70d4c57940a7814e27aa298c14f0f2a0802053c9e70036035459b81df0ace27bc4ee80910136003c05680a713d20a34035838716ba18944ad895d12be211c424884b123a2194481814f096e0e9c5b483f50d32148426b85310a992da647488eb105620bc414886d000e05c40268b6896bb27740538b5d13d12cde03583870036278406b856713de2cdc312895b12ba) (q (ReplayFast.packedGroup 6 0x14243b585d48f131e244f842ff85fe278a07bc9e301ee276a0adc15b13b515be4f4856f13b515ae4f6856b13d1149629289e88ac7158c4f5457793d627b42bb89e88adb15b44f745678ace27ba2b8c9ef0ae227b22c0c9ef13da16044ed457393da15cc4ed457f93de15fc4ed422993be276c11489e6844b279c4ef822513b9089e4ef89dd044e27b2111c9df13b6088c4ee422d93b6277411689e6846327744f3823113d918c631889ec845f27b44ee822f13b505660ac89da82bb05744ed47e18fc227d2317c62f13d91cae39589ee8c5718ac4f647e38fc627d2400c9ef100227d2401c9f113da200c4fa480d93e227cc40689ec8ffb27d44f687fd13e520664f889ef1032279a40bc9ef13e2205c4f6480b93de27c440589f28ff327d44f887f913e5203e4f889f3101e279a3ffc9e713ea1ffc4f947fb93de27d43fd89f2902727bc4f9881313cd201e4f789f5100e279a408c9ef13da20444f9481593ce27cc40a89ec899313244f3480993ce27b440e89ee8f6b279c4f6880913e91d8e3b587c90ec51c6e3b587b50e3612bc30c882684c70b94131410b85ca050c29d810a820b14ec0a18104824b279409289da820f0b9429d8143020d08ee30c81ed028612bc11d42378c3206540f68143046d08f630c8143032a12bc11e40ff81fe276a3b4c7c90ed1141e28485068e2b27d438a89e48e971ed43a547498ed61d223fbc9f313ea29344f6433d867a2792306c7f713e90c364fa89e50c1a27b211cc619032a12bc0f6823885b30b644f242e185ca0b8216fc30d05ca0b7a169c2d313c52c8659089e2866b0cd44f242fb85f6278a199c33313c90c9619289e485ab0b544f142cd93c60b344f242d785ae279216dc2db13c90b4616889e285bb0c3417282dc85c70c3417147c58f8a27ca3dfc7bf13e50ce619c89e4866f0cdc4f2432f865e2792198c33113c90cb619689e485530aa44f042ab85562782157c2af13c109e64f2827913c10a261468288864f0c9c4f24287850e2792502c9e1140a278a194c32913c90a0614089e085170c341454285850a279213fc27f13c109f613e89e085070a0c4f242ad855a2782256c30d03da1f2425647678ed61d9a0c9c1ed032506460ca8190894327d425089e4882f0654257828d082d10663b58195095e106220dc76b051a065420d42cb93ca0b2c4f147b38f6627d23d7c7af13e507560ea89de8923279c24889f4893727d424d89e4895712bc3e481ed0955122e4f3848b13e9121e4f2848713cd12364f3848d13c9085610a89de842308444ef44c38986279a260c4c113cd12fe25f89e6897b12f44f344a9861a12bc3e484a8894f0c3425781ed094d12964fa89df094a279224ec9f5093a277a24cc9df0932279224bc9e713be125c4fa449593ce12544fa449393ce277c24989e4891f279c24789de8913279c24489de846b12bc0ca814303da08d2291c52313d113ce284853b09e5152e2a589ea89db27ac27689e889df13bc4f444f58a76142427a481f8f6a1dac30c87c90e36207a412c76b0e3618643e484af1049294e4ed8a5313c90aee15d89e08f231e444f841c7838e27720e1c1c313b907160e289dc8997132c4f344d389a6279a3c9c79313e11e3e3c789f08f1b1e344f845278a4e27a2509c9f1142627ca181c30313c50c2618489e28f8f1f1c4f947c38f8627ca183c30713c529164f88a4513e5135626a89e6899f133c4f344cd899a279a2c1c6190e36142429d81430b0502564f4809513c102964f489db014a27820abc15713b5054e0a989da836b06d44ee41bb83762772051c9e913b6028c4ee409793b6025c4ee409f93d2027c4f04ac3958627a20afc15f13b502a60a181950a1202a21b6c30d0e36050c14682e506d928364f68a0d13e102ae0a18509051a02aa084c2e50a7604220b0c16113b5087610e89de844308844ef421f843e277a27cc53b09f105d60ca817489ef142427b42fd85fa278a080c9eb13b604044f1435d93c627841ae89da868f27944f1834713c10d8e4f189e706c627ba1b0c9e713b60d844f1434993c6279c1a489e48207278c08189ea81fb276c07e89e28697278c4ed834b13c90dbe186871b095e050c172836e94b327c44ef8a5913cd15964f5856513d903ee4f580fb13c503e64f580f913b515e64f489db0af227aa2bdc9eb13da15ec4ed45f193e617c44f646298c5227b22f9c9eb0be627ca2f7c9eb0bde27b2316c62d13d917d64f589ed0bea27ca304c9f50c1227b2313c62713d9184e30989de8c2b27d430a89de8c1f27b44fa860f13bd182e4ef860b13d9282e4f289db1416278a396c72d13dd208e3da8619095e1c6c3e4882290431ed43e484af0c321dac410435793ca279c1ab89ee869f0d3c4f3435593ce276c1aa89e48457279c4ef822b13d920164f889f5100a279a40dc9e713e2206c4f6436793ce27bc1b389e086d727bc4ed836b13cd08ce4ed89ed0466279a388c7110e2e190a10bc21f0bca085a3cbc7f90e861e5a5e0c5c707da18944d8c77f12b61fce4d989b08fdb1fcc1e287ec977f17fc3114bbd82a205340418117069f27841a789e49777021c04189e90b9f173c4ee4bb9810a05425dbc7a50e1a1fca5dac39102e12ece2e685d113d202144ee4bb1880e0fec1bf4baf8e661cc44af4855821e21525d6c73302d217045d5c1ab110a) (ReplayFast.packedGroup 6 0xe64534830300b600a4063800e8733093c5ad8bb10ff60e645d1853f09eb1b8c1e7883b09e921a65d887fb0ace2f1c501886908c611d45e6c14116b12f1e2b38641178d21a65d88b5b1022202c1cc8b5f174601ac434890712c62f2e31289058b8615b2434c90510d212e40a883cf01da14fa5e4c24f05652f1e5e3856c973f238c0768b9e978f2ec43fd881110162d6c1c0837b106a093c5348303018e0b8a5e2c5c30b8e2b0a5e1c7a70f7d2ef6559814c976703b40358b9f932221940a848df849e2e7a41ac4730b86238c076899110ca05340a88111109620d44c288df15ba2eca5d8c72d176214225ddc2bb176f016c1454bb3897212dc1ea844106ed2ec63a38ac497470e6c1cf82b2973f2c841814b9b87360e7c1584b93849e0c0a5c8c471096d2dc61cd8ac495b32b643114b698df61cb25b2c3ed16c3189453fca7f097527ce1f689f296bf0ad41cb82b887330e641ce82b296a3280c1594b4f849e0aea599c53b057525fe39f8a9f132d25a631d897f134e25a251fc74f0fbd263e384872c925b25644ae89cb132224b44c7892e9443288451f492f8d8a1c7c3578546906f2644497476591be28fa2a5c9e30bca087a27ac37b07360e5c181830b018e2ccc2058b2116820ad4014853b001e01741bc876509ea198437e883689eb13d42a54b41940609e4321800f006a198259bc0fd0132003c13c82b496671fec3df87a505c62bca562c7bf0bba1f1a50bc0ad001d27d60b183a291b726fc46d837693e72b7425a49f1873a0aea4f7c625142e07aa4f6c257057527963fd8af293bf2d5426a848713d51c4638889e4842f085c4ef479793e227cc3cb89f48fdb1fb44fa49e7977a279a4f4cbbb13d927864f98bb713e927764f88bb313d90a364f88bb113cd098614682608dfb27bc56289e48803277420089f08a7727a45a789e08a131bf44f74143828614ec5c94195832a050c2848b708df727d437d89ee838307044ee4713832a1c4c4ef49e3832a2e8c4ef449f893e277a29fc9e10a7e278a598cb5f13bd2c5e4f289e7173e278a48ec91d13c517de4f789e513c217dc4f144d193ce27d426889e0961b278c59b89e0908f277c4f6884713e90b3e4f789e3059e2792109c9df04262792574c9e51722277a1e3c9e713be0f1c4f0408f93d2023c4ee42e585ca2e6c4f041bd93ce06f44ef484993ce27b442489de84ef277413b89e68137277404d89e0880b279c4fa840513b929a64f18ae913c1281e4f189e516a227822bac9e113e227cc2ba89e293b72da44f8461993ea27945b089de8133276c04c89e0895f276c53489dc80371864257801a8ed727d43b58a0695eb065457a47ef93ba27944f089db0fde277a579c9ef13ca27d457989e0814327844f289db0142277a577c9dd13b627945b289de83db27c40f68b3313b92bb64f88b3113e52bae4f089e513c62d044ef4a8193ce2c344ed4a6d93b62c5c4ef4a6395de27ba526c9dd03da2a02524c9e715d627d250ec9f313ce27d457689e09423276c53689de8e2f1c5c4f2470193de1c044fa470d8e1a27d2387c9e50e1e27d23d8c7b113e91eae3d589f28f4b27cc3d289f48fcb1f944fa47e98fd227d23f3c7e713e91d863b089f08ebb27d43ae89f08f071e0c4f847858f0a27c23a2c74513e11d1e3a389f28e8327c43a089f2841b08344ef420f841e277a19dc33b13c91d7e4f8875f13e9063e0c789de8e8727c43a189f282e705cc4ee418b93ba062c4ef41ad835a27720c6c9dd031a277a1fec9e107fa2772280c50113d11e9e4fa87a713e51c664f2871913e91fae3f589f48f5327d43d489f2894727d425189de8f171e2c4f847878f0e27c21fcc9e707f22772207c9dd13ce103c4f043ff93e20ffc4f0440b93e2102c4f0440993ba10244f0440d93e210344ee441593e2278420a89dc836706cc4ee440793e2101c4f343fb93e20fec4f341af835e27720dbc1b713b9104e4f889dd0826279a2e9c9e913e2174c4ee425f84be278a129c9e304a6278212cc25913c1097612e89e284af095c4f0425b84b6278a4fdc9f3149227c2159c2b313c10ad615a89e085630ac44f0424f93c2093c4f1425193c609444f042b98572278212ac25513c1100e4f0840313cd0fde4f383f713c127ae4f08a1d13cd209e4f88a1113c120764ee8a6313b510464f889e10822279a2a6c54d13d5024e4f4809313b902464ee809113c102364ee808d13b507460e889de83a7074c4ef47c993f627aa095c9e50256276a096c12d13b5049e09389da827f04fc4f2413982722792091c9db0246277a09ac9e5026a277a09dc9e50276277a094c9db0252277a09ec13d13bd082e10589de826f04dc4ef412f93be279409789da8ecb1dac3e487648a07140c4f4413393ca04cc4ed47038e0627ba383c70713e91c2e4f7870b13c905064f2814113bd04c64ed813113bd1c264fa89e50e1227ba0aac15513b50cae19589e486a327944f0835113b50d6e4f189e706b627821a6c9e3069a27921a9c9e513de0d4c4f0436993de27841b489da86b327944f7835913b50d964f389db06ca27821afc9e313de0d7c4f044c7898e279a262c4c513cd14be29789ea8c2318444fa46338c6627b22e7c9e90b9e27b20d8c1b113b906e60dc89dc8ba327c44f685d113b917364f489ed0b9a27c22ebc619032a14242eb45d58c32)))) (q (q (ReplayFast.packedGroup 6 0x254c43d4927930a249a48ac985122922a64c288a89187261446148b1930a22c213dc9a704f5213e4d3884e86ef269c1bb4831934e20c249bc9a71349242e4d3899a920f269c48548a7934e229a472c9bf11c921164df8844800f26fc003488b937e222a46ec9bd11b92276483889c8b4f25842d3493192c224c244dc961113519e64d9867891cf26cc473484193662102416c9b310591ae64e586b88cb7272c32d40c193960302013c9cb004d215e4ea885680ab275402a46b992f61ae233cc9750cf1196e4b8865a91cf25cc32d463b92de18ea472c9670c7523764b2863a8b4f25142d348579286169a2cac9410b29161e49f8586909f24e42c34845926e161a1ddc8e70775210647283ba86ef23741bb40c190ae030202ac84f00a9009e4208026905b21140134007905a001a49ec28b056114f629e893c84ff2bfc13f46db8db6324250ec7ff1439320e31e8c8293e7171c4f94aeb868e2baa640c7f90f852fae5f58570966f0d4459b4a0d8b52283262fc34f190130fe05c8c3e98a70d1c62f4c29868e314a609c80f18512ffe0438c12942317fc50848df868e237a522c74114892e8e5d18bfe97f30df45fc4b5186a22d4246cc11711b12cfe2e38b3e949f0e2c5274cb38ffe1012658c7ff09a1277e1a789de995f0d2462a4c49869231225f3c19f17cd32b61ad84d099570d6c1e346198282186258bc349162d1fde3fe87f6859f0d341674575881615d2505c34b14152ed60108bb49953124c58a4ca78276003a5e6c4931799329609b800e90d321a417a4ca38eea0a9a650c2670549272612182f292db2b3c4e481a8927b170c26c84db09ba18742fe8587127a254c4b688ab0c760b0c29586af05ea0bcc520831f08b23282620c44718813286134824a993f09041534c9d82fe17f41044185830a082264dc263056932662e38bbe992f0ae40358148992b103c26a4c938f4e287a648c4db0dfe2df42a449d393aa274a647c5eb0f8132360b281ea908715244218520991706a40d5817d02f6059c0b2883299131d4c3bf49d393a61f7a3f8c5ff0fe1321e2e18c8595ee0542641ca0305660ae41728255173932062078ac314060ae2491c9bd124531fe2e1862498fb021c07685c302a22ad45df4c7b8b862ada63cc139001d31de0488c7584f20ae2639c621156a0532638c26b04ce2dd2486c985121930fe0898c3f0a5931be041815098db03f40074c6b927a161a634ca490999319e0be81a898cb089426a827709122d52631c2cb060d3186165827698ab135462a827697ab103c15c487197aa21c262fc9eb14062c5a62ec22914b1308e32c8c2298b70b2c58a4c59879e315e3a68aa298ab121c5aa4c5394062f2245fc9bd117d314644b88609123073c164889112a62312627c933119f241c4674c4d85ea312e432886098932d54243828d09a9311e13582a4907720ec1904c4596aa292420384d498871124620c2bf05e9116e120845a91c323841bb4c3f8ad224aa61ec70513a11fc607687f1185530ee52484ce987303b40a84c37822e2ada61ac16702d21cf2619c3d705492b564de8ad4832f01ac0cb4829937a20a2618c5290bd930be2fe8ae38a5a161c571892493771e8c4dd886a985b2e044b14c2b822e053241dc323058620ea612c86d02ee00ae0e2802b10d92a3e2448c2491e30ddc54788f0985308a426a4c278bae2a8a612c48f06fd308e32582a6984317fc2418117040d307e2cd874314910b7e35f843b05bd307640585090e59306e47f88b7936622da4c8c5c5156d234e4c888d296d320045b44c19847e295260bc7fb16d13056405872c982701ac04283fd05710986130830a9823094c2844bf1964209e4165833313d60acc127825306fe2fc43214c0f890e12341bf4c0d93d61332605c53b056930263d587c2980f1afc21d82e2980b2c841834c0184f23002601c2cb05fe27ac1584c0193d60ae244fc057113d2ffe172865f05652ff6061833a97f703541834bf993d612342664b0d82ee292a13fcafb161a09fc17f82b297ef179c2b04bf581f62fce166830694af040c52b4b7f93d60aca130c65f04c100ee32f82610076179c2a64a47948e061a13fc30b060e093c128825305962c84166837f001e190c57f82b9173a01745bf427d84fa09fc00782d50c8500b615c82b3005a2e7619e8b9d16b12fc633d82b900b20f325f7c3770f4223744d389c097db174c0e24beb8aca2fa636a872497cf00542c68aba97cb19f41444be381062f8634d8bdf82a22e943934bdd880e1d0c4078ae0948b2f645224bdb8bbe1f0a5ecc5dd0f7d2f5e2c3824d127a2f564a988aa94a71bc45294a2986ee28a439f4bd38db619543de4bd18b8e2f3e41382ba978f0f3c25d4bb188e612da5cfc6d50dae0402471c5a90c492326044869d054e1c9c45b89b3131921a64ac886593962322425c7f9158920ee16088d6906b0644110472b8ba22b8227ac4d70a910e665d8872b0ace2d6c1cc806b09ea093c41a44f596b60e6403584f5106b0aec531840889eb21a41cc8b5b17622044076838110161fec035890511c62644432814d008204345af837906f6095c12a86430ada20d413c800f015a0b6c4258b15105a12ac4df885902410e665d88b5b1022202c1cc8905173d0e661cc8b5b17621fec12784f505750e665d8881110162d6c5e28b9f049e) (ReplayFast.packedGroup 6 0x59c3d64e0788822382598cb3106fd38160388115029d380e4948a2a9a4b34944ae4e0195262ec26e9c6971ba537fe2ff8117168537f622980e9158137ee536818b044608626fcc79d0f5933ee23c8cfa9bef0a9c1528269163d11de0e68477040d37d622f86cb10a137ce1a089a89be301f45124def84820f941534ded822a37ae0888acc9bd31d042f987a70f81316625c8c590fb5379e04385c3185925b60f381cb01062ea468085c712d937963d985e306fe1d7c5b146618e82198265bc20902f632da6f1c615105d37862f98b8a99430f646504ddf810e32126eecab312ba376e2e286249bb308942674bed951e133a049c4130316024c5f644bf844212fc10c496f8b6225ba6ebc0871709371e6e388e09bab25044e287a09ba7091432d4dd180fa2b326e7c6f510a1373657b814c9b971e8c3dc46cb85861b2c17a4c2d985a188a6e4c24505f1371e1608a249b8b08c46574dc3846210126e0c117158136fe0428ab09b7b23fc45b82a4947b1e6c35587ba8d2b1a5451e4ac1958205326ddc00f0136096415d4db98f361eea689cd1304e536de2c38db58b7218926d9c607129f213c4a74061962a018419e4db1827e31e26d7ca251af936b61f48083156136ae4ac8963112e2aac38281eb097606740a84da9911e073a6d3c95f0ef52f565618bd49b4b120c3ef4da391ae0a8a6d0c34115222e0c3a987da9b3f091446b4d9d8e6a2dd26cdcad510d605c26ccc5b912752c7e121824110651b7639886dd0f79195e07482f505f207ac3de82c30726195c2c98b1e9b2f234c4504d958b72187a261c219098608826c9c165034d36462e38c849b1f119425b4d8d882213326c5c49f140d360e6c18d569b130f446c3c46f097136160718a249b070214043841518ed360615e83069aff044449d80e31599339e67386249afb12ec25b83dd07a235ee23488e09af303a42298ab09aef20044c74d759556161c6b9c4b7097611bc23483dd14d535c62f987c69adf09141514ce987c633a26b6c893125535ae24f8135162935a62db85869acf1d046b2c5a915c12eee23483df11c118f64d2863d15462eec5704d638b5616dc49d4d6183760ae26afc8190e5a1bf420888f9099a121c19b837f05660e741424bbb8cbe1d7c5dd4d5d85fe0ad26adc2cd0135356624f833a9aaf295c5fa800e9aab0f5423584b889471274251837e9803295c5fa8307001e0b2c6004d53849e0ac2573c73515cd3546382814e9a9f22dc4314d4d801e026c6724d4b8ca214826a4cb831a8f0f546a2c46d0971350e25d84b707c20f545bdc46717052c7658e8b7b029d35060c98a4a982f18f460b4d3f810e0fac5584d3d8ea6238269dc23f054e341445d4d398316085a69bc18b001d34d613b84ca9a67204c6324d3182f22e52697c7350f3a1e6c5ba4d2d8852073a695c86505f134a640983c69a4f124c2654bff95fe2ffa268c80709a1349648f851e9a47021c6434d2195561c1468c814d0222289268fc27902762d6221ac21f086a086268ec4d70a41346e5c188a90495313608880d9058231340a64d19896e12ec1d3846507c2238268bc66f09fd345600388291226242427f86350e9e2fc43bc4d13800e22ba688c2cb087d343e35987ba9a1b17540e24d0b98ee003a684c10d0299341e4818d0594fa31fa681c3e916c134060778c8c99ff10e41704cfd9292172a67dc79d0fb933e60e5820699ef1e045d7877e99eb059403f81aa99e70b0406e82f499e31ccc3de4cef8e7e13ac676c90f133d33ae1f38ce982ce06aa673c9631556296a672c2510575326e5af8c9a99c7245c4d54ce188ce11b453589ad0eb5337e2388b9899bb1ab43dd4cdb88a62e4266cc6d70e49335e0438bde99ab24a44624cd3890e2472668c5a90b8a104c5704ccf892a1c5458a4ccd8ebe2a8a665c0850b92015a664cb59128a0cea02bc6990a4100be02b802e998f1a640428bde998b1bbc3758a2a97471ffc5d149d58ffe2752660c6991981330e0418c2d193133065388ba0997f04fc13c8b58997b233c4ca470d86021c343214cbb928226ac3ac4cb98c3e258c41e8cb7840e08240e581cd02fa20ca65ac22d1965239e369824511cd049e0968127001d32463108a7194e21c9a635c6f904f6260a5fcc5ff0c412fc62c784ea97471f0c3d489ea966f203c4eac495099921f649d8587159a21f408781cb029a217c5818207040612040c349cb8d221a1c1a049bf8d8e26f6375872484c710444078aa317ba2b844d28741079219fc1458bb70012098c15d49b382a2053c06c80e502262b324d3c805195926965d18ae0805f00bc007499b8b8a2ca438f49858e4e2e940a748e78e42239c4c6497b8d321a744bac411057525ce40d86990e5125c62da896f8ea21dfa081c0fb0206003a4b3c1eb0f7a059c4a9c5930139252e4a9894a92cb104c4b0c8050999254e36b80e908be05444308ab310ce29d44ae89930f7a18943b8872892a329a4503494b8dae03a422f815110c22acc433889714ea25744c981eb0f7a18942c6839501390a1612b87450745096e1438285001e096c1bf427f868e09fa4a2c34917e1250e07b8b3691f30d3c5fc487391f221ca456c8f91159231e47c88c690fb23e443e494192a631aa49fc95312a124e64a9894a9253254c494491792a6245a487c953121d21764a9885c90f7)) (q (ReplayFast.packedGroup 6 0x216c26744c584ba0504407805906aa0d3c0148493044a03a4637886114621312282c1d5087d131607486130ab60d1421c822184422bd428185610ac614a436c854684bb0df40a0880f00b20d541a7802909260974262822504561e3c55180e901061d042d48c2d03aa17e421f84bf0e220b640c886430a0a1a0a12ec1410926184c12dc1d50439084e2f8863284171e3434187410c8501660a08493042638fc4078d8d00b20894014806901d209746378ab312ba0df4105876304b62d6242dc7850f7d096e12d8063044220d62fc86208ec720d43b1843f0676018c2f18220906b0df45f2833b0ec710ec2ad47138e821efa2adc7bf0e821c422a5c37d06f6003409a82d71ad62f9419d421380d200a402c80e9044a124c12e85c7042602b457b84c9829a0544020812100f20fde418885a850f1d9c2cd421384260a1c21d849307ee1c643ff8de287ef0164112849304ba171c3128287057a01a4014805901d208944ac896312ba21943828a8902a231bc5dc807909921a3c34283f70e3a1ba417982f50c760e2c456824a899300a4170c2e50e510a1e109837d09260974105806900520164074822505c2050465486e7067609e42648727132629f414344c98d321b9c13c828712ba2a241fbc72505cb1b642b14287974217e441a421380d200a402c80e9050e0b844f582130d322ccc29d82b915fe09e41bf8255001d084e034802900b203a414382e113d6050465486e7042601ac5ef42e1844a124c598869b0dce0f34132833c850f016401482e10c7e1afc14384c90f7e0e6c3a4428789260974034802900b203a4112825f092600a417086bd0c7e082c02c8225050e0dfc57f82e4850f347c1bc814104b7184c41a420b80d200a402c80e9044a124c12e820b03aa38fc1438ca916b20a0c132863f0d7e1d8c2ef87c513d61d241cf825b05750a1e249825d03aa38fc02c8069005203a411286e7166227ac109825b80d63642109c2b905762bfc1bf82570e2103fe0368079144901660148069092609742658b55079e203c02c814101fe084c10f8179078203a412d8277031610e419d8be51951096e04185c702a206a410bc88110c5084e2f280ff8926050471540598282124c5aa880f04ba132c20785c707ee27ac01480ff042e087438989e30bf2084c00480590676188c373843b12ba2a2439282b519361b6432f85f30f89085e20783f713d6124c12d40ff8926085a034c493025e08a42658069042e0fdc20789eb045204bc24980ff04b710e419d8279032103fe097821d13c6156c1094069892608a4097802904b601a45ac86bd05060874249812f0ab62d62034c25b092608a45aa880f0d3600a43ff84cb025e09741df80690512190434082830e262e545088277036e06cc16b8161001e00d407f85270e52170c5394283819e33fa12dc4930452132c097833b19520efc33e828900d3018c10b402989260d240a0802900d20cec654867d04b608a426583bf0512018c601425d902a390212dc141069201a465486e7092600a419d825b101e1a6c3938995117a099418380d51662132c1e782a1047e0c0a12dc26518ca133404183cf060e03540a88863060622dc11f829e80d300a40a0834909260b2c1668e3f0d3634d4034825d0e2e2d64132825b079a0354185425d80d2124c1a482cb059a050412e871716b10976143825b001e03f4185406989260d241658d351c7e2c8401481410c8601a45ac826504ba0c2c06a82830512018c3b182290a951d8e71f8d350d360f361f78083054a353c0a8428381aa00a41a48493077e13342658815044a08a412fc0831b21097616682cb04ba097c1bf8283001d01a65908643059a0b2c01481410692124c373833100d20dfc5f1830b047e097c32f800f031e39245628e3f0d361ffc3938995117a392c3b183cc9c970f3c13b8083054d39261148c038ab6087a5f1ce3f01aa2cc426583c1042d01a637386431c7e097418580d51662132c13b8be301fa003c6018068966308941148083166101a671f84cb16aa0f3c13b881500d20224041856e80d3171c06a86e717c6155c2b78c7f00d2258c0bc88870351300e06a8e3f00d6016410b8b318d362f7c114402982820d24249802916620b3400789451a3d2cc6014834909260cec6548aff140609e4007853f0c861aec46f8b308a7f094c181402986920944181849304a239240148c0315fe391c01882cb16420cc41bf86430e8e14fa601c34918060cea724c3490615391e50183490569391603582b496671a645994d35844a34d2721c81516a939061158b549c7f0a3440784cc8a7f362c4f5853e9c7b0f3c207869f0efd37ae70280eb088605440a6807d1bd62e0a71dc69f010e148271cc5fb128138de5db82b29c6b094c1818331056938ce03d8832994f04d46534e318b8e0fb456f4aad88a62ab2717c8b9136938b60378a249bef32846fb4e2b8c260872420c3d904ce1d4c4204e2987d20a9a646c0e31919389e06e81cb03cd389602f800e9af7115c6d64ca5944a11bc6bd413d827a3292711c2a5054e09ac1228a2a9c43164c1ca8ac89c3f008c55d4e1d8eba190a70dc241070e0a9a70cc5b71281385e112818b0435385613583229c2716e42c34a7f87da29fc5d04e119aaa29aa707c0830b8e2ae2706c5c716c9382e0a880e5144936be5558dae9c13) (q (ReplayFast.packedGroup 6 0x1c9a739c089010e037411683cf06d61352738c36109a939ae1aa8c549cc303d417c4e5f89aa133c25683549cb718243da863281bb037468bc0870ae52db64068212948f24c44c94a178c2a128c10e4129816a0cfa06eca4716da0f741e880770102022403583cf01ba225c4ac86250b5216ac2db8e5f038a071c49d81730316285c56640dd810201dc1e883dd01ba396c0e48a4716da0a4414b8087011201ac1e781291cc2110c25888e1144a02b468b80fd001e184c6fd4d17810201dc51280b5010e02240358e670636235459e8a7d1a2e16ac3124e6786962bba730ce6103d6058c0e385a90c4a25644b18aab096e10a4470833f014e02f47338b3c9cc3396c06a80b1144a001c4708859085239ac25b834b11f62a5408e831a8253396c22981291bb703d459e412983d60bbc0b18ddb1199037673083dd07d60a7403b80810252114c73881e703ca037400d8a2517ce18944b1895d15562a246be87290dae1fe2738c899112e2a2447e89590e4e1ca44fc84b70c421f5436b8e6f8be639a63fc8b8a825339845238b6d07ba0fac1e8829d0522021c03b8081011201ac094834b1cd2110c4708b83014e245c5128e6f11322a2439387290d4a1bbc1a086d1167939be59e80df03c605c42c285b70b2218944ae8a89123e1c9c37780469cd30f3c73481e703ca006c0b181c70b5218944b1895d15562a2425b872908e61fe4736c6d5167939a644c8897151223f43938729096e1a943778465167a2e0c368834082530f3c7348e6d0252062c0b081c501aa16a450d81e69cdb39ac636c0f718d939a61e784430962238451280ad1cd2062c00780fd1cd704c40b04e69949607140b185a90c4a25644b18897109a078c06a80af01660c6c57747898f861e243e2420d8316083400780fd02c1399e44b8a3103d6150c26c81709ccb04bc5778b9501ee03f469b4e6382620872730c08716b52abe55786209cbf16a42d585b7038a25040c68b3911c1371e15f8dc6948f0224040807707a20fac1ee8b6d053a291a72ec6d91679396e21680bb106539562db86249a2f28944a080b1017a16dc26c86251466150a5b3c7bb1637232c4e64a479a2e2c6c4ac8b67148d2c6e5238a31112e159c5c783cf032e2c6c00d8e551606255c5b34b1b963620025b6c3dd07d60f4414e808700ee02040448223045e345c2b38b6d16ce25644b18897146220f45558e5503be006c25b8475100139565c781e7088612c4470887b014e28940b885850b22061c2a180b90401394620e88e096db08bc1118a4796da2e3c5234d17971e345c5b68a47948e119c25888e103ca225c4ac8e50948f2e3c729844311c2289452389631ca3189431085971281291e44e883d03c602bc10382010bfa291a5b6cb8f0b0a16dc72a81871ca21894470895912c6289444b883d03c62db40f24d17971e2d9c4ac896312ba225c53a8aab1512247c39387290d4a345c23384750962238453581e7014e271c00d81710ff2164c6e54d17896e110c47080a7122e05c42c285b70b22345c28c4e598bfa16ac3114e57815e288a72ac87711b6110c2338e5383ca12dc44d8902942b28543104e518886119c25b88fd1206225c53e81e513321892727c6b70a5a33541644e4d8d3227e2724c705155605440a68d4300e201f4720c10f1599379e23a8b849bc7262c43282f49bbb04340758cff974e1ca2574c3670e590fee24a834f09990ca63788140864f1e9c417422189260d5411484d2805300a43058221005208ac2498326844300a41158493102a133c1e082210012182c0c882e1836e084a110c0290c1600a41158493102a133c1e08059069e0884170800d15d2064413b42e18782003c09d818b043a106c2f8839b191d00a60148059069e0d541108329044a124c1fd84cf04ee050417085f904b50b860148059069e0d5411080e90d36379c310895d15120b821fdc02900b20d541a78221065203a41128493098e050471581c90d360fec69185630db233fc39481631326376e0e38a7d11c533fe36c872903c622744ca4c9b818a00c400743fb8d3601ac0a88ab310ce25744c987290db231fc2b1432981d2097a193c141043d0886194805904420c9c1a783550926203c12e80290c262cc411584cf043e0fec0318190966303a40418c6f1566219c4ae899316662f6c6018c9b145638e45984c9b8dda1a245ef4c038da62f8e349872897b71ba43638724966716ec3124b3181d2020c6168a738b5e16ec4a04a098cfe1da2194c05904420ca4249880f064b1e9c6f14221805201641aa8221101e124c192828d099e08ac12e89e381d20d166ee8bb8864b1ebc02c834f04421a741aa8087092600a4192843901d20d145ef432580b20d3c1aa8493101e0974014843f01d20c946378ab312ba376c11588d18c1608723b1c60b0c650d1637381410689156e1da804f141113160d48617076a013c468425d88263762110c80f00b20d541a780290926097414684cf044a08ac0748c6f1566257411084c4850714bc2f642218506203c249825d051a133c112802900b20d3c1aa80e918de218451881410ab62f6c30982208ab7203c2ad4283901e124c12e828d099e08940148059069e0d54074822b18de2acc4ae8861146205042628613050629143884283868a088435f8282898b238c551425d8f5e203c249825d098a) (ReplayFast.packedGroup 6 0x39ee08b85ff0c4225645188865112e03ac20286e108be151c72782f69cef08fc1558afb057a0b34370845f05ed392e0898df580e205226d1c39d02ed357e169843e98fb121c1bf4b378ace2d6c17385ff0c42258c382881306ce03ac3968c2b0e1526ee03582ba85cf030463e82e7081e26ec1b385a9100e38945e2819a937716a4482863d86ce201c5748b690c7a1c22173c2e70ad921fe5c585d9105d1e564dd8bb485cf2d6c7258c7d0182159c07585ab0b6e021c0a8886110be218c44b8a31152a22dc2028b37022e368c3ca84631492161c1c08e7514d6099c18d82c3185e0b9a3cacb5b166e045c725856701d6021c0a88863116e217c54a88611462225c63e85b70b56357c40380c10e0e368c2fc8b630b0e1d744398df51cea30bc2a182e70a22137443f8a410f2a2be40fb81e29ceb000c0028cb89beb2cdc7258b5b0ace03ac043815110c2219463e85b70b56357c40386390c6e1a8c6fa86430e8233426d1cb5b0ace03ac0438b9685cf0b0c16085470a861b7c173851109ba368a59bcb5b0ace03ac725808702a2218444b8405146221940608d5f08260d5c59b86e108be151c17a8e4f817e393a725c0c11abe104c63e85a91c4b0d8c403872d15461fa42664d5f920a31f265cc8730ad2072c0f381e308b205c2202c1cd080931f65ad856d18fa0d9c1ab808705d931f6403896d8e0e1cb2441c39503d521fe26c808701d60a9c1528bb504d2246c0f14795870e2b220cdc72d0576094c37d40c196b6159c075823701820f3c0cd85ff100e067431289630e0a279c26a419d8b8a15b20cdc0c116b6159c075819b06ce0d5c4f383d707c6045c42f8ab31606257423b861d14e623820cdc0c116b608dc2b380eb033a045c1e784cb08c618844b18705107a05240cd8208833b1e540608b5b0ace03ac43f81a300da067403c861d12b2225c0f581e307062e3c1ed8d5e90ff1e545ad856701d636446af47f18d6630fa3cac0c1079e2d6c11b83ef10321352060c0c10ad913461b384d0832f2c8458a40c196b6159c06085c5010a03ac43f88831102225c559895b052e052430e8e59022607d452181e2818317145ad80850ace03ac0d581a919ea059c0be817b171e0304409881918fe25644b188970e0a1fc40f340c196b6171404281ab02ce33d40d4817d02f62e3c11b80c1032e0d5c176c1171571065e5aa84d5051a122c24382910f2a3082060c5c516b602140d4817b02fa06ac0b38cf50ace03041768c7f12b2258c44b8705032e1fc614b844b191503065ad85c5010a06ac0b38cf5035205f40bd8b8f0ace03ac1b3836306ae279c34f81171b8e218442f886315660f3444b8865152a22dc5a9895d04d625b406082a685db171404281a902f606ac0b3816919ea08dc5aa84d508c60bb43f885ff177e32e44ae895b022e043c48f87f313be2b3471d869f133a136c39f87808fe3292424a8397872e0e6c29ec30306161efc0638c0685db0ef42e280850356059c67a81a902fa05ec5c780eb0fe20dec201869f02a231f4430885f10c62acc1e68495112e219454a88b716a6257408b826b1b8e25b472580c19c76111c58f82ed0a7a03023f8ca4906fe1fc42434d2f8f7e0e7c3a4c65f0e9113c60e484f08063071c0e280c300623892693c6ff0f7634bc3de4d178e161cb24d8c5c713622e82618c743158913c63cc8c3088f708b420984d4880b111c0f343e583ce39f40f54297821e036c0a44291822e053a0cbc0eb171e079a096c47b11c103861b18807080903760438b5b09e2345c06e829d05220a5c04380770102065c09683611cea262c4ca898910ca29d44268a771a4e1ffc40286d707b20f940708b3c9a4f1bc473f8d2707ca371c18e831f08f22e0c56680af1d0e2cf2693c6f11cfe203c69386d71cee0bc418e831f0706107c05788329cef39cc6e3412d879e01ac044808705220a7406e8197045a39dc0b08e7b021a08b42318b0f0de22924248812c9cf708b42654e77832e13c468b8089010e0374116829d052201dc03583cf01aa132c744810101fa03dc740800f1cee16a42e181c5038e203c0c581630daa39ec3944e77845a132c73b8aa106f6132c23186d50ffe1bc4256872703162654525884d073a0c74745c2bd06053a2606a819709e2345c06e829d05220a5c0438077010239d44c58995131221944268a771a4e170c73c4e878db20bca693c80f100a1b5c3788e7f05e60be41c18dc6832f022404380dd045a0f3c1aa8d27079e022404380dd06aa08b426583cf00d6022404380dd010201dc14e8d1709e23a241aa822d08c6125424684870bfe0dfc1c0812b02c203540808bf912b2258c4ae8897107a2a2452e86d5101e0f645c781e3032e0812095c12502563a1a744c22d06aa01ac59e813302c2035436c87291316264c5188a7d0a92144c3124e7f874e0eb473f412d8262049c0968e8782e63502742c4cf14921d0c6b84e8381aa07aa740c37907862c3273fc57d0fbe0c7405b85ff023903866e382f105e6112407088329ce70e241c187bc89e3021c2788b3c9ce3125c2674e6b845a39aa278c3cf010e0374044822d1ce203d468b8e730db20a7473a8e791316144c2784e7d870e2e3a73dc98b1326225c5188a7d03c6152472c891a9cf32ca473a411d800e216408e4e7794921bc45954e759cba1ca2587c323161e))))) (q (q (q (ReplayFast.packedGroup 6 0xa426a5c6930d9e1ca263dc805092a0d242664b4585223b0214bc62112c62aac22b8a5b097611b423383dd11c22e0c51287f1052d2c7611b88f31891143607585670306038c06b8b450a1a158c58e86ed0dd21a6c0438c7b0226001c2b48d4a968b03ac7628e6e93070f7425d450d81d6158c075818301c603a406b80870a1a044c5a1450d8ace021c34e850d105220c44be89830c42258c4ae870515120a4439486a5168a1b92762c0eb0ace060c07180d71d8a1ba43768ec71d7a044c2b180070ad21a746a5c9130c7619de33b85ab0c462574544891f1a961ca233bc4ff0c422574544891f0ced3b160758ec51d7a3b1e04385629d8b03ac2b3818301c605142b1869d0a19143e0c180eb01c6143c2b14ebd83062d0a6f4c62119222574344869315121c94361863b05ce15a26c1c7f91bd12fc608b8718963b1a6c64849658e821e32419c83d109a11dc18f86ab058d143e37385670d3a021c286c72714e226542db85ab0e0a24ec3f8814e89bf170c34c8b2a830717fc2fe80eb0ace038c07480d701aa158c26f85b70b86171449d88a90fe22b3403881830a1a0c14287883306b629a45248964906703ac2b380d701d2038c2b184df0bfa16dc49d8acd007e22a43f8807103061434182850f0a36381442f8b0300a220cc23881dd0401143e0a7886310ce22dc4c982a3054a1ca41c286530499060e07580e90ac6035c07185fd09be16dc49d8acd00e225042e285c30bfe159c287869d1d7a060c760450f959a01c401f87f10ace146c702850f10c6219c6628b5313261a4433bc51d0ca21ca228dc3471aad143e0388e0510ce264c393872513961aac585846308e20d6c58e44df81d603a42b185ff0bfa159c07180d70a36021c03881451052001c2b48a2512fa22bc48985870c4a258c4ae884d1512143c5f884df0d221a1c31d8677198a1c94355831f06420ebc1394677810e0d1c6c144df8ace18944ae891f15121464394872709be1a9466286e50cee115c4194677868e17fc24a8b1c8a1f143c27f866f0e4d146e07585630ace038c06b8ec50a350c1633b805306093b162fe8625157225740898a89000e244c27f866f0d0e1c9a58ec5ff1639146e07580e901c6146a58ec9a7046e259228dc5630bfa159c58e8ec50a3e146c34c869d0b22189455c896303f6045c44381a70a630d1c20a85309d8b2d4c761c95b0c493b0624a834912c92c7649d890d0fe22c720c1c5fd01c6035c4198443089e07740c185b71a4a189275fc3470a6331dc6ab4183927625043f88acd11c201c423681830a6120ce2fe88330c4a16dc49d89410fe22b34038814f157a2184559846d08ce07dc44b890111c207941c384ba906725644b188970e0a2aac25b84bb08da119c0ff81f7029e0794038838710652fc62b38c7f0b861a644ae895b1512247c3f989ff0a3e01c43948829000e194448489a317e2280275ec0870d3a17f4148886310ce2d4c4c9851d0a3e16dc4a087290e4e19446624ebb86b629a275cc1eb03ce072c0e6893b02de05b45c188d708fa0c8a75bc59100462b226e4c6d31b913ad6113860f0c6529c653886229d6717fc38c4c438b5a186a5b3c79d08922d9c6214eb18dc2152260cc2bd18313abe075845717093ab61f484b912022acc47945a18ea216843ef4eab87d212ea703c44d1c0d3aa61f684b89d4f14b405f82f29d4b2b745cc4ea395ee31ba6e0c4711b813a866798c41039d3a7e58381ce9a5708fc6954e9d9ada14b274dca650f753a660d481fb029d3a5e22984b69d2b1ab43d04e9387ba113c25a4e91829a053c06d806f15993a3e55584b89603236c5804e8789b2136c4284e418182390474387fb08ea2e64746c9031d1329f45fc4e878182115c0608e4107d612ec740c90314fa2f2a73bc9c50f45390640085ff152620040608b891015386e23a85ff15b531f622888e098cf036c5124acb80f6039c0a8498195fe0ae2479c083052121f61eb8c6690af0a9414f864d04822dd2060c0c10ad904b6240812c8fe3044c72046f7908a33f2173c113052f01bc5a140c19cee1fc417385ff01822d6c2b380eb010e0a5c0a8886110be218c559889710ca2c0c45b895d080a187472c85b70dee2b2422c8241070e386c0f382f9053e1a5c0e586cd11ae39ea37bc5b7080a17fc0f581e308b2072c6b18587022629ac2408aca852f1fc45ad80871cee0b9c2ff80c10ace03ac43e862112b2258c4ae895712b6225c382891f14ee1fcc0a48e4b052e2b34003870b11e6244c4c08d630cd22be40e681f303de24ec74081eb18fa2e3c230875710ae1f7c3ed84fb0ded31f61c18c7c9d032aec1c38c7d98fa1a7c4b74c7d86c631f2334c58509b219a26b1cacd1ac52be60f381e3071a2aea43ec0870bfe045c148848310be2acc5818a9512ba11dc610861d1cb2072c2db887d127609a457c88c306461bcc1634e7f899a121c2468bdd06fd39ee0ed893b05de230c1644e778fe22d6c03d82e70bfe159c5cbc0eb172d31f640c872c966f137429047f196b6159c07582e70bfe31cc1b380c1081e1fc415d823f05722cdc1738b5b0ace043408b8e7b0e162bfc1278c7d140d1fc62b38b5b05ce17fc59b862112c61c144ac8a751462219444b80c106ce03ac035809b0292043408b870b1cee39f4370845f1cf6151c0f587bb00421fc273ec2cd0605) (ReplayFast.packedGroup 6 0x2cc4ca8705022e0b12059c2eb02d61bc424181171daa02cc016814d10c2217c5188b03152a0c84191882d142a2ef41004a159a2628525dec483022e1bc4016814d10be2a54190842d06463b54059882d0cd62184518816b177a3084689c6ab0d6e151a610c27b04e2249436c852d0a8d2ef6368864b0a912856335817b02fa289468988a18d2628aa059c6f10906045c059832111aa219c162c02d029902ce17581170176120c0598bbd114208040be80b3058a001476a8c210de2120c08b814d10be2a54191866b0ad61a4434e88e514293b5637887269c1305a470449138c2e147c472891309fd3b4e47289770d410ed61da82009bff0c8c190856904e2013c216820085d71bc408b802d029a219c4c9882d17d23084406811709061bc4016814d10be2a5419083231bfe104c118886713262c0c2e88bdd05d630926ffc14d10ce264c5598901158212e439387250886113c1d4866b0c8e1aac5ba482d98421592175cc210de2120c08b8179041217e43198beb0be1061e3928ba5029505b63928a470a9105ae3788483022e004c42f886310ce2c0c54a899306420c8c6ff860102da080439286ab076a220400087270cd6191c1a088e510f224ec457818704e601e40b58293051e06ac2c4802d105905b66ff86010de2045c241801310be2a54191832110ce264c4308897000610b439387250cd6191c355827b0682230449d82c701c605b417581ea99ab1adc1638cd50a5937fe37881170906004c42f8a9506460c84433899314ee2c0c0018207085a1f7439387251bfe1ad4323834104f6270c46087a10dae0b1a009c117029a004c1484ed193261c926ffc66b0cea1c9c3ef8a77131130862ff86f10906045c5fc8dff1922258c4ab8705107a213453b814d1842082419187df002602c402182950cd60edc6894ecf8e521b446624bab87da02142e48baa8ecf1d9c3064ecd917a0a8a3d5cecd0f56190a766c7af14253b2e666837e9d931aac4594ec58e2a094c7224ebd88ae296c6a584bb08ce11b41a083dd17053a361ef84ba9c8b0d1c1854d5b87a6060a38bc10d022e1c5c1a38a0315f6356c15c4e2d94b6214e53d8724811720a4429808a9b73094c3214d5788ce11b45c14cdd8e4e1ca43678cc4992b16f42d88940980f05ec1044c018e9a1e42138c32106460b1c460827b04e220c25cec8c70b0d2c9e4eb8aaf95121c9253fc06d15992856457827293231b0c39242978462325201dc5f5102a0a5c01d497d964e27324a8c6c30dd21c824a2c941025920ce12688ad0c751d265a9851d0a3e1624275402d81d600b42b2457786920b2c52a44f791ba235c4528ec083bb1b0c45940d18ba217bc319403b83ba034401d43b1829e0e965d28728866b0c6c19186b1058d03462fa88150f8e1f0c21d837f073e1d1c1858349180e002c068854d09ee15da14bc7c70f8600ec603800b01a215342bb865d09ed00ee40a85f50f861f1c183830900760d6a101c44b08ba23820eec379181e0d241be85f5102a38fc18587490f8d00b607180e901ae03ac06a8297066a00b41a38c631aae29a4183837f007e0e945128183128a080a0c1c443089e2382016c33503ba060c0168a1511b10cd60c18335005a11c4557402d822e03ac2b380e9005a0a5c06a835b14d20c1c15e83b1196229243ff8237081e13321d8c6f109060c8474488d4866b03ac074829701aa0d1c1d8833507621b9c016818301d6159c07180e901ae20cc0898bf10e2220a423a864512fa12dc47d890114ee2a243ee87250d4e1b92419c83307ff11d41ff483387620a5c074834701aa318c534837f15fe1c541298e451d790ec606a80e9052e03ac1a38a6904060ec423184a107ff3a3425b43b181d60354074829704060d1c6318183140e0dfc0868aff067a0b341d882b907fe29fc1fe43b180d6026c4c8853a84070d1c5348b1d1802295c0a2cc0f173900b614b818301d603a406a802d028a159c367862112ba2a244ac8a750e4a1ca45a186e70c92043408b87bd068e115c4a88a69181d05160758567005a1b3c0c1862112ba2a244b1883d12b229d407180d7028a1ca432487b70f7a10940ee845d04060ec44708043144900b60758567030618844ae8a8912c620f4382895914ea038c06b802d022e11dc0a788330e4a1bc466286eb0dde28941a080431386080c0ee87a30f7520ce07580d701d2038c2b38183005a045c31089630e0a053c4198cc5144a38142b148338ace1b0c3108963192220cc31d86870ac520ce4638569008a20ca016c0eb030618844b18aab052e03a466e845714b62e2425d8463079e1c641a38b1d00593376075829701d2035466e8db913d62c7458b4db9868e36e411b8a691bd3303c2654db9868e29a458e8c0f067a0b3404d8c0099bb0a5c07480eb01aa0d1c19ac33518c627aa19ac34714d2303c58e8335060d33263618db8866b0d1c19a82cd19ba0944664800e99bb0d1c1594b45903e277a58ec34704f2355a4a8c34712a10ec610383b10405143e3528cdc8a1b270c5c183891ce61ee435287a285cf0d1c5344297830603ac2b380e301d2035c287850d1bd218844b1895d0e0a22f454482971a9638b417388290ad2229458e86e90dda18ea58ec5671a963b1c24a8349029e04345ac82651d821a6c4028b1d16893b0615282a3070a0932716ccc51c5a)) (q (ReplayFast.packedGroup 6 0x275622f894b0dae188478586250b7224ec3b3814d0fe207d400b81e7134b28e417c47678dae21844338a7513263c2439441d798562acc433895d13263c2c31285b912823c3436786c3198a3c3c51541bb83ae0d6c20781bb03ae0d6c73e44e5987e14b42728e028caf18443b341d786b601941188033081e075c62f8c7f12c61c1432b41d784a6019411881b900660304321825106b6103c63b800f1642093c607825306b6133440f8ccf018630120ddc09b057506e60dc8065046200cc20781bb038617fc5fc8efb12c61c140a6810d03ae0a14127825311471c44503428586b60aea0ebc35b169e303a0e1c7ff07f506ee0dc835b00ca08c4019840f1a2630ac3ff8ab3099a25745248c7f049e3be20dcc0650462030401981b91e260d3a0dcc06504620304019840f037625644b1895d112e21945188705151230ac0a8814d037201ac08781130576070c11f85ff0226043c5ed840503ae0a1436985630d3201f4779471d8e3a1a143ef88358c761d4c53542858e521c94179868f0cca0b240f6c8c70c75075e36c85490e52006434c808a8387170c0e1808b0db200642a441bb80ca08c40dd86208387170c2b141bb8066019411881bb0b720304785840f0bfe06e44ea886713263c420ddc0650c4a08c20dcc40f18562752019c0650462030420780330372344c1a781bb0bfe1b5c4a5845f0c4201ac4ac8d2b057506ee0dc8d13069e00cc032840f101e23e42668c0f0e861e3c5048d61134906e60198065046203042078805038620d43d383fb1856218443281bb0e861f042ec81ed0372174c142870d1e3906ee3d38805081e292443f88a3013606ec5518ae10eba1d7c3a0837f0c86075c4ddc6bd087d21fe3d3887e91471e9c4518c8114de177c2f9875f0db20dfc21f82bd056e08fc17948a38f4e17643e14835900a019411880c10066103c1fd82ad98562184433889710ca29d44c984d08387201420783fb03862014019806504620304615886110ce225c4328a7513260ab42688aec855b1e643d386d704cb117c3dd41c3900a019411880c10066103c52482651566219c4ae899307f6133415681c30f4e379436b8b34838720d4537875d0ebe0a2c004806302ee238c0e1426598561c643088ee48067103c1ad8033100a228c08b8c2b10be2a544dd8c6904ca20141ad840f049e13342318e8b06350036004800d020926ee1ad840f1792201463448a3900a103c1fd403386b6019411880c1081e344c2ff862112c61c1401986570c86094c15d82b31586160c58e40339a2626ec6078b2106b6103c60283030066342c59080c311462c524ddcd1311bd1c5e407834f1cfd195e38b8a03192d134636b845f0cae1bbc39241ed900a2b82032c9bb022e344c78384d103da30ac559886712ba264c3088d1311c6019278ec7a7143e1e0c3e085830be53c6e3d38a1f0f061efa78ac05f032501962078f151e2d017e032805f0ac13c5e4028bdd18753c5606088050dae1c943738ae115461d7c52683a114923b966f2882e83db26ec68984d1100a045c783840f0ba230ac43088971e2a18cc2f88ee503d93c564dd8d130c1113464dd8d131e2a1342438c87102e13c564dd81171a263c1c615886713263c5478b4f198be22e2a72dc5f11cb53c5e2b286d90e521a642b54f159376045c6898f0701823c4e6158ab310ce25744c98f0b1b6a3c464df893b12823c343698cc506823c3e34287269e1b1ca4392868f19893c2e2d685fd0c453c2622f86250ee21ef2783c14d1566257465687b5134e0d6c20784cb1492093c3128f05978a0aea4ddc9bb081e0d3c6f449bb881e26ec775809b059a0d3c5c98c0e80af1a6448b8a2509ba147402b85b109fd3bde0608808937726ec0608296937726ec4668867069e103c0a8806b1bd30ae463b8aff1dee37a24ddc34f081e26ec781c49509953c0644b81ea93770d3c20784cb069e103c2468c0f13761b5c62a8815101e17fc77d8efc9de728947798a709dff1bb44284efd98ee3bda77dc06b178a30b24ddcc0f091a0d3c20789bb18aa203c63b8ef700d62b0c34c83a49def0aec1ce8d4093770d3c207845f05f208fc4dd834f081e252c77b8ef995860aea1d2c3a502a13bde0a88867132625cc26a4ef5869e132a779c6ed14553bc63748a2a9ddf0e940a54eed81ce01ec0a54eeb8692132a774cba50e493b9e043856a9dcb058c22f81ea9dc71a245154abf8d362afc5cc4ee19dc23b8c44b80ed08093b8e430856d010e30e26d3c4db1b4d3b862b68571010e03b406085ff185a11d46eb87f50b6e16ac22683d10f593b7e701852c8cd30f74259459986ea099c19a4185922e06142cc86a91282072c33488398b1a078a2ccc601040e08240e585990b4a20e20c2c0050d5218040c24cd5885a335276ec16903c5369e36f8548817f02fc66a46a99252250426c85490a861aa42964d1382d6344c2b84247848e0e4c6d3429790120d9c14b4edb922e25042df86689db31b843dd4ed788b20be26ffc58f0b121de2689c02d022e31ce2ff8c7298431d4430087de977b1d4c1d4877e942b16a428f482d8d321c9a1daca7705d71e843ec416b82d620b2162c5f5102a1f1a0b5c0b302d61bc42418117005a053442f886716062a544c9832106461c9c39286850d361a3c36286d911ca18ec4578dff000a02ec1da82728167) (q (ReplayFast.packedGroup 6 0x13c32986a512250ade5918622850b093c14241bf810a089c043806b056e07240df840f151e3b940ea837f031a071452585d102c61a642b280eb06561b54394898b112e380c0f4432b902a133a123c385048d06fe15b81bf0656182c042822700e201f4035836f0ae2195c2f889dd03aa17ac1bf818d038a367431786f10fd928860e8837e8caf0adc2b881c908ae159436a80eb03ce226441b8a890a921454394436f856e021404383fd066d0ade195860b010a089c043807100fa15c415b83cf081e105434c8ef306de043410e8463094612e437887468aa72a24393436f810a021c20a8699081e0f3c195860b044e01c403e8a211a422acc48084bb08ae1ff417042b7856e0214113806b0aa6071a15bc32b0ae206fc3058085044e021c038807d00d6174434c8ef3031a06dc1bf8deb043a043409e82b71ca60dbc37887271316219453a862f06560214113808700e201f42b28cab01d61b5422f8cf30db61ef417c8a25072622ac125436f8f6a1ecc42342b794421ecc30686570cfe0ae415b836f04a128862398a209bd71a64305846309462a3c21b86f10e4e26543828aab14b612dc6aa85f1089e17b46f5852e9de7086c10c846309462a3c0868a218de21c9c4ca87051556053425b8d5501ae2882772c2271012103c5478e8b86ce134a690c5650bd303ac0a64553810a0cac305822700e201f42a985710be2277434c856501d63a2c31988150ffa1bc439385e9132a0f541f087051bd63482745c085044e182c4ee832b00e201f40d8821b09462a3c3788d9c8aa7021430582270aa606c410d821908c62a3c08684571582157607585648aa701ac0428163037e0cac1138087038a06341bf860b0aca15c4075855d043a04342a98e8b0bba18b441786f1174e2faa745c5650ae21b542f687990f661bc45f5898b14ea1eec22b8e0388be37461ad84ca8abb2a3c70184570aa33c0447e41bf80d602140df8dd10dce0cac305822700e201f42a881d506fe06340e285d10aca03ac2ae8571043e1a643938a8f132a115c690467d98a205322a8c0850c16089c2a8855d043115460358085037e089c2a881c702ee021c042822700d6071c01b818b031a0cac33e828b056d380e2318a5b091119f633e82b68aa318a4042818d06fe182c70185510bd9380e04282270c1610dc2ae821c9ba302140df860b044e17c46e8818d06fe27747018e53902a06f24eec9dd101a18ca6e8c0851ba201ac11381bf038a1744701c5710dce0cac038807d1b3937463058227151e157410f4d9d8d321c9c4ca8705155635542b280eb1a4235862278dea8e8f29ec39341bf810e02141fe837f0aba182c0428227086a06dc0d7832b010a021c20784150dce182c113806b037e1d1c20783cf0dce115c25d890115122faa3a3c3cf044e0b842f4c7fd102211cc34c84f58e4e29ec25c432b8c16021411381410656127c10f821d031a0cde0ea837e865705043058085044e021c03584090656292c10c821f038a058c0e48463092617a42ef85eb03a61d1c22b8e528657021404384090282182c113806b03160cdc6e885d10656003c12a8d610ac21b9c385869909ea262c39344f58c160504042806b010e089c0c583371ba21024195800f04aa35842b285610e1606c45188d9d01d6041c36c84f500790cae042806b010e089c305818b066e10240a0807100fa02b40e98007043a2164231849302420cac6fe824e8657358419585609ba310240a081c71a6e0e746b0856103a60cac10e4337810a021c204822700d60cdc29b8d36866f14a4042818b010e102403585d1036214dc297800f04aa15c419b8d9d868e0aea19bc06b1c9a1b64076898b1462151426b810700790cae19b832b056134de0e381c502e634da3a3c60b044e1d1c1d0862f0f811d1e20481411496062c007825507461d1c38885611ac3141c50182b6999f0f546c34c9998be03945664c5f829a05440208dd08373258c4ae870515122f6c38e8cc3145603a40dc471d8dda3c3a021c83d0e0a044c0a78043041106e60dc871d029a05440198041021e1db603d8a248e3b17fc689847518be1db44ac896312ba255c432870515562a2453b814d1a8e12dc5ed810f088211345c18a6b11861fc4164801705e61b4c38e863b192f1bb4393476d88ea17fc5df8f0b0b72325c5448bdb193212e447d8a7712821db43ef86ed1456330e369895f8d1e1ca23b6cbdb0eda257c36987289933325c5448bdb0eee1ca439386d31dfd325e23a89011a8e12dc220844d0f59317e23a81510fea2e1455983d507c211044ae88e1177e3c2c5e4c5b9128106e62ff8d1319862e840dc896308ea2aac7544b358efe1df43478d9c9147044c036814880c30d3c030800f01860c1a0e1c24f04a6303c45141b983722fe40e14a51829a054403c87f083870d3c24a81c313ab20146c641c3806606e44ea81c294131a6404283a48387070c20889eb19322e8424587a90ffe17e452841c3838632645df85a90e2d06ee20881c28373258c382814d0226043c019815100f228944558831118215a4042895d1512256443282e50e4a1ca433281b90c6e193417c82f308420b220dcc63b0d62019617982f50716092a019c0650462030401981b903ae06ec36b845f13aa25644b1889710ca29d438281e703d60be4678814d03960e4401081131575) (ReplayFast.packedGroup 6 0x5ec13480549eab11647a9c16703d53b5e1208ed69ea31fe41b7828d0f213d3e04483ef159e244c1524f4d88ea17fc7a68ad90b8617143234f4d87d60fa43234f4b8e860caa7a4c5c30b8a05da7a3c5c50112349669286229e8b16fc0b481aa9e871bac361872093431cfc12688ad13413d0637686e910a127de4d4804713ee163c49d4f338de23cca79fc13108e204ca742c6911d093cf636b8aa09e77272c49d4f398c8e088a79bce3914553cd671c86229e6717fc5384f319e5a13fc797c59d0b461f7a796c053009a0c8a795c47314b53ca613a894f907e18ea419c2a5054e09ac1c880211065180e4a786029e4f24ec792c9cb0e4d3c8e4ca8993155629f463f81771e4311c452d4f1f8c4a1b5c5914f1d932e1cf2789c99f0e793c4635a87a29e0f1a244284f01912e256430f4c478d12311a77fc36105a2295277ec805149220ba554c17b1551340612180ef134a3402779c941198935a653589c699a31b5452e899513262aac53e8cd11ad21892765c34b02660582749c6d50bfa025c40e80a3095e049c52e899513262aac53e86250b6e161c668846308e20d2c1668eb31629334625c8cd1096d3a262fc870d143d397e3fc87bf0f221ea420046479cbe17fc0bb8475167a1b5436286d10c8e2fe456d86ed12c6255c1a0863b155629dc4e188ed096e315c1c1844307ea0eb43d087da9d0b1a1c5154e5f9cbe17fc0bb84750ade36745fc841506a220744b18aab096e114c63b82bb057209441298a03001e190c07b8c049a1703dc07e8d0a9cbf1bc40c981770de2191e2ff847517f2324456d896312ae3a143238aab14ee0eac25b87df0fba110c2278e5e9d0b17fc23a896312ba255c41e8aab151229dc10284b709721c9c3ef87dd08620e0c32383ad1cbf199c3538b7498af35cc25c8e930886315a6eac26b04ce1d62668c44508a2315a60dc3d104ce12e460d82a097eb1a8c3214a4d8e4a1c9c6a586c31499108637885ff02ee11d45fa8421132a26245558a771ae612e43ee8383084a315e1e88a6a88431bc423a87270842258c5fc4421909a2aac6b984b907060f441498a6b08420c725fac6f117ea1c943938ee50d12191c31d86c50ac52fd67448992949b1a2431d457b8b0e16dc30d4579823609a45874177973e0d541b58177100a1bc41b0880f0dae206c0c9c5ff153105de5cf836b06c205dc36c857b173e0dac0c985ff06ca0d540bb83610db21bc4648869d0af11fae2ff86f11d95064e5cf836b06c205dc36b86d9082608b47424177882608b40c981770f4e133c5768a4882ef1fac5cf836b0b5205dc1aa85ff0de20ada3abc3750eae37523f5cb9f06d6104c116817703260d5478b85ff0de21c944c48a7718ae3692256c7e71a4105de0c98b9f06aa104c11685d102be071452683cb0be218cc26787eb095a0dec0bb4a4d8826174455141938ade29345cf836506d61a740c98729132629f45fa85a9082608b4668861a949b2e7c1b2836b0d3a064c394898914ee2fd41aa822d08262a8c5268cd18bfe30ea526c74d1876120c37887de832717445fa8413045a2a8c61283cb02ef08b46128a4d02ee00240c94a4d845a29325facb9f02be104c1168bf50ba233425facb9f06d60d941b08413045a117c5fa85d319a3071c627c3a115c12fd634e87291316264c53a8a7d0f7a18943978cd0973f104c11684d5082608b4265880517ea2d6c7798c4f06f20dec209822d095a04ac0b08b9f045a3bcc1bc8413100a0dec256881b0bfe2d6c310895d15121ca42b7869d1cbd2fd65ad8ef3189e0de41bd8413045a207405184af17ea1a7423d881b100a17fc5464bf596b61b5c36a84cb09aa2fd425688049de7104c11684cb1de615ba77dc6d70daa04041834ef388f6201477b8c0f10363bcc2ff86f1152f2a5c7724ef388f6303c7798413045a20740e283c303263be603182b89de7206c4028ef70de217fc4078413045a16a430d895d15123b9440e82b90576336440e8251024e058407b800f1b46018c5254ee58d3a1c9a765c69d14e12fce25780f717e5397e1bc881d1df9313e1bc837b082608b4659880f1cbd215e2d9894085370be4627854885331e5c765428f81ea0a3c0f58899112e20dc4658a8911fa15242a382f905ea1c9439484b70976196435b8385084e19942368b74851f03d4147837508da12dc47e8901112e21945188a8903ce0be417a85490a8e1c940e586b10cb2393c296892919890a3e07a828f126628c444e88cf1316101417c82f50e4a1ca41c886b10c9a19945ba428f81ea15242a3859100460a3c25b84bb08ce0e1c5358d9b07d2346c17c886513161c9439486af0c96199431d428f91fa23fc480889710ca22dc544840505f20bd43948d1b0d6e0a3c14d86890532215a68dc0230722196468d4e0386a630526f5c41107f528de51b81eb1132225c41b89590a92162430e4a378b1a164451b4d9d952e29726b8c3d108d612ca0b7c1eb03ce073c19f888d02de213a6b2c8fd12b212ec31283cf1ac934863fc87be954f35945894aa593962e0a2d2c3d31705013e04484b911fe013c4408b530352169428f49dd859a03ec52a47ed8452398a2cdc2410b35195e13383d7154e21f22cdc3e319d22a94153436f8f52122c2cd432b8ff235c2027c69d0112171447f8901110222dc5a98a8903520a9c15287270e52)))) (q (q (ReplayFast.packedGroup 6 0x2e541e28792879710d425780cf05a20b340938b0d0ae6054c0ae8e5f06fe1e2473687910ebe0f141e58421172939b63c48435095e0b4416a8b0d0e82284c3214789886a12bc0af812701ee025c1308435095e0b342b9815f161a2dcc09387890145397e21a84af059a15cc0af8b0d16e6049c05187431c821e263c48f4d178539063a18ae09c3b06346124d9d81461b547498d9c9acb1e6c2964d0b8b520a663fc829899a336f425c4c758d3a3d0c6a58ee50dde0d02586c43502be10d4257840105a224e607b8306902f29b45ca478597ca2c5221ac43516b51c4e2398ada8c8f390440b44ad8daa297221ac573095a104c20083cf12722c3407e8c6d0e26191c536818b086a17e456d846303aa2e52323c7130826100420686470f521fe41e78d0b09722b6c48185f914fa37ec3c28cd109411c4e2098401079e088c63a87f90f521c4c685c7a90ff2118c2388dfb0596179421f4b0d895a100449c8413024e0f3c5868e671aca342c3d4849d0c2a37ee42d8a6e9acb104c1e787f91a1711cc37884b912022a24772856e887b1e6421e843714221f72668c7410f7e1ea421e843708e6284456d4b0d882610041e786470ff21ea458687138972240c53e87130f0b1fe43df87851d121882586c4710696318a54bc6c51379281623884b8927312b42098127080210741e78457097623f4480890314ea2a2453e86211cda1fa63cf8d4b0e521c943dd86890f961e8c1a089c28f3f1b0c2878724895b049c25681770ae62d6c32387e90ff2115c3cf8a97127226544c98aab14fa296c25d86250c42119c23683dd0b16281249cc177152e24e4510ce6d0e5124e66a5869d0d123af45158903127229f431286210b1617f42e5479f895a2d6c2b9812702ee191c3f487f90f3e1a742b7479f8d86115c5508729131626544c98a75155629f43de87bb14b612ec310858b0f3e11b41ee8a058bfa1eb23f4c57316b612b409381770c8e1fa45028b0d15462b843ae8a20961b387454bce6d08ae1ef44e889cd15562a2475e86890e51288639784570d461b0c32187bd0cbe27444e7889d155629f452d8f2106960c2c06a81e703ee1882502c5a9140a174a3f4c4ad16b615cc093864717861d043d387e905a72a8c3ae82d30c851fa62d485d30f061a747448a710dce285a169c7a715460a641698c090bb6177c36087e9087d285e3088a1e895b12b42b9472b931629d43de872f0e5512b61118a97095a071430c878916b512b61118a1714da2a5c30a8a21167a049c0c5800f01ee399c0b0856f16b60d840e9821d08c61e240e383a1095a28142d58cd0895b12b472f4a2189462c3410e818b031a28840074a97942e29b41118a97161a062c0c6800f06fe03dc0e882d10a6e034a54bca1714da088c1bd8379152e003c69b818b0b52292c30981631bf6087c0e48d0b01aa286e50d81e29a17088c733816109520d8254bc37906f6285c5368223024e03dc73381610ade2d6c1b086f109522a5c0e98a10942f285c5ad4c139032319259cc1731495285e07e8e670446285c3c481c7006e0c2a50bc36101fa399c093800b04461e240e381c51a6e058c0c6837f0ade107459c85ab0b6e161c4a08893142e115c53d88991512352c6628ee494f707ac0f280b1039d285e0ea8a7b132a2aac6098131142d304e2398c56967307545028b2914f51e2609382230b52174c50288e312ba2a2453d85df0bd61e2253dcee50de204c43fc87a715da285a502c69d0cb739b45504281967229aa093cb5b024e056414044a78daa3c8c3944281824e342c07b800f082a20741ae82811df22c32140c415169d09f6587872714f608be25c84b707060ea42218b48824f35945028d0b1826105440e835d05720aec11f82530502190c3518127045e088c59e856f04fa24044818a8914fa189472c865b0b6e3c9a13ec70d08e2190c52d87f9060e21fc169827d094d196e37786251cb216a42db8f5b12823a1451586d10e52262c791865b0ff238763978ae0940b08b44d342819a160d7440e841505720a0400782bb140a0b441834d659a1620741ae8c75024f049c0b04d0b882a20741ae8ce498eb3ce41174c13882a20741ae8ce506ba207420a8c13045e3ce463a8125001e03dc1668d0b09422c5438a825314a9342e1278415103a0d7415d4c13882a20741ae8c1302c233940924c13882a0d746854b9f89962d3c5474b73973e304a593c23309a91fb63688b728b2b13642df81690b291a063738db115f5064e0c98507901e2b120c9c7430325019e55380670327303c0c98a8e80cf203c03382290fda133c0ea828c80cf1d045538b3d0db2064c0998711164e03d45fc89591462151c29485610d02019c283856e83272cf436c86f10325324e2ff8aac964f04cc388835516b12ab63788b271b492a9e3088aa710961d0c3a08a4913c12a9e30887f9167a1b645538c930dce1e9c3928a6f132a118c5564aa78f4e2cf43088e1d095a1fe436c882f0dce1c6407a828f08a61c946b281311eba26544328a31154e07ac55582f91882152475584bb096e0e9c68d4c938ff2324a70ec7430e82278414784a293c31c343fc8b6313c23872553c0f508a63d740f381c9051e088c10e8463094610345534f5d912e35927adc4db09b23bca51ccc41147210127acc7f90f06324a147c6d908a60a3a7abc0730236) (ReplayFast.packedGroup 6 0x1a6c0ea855f043a1224112802f0996103c209869b00b204343988563010e170c55c473181d61b5467f455f8fc2108468840598912089401784cb0826103c34d81d5196601643788727132a1c14168821d021a0bf40a684ed81d6158a168c69b084100be01782d10f5d0f66407825c85fb2e1c5d28ee485a300bc1b1834905a21bc43d942d183aa00bc244822505a2087408683630f320d241ad841d05f60bf436786c307b22654772856287b31c14426814f029a01bc03d80d711ae20c418f88c1058d0bf614a8725131626544c98a750e0a22f453e87bb0f6e053c5c3814d0c4a11742c5806f00f6035c2cb8829159a22944a38b830b96099c1ec869b0e62093415042fb81d61b54774814c852b18846488b4312c62574344869300de01ec14a8705109a2a240a6831f0e4a035c76442d18bc600ba01cc6d5153100be1a4835b06c60754244843f05fa0bec1688caf098e07542448225005e176410e821b1c2e043400780390d3a021c5c38ab910ce170c4c98ed5100900e6086808f007216a40d88625007a3bb44b14039838e00e4049c5590a4d00be0ea8489044a00bc34e869b011e174c04981c7001e00e42938613043a157c2f6402f844a108410e8e17021a003c01780eb029a219c4c987270e521bc436a87fe805f04343e484ed005e00e404381c70b522ae2657c48903aa10fc16882fb05fa0d8c12e835b0d360894267834908422be410e821b1c2e1c9c08681b3035e003c6578995007a3bb638285e909d92be637386f1105d1b8607586d5074a1ca4550806f00f6262c4ca85b915f11b5e37086d70acd2be644b8a310e0a2be42a380b902993af604385c30d3e18944ae891f0a3e256c3f9877f0b46258c45e8c87054a035c0718304995f0894267825d079e103c0438c871d7a03a46574ebd810e170c34f86251572321c4b1895d01d222f45448363054a0c5c7724e8b86da00a265cc38b11c127a630586f1102a08c42678463197216a42e885cf13d21a6c7728995131226343828a7716a6052c290851f022204542b28f2f148132e640a8231042525ce4048e8a908f15ac118840f038a383c2b285710db2182c0e38163108e3af4319845f12e6262c44b8865146207a417a8547085a3a7472748478462103c70785650ae21b640e381630be218b465c85dd1d3a262c39286e70de2125c4234e9d88be225c4328a3103d21b2c67985471d3a3a8276cc0250a5a229e12588a7124913c6370845f16e607a427885469d7b20543198215099d383e207835b173d32e6249834f081e212258fc5c70c4a25745448963117a1a6c04183ef1c1e1c9c18b82a489cb00a436c86f115310a6e074840503d60a6c430886505f23b5c1218d9a8537389c07481eb080a30e40a68acb010e01bc6cd8cb9163e3b5c488829b119a13a449886350c6e13942a34e09880a38240f54c5584623152756c74115c115462a884ba8e27036c511467b8cf61c4c1b18ead089e260a756c1270cf615b4043856712022acc7444e93810e15b273dca0514f20a42389c1271bc21c4c73d4e918c4a258c3828e8981d6054273dcc651a2603042544713824e378433d856707ba15c44b684730e2612e42fd8901120615b45598a7d010e2b2c736c625029e16dc690cded12751f964b287e51a41304655985e88cf70d7c3968de106be10547368aa30cf630445dbc2b305760f245db4e6d9bc239b41af81271a26319423985a90ba218944b18aab096e0e0c25c4e6d86be25b2732c2cb0605397e57f837e9ca716142df8189035137861a68d169b870cc452a80d51ea5369e228838108c6128424f85ff0c4225644b18a75155639cc25a4da38d3e3d3a085c1d91cf5041e083800b021536764998da6973f08945cf4d5d869a1cb2027c69d009d33867768e90841b088c1064cd58446399243fc7f910fd334e2388eac8c7b104431e42e1844e0b8260cc2fd1ab925ce4b98808982717fc7444b7388be3b62586c3491cf92ba64078de0908311fc420406986aa01a2563c47519c12a161b18c12927308ac729489f81ee3bfa1b7c7ff06dd00c644f80308a9712642a544a98f6a370a049c225012511ee1a48cd2886b02ec66a442b90322ba201bc0371b450f2e2288a8484c3136c34b8520824f049c5ad415d89263baa0a9c2cd1629049e1e582610ae610d40a9815d02be028c58684af01ee049c59e847b0856201436a8a5d131a2d4c4c48a77132a213445e898b14ea1a74056806b03a6132c2318a8f09261bc430984c3035a12a43c4826b04d2099c1018917144a3cc426e851c8f13213445e82a318320c72340c2bd14a912a61c087bb0f7a1e7439783a3047e0a8c1538267158e0fca215c6d514ba264c53e89951556262c53a88971046185425481c908ae12ec25b862503ca079c3dd83d107ba10ac2db80f11b3511ee2b98261086a049c6ce8176879715cc130843502be049c23d83cb1b3a2cf21e5c127086a028c34e8261095e057c23d83cb1442265455580cf02a6057430984a9843a118c52d44218bf23244378861484c309841e5c43502be24e425743c58de21a02130c573086a057c5868b73024e0574051869d095e03dc04b82cd05a2033c1e587f90de21c9c4c98a7d084212a41bc826111c60f12210ca110c410f162b98435161a049c25782cd07961fe421080cf05a2054c0ae837f031a)) (q (ReplayFast.packedGroup 6 0x64c0e383a10f7d056e0af815b02aa2a3c24b8361005e09dc110803d044a061c10781931a6e071c1d087c10bce0b7c06941938ade0dac1b085d5032500f601e8572830f292c10c83a1191d00f63058225102a06b40178277099e2a3c0c383c7195615ac0d786290aca06d401e820f0bd6292c1d087c0807b08940da834f005e09dc25f818b0362041c0db800f04aa00f41d1865d09e506de29b80d305be17b20dac09b036a074c10c41af844a205410941ad830e2054112802f04ee133c09b8211151e00bc13b82250136292c0b9813c830f20540178277044a39c440a8069092600bc13b818713d215c20c3c0d501d203ac01d4069805e09dc6ec402f805e182c12d81d500d103be2078dd080d300bc3058131005e0894244821b030e06b440487b50652206c034810d035e132c207869b0e4e2654382855d01dd06be01788090f6a0ca440a8225021a131c0d781c700d615740a5886713262faa0d7c02f0c5d06b626781b70c65061e0348489044a043401785f10bde04c407581af030e133c12e8571081e1a6c39841878bde17c4086822510121ed40d686d5065201ac0c341af805e1224112862d16a906b6263862b038d01a62448225043600bc0d781b1035a132c267893910121ed440d80690bde1b542ee843f057a06f41b08a8108be03d46f141bd8daa0ca4086802f01d61c9442389950e0a03be773814a80d31224112821b035e133c265802f0912089410d88090f6a0ca40d78939035a058c2b28155021a00bc07586d50e4a262c4ca8897146229d438284f102963b9c707402f805e2d6c017848900d203bc09381bd07b2117c36b86f10e4a262c4328a750f761e6418782bd0a090c3e6ed82f484b71224112825a81fb04c410f40ef805e01a4077830f08b203f2187c4890de21ffc3d4861515f103f601780fd06ca1a6c0778489044a1c9c4c689930fe629f418787ff0f52133c1e7877f0e9a29bc2fc861e861f1a6c393899314fa188c0ea8a1081fb03bc0348489005e10741128cb509961bc41e7840f0d361c9c4c58995131226344c9889710ca22f44268a7716a61fcc53e80fd08b21e043bf8753061e0a94150801704820e4c58788e1016e0104512430f857a12241128069005e32d4378830f087a141207ec0fd063a090422cc5c30add09063bf81b38fa6186a07ec26b04ce03f4470891705f61dfc3a8861b1c722cf42b784d9008d03f609880fd0f02170c051816101aa34e4636824108b20bba07ec38f072a0e4c153806b02c2035417780fd18da062c40b81c903d103be0178131091200bc20e822503660d941b0869b08be1b5c510898b1326225c4328a7514fa19e415e843905ea087407785f9128e186a33cc489005e06cc1b086d708be0d9434d8a21131629d43dd87990a09152e3778678836701a4244802f083a08942658b55079e103c40f869b1442262c4ca889710ca29d445e81b31df61f8c22f86dd19e6152c3de87bb19e237dc16187350f3201ac638843f02c20a840e480d50f2a07a23f1c30718da03f40c581d5102d152e22f8cf305ea37dc06a806b02c106ce15e8439172a06cc0c5816118da035422f86d705e901a6244802f044a04bc1aa806909962d542078413103e1a6c2a584af15de03543f182bd0596117c36b8a3785ea32f439447e389120df41128ca906761f8c5f2818b043d251e36b87bd0e6a33c42d6884f167e223453d41b3812e06cc40b476782c63a721ecc80504b906f624483d880b300a41a7845f0dae3cf4312897b1a562562017c02f00b2159c0ea8489044a03a44a3840f146e1d9c1ec81bd0ffe1bc446b8727147b1a642b148d7932a1c1446b476781d2117c4a5806b0ece262c4c9889714fa07ac31281630b52071a3b3c6d701d21c943788615043a04340a688610ece225c4328a7509a128de2448ef4946b1b9c5574947891207541128e2b005e01640748567044a04340a0814d06da2184433889710ca29d44c9894719661d9c2684947805e01642b384890de21c9439386d70d360f623d9cded1705139658d87bc80b300bc07681d5091208943d986d900b200a41ec87e1029a043410e85f909ca18523f0cab310ce25744c986251e1a0bee2d68bc880b300bc3d980ed03aa12241bd822500b21f842fc821d021a053417d88610dce0ca453a8efd12231e645b947e188be1b643108a3712b2257444b886514ea2a240f582f90722027202cc02f0f6603b40ea8489044a01643b3814d021a08742fc87e10c2a1bc401c47e1881e12241128ef48ecf2acc4ae87668f67122411287e10912089469983d90912204c26783cf0f660d9a46bc14d021a38aa3f0c7e1081e0d9c26540218dae117c43088631566225c4328a750fe625740f582f505f23c2451e8cf10c4a091c0108b3e8fc300bc36b845f01da0754244841d044a0164209881909a60d5c62687c910c2225c4328a3103d6079c22d82f90a92090c2c8817114be073a3e4ce9302a1016636b845f01da016422d82f904861f244308ab3112e25740f58b3f0c491f2622f80ed0dae0be4122824305ea05440a6806f010e043405b821d0ad217e44888621146e13a451a4059919a232c433889b14fa273456581eb0c4a1ef41ca8b3e805f1224112802f09960f3c207841300b21ece75e856c8abf178c10e40598912089401784cb08262d5402c881f081e) (q (ReplayFast.packedGroup 6 0x219436b8a8f005e09dc07a845f05f21ef411f872f0ece0e8a084c573092e00ac5ad881f18c903f6017827710120dac59340cb903a0aec01b8a4a807b00f463240a781ea117c44b8a750f7a1cf44cb899f1112029c0e7817103d1031607a845f131621945188a750d9633cc2a3854916f21ef426c873d132e248c296403d805e09dc11284cb01ea00ac22f802f04ee2a3c1c0803d10321c944c5889710ca28c453a82f90a921ef411f86590e5e163c1d1873d02c6265c0f488891d4100f6015881f16b500ae0178277044a00f40ad8813101e1ffc01486f10056032c09e86d90e4a264c53e811d02aa292c0e280fd0b522a3c260815f02e6058408480c50c3617e4261415582aa00f40ad881300521ffc378813d01961b64392898914ee2654426898b14622194015880f005e06341bf80f5070231042a381c1036627044e18377124e1d4c3ec86b30a5906ce0ab81b31a7a1f620e0c0b90a6506ce0ab87dd0bf61aa42b741578d661e820aac03d02b6204c40787ff005200ac065813d023a1bc436c8725132629f44c687f3131628c4432802f04ee0894231847908fe055c07e84cb06ca1a6c0aa40fd805600bc13b822501fa132a0aac18d06fe03d476b8d370a9223842d481b30c3637fc71c40fd82aa03f20abc463005607041b281570add07060178d3482af056c40788130d3200f42e180ad0ffe00a423f84790de204f406586d90e4a264c53e898d0fe62d4c4ca88bd02ae037412041578b8637bc290851f11c229ac26e84d902ad047637886d90e4a26345a98995109a22f403580a3095e207412e8def1942170c05685210a3e098426e84d9023a11e44708a6b02af289427e8586823b3cb408e883a827b032c015815b102600a43ff880f007a00bc13b822506c2132c5478463027a057c0b080f71a6e17542b7413d8de201ac05184af103a09740ab85c3015a3b944ca898d13261e245a98a7d0a42147c30d84dd0bf60c12077c73f0ef1032e59e802b82b6204c01487ff0de2203c01e82250196130401587270d3603bc1078a3c805700ac017818d06fe04f40c58173001e074c1d0839d02c6056c06584c1070205e440987ff101e08940e080ef01d2235a0e0c98b112e263405680291d1621040e080eb03c607ac211833e8383074c2f980fb06121f14066855e827b070401e815b0196204c01487ff0de2203c0178277044a086409e81c6843301ac12e872717be26340758b530be614bc2b1854d0b8634720e0c03d02b6032c260802f10261ffc4078277044a184c10c80310382074c10e4219805204f637885a90baa158c107862506b6257434d85528197056c407803d0196264c53e8c7f027906c60718dec827b04f438281b100d613b40a841b18362056c4098029007a1ffc378802b031a089401782770996118c09e825b0196264c53e837f101e383c31285b90b5a24ec16882208363086401e815b102600a43ff86f100560634112802f04ee132c231813d04b60dfc40780e917be06c42d682d180d616a42dc81c712760e746f6807b1e0908660ad8813005200f43ff86f100560634112802f04ee0dfc407869b15862e7c15d839d0ac6071c2d481ae819700bc13b815b102600a43ff86f10196203a09ec02f04ee056c40980290ffe1bc4407899501971c9c392869b0d322b0c1728b9e8057056c40980290ffe1bc4407802f04ee08940158463151e130410c80cb021a096c4ca87270d3204f212dc705109a053419080d501d2360209ec69b0279086601e815b0056130454788130052203c0178277044a096c168813d958627c452540cb80562a3c0178277044a0864065886d074204f212ec69b0d322b0a09ec2190bd6177c3e240cb807a056c0158a8f101e00bc13b82250bd6177c0e985d5011e292c1d087c480570894309821f0436032c0e4815b101e00f40178277027a00ac2d485d5011e292c0b1856301d6286a12dc6990841056e0178277044a056c267421590da07140b1806b03d608466288150841f00a436c81bc836f17ac2f1821a82b72a3c0ad83a1036e1f1a0dec0eb032506de547815b07422f620c9c6f10e4a262c4ca899314621c1453e854902a205343128621003216242fd8d2082b72a3c632815b007a064c2f985dd15da124c24b802f04ee08940db81c70b521754312895d151215b437881af0e4e1a6c65541b781d601ac0a88c8715662b0c4ae86250b7216b449d82210ad9064e01e802f04ee08940c9820f03a621b4525808f0baa06b20c9c03d18ca056c1128493092e00bc13b81bd10da071c10a821100d606b40c985c3178a16e42d6808f127608842b38363020e06da110c6f10d362f7c39380e3132a37b46a841bd807a2a3c0de85d513b506f62d4803d044a124c24b85d30ada1bc40d88cab0d362caa0d8c6f10ac606be36c8b2e832700f4632815b044a124c24b806b035a064c561808f035e159c1b181070c2604dc0db41af8de21a6c2768bde835b276c54741938326159c0758c868327125c24986f10d3229c43938bdf0bf626544c680e901d6035c071870516a61fcc6558e051c76345428f418782a22acc4ae86210c4a17ec422894917c2172a0adc02f04ee08940ad84ce82ab17940aa8b9482bf084459c8a6c82b7125c0178277007a08940af818702b608540c981c4830f057c0178277092e00f454782250bba) (ReplayFast.packedGroup 6 0x12a4378813d013602b4035803d005615ac34c8727131626544c4898d14621c1453b8b5302aa15945bc815b0daa152423184dd02e615a44aa415b8246056a0b9c4d90d321bc44b586050b2e05cc28f413d9c1e048e07d8059005e09dc1128123038e058c01e80e90056117c36b802103d6226455988cb151205345bb82f4824700f4015845f0dae008407d802f04ee01ac4a58123103604f40918137892e0f62091c03d15860084015806b129603a422f86d701f6089412e8729131626544c6886514ea1c143f982f90d96052c086860b0246125c3da821f0aca24443b5412388be1b5c53a8cf1048e048a07dc02f04ee08942498ef480b3008401580590b5203ec34d81370b9e2a840dac6d50ac506ce0038a2510b2331409041378042016407d869b005600f42d4808702be04dc36b80e90749057e3128aa1190e258c4ae86cf0d86035c07187051512247c5a3872702be147a09bc02f04ee08940ae80fb007a021c01080590d3600ac2d485650daa03ac421813709ba1ca408a8111131626542b48a25146229d445e892b0a8e328429682031a1d05ce37880eb026e2de426e84d91bda25ac2ce893a826f1b540758eee81f703ec112802f04ee3bd407d803d0b52008401581370b9e18944ac896312ba21943828a8902b61b5c22f80e919b20bd4189814c826f01642ea8225026e383c02c80210d3200ac01e85a90dae117c0748729131626544c6889710ca29d43828b5305f233cc678815502e220c4566888d10de3a845da81e882e301f4012852081f700840158059007a16a424b8a8f09260e0437880fb0dae117c392898b132629f431285cf0247048c2b241378c16026c09b81b481f72a3c24b8059004200ac0178277044a32ac1ad824f103e182c142809b036a03340618a5480b300f42d48021005617442e9862512b2257444b886514ea2a2402c8497151e124c37884d10e4a3b9439386d5049e0d6c75d897b01f6026a0afc66f1165056e0178277044a3742062c0d71b090166010802b0ba216a401e862512ba2a244ac8a7510ca225c2e9806901d2252c268808100d60162034c225005e09dc0108dd109960f6434e8ed5069100862b3802f04ee0894010836309aa202401e806901d603142658a8f02b6057c0358c870ad9057e0e385a90c4a258c38287c882b705cc1ce83030616031c08240c5805e09dc112802106c600f42b384cb151e124c2478ebb049e003418180c705c6050c320893c804300bc13b82250042124c1ab84ca804300bc13b82250042125c40384ce80430314010829682ab04546fa412381da1b6c36b8865146233cc17c86cb0a923b642a34021807a159c076802b0dae01a422f8021189a053408a811d12b22f2a08ec897146229d40f5854919e21ef41ca8e1e821305345658dec818b00ac01e856700d215c4062856c81fb06341bf40c58b8603b436b8b670d3e021c42184dd018a218445a814b194237bc3d940c581da1b5c043869f1086137426d8b6710ca28c422d8547018a04244b180fd0c35042638288bd029632843d940fd89b2021c34f85fb1c72290447081151942353c0a540c581da0444160852b029631c442f8ab3152a257418d831f0faa186a034c567007a089454280ed00d2020406240f9946229d42a38b790f6e1acc76f40c590320d9c1e3406980d22a3c40c802f04ee313c40c8225005e09dc542803d0056071c570806b0e5e159c07686d708be0544053c34310c101a640c8068810316a42e88ddf0ba501de2e88762807b00bc13b8225021200f403b836b1032134a03bc077023a00f40158109024e1b5c58c83d880ef0424093811d0102031401e802b08be1b5c0178277044a262c4c4807710ca28c453a8a77014633cc0e2818d06fe0e0469b81d30246133c1ec821d10361bc42fc85e101fa33ec3de858b061e0af406980d501f20be42a48a27004a029a040c03d005e09dc1128365099501de0848127023a00ac36b845f13162194679803d005e09dc11284cf07b2206c0aa80fd010201dc6b141558d3a265445e898b14ea0424093811d0056117c36b881b100a33243de80fd0b6e16ac4228a9f128223ac4cb8e231ce60fcc1d48d6f0e79047601e802f04ee089408e40c5807a00ac0848127005e09dc11285a90ba2031440c880501fa04761aa84ca81fb117c36b86f10e4a262c4c98a3114ea29f43de861b0bf62cf408e80f5072a3adc2a440c580d200f60158109024e00bc13b8497151e124c1c08155007a2b842e98b5b0dae1bc439280c5167900f601580fd092e042424981270dae206426086f10079055601584970212124c093845f0dae1cbc3de8b5b139a1bc455740fd821200bc13b8493092e049c015845f0dae03f440d813d8de21cac392411d81ea3a7201ec03d1679042659e802b023a2d6c36a8109005e09dc11284cf0996207c1b2836106aa1a6c510898b131a264c4328a3114ea29f422f80f519e22dcc36e8c410d963b5c17c854918e2090c3d189c1120e213c13d84e9188613ec2cf854a823b04240178277044a132c5ad802b167a1b541b2836106aa04743da8a810de2262c4ca8989131a225c4328a75109a29dc07a845f19e631046788ed705f2090c09e884108fe15f42d08049144504f619f8d9b03d1047601782771bb2042659e810906c2124c5ad84970de200ac66c898b14ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c37387290d4a01a436c86d1069228ac38e84950ffe2c5463084cc8247008401580c1005a00cc03485f90bfe12543ff869b0e4e1b9c1934069804200ac060802d006630ac559886712ba264c034869b18fe056c39487270d4a1bbc1a086d10ac501a6010802b018200b4615886713262acc4ae8d130066074c0348f4b0c4218942fe81231276211463a8cfc824700b46158ab312ba18942db856280d301a42098021005603040168c2b10ce264c559895d10be2a5443088970246344c08b80331492075c31086251a9602042fc85fd199a0dfc20e81db0e4e29343928689118e1b0c1a0893b1d72163422e81e31706072c0fb859883b71b9c6f28af883af00846898ae903a701a42098021005603040168c2b10ce264c559895d10c228c40918d130066075c0e98bc30f521d040ed85a90f06304c30e41db8e820b4a0ebc6210c4a352c36a87250bfa33144a085890a91074e471829880d3104c010802b018200b46158ab312ba217c54a8b0310c228c443288970246344c08b8033055a0db403486d90a8e152476b84cd08c6122c524874303a6075c0f181cb03d2076c685861c83d30b0c375832083b714b4617892909c2138c662883a83af076c10385fd1d6d074e432889703d60be40b1823f074501a6010802b018200b4019836d055a104c0918d1300d213320c3cae91a261ebc1a48c0f1c7d05760a6815100f61fc20adcf0b1b3218920aac02d18062f6c07d8a2b02aa04f403d814b829605420aac02d18e5052e559895d17f104f6089810f1449048e689802d01821ffc0eb880481f71a2464b40e18e9a0dba066c5c30d322a82034cf4b149100be5ac80cd067900ae010802b005a00ca015c56b004200ac689802f102a31546e283570d3a00b4043856500b31b641d2402f804200b4043802f0d3a0e9436a8564805f00840158d130ace3bdc7708dc48057021c010856500560a4443389930ae212b43da82310c12084c3da802f1e3100f62f887c2805f1594043802100560a444318b530ba216a471d84d9116e1a7c65088671326218444b8231095a038422f86d7053500ae3da8565010e3714076815110ce264c2b886d914b90086112802f04ee01a401084970f6a133a010c069007a03ec773802100b200ac034803d0aca03ac37886d501561c9207ec0fd026a074c468405980b201a42b540ab9702265202cc493004200ac01e80fb005e09dc11280870d3a01641bf8eeb0dae117c07487291316265444b886514ea1c1417c814b047e0434055821d03921ef40f4872f13e902ae305806981f6008401e802f04ee0894091806901d202ac09e85c307b2132c0478348827b00f42768068826f0a54310811512ba15a45448a4c815700f403480eb004203ec24b84930ac6023e043869d02e50166112802f04ee01641bc8e1c80d300f4015802101f601640178277044a05544a5815110ce264c05580ad01fa023c34e8c8719ae04f424b806881fb071469b80fc8157048c015803d02aa0544559895d0c42165c4308897026e112c22e80ab02b600044cc81e2826f048c010802b007a03ec0aa815115662574310859710ce264c6a58863116e218453a889703d6079c3cf858d02b6161c49d894106e610c44398341133e1ee45da868919462982055c03d004203ec0aa815110ce264c4308897024600ac02c802f04ee0894225845d02b6078c0b1858d038e21b455d818b002202ac0ae8727030e1a6c09b415d804200ac01e80fb02aa252c09e849707b21a6c370856282b7048c010802b007a03ec0aa815115662574310859710ce264c6a5894b005e09dc0e7888d11262c1c42785b9149a04f46628c7a82ab00f401580fb00b200bc13b822500d601ec03781c5038e06340b1837f1a6e02b4418888d02aa0534430889703d6078c22581ce82ab00f407d806f00f608940358059005e09dc0e2818d06fe34dc0568569038e058c015802102aa07ac44c889b1512273c6a5879f036624d431d4155821a00f407d807b00de08940358059005e09dc0e2818d06fe34dc0568831111a2894462800710b2074c0e381630056008422f844b0406073c309812103c6087413388951132118c24b8a95151204f4392831d0d860b1a091c03d005603ec02c802f04ee0894312895912c6225c382812302a20534035807b00de071c0b181eb03c6112c05a8ad6824700ac010803d01f618944ae8a891a96035c071812302aa3314512806f022a2ae20aac03d01d2048c09e8497005e09dc1128eea827b00840178277044a1bc40ae4123807a038c06b80e90056008407d862512ba2a246a5802f04ee089439387250d121b0c31d856900de2ae408a815c81f7008401e802b044a03ec0918cab027a01ac04d80ad158605544d3881b0de205cc0ad86251572258c4ae81150e0a2a240a8872501c61b0c0e0ca251d09056e01e802101f608940918cab027a01ac5618155134e206c01581730de216dc0ad81511566219c4ae89930c421c9471c86c31d09056e11281231956055440d813d158616ac2db8021007a03ec03589a70de203540718d21029e217c0ad8a95038105ce3788c910e4e2f7c2fd89951326038c3828a7d1cd9055601e813d158601ac010802b04ba05545e2815e82ab055406a817283830d6c2318a8f0642093c34041738246056c75d8a8e82ab008407d812306b6) (ReplayFast.packedGroup 6 0x218455986890d2629d44ae8a910f6e1eec310845d1c723c4a0c9c5c50ac504963888bcc81e70d244078e7e81970d6c09280a50572280c13c864318da3012009c5a90b8e004c06580cf86b620144b08aa3092a29243ae824f176d032e009835b0b8a03cc15d824f0ade067415c8061019e032a030c25304a2093c607871103860cbc03040cb80260d6c2e385a9101e13340658d13181d03ce00985c50ade0d6c2e385a901e6203c26a8237019503ce0ce85c5002615bc29d80f30272070c58640f38b8a033e2b180eb0daa064a009c5c50b8e06742d480cf002608c4079806b1295090e3e587b6848318fc38881390a721582079c5a90b8e033c009834f01e508c61a780a501e70aec15c8a0315fe03cc116c39f0cbe1d2a079c79315c21da440240138026067406786d70b8a171c2dd85af0ade03cc40286f10e4a2654382893b0432036407282259bda0886566806d029d03ce0ce86d70b7616bc2e385a915c21cbc0798db30de21c9449d898b132a29d4382884d0f7a1edc3e7821901ca0ba46f68320843305440a680791bd903ce570872f0dae188422f8ad08027067406785c50b8e16ec2d785a9041e2014570872f0ade084c4df8a7312762714009886114ea03ca109c5bb0b5e265449d87050025083e0b5856e802730ac4d9801301b229fa067c5c7033a16a438b826306ca033c0b582371e2d033e38b826306ca203c75687ab03aa083c10980cf101e2f7475687ab151e141450986430be63022067c439019e0b72109c6130be60a0a0eacbdd151e203c3d58aa30eba0a6432181d5137621fa065cbdd151e1332015c0cb054e00ac152420980e237c20edcc5f1705075e1af825316d105de5398a2a82570f2433f828a824b029412982ba82471a24349863a82031c943938a970da21a241a040cb87c6327a031c41110362c9a015c24518e10086010802b00c60862051c7f319ed023611282c880c7018c051845f0dae0234010802b02ee2cf407a80cb0d3604041aa84950e3204cc58a82bd146d04060158063004204040bb411f8a5a24a44e240cb80c6008401581770196040659e856f0ae61a6425340cb80560d94207808d019503ce36b87b70f7a11243d140a380562cf40518101011a00ac1b084a900c61b540108177151603ca080c02b06c202340108177045a1a6c20782bb049e292426540a3811a00ac1b084a900c61b540108177014609747a48aa081e731fc2b740cb845a3c0a04bc68f0e3d02360318021005605dc1168097011a2d142b9408d8056018c59e86d50de202343924097804200ac0bb869b00c62cf436a8729011b264c53e802b004215bc2b98f49177d018e0318021005605dc046836b0d36025c0eb86f106c2120c59e82130db217fc3928aad0af2262c4ca898913261d443a78865109a29dc53e87dd1b2a24ec06581190a65032e36c80cb159a1ad407989c881971b6406582bf084a0bd418e82f101e6367a065c69b0f422704418827b109e1cdc27388e6811b018c04b808d03ae00840158177045a135477b88150de21a6c2ff8c9080c70234015822d06ca132c010811f020200ac40e8365011a08b406583c3057600dc6a0806317a9047e0158365011a205459341018056075c010809702ee03047a486991e65025e0158097103a0d54046822d1bd2008204bc02b0ade0234015822d06aa132c2468c0f08c600847358ef702ee1a6c0eb88150bfe3d2404b862312b2258c4ab8a31107a29dc5f9812b02c20354080892d0fda047c3768a3e823f28ac42e8ecb18da00fc08f81791a19047e10282090396047a04bc02b1cd620540108f4902463bda046c02b04ee103c1fc81db012e12bc046822106aa121c09282d70f0a0cea110c02b03b612bc056802102ee103c051869f00d609dc20e83cf03ae08843788ee5132a22f46fb82a7047e227a0edc02b004208640ed8212844b231c4e341db881e008401581770d36075c0ed8277083a0f3c11685ff167a15bc3108f4912b2256c3f5889714621fcc7658e3d0f0203543a78753125a1fb41a08b83071e220a0edc40f03ae0084015817704421a6c0ed821284430084015821981821602109c02b0ae5076e2ff81db167907d63a987db1d2a1f7a0ebc1d7005608b46598e5b00560dac010817706ca1a6c1aa83611cf216e42d68b3d01ea1b6451c8729131626544a0884f0b0e225c4328a31109a249473a8ed70a8e14b447082c30dd6099c23e831c83b71b6454641d78f4e16a4015822d19660dac1b083650ffe00f4010802b024705dc040c69b1cf101a636c8aa080671c5443f402b8246075c407841300d2008401580c1005a00cc04081db12ba2a240fa8155069239fa0fac069004200b401981230826075c040880f1d5a125430889e083b7203c5fc8621092a17e475689e083af048c2098069004200ac060802d0066075c5fc86210c4a125440285f90bfa3acc417879903b6274463d81e98dae09920edc02d0e0a22740a6815d03ea20e449d41d7805a25644b1895d14621c14544814d02a2352c089810f00f604f42b48a4d036a1b542a387290d5e3b8a0dac02d12c61c1476381508247008401580c1005a00cc34d8d2303a61ca40da812283a726544c9870514fa05740ad4123804200ac01680331a46158c010802d0056030401981230c42258c382814d02a201ec09e810d0d36)) (q (ReplayFast.packedGroup 6 0xa7c3db83af1d1e274216ec137010605dc1f4819d032616ec2d782d504c61ca436282dd0516214216ec8bb10ce3a2216ac137010605dc1f4899504ee1c1445e814f05a7012c152429781aa0c1c18582d51b7108c61668afb05560c0a080c1770b7616bc5398db308da238204ac193033a1b540bb85c70b763aac47e8901120629d45448a7d013a08c431040098b8a15b42e28503007e04dc10785a90b8e064c2dd85af0202025429384d7052a00243628a97131628c414b4295868e04fc13c82b9056a209c12982cb042f1c4457d4009842e16a42e285c70202140c04a852709ae04dc01f8009032616ec2d782d105a61b4416e829485cb209c14c42dd82ee04dc0c985bb0b5e38e437884731276271451582e30e4e13d44ca898907be0f4c55582dd14ee238425b8675084a1f62171c4730cd6199c16e89d90fb21e8416fc425085e12dc582831c85bb1c1442682190646039c6f642d389ae00fc00482971462262c58c829485a304dc2e385c5032616ec2d786d5052e28c441b89cd13160ab6392829b0de20a0a14dc7250e521bbc3248ed285071edc3de842514e639da10bc5a90b8a171c0808503012a149c26b8177026e00fc004820f032616ec2d7862112b2258c4ae895714622aac5448a77042e0a0c14a86d5052f15240738712852b1fe452284f88507099437884730e4a1c9c25c84b70fbe1f7436883df0cce10945ba4217868e04fc13c82b9079e209c56d8463123904060bb8137007e171c0c985bb0b5e0fa4041827702020a0c10b89630c42098c14a86d50ff203ec79b429584c63c1c394428384c600fc36287250d5e1ba435687f9052e18842c3829512662aac14184b8852b0a542a380e70ad104060c98137010604045cb429792b2258c5188a750e0a151c3dd87b71596036c22888291e39085e1318705117a0544565828b01b622ca080c19302ee04dc01f827701060fa42dd85af020223f44808a3115660a545658a22820317e40c985c70b8a05dc09b803f04ee020c1f485030b7616bc75584b908c60a0c4998963020204fc14a82171d662fe414b421784c60a6c15686d5083e17e41f482d30e4e1a2410b846f0e320b42169c5f90dce1f54168c5610bb639a2156c7250e521f543448c6a8537118c2fc86c50e4a1b9c3ea829797ee20ba14ac26301b6054443188b705162144362852b0a8d0a2e34482a50ce21c9a080c19304ee0402142c6890dde1c9a10bc083068218ec43c8b830ad206241c68acb042e0692141c2630e0a22f40a78151159602bc0ff80070ad221640908c47152e18ea13bc1370106064c2dd85af132a1c140a781511596395a131c6d117c5040608086d104c5064657a819107821e4a131c7290d26040212ec7430e82128c4f04101832616ec2d78a7312763314080420f841e064c2e2819d04ba098c2b7426587a6361a131c6d90b8a16ec2d785c7187203b402c886110ce192c43289930e4a29cc54f893b0cca25e448483410d4213a435889c884bb064c0ce86d9041e16ec2d78137187203b402c886110ce219451889930a8a1c94539884f0cca1abc51589250c9a3a9a12dc8fd120228c4559854504260532107c5c5041e15ba118c3730fd1083e0d1819f0326083c0bb42138172288a107c0ed08a615420eacb3d0ace1c340598710836311cc27a41778b8a004c2b140ab9b661882019c38f0e79004e2e38013082204dc041819d0b7616bc2d48177101e10440758151156625741468407006602ac52487a90c2237ea055c0eb02a22acc4ae8bf9015600a2019c6e700ce2fe40194067901e0a343d4885b00cd05de2e380130822067409b808301d60544433899310c228c436a8d4b0e52151c392868902ed04de2e2856e80b303b402c4067901e307c7a840338de200a2009c013033a171c2d48137006606c44078bdd03aa2b84598861300cd06c60d8819c82ef1abc0bb4033833a00cc0d8c137002617142b78083129500ce0d881370b8e16a44078bdd1d5a303c0198355099900ce2e38033033a2cc40094033981e00ca0d8c137002606742e385a90362203c5ee820f02d60db4634420f8b52171c00981370362203c551874d033a2a9c72e8c92836306742e2856f0426083a09bc013033a17142e382310362096c402880f026e02cc2b74137833a04dc114425b8026067411885c50b7616bc2b7808304b61bc42b180ab9276040407580aa84b7004c2d485c70b5e16ec2e28231036215bc0418ae115461d7c11b825b0e8a0dfc20e8587108a24ec449894d0c0e18845a18959022a04446f688971486073c07181e284b706c40ce8013046216a42e38aa30b8a15bc11b81d5092e1d7457086430d46020c3a5839f0c2a1ec45398af9105e1af418480d517be091e34488a083ab3ab40ea420f9a9629cc66287250e4e1b0c77141b1833a08c42e281b1041e06c4009819d0462171c2d488051e2e2a8c57084d50eba0d844798117099e217c433846314922a544c987451a96190c53986a3198a385451541b18b8e06c44028e70836316a42e3825b0462004c0ce85c50ade04de37885bb0b5e020c09b8e391276091c4ca870502a206c40a7425b901e2f745f641378de20a54310811112c604dc38280e302a1091e3928d4b01f61b0c51542318b8a15bc2d485c718f603cc009819d0b8a16ec2d780830ac61b540758151074a) (q (ReplayFast.packedGroup 6 0xcbc23984b711fa240c44b8a7d0c4218942fd856d0b6e161c4498a7a865f0c7c1c18389070a0c9c1ee8381065305043858d8a864f1b5c07684e505f10c7e1c2838907060e1c1c083cf00420f9c1f1831f151e0c9c004832906ce2064269822901d627ba194c02100121b545694327951e206c1158849195625cc1a783650dae03b417c886513162c6440d822b18750c7e01083e307ce0e0c1c38381079e0c9c40d831f181e0d3c269823301d607ac44d89cf0ae21b54739431f80420f9c19383e3063e0d940314327864e008218fc383070e0c7a193c00901821b543128a191ce50c7e08b80eb03d6304444c43138c623892184c6d701da0c1617c8c4b02990c06667803305ff12dc25d846907c229aa175c22b14b10ba63ee866d0fb50b8e1e884b885bb01044678aab05f20bd425d84b7070a005c05b8ca4855b04340a68132853f01fc59b429b98c6090a14bc6fd1c050a0e21986c084870dfc4138980844b039c6334221869a263a107c3df07a629aa105c19f1d1a29aa0cfc3d31a89067646d88f50909064e2508a06832331b44a1827905fe0cea080c715014f347c28d40958d9e082a019c44508a229aa004c1770b7616bc2e38193026e067400486d5006629cc4cf893b033e1ca4053809510c229d43db81910f7502562e385c502ee064c09b819d00121b540cf87250e5219940198a730b5e16ec49d80a7153e24244c38979041e086437c86370d5e1a8408083e90106025456588b5088a1144141419f8b5e16ec49d8033032604dc4ca89930e0a29f43108db314a2039c06d87f10441029e4c389c50daa1ca439286650d5a1be451587a30432192422280a683230e3c57e41019462151c2a08101146229d42a086550f6d040607384e88067064c004819d0b8e16ec2d7803303221bb44288191032600240ce81770b7616bc0cf89410201082e4ac895d14ea2a243db86490e51067e36a88fd1202240c53a8a8914fa1ca43108649048506460ce819300121b540bb85bb00721c9471c899515560406132829b006b111463e40338daa18dc374879b00721c9471c898b133e29d43db8033199100260bb819d0b8e17140c98a7312f20404105829f132a002431c86370d8a1a84394400982ee16a42e385c5032604dc0ce8a73020216bc2dd893b041e0024105829f132a0ab40cf829b12022acc1a38191044a1bb41a0864505ba0dec1658297001e14ec1288527006a295214bc6e7068e002c6b583c514a2280c14b42dd868e209c144837f15fe0ae429d809f059a0f12144cc290483237c321422582ee171c2e28193026e067453981010b5e16ec49d820f0012082c14f8995055a067c14d890115660d1c4ec81910e4a1c9c3688a2b0cc6199c16e841d08d2209c3ef82890bf217fc3218711028209046c5853b04490b760bb85c70b8a064c53989c50202083c09b8009033a16bc2dd893b04160a7c4ec89950e4e1c943688a2b0cce0b5433182ad033e0a6c4808ab311fa225c1a388e10f420e043eb87d90bfe118c0a08a070e220a2412988271b86247216ac37508de0baa156c9c50de22a5c39287270da20b8c515419f82ee064c09b8a7302020a7c4b1818304ca23f448080eb112e2acc5fc8151029a13240cf80b503c50a7e555826503060a6e13284b7177612ea13bc34713fa1c42105c1010b5e16ec49d8a7302ee04dc0ce819307d2020c10586c50dd21c944ca82770e0a22f45558ce104ca3aac25c804b08d232e414f420b820216bc2dd893b14e606740c9824705aa03ec1318340820316a42e385c502ee064c09b819d14e616bc2dd893b05360ab40c981370b52171c2e28177033a064453985af0b7624ec10582dd01d608f40048af50ff218645288ab312ba18842fc81010f2e3ab425089e08203171c0bb895d0c42240414d83cf104e12ec25c841d089e040216ec7f912ca190c38687a5142d082e3fc864106021d74551878d04160efc3a18417055a280a144c2dd068e094c27782bb001e01ac14b815083470de414488de8323083c2ac85c50a4a155c2a78501034606442e3852305ba190c174819d026e16a40bb81930b7616bc53982ad12750ba61a3822505a10b76129866085a3281c1a38b210d822bec21b8e5e855b25e44e282191566219c4808993055a1bc439287270da22a5c17186a0855b0ab41e783df07a6394414c42ad897212ec2358182832306745398191048e0b7214dca73026e020c0bb83e9032603ac5cb8dad0fea110c227818308de04020c8ca73026e020c0bb83e90b8a14040d185550ab200242d485c703261a8c3218741032203ac14d8dad0fea11b40c1429b81060fa411e80eb043e118c3fa41a3834605dc22b809485070ba447041a38326067436a85570b8a14942ac8177041e16a42e385bb0b5e068c1a382251b16281c2318da70942208c2ff8bf915b6258c4ab83d3155629dc6fc8c58844b0dec1278bd08347064c0ce86d50b8e17140d188fd120229d45448a970559068e0c9819d0daa171409b85c70b7616bc11281a3060a18dc184872905361c9432586f10506045416842838326067436a8137029e30f4141422582ee16ec2d784b90976119423584510f59086610c80e701b60892187c25d10950c161828309932a1c140a78151022204540738a22860b2a5c39487250dde3b4a174c8ab133e28ac126873d0d5a) (ReplayFast.packedGroup 6 0xf746c5805b0e21080e44581ce83f722047614095834e02540fd8f01080d02560d3804903560eac10880e301d6035c51288310ace001c4cf8203111a189443b895912ba062444b8a75151216140f28a7b06e610c43dc8a61012a1dcc0d987268423069c0d583ab0422078c0f580b50896117419f4407805a07bc0f143e78c220f0e6c189e086df1b4436c824c828f11c456f407384d201cc152408180ce15ac1df80670ae600b404080210106045c0a38861112e218c4408b530aca0f0451886d50a92217c37786eb0d3a2de431d8cc506de142c674887d14d50dbe7ab851f0b663b6a040c0670aca0efc37880670ae600b401086eb06de1a7404085f11cd10dbe033856a8103020c08b814710c62d4c44085c907de2b3c1e682611552244a033c02102ee0f9c59e80670ade1b5434e8aa080cf0f9c01081770de2019c231836f01022a9a1b7c3e7167a00840bb83bf0ade1894044869d0dde1bac4b1895d107a22f448f829f04c2147c27b8cc5000a046448b8c9d09fd019e1f383c30de21b9c2038413154e103c1b0836f099a1e1c033441392ba247c5448963117a221c1f38b3d004205dc1df86eb07de1a6c1318aa91b4615ba207caa7051a0d84266440780420fe60bb862487e71ea471f43c98de218441e443e7804205dc1df808305d90efe1e186f1092e185457c83bf0f4d0f663788615092e0f263d38af8877f00841e186f1092e017c11581770452185457c87990c4a02541df8cc48787008437887b50ffe20140bb869b163e196a02fc6f10c2a1b9c57c8b63036e2bd42f3805e8783112c0e681e6877f008404181770c4a2ae44b18111022a1c1451280e3073d0e86662813d022204540d943159556260c18a439f829a054408881150ed90c563828aab029a05446b883270222045471942838f4e0fac3fc83150eba1d7c1cf87410e86190c1bf86110a6a0a0c417439f87d60f3c3fc8ae0862b1fe450b404f92ba247c4b18aab117a221c34e83e9009e02240d58eab054a0e3420f83150989016e1a3825305760acc722805b02050de622b8a5b0daa3a6a18fc6d701ea225c4328a7503d6079c17c87bd0b263a8452f8bb483af089c2e8819b8c162db2095c42d01760cfa05fc0bf0ace03b40a6811102a20104615856d1932223c312895912c6225c555845303ce34b425b40bf8ada159c076814d0222054402085ab0b6e326449d40338066298c01980091d21011671b82ba8067008401983eb06be0f5405f804505e20f3c482862512c61c14555832711c20894561819a806702fc022802105e20f3c1bc89630c4a18842d4859702560f440198465096229ac1a18861112e03ac0f5858d0b0d00ce1e78045017e00841bc89630c4a16a409586210b2e0bc40198445064e23f4480889715662b2c075899903d500ce01083cf008a02fc1bc89630c4a16a409583d105e20d0c5598901096e0084312862107a2165c019412b86be075c18f8aa305660244095437980420bc43828aab064e0d0c2358a5a86872e0c5a48acb1bda3382193c4451b1d0c7e1af81d7057502fe0108457017d08967028225050305340a88111041102fe0108473008a0bc425b88fd11f6240c5188a75152a29dc53e86250c42165c05f8281064e37e2140c5a9079e1ee41bc872f0eea3002022c02105e2011418f83430c4a18842cb828108e6208425b88fd11f628c453a8a9514ee02fc2b685b71c7237e44cf8a60817f165c1ba83a9075a0de43cd87cb06460c740888115017e0b1c460884f10621624073854286f31ee43dd87d90b16193c3648dce8503189431085970bf20f3c40083eb07aa16e45e2877506be0ae415d824f04a6128c37d8379096e23f453a87b90f3218342c383c905010de62328a6b1b6d0d0e01082f112c61c1455584b708ca11ac5c185e9022237b40738c5f0ad900ce01080330b0e0c9e2db856c863f115c010404585e211c4689811710020f5418f8445006623845c188c3064e258c382884d029e053407380db144a011419a43278c4a3c2c709431f9d022e42178c38307120e1418f83df07c20cbc17883270686344c5c888fd14ea1ef436a88010cf50d0e1c18389070a0c7c1a182f1064e0cbc1ee83e107be0e1c1e78347073a0b341bc867b100217fc3108959112e3a0c1834379879e0c7c1ef83dd07060e241c282f1064e0e7409c8378873b0d1c63b8d4c872b3394007437987060e241c2831f06860bc419383dd07021b547398da7139a28d4503436b868e31dc1b5813901350dae1a382bb04a231e2178c31f065e0d0c1ee83e107be0e141c181270dae39cc4e889cd119e2aac5448b9106a22d6c5c886d70e4a369c17884b70dce0af479f8b1486af1bc41a88a52865f0cbc1a1c571063e0f7c1a183e1024e1b541c2838301ea0be446589cd1ce50d0e07586d506860d5c4304343863e1b541ee83e107120e0c1a1872513160d5e53a8e72838b02440c581c486871b543de897d0cca1b543de89cd106e15242a3864b0d5e23944bb86a10a2a0542197c31f07ba0f841ef838507120e0c19786d50f7a27444e689cf0e0a233c41b8a8914fa0d0c394862501d605340a885490a8e02e428b80410032022a1a1ce61024d0cbe18f83e107be0e141c48383065e049c36b87bd13a2233c17c80f5024d0cbe18f83e107be0e141c48383070e0dcc193867b1002)))) (q (q (ReplayFast.packedGroup 6 0x12c15141b7810e16dc71c86211686258c0258ecc836b06d423783d10fea12e427a80e311fe1ba43768a25116e28ac32982a6836b113c22181831706217451288b10242038c0a78bdf10c61bb422488b7031f09d432982a2815702ac59e4187816e02bc17a40b18ba2200c75a40ab8aca021c2b3869d0156189455c8aa112c6257436787051512247c5a381510e4e035c07181b28157021c2b3803b0d3a115c05584bb1562080c47f847f01ae038c0b788b70ad20b4c55e40ab807616dc2d58187010e0f441ee80b112c602aa058c4570e0a2274555818f02a2296c0ec80b0804b22dc5a98ec10546009428e418f8e0a22740a883ab03c9061e2b3803b1046021c0c380950c4a258c3828aab02a2006c41541878ace00ec34e85ab0b6e061c36b84550e5235d44ca41878ace00ec34e818f0e5e115c0c384bb040605bc47e84f515b629d43e587b8830f16ac0c386cf0911063e2d580870ace00ec34e818f08ae20ac5588203091223fc23f80d701c605bc36788b7115a15a4760804b1579063e2d485670076208c1e78ae0830f16dc2d583dd07a237e4411869d08ae122436181870e4e335c4c5801b03f5061e37684490c7626746b98a6514c100ee59e803b0ac905564dc89b7094e29f45d0403b807605540168d2280772cf40da8567005205540c3881504560f6424b803b06da2d5201dc22b102a17d401087c700761f0c267839b020606dc0c7841a87b3159c010815507de17240da80890d3a1bc44648ee5132a263445e8b530fe6332c0b8878118460e4c2c78cee858b33b439f4187836a159c014802102aa17241df8b2c82ab2cf42b38155036a203c0c3836d07b2121c1754187836a203c1ec85f5058a276c3e1818704562a3c30586330f16133a1ecc56702aa06d41ec848781662ba21ecc02102ee05540da880f0ace0f64596415582aa2cf21d1c487181e0a343a183a282ab05542b243c3892a1fda0aac567036a00a40108089005a05444338993101e08dc62481550c2212541e142fd81ca04f20dac5650042159c0bb848f095206d417e8b3c89532cf42b380890d3a057a253c705110e3a620dacb3d0042123c2b381770d3a3cf40da8805046e31220dac1b5177d099e1338c32891f123c2b38b3d004205dc044869d012a18940b28ab91542258c4ae86cf0e0a247c0a88b4701ae06ca247c567004205dc59642fd822e020417e448d8d3239244ca87288913115c34e80870e520e944c5899501c6225c53a8aab0f761ef47558d7d0f3a38845838a7a86eb214c5c442c990363122095c6d708c6127c25b838111fa225c4328a750256079c0f582f506ea02ec164421b8436087c0e4810d0cfa079a23fc901151223fc45b88fd14ea1e7c6a5828b0c7504ae36b889710ca079c09582f485931b5c17a87bb0f7a1ad42c98b9d059111e61eb826d054911665ed871d198618ea224c6e90dda0d0221ec43d01361c641a38230887b1c640c9824f06f60d1c5e7443985562bea21bc6d10d222a82219c00901ea114c30e895912c6225c4438e27080a322a210c82f0f5210762008298882f12ec0f5838717cd104e1118e62881f226c4e788e1112e25643128621081e165c49f8606881f38e43e7858b0f7102c60f581e5016210a419f4389874e115c44b8389085207921c4c457112e07ac0f280b1067d03467908f2b08ae12ec068841307120e1c2078a7503f61ef436b8126881f159c4ac898b0c4a16dc2d58941081e3372209c56708ae12ec1938f2b1e42296c23580d111c22e0c5a4893f18ea264c53e86250c4216ac30340d18c1e089c40180d0881f115c2b384bb064e296c23588e1071227142b186911d0a3314361840f0e4907ee22b889714ea07ea207c4571316265453a8aab0f7a1ee41938f2b0d861e8a203c80f1b19025604a8ab886e30b9c6c5416f8976240c53e86250c42165c004890115122acc47e8a75112e05bc0f281e70b1a038c07585670f3e213c5648e2113820dcc3dc87cf0f4505be2cb81f7085205bc0ec80d7081e29ec19f87cf111a1ee439c884e82df053405a816e840712ec4818a7d0c4a18842cb890115122acc47e8a75112e0dc41ba820308de101c207814d03d6054405a804117cd103e07581d90ace29ec3cf888d1126213c4e3858b1b95101e25d890314fa18943108597001223f444b840684070dd41b884bb120629f431286210b2e002447e88970406101e0f281e70b1a0eae0718ac884072404559820301ae084605a814c8407240c53e86210c4a165c47e8a75112e073c446888f1126213c4e3858d0b1607ac3de87b901d61a9c3d185670d9e080a0fdc1eb01d6159c0fd8375074e296c4808903151229f43cf86250c42165c53d888d111e224c42789c70b161ef43dc86cf0f46080e101827a83f707ac075856703ca035c07480e303f60dcc1ee8e73071236a436186cf0f722b341a0803f14f6224c4e387a3040611cc28d42038ace1bb452d890115121c9c4e5856283f70cfc214843114b61ee44818a7d0c4a18843ba858b0b2e2a7c4cb8a60812b07ec04a802108ae18944ac896312ba225c53a8aab151207ac0f280e3005a035c25b84bb08520e9c6d48ded04060f8419f42038042115c0f281eb005a035c21483a7040623d407585670f3e12141088b4914d6352c07d863a84230f3c22b81eb01d203ac016810d0702) (ReplayFast.packedGroup 6 0x1c740ee438f8ace00fc411838f075702140048625012a258c3828aab1772006c25d438f803a10542b38141076e252c02d83ab0e2202441c78d8a876f159c01f801d00d60eac07486d705ba258c4ca86250a2e1ca216ec70505ba05321d5c14100b61c446c58295071f040c173438d92a61ef20eec1dd0c75023e23986f1011d007e3938bdf131a007c5b74317841e18ea0e0c14104ee362a01fcb3d0aca00fc01080850ace070434c8317005205cc1b6837181d236421b6c7ff092e0084042801d06b613342018a1d1b2203544fe43178ace070434c803f004205dc042815e838300fc0108177003a07040bac17501d20a8e57b8bb882eb203c010835b1b1a295c54781750ae907063128ab5010a02540ef8bb8815f175c5ee403f8aca0a8c042803f0b86159c34c81c1062e0db40c180af18fd0c5e151808508a600fc0e08567003a146c1a3826d01aa331c3fa86e708c6347a151c44f088600fc2e185670d320704151836d062e060a1b6c46b15bd0a8e229801d0282146c151834704f21024103849f12390cae1c6838f1755081e1fe840906fd00fe0e0801d08ae110c227845303b20db428d826d007e0354103808500120cac5dc818310c62acc43d888112ba394c79a436d8ace11cc37884b909ea23ec48086910d0e2a5453b8a890e4a063c35586a7063a1f743ec85fb076e2c02136c14104d90cae004846f15bd07060e083d507da159c34c8383079e110c0c182a3062f29ac48b80cd05a60b8e3938d0513250b4e37781ed0ca2193c63f85c30d3225744ad891f0fe627fc02385a30ef10a8e229801d1d7d09f61a38c7683db1bac377863a838312c41c18567003a115c0ec81c1010a0f4c00481ed0d221a1c13e86f10886060c1078b830c760a8c35582b70e4a38e44c98a7d16650a8e4588b0b022a37b413980e3063a2c240a8427d879e0504229805b0e220a246c5426d84ee0dc20f6c00907a602140c180af0c422ccc71c41c188ae076425883830ace007410386f104da0704221845316920ea41d681ed0e4a26544c4884d14ee0c743ec86b50f42272c4e141ed8d0e1a44378827d063a0c8c05b86ab03da0b1a13ecb1111a907062b3826d08ae076400e82070de212c41c185ab0a2e16dc2218b4907520eb40e08725132a1c14702814f1afe05420e0c6f1038227643ec86a71e750706382884d1c0a053c0a8831d0222038c35581c084db115c0ec8567003a081c3788727132629f4312856708ae076400e82070de21c9c4c48a77132a2aac42684b1070616dc221845304fa08bc5a48111063a0eb43ec87df0d6a38e446282c6840f114c29841fb81220a520eec6c30c4a1ba459140af92c62574382891f029e05445a38521015e007c51241b58bea1ff45c5401d803a2cf201dc0870d3a00ec25d401d803a159201dc8ff120222dc5598a89054a2e1c18b8726803b00ec00e83eb1d7906c61d783b3054a38bc3bf418f92d21b9200ec01d1679023e3a384b680ef128438a87f6803b01dc043803b011e007408b847115790076047801d00ee048401d8087005a379a047c01d00ee021c2b3803b0d3a063c4ca87270dce00b40a88ab31202023c37884710656184425c8f590505023e03b8087031e26540478564831f1c140168150811f007403b80870ace00ec34e87270e5200b40a8885f10c62acc5818a77116e24044ae808f02433d2c25083e6811f0094043869d08ea17fc5df84b90b5616dc1ee808f040e044c0c78941084a26ac533408f88461eb2012c46d05c5007603b80870ace00ec34e801d005a115c5ef83a5170a2ac436b86c30d9e119c1ee8565010e1a745c18a6b11520d04338866f004a218c4ad8b8703fe15ec2d58d24803b021c34e846d07a212e43fa88ff120222dc5598a89054e0a945c387291a960a2c00e826d021e077203bcb3d0ace00ec03b804b024200ec03b85670096023c2b2412182421592025c08907d21a7422b8dad1d56035c07188ff120222dc5598a89054a2e1c3938d4b009502ae37881b08097012c0d9404f80121a744ae804f0aa501de59e80ab036a01dc047c567011e07667a584a307cd06d605580770156048203bc5f5101a089c03b4121836e021c2b3803b0d3a06d40ec8729074a26544c6899301ae1c145558b5314fa0a8c09041d98ace00ec043869d036e076409080d71bae2f7c558846f08d21f541ee81fa83b3159c01d869d03b21c9c4ca898d13261c145558b5314fa0a8e5a38d7d0b6e38e431041d98ace00ec1b6869d010e0b4c37486ed03b211a4151436d810e1a741ee898311fe240445b8ab3054a012c5c341d9970623840ec844885470004043856700761a7455e84b70096013447f88b716a60a8c28e851f0cb2162443a42d388de0f441368dbd096d0486043869d02420b4c3938cd7132a038c6d742d388d211bc043869d0faa07ec549898283f71bb45c189150cee1122090cabd170a048407183f6836b159c01d869d036e06d4394899513262aac53e8aa10c4216ac2db8e390b0e060c2378c56836b00ec22784430ace021c34e81b7036a001406b815117be218c45b818f08de0f443fa418f8dda2e0c458818f089106de25283e6836b021c34e81b5036e11bc1e8826d19a106de000844f08861a740c18b8303b211245278727036e2ca20ecc0870d3a194432981b70a42248438288bd170e)) (q (ReplayFast.packedGroup 6 0x330c00d827d02ea0314635866f0cda034447f890115562d4c3f98ab30536054403e856513fe37fc0e0429b805a006a068c56700b61a6439381d919861ca4352801b04fa05d4635866f0dce03146a38d43096e12ec231846707c223840688e4912c631fc3fb40d1921a006c07280d9041203444d9417588ea05d213ec45303b1085e5c189011a8d07e609e814c83b3159c02d8699003600b40ec8103810a17241f68cc702a2040c55887f510c624844dc832b1102147c3bf8acf0cde2b1a0ecc01d029e146a0eac4091aa5053e13c8347027e09f410382cb0a7e085a062c56700b61a6400d80c508aa1b5c246872901ca03644ca87051556350c090cacd00e226ca081c3ed0e0a221c555814f035207e475440c58aca115c0908719003a0d1c02d8d07096e118c65f8103018904862b3805b0d32006c23a84b712022acc544872912a21b3c05d802d02a22b040878208818b1c641a3851b061604fc127819280b7006c02d856702d639bc02d84570189016e0ec805b0241017609e80ba80b7016c2b3801b08ea01740bac4b705a6240436986c715120b1405dca2b1d0a325a02ec45300b7007405d8175010a016c02e851a80b7076400d801d00b6360c23a829a80bb04fc00e8279068e006c0ea8afb052a2c84165805d0c860dfc3b0868285a711d425b890115122f6c3948e85058b0b146f382fd15790b1603e8209027a0364560420b8416119c25b41d983b2159214dc347079e209c3fa82cb17f50a262058b5f0576280c12b864283b3159c0ec845507550a0616b82d91b76190a046c6b50119076600d8175001200b415141b7956a2ee20bac01d0a6105ce20a836b0879057e447801f933a007a00dc01b167904ee1d98b8311b60d0447a874f0909049639a83e1141d03a611587270e521bc43da86d71955038e1a784930822206c42440d78e0a2aac04a8d1881a31d2443140c58ace03144808327096e12ec068846b07be083c5c188e1012a219c4c980d70d22272c0f6899081af1c9c39486cf03d903165598a89012a337474286c31379025670280c5050102462248b82807f0e9c392872905ea0be43588427070a2a9200dc56500360084042803f06e2159c00d8091007e0254010808502ee1a640af836c812b0084042869902e500fe2b38091003600840bb803f01ae07640428625012a2ae44ac895d02ca04540888a75151228943cf838e81af159c048801b004202140bb801d01ae1a443438175012a077455c8165022a04442b440d78122159c00d8021010a05ca048c01b004202140bb85670052024434c815e8123007400d856700420214014894b163a0d3c208805b0249007e61a8a7a803700fc2b3809100361a642e180d71572045408880e901c6007c18c8b8481d3170c34c8a250ad2346448c88ff1202240c5a98a8914fa147c39386230cde167427f40d78d3203a406b81111582053423584651566219c48089931a3212ec3938729122e0f8453582d281d301c434c807d041215a468c891912022a2439382d30e51006e048801b007e03a47378473096e2af45c28903022a04440718a7d159a18842fd8e55127503a6048801b007e39bc2b38473011e12dc28b8adc812300fc04885c316ca024409d80e9190e159c34c82e300fa01c42b3803f0b8606dc63f41c18b86159c34c8921137227fc3bf877909d60f8416241b781d2258c4ae8705151205346618211036504ee04885670d32006c00e8347036e129409d828917be1b9c68f810303810a2600d8091036e00741a380d5038329a438c8141032504ee252801d068e01ac0e0810304f204ec48e8207057107061a38a6918c62ffc1bf41b7803a0d1c2b388250282137c3738d8b049e277428d8ac5013609e45cd4091803600fc0db8091051203a40e04289801202145dc8ab1170a218455983d307be11a444b895d11c22ea479a41c1803a02ec06a81c08177102c02d82888123006c0db8567007e007404880e9014e35e40a88b85074e21844338469112e21944c98b4917b60e141c382ef03c202ec44840a781d201c403e829b014e0e247428bdb0d8e0f621c4c0e904220822053c0e9014e0e2439483d985ba2652053c0a70e4d0e2636386d301d21bb431d8569042318944ac8963112e1c1410881e6853716ac2db8517014e1c9c39486d31e81029e074898b132a225c55584bb096e0e9c2348b49070e07aa048c01d068e029c048809b020604d416689dd18c62baa053c347082a09f40818a690535006e2b3803f0036029c1c48a5b064e12ec068846b07be0214004840f17062ae46468dec871323f4480890314ea2acc5448a7d0f3e38143128389029e054408880e3144a0e3e7428cdc871301f428b872919ba1c9c36782090742035c0a6401b8d32170c312871b1542057c4ac896312ba1b3c038807d112e1c145558a8914b612ec39383e10712006c0a681e7020302d40d940a7871e12942b3803f003a0eac1a38101001218944b187051772035476280a682030d1c252841500b604021d5c94b01d21b5c03883ab0a2e18944ac895d076f225c53a8a89071b07ac1e5838c87571b5c074894b1e7a1ca44c58995112e1c1455581e7029a02d420b438f8ace00fc41183ab076e0e3c068808f11fa240c53a8a7d199218943108e850b6e38e21dbc6990b861894550896312ba1b3c5558a890602) (q (ReplayFast.packedGroup 6 0x38a024c0a70092204c1a78d16814f1c2c215404980361b5c010808501da172417f862512b2258c4ae8a310e0a221c48f8eb10a8e052426e80b9014e0134024851f03521a2c3b980f8814f006c2a380b916b9027611583c68137006c04d835301a6095c136809d025603f405384a50ff218543d3882f0dce1c546b381ae8257027404d835301a609b40eb80fd8036114c36c80ed1c9a262c4ca88650e0a2aac0a684b709760bd40c38427074e0f840ed409d8036026c1a9826d0db2115404e80cd0755027600d826d08aa026c1a986d901da03f423184a5093e0e0409a8eaf02560b742c2899513a2027207ec0d3044e09b422a809b06a6095c09a85d101fa182c0a0821c81fb006c0768227042a06340e4833703ce0dec44c8bb301f904d600d826d01360d4c0698e4d0d32262c44b886514ea006c22a86d901da1cc40f58cf100b201040c3801507962aea069c26d01360d4c1c48867132604d204dc0d3043609b412c82810136029c252409b803609b4069821b04ae1b64076809b0dce1c944c5899510ca1c1461c806b057608fc22982f8813709b404d80d30436096414080a70ff20c92053c01b08a61b6407680a7172e30e45c288670faa3b42140c01b04da1a642e1806884b3034c10d809b05ae075c140826d04b21c6216bc0d30436095c04d826d094a127c12c82898ba220347204281803609b436c80ed03ae393434c898b10ca37742298a2d1629096600d86d901da393434c899500b2114c16e4257803609b420a8e4d132a2aac2298bc68437026c1cc80d304da086c3858c77093e320c0a08b1516b22bfc140837e843709b404d80d3043610541e784530b862d8210dc01b079e0e6424f80ed1022089c22984bb12022acc0a6810d04ae189c170821a84af1f0c2f588d084ab12943d3830c81a709b41c488671326034c09acab312022184432808508a600fe00d86d901da2e1401f84ba81a71c2c04d826d07122acc4ae872d182a20442e486248137034c00d826d08aa1b5c076809b0dce1c944c5899510ca1c1455582f9047e2f1c12b409b803609b414484550dae03b412a825901360aec11f82f910ca23f41ee801b047e11540868308813701ac04d813507650a2600d84550dae03b404283891b7e2e14430886710ca264c01f4259803609b422a80ed079e0e3c6df8499082a2c54726810d174d095600d826d08aa1b5c07682bd05ea2334432886711fa262c1c48e4d082a31dc12c82d915fe280c15582d706fe095416d828885b30dc400d42598036105412bc36d0575034e00d826d08aa1b5c07682d904b22bfc13c8385047e0aa417c88cd10ca219c49888fd07120f6437e833904ae36ec1bf81d101a614a42a343d987b2095465383dd964a2c521ecc49f1a122c521c2c70b003609b4076845505b20e141bd838f057601ac0a083b3962a118c5c2438f879e36fc1034385893e050458a4259870a0e3c37e825904ae329c6ac438f867a2bec24f8255194d0e1615982b5079e01ac55842d9803609b422a86d701da0af417a88cd10ca219c47e838515fe09e4501838905ae081c1bf82d90576095c12a864305b70b6c00742d986da006a16bc2d905ae190c5e38dba8713006c0428c38870b006c13686d701da115415e82f5119a219c43288fd178e0dc615c836d80d630e21b5c24f04a6094465387111b150cae1a38a6906510bfe404822b13bd05163a78834813f2c5c4f5834705720acc04f824f02890bf6567888512e10bee2da894085c7043c67c42d38d0a1a3c1a042c5869e32c214dcccf05fd09f623b8a6a84971a14347863a83b30fac5cc84bb0766107c242875b126e23da0e0c2fb145506e64028411099d06d61ad89d4805b00b422b8dc0831f19ac18e402782ca009a0aaca77160626a45c181cd0f3a08140bf8a66827f12045c140cb8822032a090c00908ae36ac31240e188ea17fc56c40d9804a12dc4c18b7a815f28bc31240a9802a005c4d281ea80b7002478f401d9ae6048a00dc5630aca159c0548699015e016c010801b02ee036400e8b3d010a045c1d88985186e0a4436986c70dde17f44318cc506822d4c3f9891713ed02a602d80a915d202be00d801d1a262cf200ecb3d0aca159c02d802102ee036404280a900360074057869901ca1ffc38c83fb079e27ac0aa80e10efd03960dc8bbe815f02a402d8021003a0d3c20380af181d02a659e856501ca02a42b380d900b600742b28495069e00840bb8f3d0d322752054c5670036016c06c80210dae0074054802d141102a60908d13069e008404286d70822206c016845f1b1a05441d28c0f10c2219c3488687070221944c982f917b608fc46e82b30576229413c824b002202a2090c021010a1b5c0bb8bbf0bfe3cf44b1895d156e0adc34887051512043c08986e91c1602ea06ccb3d01b21594072c01b00b600840428291156625741fc40d9803a016c28d835b163a04fc0e1847b16fd016e02d8b3c81a30d745348c6306fe2bfc1e783ed103a0ae2062c85319b5016e00d80c5022e11c46fe801b018a016c0168dc080b7159c00d80c502d6016c34c8457005a30ac4318ab310ce2d4c3f9895d13261c9c39486eb0dde063c328864f036a1a642e18f0b008e338c50040c583b2016c00d827d018a26543828aab1c92350c07280d9024103162b3805b0d321ca439386a503b2) (ReplayFast.packedGroup 6 0x1e4036896312ba1c14544814d093204442b48a25097e0396342868f1455027e0d1836b0569010e021809f01d6039422982ff0186075419988fc83ab114c0e884b709760f540ce8429084e28ec0f340e581d615ac0ea834701ca38d438841d580d6364456140e5868e010c0a0809f0ad609040728d8b15860752061c45305fe030c199c89710ca28c40f382f505ae10b472740c391fa262c14d84588087027c2b5828f068e010c38c80e5158600bc0ea84a0805f0d1c65f80c3005e003c128833281cb0d1c07580091c6218942318963197e1c1406182ad16b1010e07585ff17f211d456d84ad12b2258c71883d5146220f4555804305c612dc0458183003224a416c82db061214b204fc56b004205dc014834f046e32c4072834f013e132c4f582cb0a7e1c441a784cb197e27ac0618b16866335540e884b908ca2e0a0e8c3e1089e12ea0d1c34715fe09e450183310876190c18186bb034609441bf800f03a2357a120c3471a3e030c1b5833281870d1c0618241049e39f429d424194060d1c06182410346093c534839b06060b345a0443b868e10ea125c49914d6092c25fc7270e520c940f641d5849e0cf40ea443b866214fa19ec347065a0c0a120c3471406030c4f6824081872bfc1a3837f18c60d1c1bf8a070596030c181825102090cce0178c0a807b1ea401e4061899a27ac165853f08761c442bb80610679027e607824f069e0c0c1968333013d10ee1a784cd13d60b2c1fdc30304a20aa45fe8104850f23e41a7849507f627ac16587a90a7e1c546298286863f0d6c534830b060e2924697843b181906561ad8a49097a2d3a0a1c1950285006e18f801a84b7096c00d416d82da006a21bc43700350bc6178801a886710cc00d44ad972e006a019c0330035098e131801a8433086400d437986f2006a1b7c36f00350d0e1a1801a89533ac400d44a79536006a14fc29f0035016602c801a835f06bc00d406980d2006a130c2610035128e3f6801a89332a5c00d41098212006a247cf5b003512262ca801a823b047400d400d801a006a083c1070035121e256801a890b2fa400d447f8e62006a0dec1bd00350a3e147801a807300e400d4185830a006a23bc6a90035116e6ce801a80af015c00d44239596006a20bcb790035103e693801a88133abc00d43fd9ac2006a1fccddd00350fde22d801a87cf30e400d43dd9086006a082c10500350f665e9801a876724bc00d43ab925a006a0a1c14300350e862c1801a871f246c00d43878dc6006a1c2c6ff003503ae075801a81db03b400d437189b2006a06fc0df0035036e06d801a86db136c00d43398a56006a078c0f10035039e073801a866f137400d40f581ea006a197c6df00350c96368801a861f1b2400d430d8d9a006a184c6c500350bfe36c801a85c3150400d42db8a86006a16cc54900350b5e2a3801a8547290400d425793f2006a112c6d50035086e00d810706be1cb400d810706be1bf429f82cd0662050c60c41bf837e080e1278409057503a61af8d8b162a1024166839c81c716f439986950f6e1df43cd814480931d0c2834013803602fc0108049002603ac1514049803602fc1158021010a012407580e31772219c4c980e90d32206c65586d90e4a1bc424b805e81d3006c115805901d2205465540e3817e08ac1b38809078d02fe00d804901c602fc06b889913ae24044ae80eb18fe189431080090b6e17e407c8457089e110c09ac13509722d241d6830f030f006c3788e390fb227140de86c50f4104d622b8c7f08e60c3a07cc4b7097607ac2358465070e2d2206bc01b15662a2407c8225152e1b446628e850e4d02fe00d80e301d601240c3845301ae04d405f88611566225c480895d03d6079c25b8625070e10a40048b4a826b006c22980eb097635e447e8901120601c403e8a31156629f409a814c830f006c07180490406115c0c38c7f12c61c145558d551ac1080e071804901ae05bc0c3418d8e0614241298bb713f505be00d80eb0066080c25d816f156223f44818ac100e201f45188a7d0269035e06b896318fd061e1af89fd183904d600d86250b5616dc28982130a85038e00d80490ae2038c07582d708d611940588457089e075c5c18a6b010a095c09a40b188ca11ac2398187016206342f841878036119423580eb1772219c4c9801b010a36fc54b83df041e061c5c186d104350b5e00d80eb01c615c402481db08ae113c221825903ad0a0600d80eb089e110c12cc01b010a1fd41e9820f030e2e0c12bc6d10d8a086e0f689cb17bd076e00d80eb03b5085600d87230fda07b20edc01b158204ac5c284b70222045436886c500fa0824480856903da3a142a9418d80361b5407c890109760cbc5a48187826a169207cc0f9003504d600d821910ce264c3948a97139504ae00d84b7120203e65598a89044a1ca454b8e8481c7006c2b880490d32038c23584650256113c07c412b803603ac34c80d7132a1ca439386d103da29ac1c083e1037e2ac2071c01b0ae21a6402480d3089e110c07183d501f33584535886713261ca439386d103d9038e00d8699097213d44808ab31512089476740d3803603ac34c80d7170a2b044ca807d0e521c9c36883a0814f305c4fe83070616190c35f8d2e81373a1c00d404984da026c0108085009200a44a5801b00921b6401080ed1412))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc43389930e4a1ca437686e9076906ce0a680b9099206f42b540b781ca08940218861131605340a887250e52043404186e70dda1bc437484c91da60ed405b80b50c9a0b64499889d119e079c179845706b606ca072c2250086039401084571712075647e83b71201039611281dd14620b6444b836f0dda1ba41808083074a192c123890f03aa0392180c043076a0c0439443b58c963b4a1b7c2250e4a0c064c98a7d17f215aa0fcc9cd106e0b5a0eec04312b22fe42e688fd10c202cc0a88b8900d6020c208881b069e25d41168ae083b3280c3b441d58006075209fc6ed089204fc6d041d5860213a20a9c13902a5068e61f82d681cb24a429682d6808703ac021856d03ba068c2b58225001207641b78d911542258c03c80e50e0a07e20d1c0eb034506ce2498b591952280c166853b092632a45038b21080627b432141a3808615b40ee81b3044a0e6c2b5814d0012068c0ea818687372acc4ae81d90ad506ce11283ed08ae12ec55888fd120201e40368897146229d45598a8903ce0b5c1c2814d0e4a02f40d9436f844a00240ec818712ba1abc557430183963b720eec56b06de15b40108043044a2a8431286850d1e25644b1895d14ea2aac544872503ba0e6c3b9882a83bb18944b18aab060207721cdc7bd0f6e111422886ad0c763844635436f8ada010c010822506de1ca44c5899514ea2aac1cd877510550e6e01084570f790dbe01087770ee20dba1c9cb7d0f790dbe22b8a8286d708ac655408d8dae225c4328a751c4e0f0417a81e9011a3c4218cc46308ea347a17dc7fb04410a1e00481a884bf3c2c5e4862484b73c341928109198a3c3a04fc347013e362a109ca7d03b3002431241d5817213220c3c62514660b5a0adc3470e2210ec15c41298e3a04a209dc1090e4904a608487290e4a1a3c7784109864a0c245154101906606aa03dc16b0ffe068c06a80ed063d0196160806480df1ffc14340438ada04a4021869b00de04044ca82630e4e0a1403d410187d603ac3828aab02120cc203dc3eb01d61bac6628341073e29e4198406f80861a6c0c3812907d60404075815b03a601ec03782fb029a076431a813b116a22ec45b88b9146229f44c688ff136a189439381d10b5a16e433682130ef60b6c39f8ced09d104ee07580430202061c094815b07d61a6c0e9807b00de0bec0a681d90c7218d412d872709ea26544c68aab0fe612ec0e88443033a04ec1d781d50541096e07580430202061c094815b07d61a6c0e9807b00de0bec0a681d90c6a097c338866d03660a8405a80b903aa26bc4dc889714622aac0f182d705b607441b7859110e1075607580430202061c094815b07d61a6c0e9807b00de0bec0a681d90c6a1dfc3bd85ad0b720e4c39f899f133a243c45484e906de093412d81d483b31a6c1f581d906d626d4544826306321c9a0ecc69b07360c641928263154226542d681d887371a6c3938c91132a167c0eccaab03b10dae34d877f0ef616b42dc836b064a098c32a898b14620b621b5c3190e4e262c1098a3110a20cce18482d6863331ac18486af06661ca217dc69b07d621844318ab310ce28c445b87f3120225744c983b303a2189412b82630e4e31ac2dc86710cda0a844d0877a83a705441d28bdf10c6219c1928309116e264c1458c6a82b71a6c1f580eb03a6098c3948727061231ac33882fb00f60dac0ae815b12c622f4555831886d70fac4318ab3116e240418cc2a10976351c52742fb82a2353c145426b82d217040d541c18042020c1f780eb0d3602040a883cd10c6219c1358881116e264c391832505fe0c244198a2b0356170417d418782021ff478c4101808615ac080856c8253010c2b580eb004205dc751410181d61a6c12f802107d604a40c381510846053403781c1097623f448088971512079c13181010e4d0706075825f0042061c0a8806f029a108c1f5869b089e110c0e081831706289405c831908920c941318333948e0b5a18cc727192213d44c5898d0fa638e451887f31bfe0b6a0e0c3eb0d36333c237875311fe3a9455f87f30b5a16e4192897f0ef5061e34d8ab310ce24044ae8993173218843ea872682530fac34d8475157e2e643fa84f5064a0c24480807b0dda2acc0fc8a2a8087010c2b6410593fa14fc1668104822b13342f88ba2808703ac2b58043030e0ccc09488fd1202240c44b8ab314fa07ac0f38151029a189400a80b5022a0024045412986320c2419281c101d6068c6aa81d1096e11945c18a6b068207b434287271316265444b870503ce04a40a6431981d6068c3f08151029a044408a831911fa240444b8a31151207ac16c8f0d0046289218ccd19096e289418c801902d90cce0e080eb03460ccc192830906d611ac1ea8adf15b616b42dc8db286d703ac0d18443089e07040c18b8314d624fc1a081ed0d0a1c9c648899314fa18942d68606866703ac0d187e102a2053408881150666355423588fd1c6228c4045801905b10cce221844f030629ac512801905b205b451881ed1316257a0e0c0eb034630ac6e08ab310ce113c221890112ba264c5028d470c4a29ac3bb84be830f03ac0d186f108e606f419283090382113c2218145066635541ea88fb15be2b6c53b85b9030d0cce0a28b8314d60d044e3871d076a26220e0c473011e2c4c34281c0834700840bb8d910c4a) (ReplayFast.packedGroup 6 0x12f41278a69067a050c15840ff849e02ce19e82b2806b03ac05980150d3208943948035036502ce07580150166008201ac225002a1a6407f80210e5226545558d470222036c073811f076204f43f88034823f351c00a807104122b3401ac0351a85044607f8021002a1a641128729132a2aac6a38705091a02e409040ff802a08940758a0881cb19bc63540b9802a05340878c5e8167089450440a990b6287a045c5f11901010e0f58d1b05b100be17a8e4f05ad00560758014803b114c07c40158ada010c00a856b011600bc07285d3003a1fe405980b50c2a097405c80a90fca278205cc5d30ff212742008ae0816b30ac6e08ab310ce113c221890113260094131828509322dd2059ce690e32174c05984a1081a1e5a059c5d90153174c3fc8420805f022c2b5801d008600543fc802f0ba610541728ead15c22a8c3cb837d00f31d74321870d0c2214d412e8f1504763092017c56b0012022c31289630e0a05440a6802f001218944b18aab0e0a086408880ff00f211942358b8303063a3203cc00915be356c25b402f8ad6022c004862512c61c140a88079029a005438c802f099212941208453042100be004862512c62aac147819f027a00bc0c184631625022e010856b01ca15ac01081770c4a258c382801d008600543fc808b092e00a40da83c9035d022e0108c2b046e0b12041cd7d1b12381a020cead052d00562b680150ad60574059804300820394433899301f6098c559895d1202218451888970c4218940b685fb06121bdc31d858d0b1235cc62b81e305b6110c227846f017a0cfa020c0150ad60574059814d02a2108c020808301161bc40888a250275022e0208b5d016a02e404588fd1202240c44b8a8914fa078c07d86210c4a163408f408b81720c2419280b50116079c6b988990c762a2407d408b81720c2419280b50886113c04584b107a20a7462b8183170618ec22480a8817302e405a82d7126628c444e898b03ce1ca4221829d011702d405c808b11fa2404481889714622a2453e81e305b60b5c07d86210b22047e71c810881170c9c25c84bb08de113c5c18a6b01160c9418484490c76048c054c0fb1922262c4c98e39112e29f45a681e28117061c16b8933113a078c2c68d9a80330a541a38394802b15ac0ae80b3008600544308ab3112e28c44ae86250c4200242fd86f70b12163416c82db03d6078c18480bd0a5a110c6b681ce802b15ac0ae80b3003a010c0a68151021a01040358247082a02a40ad86f108e604440de808b064a0c2400a8019031e047c25b418f91fa23ec480889714622a5454481e305b61c9c21a818f1da5047e2278443029a044423984b9045e0d0c1d682dd1266276416d87d9023e1e8216ec89d109a078c18e82c71d3e2312054c04102ba0bfc22980a905ba022c49980b905ad091e2b5815d02a2053405980090c4a258c5558265048e0c042398111096e03fc0c1430180120544035814d021a1324108845302b5091e02183cf097212ec2398453060104ee09d8995155635f41238326827703ec09d4327897212ec2378182862b098c1a0844906121c92180c3470816209c24f82cb07f6318a04fc49f013d0576059801d004205740728043004205dc01486f1101e06bc1ad8d8d18622a3a0aec0b3003a010c11585cd033502ce18084750ad617fc02180b3051e12b45fc8e1b00d6258c1e7870515560ab425b8443089e056c0ae80251705056e0218347052a056c15c82bb005e280c1968253049e09441838643001e032416843018ad6010c059801d004205dc5df89630e0a279c63782f3880e01260248c0e848f0f440c141dd827a060a0b6c8611566219c518895d13260b6416b86250c421c9439486af0b1238e41234121888a11445c140e580123a8a06cc5890ded024e01081771909007600e856c80db115c004862512b2258c44b8705155632340f581e71146059c5c7846d07a612d200ec225003a024c03680d90042115c0d987250e52352c0fc8689048e0d044e18c6b08ae0e7c18a8ab313a224043dd83270f4503661128083074a0544344869310c2219c518899305ae1c946bd86af010231aa036c093044a010c036802108ae06cc39281dd0e5101b6021801d0126185403680e50dce08944028497105e1e6406c87bb03ba25f206cc45f036901b6112816d0e4a262c4ca8a3114ea1c1416b814d02a202e403c806d106220a449289090a5a18dc35984e90b1e1eda049c01d044a0484010802d08ae024c06c899513a21c943948d4b0f3e199463540d98e0a2aac0ae80d8812704840108457005a007411280430126077439483f905e6262a0eec1f90cca07720fcc6af03f2143a049cac30042115c2e9822502da1c9426b898b01260bce046843c82430074112812101060e940a886890d2621844338a3113260b5c39286af18d6334c040412181ca0074021812108fe045c05b41218242007411280430cca15ac0048237030e269c357845f03b90486021801d044a1c944ca8705185602dc072c1210ad502de4028dea803b089402180e5016e008422b81b30e4a1ca437686e903ba007447e889714ea0e320eec3b51da60b6432483928367115c112898b132a225c5188a75155607ac0f382d70f7620ac52d83cb017a10c41d3833e816f039411280b714620b5c16c81b301060e6c0a841b38086)) (q (ReplayFast.packedGroup 6 0x58c50680f2806b0d240018e650519003600a80eb1772219c4c98486800f000c40d8411001a0dac6898cad06260054001881b00420214075800d06d6045c0a4885f152a218444b8d13000e01ec0da846314920e042ba816303d6078c0e581cd006a11841d488ef117e0cd203dc0150042021407581170292217c54a8b0310c228c444b800305e208941e082d7006a05f423e83a9040210d418d4007801a000c40d841101d6005401080851a26045c656814910c6220403d8007062501ee208881b004206d452487430aea058c0d585a901161f9c3c84007802a021407581170292219c4c988611462089400382d90b6614442478722801b000c40d800c806b2b5447483f0801b000c624835b02223632003c0eb002a02144308863112e22041e081ab1e8a06a40b3817d02fe1eb2001c007000600540758c868007005400180850042001c2e1862512c61c1455580348007005400385c3001a01ec00180ed0126021c34f8d3f02a20fac6168441089a218c3fa87f303621dfc3e9819c8127000c00a800d00c3041c0094003800e01ec00a800d00060d3403080d50656021c34f83eb1a760e1a030c007002a348c001834d00f6003403083990651018600380150b8618944b1870512b2225c03d800d0006115c0f381c900c205240868093012a208438484a501d102560018de08127115c00380150b8618944b18887001a0fb411e89f3050e118c6984061802a0034001808500c212940494061800601ec003834d00c1024e385814101d101ee0758021002a001c038c0850125015e4328a3114ea0bd416b81e90f3a393a006c071001a01ec010400d802a015c34f8087001a0a4443188b71bde03b46508b531102218444b85c907de0a7c0398acf0a420dc45c781e7088e1eb2038c00d002a015c04382911566240466f807080f7015c0068015010e1a7c1488863116e0fac1528269054e045c2388af1071632845a9885f1606060c43d807b171e32540b8407b88e2045c46c8b3b040101c60068057002a021c34f829110c622dc5a98881004217241f7829f0a42098456781ab054e0dc41c88bd680af003408b8d130006005402b80d501b6039c07680070b86030463f8ab912c62aac08f87fb06be029a02bc00d022e005400385c31b990036075800c806f02b41ce400d802a001c691800300e2279400a800700ae008463f89631c92001c2ff80030e1601c400a8057004231fc4ab8a7712c620f4382823b001a043403d8148801b000c02b802108a60d4c0068aff059e2bec166827e801b000c02b802108a60d4c1cc837f0596318c18185f7001a00dc15582a91a8101ee221847505c6005410489c503ea060a038c015000e015c0108c7f12c61c147258aab12b229d4518889708ae0f040f381cb023a0c3c038807b096a0bc41ea83e517060cdc493852d05b501ee0e58457002a392c23681f3029201f41048b8f138a2b9a038c0570042001c001835300c3208468b405781d6001c00180c107da00542e4808518fe25644b188970e0a221c0a4828719ea07bc09e817d0306079a003c571000703ac003800307d6005404386991a7e0e940a887f5064a0c244318867083e22dc4c9828b054a0a9c31d83af071629aa029c75305a9000e0038003002a1a6406b890103a2355401a8867132612fc53584650886034a01acd55002a02541fe8d188007000c0038035002a1a640298151074a2f7c5598867064a0c243738901132601542528c870fed01560e88ccf0e3a112431d8b8308860a6a029c015000e03f41a380030d3201ac042805318fe258c4ae870515120534393810d0dce080c6c54053802a000c00380fd002a02140358347037d000e02980150d320e94184832517be000c6358007002a054455989011a8e218c3f98b5310c2225c34c83a5064a217c5ef80350cde19b4338851d0a3e37fc07783370b622dac0f383e5096e07c40f98054800700540a888671326218c5a9807b02521c74000800300ad014e00a807d00e2014c00380610b7a16c404e88611566225c48081d11a8e2e3c5b584b703c2119c6cd40ef83a212ec3bd84431451027600a80610b6216f405c893a80c3005403e8007013a265403d86990e4e26e4490806106120c9402980ef10c22acc44b890103a2351c635801500e201f45c7866f0cda14646ff877f07ca078c2218d9a81df1b9c0308309064a005400380fd006a1a6405c82ad133a31ac0c9866f0cda0e0428c8dff01dd027600a8705155639240a68d4703b901ee003847500c20c24192871d02520d0409e814d15822acc2278443042d018600380150d321234394844f088626543828aab01723522029c007002a1a640814007806a001c0148015004202140e08013020e0d6c6c888150139001e00a8021010a05444318b5319960db434c85c90a3e0a7c4338993110201840e083cd10fa185c0298f2904ea0c244578723000e1ac4357885480c30054010803500c2344c3ff812105fe0c7c1ad8cad028601ec0ca81148243045c6898015010a17240a88863110233ac5a98ccb06e20db434c851f10ce264c42f8b030e460bb40f6812115ca09f2090c59d0c05018600a8021010a05444318b5319960db434c85c9053e219c4c9885f160621845188897006a0d3c1d28059061201bc05d8d91027a20540308463030904460108015181e) (q (ReplayFast.packedGroup 6 0x12cc0fe84328023001c00580ed00221b5c22a802d10ca28c453a82f505ae1eec2178e4e805b0034003800b01da218447e8959029a12dc0ff86208023000c00883531016345a008c00b051e001a006c00b01da00346158ab31202336c003400d8ae2002c01680ed002a021c0a888671326218c45b886110ca000c01e85d1001a001c17f80110d3a1c8c22982f51b921ac4373828318d619c4152402d800600f42e8800d000e002c20a803f08a600b4005800702ea005201fc80d008100f62b88033002a002c003838910ce264c559890110c22194042803e8067002c013c453000d0036003800b01da11546e0800d05e215c4003800b08aa03b400a8175011a218447e80b91aae296a006c571000e002c22a80ed002a05d425d808d11f9002e02e800d0006002c3238027006600f400380030e0e184478d841d06f60df43d487bf143e02a43a08078806700f40138003001600343238007002a021c11080331cf50176003800d19a6009c0058003069a1c2400686470e5900f60058570804f000c005800d0c8e344c6f0400d8016000c1af80130006003420a800b06be001c689870b073a0b3409c815315f62bfc50184ab06f60c1c18180c904a60b44321400d81d6000c005835f001a004e400896c801b002c0018d130e1600344058d5c801b002c2b8806d000d002e075800d000e002c05a8007002a021c34e83a50612335c373806102a2219c4c9801310c62d4c63581d30cde28541414013890e0052006c00d004e004c00a8c2b10be2a544308a31000e035c4ae890108e2045c001822f0c4a396425183230b6e3bca009c00b0026009e0068345002900360058003001a009c2e88803007a1072016c5d110061e5c7568076804f001c006800b005a004e0018172801b00540428061001600340038151156624044318b5300260e945ef8309004e11c46e081ed09720166221820e804f001c11a8015010a000c0058c6b0cde182428f85a916d9004e0038015010a05445598901033e0184343801306120d0431d87650415004e0038015002611c4140812a80270054042815110ce264c392868700c221845188c6b0d5e0b5a006c007002a02140a8886713262acc48082250e521c94030819f0d0e05444308a75112e001c22b83c1156207e41a0850c801703ac00580150296021c005800d1a26005403e8037002a2fe44ac896312ba0eac51887051512128c02e814c8017002c0758011802a1a74043800708ea379c3fa806119ae0e0c1e8844908862e0a005c0eb004e004c6898347000e11d4001801500d60544030886110be218c433889714622c0c5a9899300160c2405d8185021a04f400881050e2207ec007823100b1002e0a888671326000c20a83470e4a1b9c1ce805900160b340a983c505560cf2035c003004e004c689806b00b310542e8880d068e0a2412182b915460df40ec40378006105401b8058804f001c23a8015010a05446f387f510c2217c431838307a62c0c5a980611462225c00a8085000e11d4221818317060614454813d04920cdc0134061802a0c9434883a480b30d1c00a806b04120aec15c8e8504a6280c5fa4013844a001c23a801501d6296c1bc8457081223f43cd8ac100fa28c40d14007800e005400989e30041004e2b880030026203c003801500b20bac745806080b3001c17f8013002a008404283e710ce264c03d80590d3a1c8c373808107850166001801300f606ec0038015004202141f38867132612640038015004202141f3886110ca03b417f8003002601ec0dd8a3109460b6416b833700ca001c00a8021010a0162032c2ff0d0e3a1431d8929115a0194296407b802a001c010808507ce219c4c982ff14ba05ac0098003069e0bca038ca2b0c76250453585b310f9004e00386d701da00540108085020e117c03d807100260544680886110c6225c4328a31110207ac0f382f507ee0b5c0b480bd085a022c060833f039e0f5c4468287109e0604418408b80e215c2009c003100a001c0768015082218f4009842b06ce0304579870117e218c418284d3047e1244022407b800e117c01086d701da0054042807b02a2340443088630e0a225c4328a31116e116c0f383f705ea0b5c05e842d0d6e022c19f81cf111a09ec418868d08f1022e6898e4e80f701c4003810700060054009842b1a261c2a038c00708be008436b80ed002a021400183e710c2219c44b8a751326259a006c009002a06dc5df400781d6001c01080710029001e001881b001a08ac52c836301d6001c001800d04560b2401080151772219c4c98863116e220440d8085077e1a743918225006a0f3c26785f1035900d618483250d3a099c6238073106604240d581a510f616cc0c4400d8042001c00688f310ce264c2b8801501023b92006c5710042001c00683e307ae0f3c00180eb10360d2400a80850d3a2ee4430885f10c6219c44b8a31160622dc5a98993006a1334231849501d60054010808500f6044c087808b039a078c0d081990a3e1484102859d0545022e0108b8315aa1fc44778461191901ee00a80eb0042021403d81cd030a238203dc1e30332080201ac0150d3a03ac20b822507820b5c16c8723170629ac19b86af115218ec3388ec0801b15c400180eb10360d2400380150042021434e8bb910c6220445b82a7047e003401a84cd0746) (ReplayFast.packedGroup 6 0x1f6001836880f7000c1b04079800608ca03bc003045101d6001835880db000c5a8406b8006250a031c00306a90186001813280bb000c577404b800603da020c00302c100fe0018a0a8073000c04c82cd069600e419d403b80fe01d451240398556282a01bc00318da03dc04c8294805b00b401ac00316b500b6003800b08ae089400885c318fe1a64057895912ba256c3cd879d14ea2a243f98cf7070a1c7c09283d50121007e11284730de238b200ac699011d002e0018021000e04dc0058361006a08a401b8a591032089405786250f361e744ac895d112e29d4544891f0f7a007c38f86f10ade0054044802d04c2057a00fc00306c208a452c8819004219240088e8513962c1c00f403780062d6c00180350452001c01081370016089440f8625015e32ac4ad879b07de1a6c05140358006001c0108137001603045fc822512b2258c057889714ea221c3cd87bd006a004401b86f113361a4474289cb133a30d40f281eb039603c4512807502f6069a01bc003002200d40108007026e002c0608225015e2fe44b188870072266c3e68015006e0224674403981821a7400a40358006001c0608225001600845fc895914ea1ef409b80af0f3a1e6c4ad87f312ae29dc4ae8a8914fa17fc67883850e6a2ebc01a86ed027e1f342b7840f02fe1a641ed8bbd077500d6112871f12d61a143b984811669002e0018b5b0006001c010813700161bc41128b2e804f0f6c6444011800615ba005c00306c2008400582290926132c5aa8011004e0a3440c8137059608943128a5316450046001800b04520d8424984cb00220f3c5aa844b08ba00840038137103e15fc63f80890d3e258c4ad8bad110e1fcc14389710efe0ee43d64011800604bc11489eb08f609e41578c6d0141002e001844b08ba00840058011006a009c06081370ade00de5fc895d123e258c44389570bfe0224016887d02a900d6001802107de001c060813717f217fc34d895d1362247c3a9856f005a2e0a00cc995110e21f43d640118022005600184110266070c505809900310046001800701820d8440f89df0022303c25e824f141602641588279065a31b452a40118006001c060881f0bfe0d8426689eb05960d5c01c400b80060084225845d06c2118c2408b83002a002c0088027026e2fe44ae891f0ade00b611280890d3a0984224899a804f000c11982c88017000c1b08463002a12045c1800b0196018c7a485ff007210dc22440158006030477b823316a9004600180210ade1a6c1f7845d025a02245d682fd1281002e00184811706008400580c1026e17fc112803915421a3c224400b800604b423183610466277c2658809079e27ac11282cb06ae12144c5898d14ea1fcc2b5869901c625bc4a040078ae6000e0018007002a002c083802d017d000e0018027002a021c008800b01d612b40a88ab312ba1894018c5ab0b6e36ca013c027000500b600a80870022002c07584ad02a22acc4ae86250b5616dc6d9802780220054003808701d60544559895d0c4a16dc2d58901095a38e42c383271afa12c462b4003805a000c01384150022002c0038015006200d422b816e806b0d7c405818d182900c60088007005a005400580bf01aa000c01380d71132275c480895d01f218943108457089e110c2db85f9026900b6016801107420052016c007002a002c05f8027000610541ce80c7068e2e4c19440278022002400a808501d63212008c571005a009c008800708a600c2016c00b0022001c00a8107017d009e003801108a600541c48ab31202002c0838eab017d00462b88011005a009c018c015010e002c00180eb02a22184433889714ea264c02081d6804f0044001800b007e001a008c007005a00541f4801100760044016800707d2005434e8087001603ac5dc844f0886218443188671462220445b8993006a099c53582148023001c0168015001603ac02580310022009a018c0150d3a001c04380eb1772218c45b8e2907d20a945a9888110c228c4005844f088613142d9855b034a0594251824d149e2294456847904de20a431d8339066500b62b88007002a002c05f80610006089c20a85d1006200b402e819b000e005400580bf01aa000c11281b30e4a07e439486e7139600dc6c588ed08122ac41c083a707e901862b88007002a002c05f80d5005a0044042815110ce264c4308a75112e000c020802700bb02c40ed4011800e0054042815110ce264c5598901170a36fc030846907be0042020c007000608941c6402d800e002c001802d007f115c0eb402d8ae2001c221844f002a002c05f80d5005a001c00a808502a2219c4c9849904b200f62358b8314d600ce4e584be805b001c00a800b017e000c22b844f0886203410d8007002a002c05f80d5010a054443389931566240401380610021009e001880d00160952008c007002a09945c184490e4a1c9c18489ca801b0bfc52e400b801603b4006800700663702006c00b002200340768015010e05440138ab312ba24044308a31112e001c2028e271cb200b4259866907a211dc470402d801603b40088015010e05444308897001a00b401381e71566257472c81eb1c4e1014432800708da07dc30e85b7153e161c4358a6b176a3b5c186810a805b002c00880ed002a021c0a88ab31202218c440800d000e00241f481a90066)))) (q (q (ReplayFast.packedGroup 6 0x405c82ff0e4a262c4ca8897155602e401080f50039000600380030de200240d780150002002c01c800b002a001c001847300121bc4589862515be110c227895d12ae0f4c1078b83151229dc4e384bf09322c643d089cb064a1f643338ed2807301dc4078caa802b000c378801109be001a002c3390d71000601a80030de200e401f803b000202e401c80030de2120c00580430ad6005434c80050886113c39383d5131626245188a77184236943ee809f008f0c24038404397f2386c64889570ede274a000c0030de200e4000803f85fe0312000c001007717fc00340018072000c37884830086004401f86870d22000400482b716260c2401d403f800600e4021801107a60f7c37884830e4e023c4ca898d0886060c41e8b531706011c0248acd053e16fc42b4001801600fc40680030072010c1e780110de2120c343869100a61d343c78aa30e5e01642d480010fb901664ec89d715562a2425b84990077110c18b400187a600ec08d80471b2e000201dc3d30076126431d883f041e09cc16f403b932a2a24443883d1556122402484b71976060c0bf803b1b262892029c6f109061f7c55689d906122aac31d8059096d010e01c80030de2120c25c88fb160629dc0238da5009202ac01c80030086120c25c8901151223fc440803f0cce15ac3488b19093204241a089a9007628940b28cf5034a16cc0be87588093046467c40438012038201fc03900060fb40028043007e17fc2b540438de2120c75489011512012447d8a77184223f4432889700160bfc07a84530e420bd434282c30682270c0298e08800b1a6405540018642010c35a842f00020014138403f800600e437884831d52240454488fb14ee2a5458183ed147e011c6d287dd0ea600fa024c325012d010e191832104e61ad44a7403f80061bc401c848301561264347863b107e231c1398323063a046421782c68073002c04c803f007215c201fc011001600fc40784110042001c0bb8042808f046c6034043800617fc378862312ae29dc6d2874d184d00fe00385ff00061bc401081770c46255c53b8da50e9e120c610895d123e016a01cc0c100ee34a2001c035000e000c07a82ff001600e40148453018600fc2d480090022021c20a808d038e058c0f58899106e2a2416c851104ad00fe22980f505fe1894589895908de11a444b88651462010c17c4039800e000c07a82ff00fe002c1478bf9004205dc008895912ba256c44b8a3115121fcc20284a3007200fc208880f099a0bfc147802102ee2fe44ae8a8912b61fcc07a8959112e101451884a3007200fc0058048807f1a6438f8027012100e607a8f548007000c01c8037806e09b201cc037000e02e4005800f047202d404282cd00c201fc13b8439007d003e03f8411080e03fc6074003801e001c05280110b862c4c00380a5002231fc4ae8a890d32000c41687d1008e2f040434003801e001c052847517f227cc4b18aab0005003e007802d0071011e373807f0fa20c645e080bb00b9003e052844f0886001c5fc895714ee257448f8a89014a11d400385ff00fe018400885c30d3202bc37386e9008e053c05d89fd180a190c5018afb059a0b2c007820704a201b2023c5c312b61fcc4ae891f07da009c5e08971008d02be34c8c210fbe1d4c38f8309008d016e010817700221a6402d899a814b029403f80af00c2303c0e18403016502be03f86e7017e054c65f80611642021405d81c313fa391c32140a5800e002c01485ff00423304008409f8ea62fba001c4b5079e000c025839c80e323841bb894113820dc40ab82e0808f1d3c4708145122e0db4023405b8612042448b809b008d015e01f80848073050424f8039013d008e03c8e42803f16ac70c401b8012340a005c035000e002c22f86d70036007c02b80d3131602bc392401b8036002c0118007004205dc31281af12b20efc02b4023800e002c22f80230bfe0304700862112b2015e005845f01ea1b5c02b40238016117c36b802306ea11d437880d28047006c005845f01ea1b5c010801101122974680898b132a264c44b8865146229d444381eb1c4e10141fb8dc905ae1ef46648593171a2b8c03886010eaa16cc27d85a68037001c05e80d10016008c02d8bb111fa240c109801a80b700d40118007017a002c07a80d10186034c231805b01161054057808d014902be00587cd0faa07a450c8620814b021c0d784a70b5202940e381c51935016e00586d70012016c3e680ae8047001c05e800b01ea034436b85ff1c0218844ac889710ca28c453a81eb1c4e101425482d703d20f2c01183d91c9e359445382f681a7002c07a86d714b6030c0ea40bd80220084068800b0dae03d40038177015e18940c3879b0f3a25644ad8897146229d43f98ba903ce07ac20b87bd017a059c296892512160ddc13d873d0d16009a068c45f001500b6127806b05cd002e01a802d0172002c00382250012115c057862512ba2a2439287cd19cd000e00180d08197000c20940c980060642063c00318b902fe00183568177000c63640b98006049a05ac0031d9502c6001820c815b000c73340a980063352053c003026102960018a108147000c25740a180060d7204ec003069502660018364812b000c052409380060562046c0030445022e00187ee810f000c40e40858006026203fc00306a1) (ReplayFast.packedGroup 6 0x1c706800f801e114c009800f003e0072009c00100fa004a00fc00701ea002417f81af162618941888868801f0074050800f003e110c2278011000e0024312895d15121264012803d15bd009624c83d3041e00cc5c1401f800e0074050800f00122c4c312846508d6258c4ae8aab151212ec24c83df041e2e0c25f89cb00210076000800700060024252814100fe1c6401b800f162a03d422982ff057a21a4312400f8002004a001c0350006003c00382ff0081003e008801d003e001c34e80890012000c32b800f05fe03d42cd806707ba28e4391837111c2264c53e8e591281007e0038001003a022434e8003001e0bfc0048063092a03d479e83dd06da1c6400f85f90c3a25644ae8a311512247c16b87230a3e1abc072401f800220141f9882e803b0044003800301ea0bfc004862512b228c416c895d151221940c384a3066e00744df806500d1007600080b7001f0a3c001c035000e007400480030d360fbc007801f0c4a256c3f987810e5e00043ff8bc2803b00d40088007003e01ec007800300121a740448025010200744b1895d110e22f4544891f0e4609841848101079e175c013401d800e003c00f80090c3a17e42eb800100f61fe400e8027051a12f43d48dfa804f00043fc84cd09160a62012c00100f61254030871918b638fa00fc00700060024312801b809e0042007c007001e03040048625000600444ae8a89090d003e003800308ae006a001c001004a000c00c87ff001e024c18f400f8002003c3ff80a1036a29243a1824f0a79003e000806f001d000e00f8035000e11c40048b130c4a051c0088443089e25741e98437041e2e0c54481ed0005007e0038025004e0fb400482390c4a258c4ae8aab1512007c016869917822a8401584370e4e0c243368340805b000417d401f812a0284016801e804b001c01c802500760304021c22500830334008403b800e115c23889f2804b00ec01f8001092a0094050806b0aee27ac15d8153010900fe00087188077001c01c800908ae2d9201cc007005e0024312896315563c8400080070822201405080cf00721e3c11682bb0bae025201cc00108222014050875f0eba01146c6824f149100be01280a100d60c2a00bc2a50542005c126402b83a2355c25c402980021c3c0cb40278002009c413849b05961ea421f85df1901009e012807f00ae0aea012c00104a2094c1278db10e2a064a011c04b0161007e00084a1003e36c412882bb056a2bfc20c401f8192010200ec00118890066000809919610056000849700c62d52002c07700f62962000c027003a001401180b9000e0044000800b176223f4481889710ca29f431086250bf616dc4278a9f111a21ac07a81eb03ce2ed417782bf0582073a005c4530171000600e802708e6001401180b9000e0044000800b0bfe005437986f5003e23f447d890314ee29f45df85ab0b6e24ec4278a9f108a026c1a089c1132e268c1978697048a374c60d873b0032299a00fc027002a1bd437980070bfe000400e8005004602e40088b91140a020c012844d088203745c18341003e188c5ab8260802b001c00e83ff000e17fc00e802708e60004002802301720044005844d088200a447d8903152a29dc53e87df0fba2efc2d585b7128200544d582c31baa0c72014c01d000a008c05c8441089a001c2ff8027000200445028083004a037448b8a6b0052007c00e802708e6001c00886231a4a258c4ab884d14ee3cc433987de805326b400385ff003a009c2398001000a008c05c80110d2e1a34149863b05860c7446a88d314fa275c5df87df0b561d62013c001003a001401180b9002200d40068027132a2aac74b80b8804f00740028023017203d422984690002004417f800d13162194518802e804700d40038001003a00241f4862500362b7c4ae8443089e11bc5448b8301f60c5200ec001004200d4008869d003a001c0bb8068803b004401a8021000e05dc000869d0042002c002880f00f6031c2ff8f4701122efc4ac896312ba225c443883d123e21f4674829f0a420dc400e83cf099a118c65b804d171e08140cc802703c50076000802101121a740058005101e01ec0638bbf12ba247c290837104c20a7c4b1888719d221f44ab8a771512256451888970bfe0a1c0d5817f02f60e3c011801d03ce009e06f8b8c803b0014005801d03be10941d982e91be6299a011c021050e05fc4a24005806a004400080050d3e001c2e180cd18fe10dc184896312ba2aac54480550e4d00661b987a0800b001400c80c1004205dc00083ef00461a7c0448c7f12c625744ad8887123e1fcc143826b0a3e25bc01380511539008e2b680198042008c002817700021a6c03440058ae2000434d802107de008c17f800b003200a43788721131a1fcc4b88995117a01cc5a9898b1462219407a8c411dae15ac04485c9053e37dc01582671b8e011c002401980460bfc000869b00420fbc07a856b0112172452e859b05fa262c4ca8897110e101413580188047002c03d80391026008c060807709aa2d542498397151d00e6000869b00420fbc01181770c4a256c3f9878112e2257448f8963110e002c008808904c233a4135897e8047002c03d8023102a01e426a802100020ef45b8841a803b23c42304001800200d200ac7a10eae35a2001c4991e49000600186f1002a)) (q (ReplayFast.packedGroup 4 0x36ca01ec183000900ee6aa800480733464002403798fe001a019c001094900c600180a2805b000c04640298b5a001a013c44300090096232800480470f84002402188a6001200fc3eb0009007625b8004803712e4002401988e2001200ac621000d00360038001001a003c0188620801b000c05c800d0ada004e1478004801b000c002801501722e444808a890026003401a40158002001c00180b900c2003c2d48015011a129430a821d0032072417f801b01ea079c31088990b2e20dc54482d9001a036200dc0010006023430c818b00c21854252821d010e10540458c9b038d0056002800301720a3c00c4013800a000c05c828f0025003e312800680130004001808d094a0504056809d0152008c10f40058042000e0078011011200040038005001e0fbc0018615003601dc24b80a7043e05e40048a86800b001c000801b006a000c402800500ee005424b800900be06ba00dc035000e0024312801b001d006600080751aed003e0008003001e01dc24b8099003e006400e401f800206e200cc0070006003c03b80430031007640383c6801f001c004800f07da007c00e80070886113c312896312ba2aac544803509320cc46aa8a6b05a612fa00fc01f08a6007200fc00100fe000c0a084a500521c6468f8b590176280c4fe8642803b) (q (ReplayFast.packedGroup 3 0x27400481530061001601a8001000600140078015000e00a4020400592c625745558a89009200ec1258025004e0072000c003001a00d4005801312ba2a244b1802f0d36098c394872706120004338801f155622f402480051152005a006c003003200344b1895d15562a2401a803b003a006c0118027049500360018035008e096c4ca8aab007200ec01e400b806e0042001c00b12b2258c555800d0006184c44b804301ea079c00e81c908c60112006c043002600d2005c003001a0042002c02b0009000e0028003001501260e88004800f36d4003404784be001a000c00118d5011600180ca8087000c05c40418002) (ReplayFast.packedGroup 1 0x40028007005a029c3098033043a0724001802101ea079c44b89590015001e019803f0c26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700027 : (runProg 6 (evenMask 217) (s700027,get4 s700027 0) p700027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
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
  intro h14 h16 h24 h39 h40 h46 h64 h94 h104 h109 h116 h118
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3295,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z745 u16 16),Z1430,Z2401⟩,⟨⟨Z157,Z3434,Z157,Z157⟩,Z972,Z1572,(R u113 Z2617 113)⟩,⟨⟨Z289,Z3617,Z289,Z289⟩,(R Z1142 u94 94),(R u103 Z1797 103),Z2818⟩,⟨⟨Z521,Z3820,Z521,Z521⟩,Z1288,(R u104 Z2076 104),(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3313,(R u1 Z43 1),(R u1 Z43 1)⟩,Z776,(R u25 Z1452 25),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨Z184,Z3464,Z184,Z184⟩,(R Z1011 u24 24),Z1597,Z2652⟩,⟨⟨(R Z326 u39 39),Z3660,(R Z326 u39 39),(R Z326 u39 39)⟩,(R Z1172 u24 24),(R Z1844 u40 40),(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z581,Z3849,Z581,Z581⟩,(R u89 Z1324 89),(R u41 Z2183 41),(R (R Z3130 u45 45) u57 57)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3330,(R u1 Z89 1),(R u1 Z89 1)⟩,Z894,Z1502,(R u113 Z2511 113)⟩,⟨⟨Z218,Z3521,Z218,Z218⟩,Z1045,Z1641,(R Z2731 u118 118)⟩,⟨⟨(R u103 Z346 103),Z3712,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1198,(R (R Z1945 u40 40) u46 46),Z2983⟩,⟨⟨Z614,Z3869,Z614,Z614⟩,(R u89 Z1370 89),Z2239,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3393,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z933 u81 81),Z1522,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z257,Z3560,Z257,Z257⟩,(R Z1093 u81 81),Z1729,Z2754⟩,⟨⟨Z400,Z3763,Z400,Z400⟩,Z1241,(R u103 Z2029 103),Z3034⟩,⟨⟨(R (R u14 Z692 14) u16 16),Z3901,(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,Z1407,(R u109 (R u105 Z2313 105) 109),Z3240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3300,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z749 u16 16),Z1434,(R u109 Z2411 109)⟩,⟨⟨Z161,Z3441,Z161,Z161⟩,(R Z986 u81 81),Z1582,Z2635⟩,⟨⟨(R Z298 u78 78),Z3632,(R Z298 u78 78),(R Z298 u78 78)⟩,(R (R Z1146 u94 94) u118 118),Z1818,Z2822⟩,⟨⟨(R Z538 u9 9),Z3826,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u25 Z1292 25),(R u41 Z2119 41),Z3090⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,(R u65 Z62 65),(R u65 Z62 65)⟩,Z811,(R u25 Z1459 25),(R u104 Z2472 104)⟩,⟨⟨Z189,Z3493,Z189,Z189⟩,Z1017,Z1601,(R u49 Z2687 49)⟩,⟨⟨Z331,Z3668,Z331,Z331⟩,Z1181,Z1871,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨(R Z590 u16 16),Z3855,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u25 Z1343 25),Z2223,Z3135⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3335,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z905 u17 17),Z1509,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z227 65),Z3528,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1068 u17 17),Z1651,Z2742⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3726,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1229,(R (R Z1950 u40 40) u46 46),(R (R Z2996 u106 106) u121 121)⟩,⟨⟨Z618,Z3874,Z618,Z618⟩,(R u89 Z1382 89),Z2243,Z3211⟩⟩,⟨⟨⟨Z139,Z3399,Z139,Z139⟩,Z942,Z1557,(R u49 Z2578 49)⟩,⟨⟨(R u14 Z261 14),Z3581,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1103,(R Z1736 u33 33),Z2789⟩,⟨⟨(R u14 Z472 14),Z3769,(R u14 Z472 14),(R u14 Z472 14)⟩,Z1246,(R u104 (R u103 Z2060 103) 104),(R (R Z3051 u107 107) u121 121)⟩,⟨⟨(R (R u14 Z696 14) u46 46),Z3907,(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,Z1411,(R u109 (R u105 Z2320 105) 109),Z3255⟩⟩⟩,⟨⟨⟨⟨Z35,Z3304,Z35,Z35⟩,Z767,Z1438,(R u109 (R u103 Z2422 103) 109)⟩,⟨⟨Z175,Z3447,Z175,Z175⟩,Z997,Z1586,Z2640⟩,⟨⟨Z303,Z3641,Z303,Z303⟩,Z1163,Z1832,(R u103 Z2829 103)⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3830,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,(R u25 Z1296 25),(R u41 Z2126 41),Z3101⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3321,(R u65 Z66 65),(R u65 Z66 65)⟩,Z822,(R u25 Z1466 25),(R u104 Z2479 104)⟩,⟨⟨(R u1 Z199 1),Z3503,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1036,Z1607,(R u49 Z2694 49)⟩,⟨⟨(R u103 Z335 103),Z3677,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1187,(R u103 Z1901 103),Z2957⟩,⟨⟨Z595,Z3860,Z595,Z595⟩,(R u25 Z1353 25),Z2231,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3341,(R u1 Z103 1),(R u1 Z103 1)⟩,Z921,Z1513,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z239 65),Z3536,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,(R Z1656 u94 94),Z2746⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3755,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1233,(R u104 (R u103 Z2006 103) 104),Z3005⟩,⟨⟨Z658,Z3879,Z658,Z658⟩,Z1399,Z2268,Z3229⟩⟩,⟨⟨⟨Z148,Z3418,Z148,Z148⟩,Z955,Z1561,(R u49 Z2588 49)⟩,⟨⟨(R u14 Z265 14),Z3601,(R u14 Z265 14),(R u14 Z265 14)⟩,(R Z1117 u24 24),Z1757,Z2796⟩,⟨⟨(R Z483 u9 9),Z3776,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u25 Z1256 25),(R u104 (R u103 Z2064 103) 104),Z3066⟩,⟨⟨Z736,Z3914,Z736,Z736⟩,Z1416,(R u109 Z2358 109),Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3308,(R u1 Z39 1),(R u1 Z39 1)⟩,Z772,Z1443,Z2435⟩,⟨⟨Z179,Z3455,Z179,Z179⟩,Z1004,Z1593,Z2645⟩,⟨⟨Z314,Z3651,Z314,Z314⟩,Z1168,(R Z1839 u40 40),(R u103 Z2833 103)⟩,⟨⟨Z568,Z3843,Z568,Z568⟩,(R u89 Z1317 89),(R u41 Z2174 41),Z3105⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z826 u78 78),(R u89 Z1490 89),(R u49 Z2495 49)⟩,⟨⟨(R u1 Z207 1),Z3512,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1040 u116 116),(R (R (R Z1631 u16 16) u24 24) u64 64),Z2705⟩,⟨⟨(R u103 Z342 103),Z3701,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1193,(R u103 Z1913 103),Z2965⟩,⟨⟨Z604,Z3864,Z604,Z604⟩,(R u25 Z1357 25),Z2235,(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3384,(R u65 Z116 65),(R u65 Z116 65)⟩,Z925,(R u14 Z1517 14),(R u49 Z2532 49)⟩,⟨⟨Z250,Z3553,Z250,Z250⟩,Z1083,Z1723,Z2750⟩,⟨⟨(R u104 Z394 104),Z3759,(R u104 Z394 104),(R u104 Z394 104)⟩,Z1237,(R u104 (R u103 Z2010 103) 104),(R Z3023 u57 57)⟩,⟨⟨(R u14 Z676 14),Z3886,(R u14 Z676 14),(R u14 Z676 14)⟩,Z1403,(R u109 (R u105 Z2303 105) 109),(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z152,Z3427,Z152,Z152⟩,Z968,Z1568,Z2600⟩,⟨⟨Z277,Z3613,Z277,Z277⟩,(R Z1121 u24 24),(R (R Z1763 u97 97) u106 106),(R Z2813 u39 39)⟩,⟨⟨Z512,Z3799,Z512,Z512⟩,(R u89 Z1272 89),(R u104 Z2069 104),(R Z3073 u64 64)⟩,⟨Z741,Z1426,Z2382,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3296,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z746 u16 16),Z1431,(R (R Z2403 u39 39) u45 45)⟩,⟨⟨Z158,Z3436,Z158,Z158⟩,Z979,Z1573,(R Z2626 u116 116)⟩,⟨⟨Z292,Z3618,Z292,Z292⟩,(R (R Z1143 u94 94) u118 118),(R u103 Z1798 103),(R u103 Z2819 103)⟩,⟨⟨Z529,Z3821,Z529,Z529⟩,(R u25 Z1289 25),(R u104 Z2082 104),Z3081⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3314,(R u1 Z44 1),(R u1 Z44 1)⟩,Z808,(R u25 Z1453 25),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z185,Z3467,Z185,Z185⟩,(R Z1012 u24 24),Z1598,Z2681⟩,⟨⟨Z328,Z3661,Z328,Z328⟩,(R Z1173 u24 24),(R u104 Z1845 104),(R (R Z2863 u24 24) u40 40)⟩,⟨⟨Z585,Z3852,Z585,Z585⟩,(R Z1340 u94 94),(R u41 Z2184 41),(R (R Z3131 u45 45) u57 57)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3331,(R u1 Z90 1),(R u1 Z90 1)⟩,Z895,(R u14 Z1503 14),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R u65 Z221 65),Z3522,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1046,Z1642,Z2736⟩,⟨⟨Z353,Z3716,Z353,Z353⟩,Z1199,(R (R Z1946 u40 40) u46 46),Z2985⟩,⟨⟨Z615,Z3870,Z615,Z615⟩,(R u89 Z1379 89),Z2240,(R (R Z3208 u94 94) u118 118)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3394,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z934 u81 81),Z1553,Z2575⟩,⟨⟨(R u14 Z258 14),Z3561,(R u14 Z258 14),(R u14 Z258 14)⟩,(R Z1094 u81 81),Z1730,Z2757⟩,⟨⟨Z459,Z3764,Z459,Z459⟩,Z1242,(R u104 (R u103 Z2057 103) 104),(R (R Z3046 u107 107) u121 121)⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),Z3902,(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,Z1408,(R u109 (R u105 Z2314 105) 109),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3301,(R u65 Z20 65),(R u65 Z20 65)⟩,Z752,Z1435,(R u109 Z2412 109)⟩,⟨⟨Z165,Z3443,Z165,Z165⟩,(R Z988 u81 81),Z1583,Z2636⟩,⟨⟨(R Z299 u78 78),Z3635,(R Z299 u78 78),(R Z299 u78 78)⟩,(R (R Z1147 u94 94) u118 118),Z1820,(R u103 Z2823 103)⟩,⟨⟨Z543,Z3827,Z543,Z543⟩,(R u25 Z1293 25),(R u41 Z2120 41),Z3094⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,(R u65 Z63 65),(R u65 Z63 65)⟩,Z813,(R u25 Z1460 25),Z2473⟩,⟨⟨Z190,Z3495,Z190,Z190⟩,Z1018,Z1602,(R u49 Z2688 49)⟩,⟨⟨Z332,Z3670,Z332,Z332⟩,Z1183,Z1881,(R u104 Z2874 104)⟩,⟨⟨(R Z591 u16 16),Z3856,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u25 Z1344 25),Z2228,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3337,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z907 u17 17),(R u14 Z1510 14),(R u49 Z2525 49)⟩,⟨⟨(R u65 Z231 65),Z3531,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1070,(R Z1653 u94 94),Z2743⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3730,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1230,(R u104 Z1963 104),(R (R Z2997 u106 106) u121 121)⟩,⟨⟨(R u14 Z620 14),Z3875,(R u14 Z620 14),(R u14 Z620 14)⟩,(R u89 Z1383 89),Z2247,Z3225⟩⟩,⟨⟨⟨Z141,Z3412,Z141,Z141⟩,Z943,Z1558,(R u49 Z2579 49)⟩,⟨⟨(R u14 Z262 14),Z3582,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1104,(R Z1737 u33 33),Z2791⟩,⟨⟨Z474,Z3771,Z474,Z474⟩,Z1247,(R u104 (R u103 Z2061 103) 104),Z3052⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u46 46),Z3908,(R (R (R u14 Z697 14) u16 16) u46 46),(R (R (R u14 Z697 14) u16 16) u46 46)⟩,Z1412,(R u109 (R u105 Z2321 105) 109),Z3256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3305,(R u1 Z36 1),(R u1 Z36 1)⟩,Z768,Z1439,(R u109 (R u103 Z2423 103) 109)⟩,⟨⟨Z176,Z3449,Z176,Z176⟩,Z998,Z1587,Z2641⟩,⟨⟨Z305,Z3644,Z305,Z305⟩,Z1164,Z1833,(R u103 Z2830 103)⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3831,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,(R u25 Z1297 25),(R u41 Z2127 41),(R Z3102 u116 116)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3322,(R u65 Z67 65),(R u65 Z67 65)⟩,Z823,(R u89 Z1484 89),Z2484⟩,⟨⟨(R u1 Z200 1),Z3506,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1037 u116 116),(R (R Z1627 u16 16) u24 24),(R u49 Z2698 49)⟩,⟨⟨(R u103 Z336 103),Z3679,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1189,Z1907,Z2958⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,(R u25 Z1354 25),Z2232,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3351,(R u1 Z104 1),(R u1 Z104 1)⟩,Z922,(R u14 Z1514 14),(R u49 Z2529 49)⟩,⟨⟨Z244,Z3540,Z244,Z244⟩,Z1077,Z1657,Z2747⟩,⟨⟨(R u104 Z386 104),Z3756,(R u104 Z386 104),(R u104 Z386 104)⟩,Z1234,(R u104 (R u103 Z2007 103) 104),Z3006⟩,⟨⟨(R u109 Z659 109),Z3880,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1400,Z2269,Z3230⟩⟩,⟨⟨⟨Z149,Z3420,Z149,Z149⟩,(R Z960 u17 17),Z1562,(R u49 Z2589 49)⟩,⟨⟨Z266,Z3602,Z266,Z266⟩,(R Z1118 u24 24),(R (R Z1759 u97 97) u106 106),Z2802⟩,⟨⟨Z499,Z3778,Z499,Z499⟩,(R u25 Z1257 25),(R u104 (R u103 Z2065 103) 104),Z3067⟩,⟨⟨Z738,Z3915,Z738,Z738⟩,Z1417,(R u109 Z2363 109),Z3261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3309,(R u1 Z40 1),(R u1 Z40 1)⟩,Z773,Z1444,(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,⟨⟨Z181,Z3456,Z181,Z181⟩,Z1005,Z1594,Z2646⟩,⟨⟨Z317,Z3653,Z317,Z317⟩,(R Z1169 u24 24),(R Z1840 u40 40),Z2840⟩,⟨⟨Z573,Z3845,Z573,Z573⟩,(R u89 Z1318 89),Z2177,Z3107⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z827 u78 78),(R u89 Z1491 89),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R u1 Z211 1),Z3514,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1041 u116 116),(R (R (R Z1632 u16 16) u24 24) u64 64),(R u113 Z2718 113)⟩,⟨⟨Z343,Z3703,Z343,Z343⟩,Z1195,Z1924,(R Z2969 u57 57)⟩,⟨⟨Z609,Z3865,Z609,Z609⟩,Z1366,Z2236,(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3385,(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,Z1518,Z2548⟩,⟨⟨Z251,Z3555,Z251,Z251⟩,Z1084,Z1724,Z2751⟩,⟨⟨(R u104 Z395 104),Z3760,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1238,(R u104 (R u103 Z2011 103) 104),(R Z3025 u57 57)⟩,⟨⟨(R u14 Z677 14),Z3893,(R u14 Z677 14),(R u14 Z677 14)⟩,Z1404,(R u109 (R u105 Z2307 105) 109),(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z153,Z3428,Z153,Z153⟩,Z969,Z1569,(R u113 Z2612 113)⟩,⟨⟨Z283,Z3614,Z283,Z283⟩,Z1122,Z1773,Z2815⟩,⟨⟨Z517,Z3803,Z517,Z517⟩,(R u89 Z1273 89),(R u104 Z2071 104),(R Z3074 u64 64)⟩,⟨Z742,Z1427,Z2388,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3297,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z747 u16 16),Z1432,(R (R Z2404 u39 39) u45 45)⟩,⟨⟨Z159,Z3437,Z159,Z159⟩,Z980,Z1579,Z2633⟩,⟨⟨(R Z295 u78 78),Z3619,(R Z295 u78 78),(R Z295 u78 78)⟩,(R Z1144 u118 118),(R u103 Z1810 103),Z2820⟩,⟨⟨Z530,Z3823,Z530,Z530⟩,(R u25 Z1290 25),(R u41 Z2085 41),Z3082⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3315,(R u1 Z45 1),(R u1 Z45 1)⟩,Z809,(R u25 Z1454 25),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨Z186,Z3488,Z186,Z186⟩,(R Z1014 u24 24),Z1599,(R u49 Z2682 49)⟩,⟨⟨Z329,Z3665,Z329,Z329⟩,Z1177,(R u104 Z1851 104),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨(R Z586 u16 16),Z3853,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1341,(R u41 Z2185 41),Z3133⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3332,(R u1 Z91 1),(R u1 Z91 1)⟩,Z896,Z1504,Z2522⟩,⟨⟨(R u65 Z225 65),Z3524,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,Z1649,Z2737⟩,⟨⟨Z354,Z3722,Z354,Z354⟩,Z1200,(R Z1947 u40 40),Z2987⟩,⟨⟨Z616,Z3871,Z616,Z616⟩,(R u89 Z1380 89),Z2241,(R (R Z3209 u94 94) u118 118)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3395,(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,Z1555,(R u49 Z2576 49)⟩,⟨⟨Z259,Z3575,Z259,Z259⟩,Z1095,Z1731,Z2759⟩,⟨⟨(R u14 Z470 14),Z3765,(R u14 Z470 14),(R u14 Z470 14)⟩,Z1244,(R u104 (R u103 Z2058 103) 104),(R (R Z3048 u107 107) u121 121)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u46 46),Z3903,(R (R (R u14 Z694 14) u16 16) u46 46),(R (R (R u14 Z694 14) u16 16) u46 46)⟩,Z1409,(R u109 (R u105 Z2315 105) 109),Z3248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3302,(R u65 Z24 65),(R u65 Z24 65)⟩,Z761,Z1436,(R u103 Z2416 103)⟩,⟨⟨Z172,Z3445,Z172,Z172⟩,Z989,Z1584,Z2638⟩,⟨⟨Z300,Z3637,Z300,Z300⟩,Z1148,Z1826,(R u103 Z2827 103)⟩,⟨⟨Z544,Z3828,Z544,Z544⟩,(R u25 Z1294 25),(R u41 Z2121 41),(R Z3099 u116 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,(R u65 Z64 65),(R u65 Z64 65)⟩,Z820,(R u25 Z1464 25),(R u104 Z2475 104)⟩,⟨⟨Z194,Z3496,Z194,Z194⟩,Z1021,Z1605,(R u49 Z2692 49)⟩,⟨⟨(R u103 Z333 103),Z3672,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1185,(R (R (R Z1897 u33 33) u39 39) u45 45),(R (R Z2888 u116 116) u118 118)⟩,⟨⟨Z593,Z3857,Z593,Z593⟩,(R u25 Z1345 25),Z2229,Z3140⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z908 u17 17),Z1511,(R u49 Z2526 49)⟩,⟨⟨(R u65 Z232 65),Z3533,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1071,(R Z1654 u94 94),Z2744⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3752,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1231,(R Z1975 u118 118),Z2999⟩,⟨⟨(R u14 Z621 14),Z3877,(R u14 Z621 14),(R u14 Z621 14)⟩,Z1392,Z2266,Z3226⟩⟩,⟨⟨⟨Z146,Z3413,Z146,Z146⟩,Z944,Z1559,(R u49 Z2586 49)⟩,⟨⟨Z263,Z3585,Z263,Z263⟩,Z1113,Z1751,Z2792⟩,⟨⟨(R u14 Z477 14),Z3773,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1250,(R u104 (R u103 Z2062 103) 104),Z3060⟩,⟨⟨Z724,Z3910,Z724,Z724⟩,Z1413,(R u109 Z2326 109),Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3306,(R u1 Z37 1),(R u1 Z37 1)⟩,Z769,Z1440,(R u109 Z2424 109)⟩,⟨⟨Z177,Z3451,Z177,Z177⟩,Z999,Z1588,Z2642⟩,⟨⟨Z306,Z3647,Z306,Z306⟩,Z1166,Z1834,Z2831⟩,⟨⟨Z565,Z3832,Z565,Z565⟩,(R u25 Z1298 25),(R Z2143 u46 46),(R Z3103 u116 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3323,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z824 u78 78),(R u89 Z1485 89),(R u49 Z2490 49)⟩,⟨⟨(R u1 Z205 1),Z3509,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1038 u116 116),(R (R Z1629 u16 16) u64 64),(R u49 Z2699 49)⟩,⟨⟨Z340,Z3697,Z340,Z340⟩,Z1190,(R u109 (R u103 Z1911 103) 109),Z2959⟩,⟨⟨Z600,Z3862,Z600,Z600⟩,(R u25 Z1355 25),Z2233,Z3158⟩⟩,⟨⟨⟨Z113,Z3361,Z113,Z113⟩,Z923,Z1515,(R u49 Z2530 49)⟩,⟨⟨Z247,Z3542,Z247,Z247⟩,Z1078,(R Z1658 u94 94),Z2748⟩,⟨⟨(R u104 Z389 104),Z3757,(R u104 Z389 104),(R u104 Z389 104)⟩,Z1235,(R u104 (R u103 Z2008 103) 104),Z3016⟩,⟨⟨(R u109 Z660 109),Z3881,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1401,(R (R Z2270 u106 106) u107 107),Z3231⟩⟩,⟨⟨⟨Z150,Z3422,Z150,Z150⟩,(R Z962 u17 17),Z1563,(R u49 Z2590 49)⟩,⟨⟨(R u14 Z267 14),Z3608,(R u14 Z267 14),(R u14 Z267 14)⟩,(R Z1119 u24 24),(R (R Z1760 u97 97) u106 106),Z2805⟩,⟨⟨(R (R (R Z507 u73 73) u78 78) u106 106),Z3787,(R (R (R Z507 u73 73) u78 78) u106 106),(R (R (R Z507 u73 73) u78 78) u106 106)⟩,(R u25 Z1261 25),(R u104 (R u103 Z2066 103) 104),Z3068⟩,⟨⟨Z739,Z3916,Z739,Z739⟩,Z1418,Z2369,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3310,(R u1 Z41 1),(R u1 Z41 1)⟩,Z774,Z1447,(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,⟨⟨Z182,Z3458,Z182,Z182⟩,Z1009,Z1595,Z2647⟩,⟨⟨(R Z322 u39 39),Z3654,(R Z322 u39 39),(R Z322 u39 39)⟩,(R Z1170 u24 24),(R Z1841 u40 40),Z2841⟩,⟨⟨Z579,Z3847,Z579,Z579⟩,(R u89 Z1322 89),(R u41 Z2181 41),Z3109⟩⟩,⟨⟨⟨Z87,Z3327,Z87,Z87⟩,(R Z829 u78 78),(R u89 Z1492 89),(R u113 Z2506 113)⟩,⟨⟨(R u1 Z212 1),Z3515,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1042,Z1638,(R u113 Z2720 113)⟩,⟨⟨(R u103 Z344 103),Z3704,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1196,Z1931,(R Z2970 u57 57)⟩,⟨⟨Z612,Z3866,Z612,Z612⟩,(R u89 Z1368 89),Z2237,(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3388,(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,(R u14 Z1519 14),(R u113 Z2556 113)⟩,⟨⟨(R u14 Z255 14),Z3557,(R u14 Z255 14),(R u14 Z255 14)⟩,(R Z1089 u81 81),Z1725,Z2752⟩,⟨⟨(R u104 Z397 104),Z3761,(R u104 Z397 104),(R u104 Z397 104)⟩,Z1239,(R u104 (R u103 Z2013 103) 104),Z3030⟩,⟨⟨(R u14 Z679 14),Z3896,(R u14 Z679 14),(R u14 Z679 14)⟩,Z1405,(R u109 (R u105 Z2308 105) 109),(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z154,Z3430,Z154,Z154⟩,Z970,Z1570,(R u113 Z2614 113)⟩,⟨⟨Z285,Z3615,Z285,Z285⟩,Z1124,Z1774,(R u103 Z2816 103)⟩,⟨⟨Z518,Z3810,Z518,Z518⟩,(R u89 Z1277 89),(R u104 Z2072 104),(R Z3075 u64 64)⟩,⟨Z743,Z1428,Z2389,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3299,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,(R Z748 u16 16),Z1433,(R (R Z2408 u39 39) u45 45)⟩,⟨⟨Z160,Z3439,Z160,Z160⟩,Z981,Z1581,Z2634⟩,⟨⟨(R Z297 u78 78),Z3620,(R Z297 u78 78),(R Z297 u78 78)⟩,(R (R Z1145 u94 94) u118 118),(R (R Z1815 u97 97) u107 107),(R u103 Z2821 103)⟩,⟨⟨(R Z536 u9 9),Z3824,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u25 Z1291 25),(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57),Z3088⟩⟩,⟨⟨⟨Z61,Z3316,Z61,Z61⟩,Z810,(R u25 Z1458 25),(R u104 Z2463 104)⟩,⟨⟨Z187,Z3491,Z187,Z187⟩,(R Z1015 u24 24),Z1600,(R u49 Z2686 49)⟩,⟨⟨(R u103 Z330 103),Z3666,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1180,(R Z1868 u116 116),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨(R Z587 u16 16),Z3854,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u25 Z1342 25),Z2195,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3333,(R u1 Z92 1),(R u1 Z92 1)⟩,Z901,(R u14 Z1508 14),(R u49 Z2523 49)⟩,⟨⟨(R u65 Z226 65),Z3525,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1067 u17 17),Z1650,Z2738⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3725,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1228,(R (R Z1948 u40 40) u46 46),Z2990⟩,⟨⟨Z617,Z3872,Z617,Z617⟩,(R u89 Z1381 89),Z2242,(R (R Z3210 u94 94) u118 118)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3397,(R u65 Z130 65),(R u65 Z130 65)⟩,Z941,Z1556,(R u49 Z2577 49)⟩,⟨⟨Z260,Z3578,Z260,Z260⟩,Z1102,Z1732,Z2787⟩,⟨⟨(R u14 Z471 14),Z3767,(R u14 Z471 14),(R u14 Z471 14)⟩,Z1245,(R u104 (R u103 Z2059 103) 104),(R (R Z3049 u107 107) u121 121)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u46 46),Z3904,(R (R (R u14 Z695 14) u16 16) u46 46),(R (R (R u14 Z695 14) u16 16) u46 46)⟩,Z1410,(R u109 (R u105 Z2319 105) 109),Z3250⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3303,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,Z762,Z1437,Z2418⟩,⟨⟨Z173,Z3446,Z173,Z173⟩,Z993,Z1585,Z2639⟩,⟨⟨Z302,Z3639,Z302,Z302⟩,Z1159,Z1828,Z2828⟩,⟨⟨Z555,Z3829,Z555,Z555⟩,(R u25 Z1295 25),(R u41 Z2125 41),(R Z3100 u116 116)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3320,(R u65 Z65 65),(R u65 Z65 65)⟩,Z821,(R u25 Z1465 25),(R u104 Z2478 104)⟩,⟨⟨(R u1 Z195 1),Z3500,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1023,Z1606,(R u49 Z2693 49)⟩,⟨⟨Z334,Z3675,Z334,Z334⟩,Z1186,(R u109 (R u103 Z1899 103) 109),Z2946⟩,⟨⟨Z594,Z3859,Z594,Z594⟩,(R u25 Z1352 25),Z2230,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3340,(R u1 Z102 1),(R u1 Z102 1)⟩,Z920,(R u14 Z1512 14),(R u49 Z2527 49)⟩,⟨⟨(R u65 Z237 65),Z3534,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1072,(R Z1655 u94 94),Z2745⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3753,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1232,(R u104 (R u103 Z2004 103) 104),Z3004⟩,⟨⟨(R (R Z644 u9 9) u45 45),Z3878,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,Z1394,Z2267,Z3227⟩⟩,⟨⟨⟨Z147,Z3417,Z147,Z147⟩,Z945,Z1560,(R u49 Z2587 49)⟩,⟨⟨(R u14 Z264 14),Z3598,(R u14 Z264 14),(R u14 Z264 14)⟩,(R Z1116 u24 24),Z1754,Z2794⟩,⟨⟨(R u14 Z478 14),Z3774,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1251,(R u104 (R u103 Z2063 103) 104),Z3061⟩,⟨⟨Z735,Z3911,Z735,Z735⟩,Z1414,(R u109 Z2357 109),Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3307,(R u1 Z38 1),(R u1 Z38 1)⟩,Z771,Z1441,(R u103 Z2428 103)⟩,⟨⟨Z178,Z3452,Z178,Z178⟩,Z1003,Z1589,Z2644⟩,⟨⟨Z308,Z3649,Z308,Z308⟩,Z1167,Z1838,(R u103 Z2832 103)⟩,⟨⟨Z567,Z3842,Z567,Z567⟩,(R u89 Z1316 89),(R u41 Z2171 41),(R Z3104 u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3324,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z825 u78 78),(R u89 Z1486 89),(R u49 Z2491 49)⟩,⟨⟨(R u1 Z206 1),Z3510,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1039 u116 116),(R (R (R Z1630 u16 16) u24 24) u64 64),(R u49 Z2700 49)⟩,⟨⟨(R u103 Z341 103),Z3699,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1192,(R u109 (R u103 Z1912 103) 109),Z2960⟩,⟨⟨Z601,Z3863,Z601,Z601⟩,(R u25 Z1356 25),Z2234,(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3363,(R u65 Z115 65),(R u65 Z115 65)⟩,Z924,(R u14 Z1516 14),(R u49 Z2531 49)⟩,⟨⟨(R u14 Z249 14),Z3543,(R u14 Z249 14),(R u14 Z249 14)⟩,Z1082,Z1712,Z2749⟩,⟨⟨(R u104 Z392 104),Z3758,(R u104 Z392 104),(R u104 Z392 104)⟩,Z1236,(R u104 (R u103 Z2009 103) 104),Z3018⟩,⟨⟨(R u109 Z664 109),Z3884,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1402,(R (R Z2271 u106 106) u107 107),(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z151,Z3424,Z151,Z151⟩,Z967,Z1567,(R u49 Z2591 49)⟩,⟨⟨Z276,Z3609,Z276,Z276⟩,Z1120,(R (R Z1762 u97 97) u106 106),(R Z2810 u39 39)⟩,⟨⟨(R (R (R Z510 u73 73) u78 78) u106 106),Z3794,(R (R (R Z510 u73 73) u78 78) u106 106),(R (R (R Z510 u73 73) u78 78) u106 106)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u104 Z2067 104),Z3072⟩,⟨Z740,Z1425,(R (R Z2381 u78 78) u106 106),Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3311,(R u1 Z42 1),(R u1 Z42 1)⟩,Z775,(R u25 Z1448 25),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨⟨Z183,Z3460,Z183,Z183⟩,(R Z1010 u24 24),Z1596,Z2648⟩,⟨⟨(R Z323 u39 39),Z3656,(R Z323 u39 39),(R Z323 u39 39)⟩,(R Z1171 u24 24),(R Z1843 u40 40),(R (R Z2861 u40 40) u64 64)⟩,⟨⟨Z580,Z3848,Z580,Z580⟩,(R u89 Z1323 89),(R u41 Z2182 41),Z3114⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,Z883,(R Z1497 u94 94),(R u113 Z2507 113)⟩,⟨⟨(R u1 Z213 1),Z3517,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1044,Z1640,(R u113 Z2725 113)⟩,⟨⟨(R u103 Z345 103),Z3706,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1197,Z1943,(R Z2971 u57 57)⟩,⟨⟨Z613,Z3868,Z613,Z613⟩,(R u89 Z1369 89),Z2238,(R (R Z3206 u94 94) u118 118)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3392,(R u65 Z125 65),(R u65 Z125 65)⟩,Z928,(R u14 Z1520 14),(R u113 Z2557 113)⟩,⟨⟨(R u14 Z256 14),Z3559,(R u14 Z256 14),(R u14 Z256 14)⟩,(R Z1090 u81 81),Z1726,Z2753⟩,⟨⟨(R u104 Z398 104),Z3762,(R u104 Z398 104),(R u104 Z398 104)⟩,Z1240,(R u103 Z2016 103),Z3032⟩,⟨⟨(R u14 Z688 14),Z3898,(R u14 Z688 14),(R u14 Z688 14)⟩,Z1406,(R u109 (R u105 Z2309 105) 109),(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z156,Z3433,Z156,Z156⟩,Z971,Z1571,(R u113 Z2616 113)⟩,⟨⟨Z286,Z3616,Z286,Z286⟩,Z1127,(R (R Z1791 u33 33) u39 39),Z2817⟩,⟨⟨Z519,Z3813,Z519,Z519⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u104 Z2075 104),(R Z3077 u64 64)⟩,⟨Z744,Z1429,Z2392,Z3294⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700027 ok700027)
