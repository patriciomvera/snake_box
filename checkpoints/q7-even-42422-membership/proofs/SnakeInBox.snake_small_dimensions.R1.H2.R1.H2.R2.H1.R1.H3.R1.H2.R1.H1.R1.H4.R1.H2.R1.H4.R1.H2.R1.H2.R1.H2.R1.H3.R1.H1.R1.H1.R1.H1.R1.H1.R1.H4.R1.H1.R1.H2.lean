import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s650785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 132507192058031) (lf 57349) (lf 57349)) (node (lf 10404369013426501156891) (lf 3211577) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614182553) (lf 14430036119)) (node (node (lf 40134926082057) (lf 13872496543863466033208) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751766533) (lf 3391835) (lf 2751766533) (lf 2751766533)) (lf 175926223028280) (lf 53332555817037)) (node (node (lf 25840603750411) (lf 141304224751809) (lf 25840603750411) (lf 25840603750411)) (node (lf 128655344124075) (lf 3309947) (lf 128655344124075) (lf 128655344124075)) (lf 12101460469257547055112) (lf 1585320401457348696)) (node (node (lf 1237015) (lf 3162395) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 12322920488879004368910) (lf 16711983273))) (node (node (node (lf 9463472261) (lf 132507191877809) (lf 9463472261) (lf 9463472261)) (node (lf 156132597514260) (lf 3260741) (lf 156132597514260) (lf 156132597514260)) (lf 16845873339) (lf 66526963769417)) (node (node (lf 110511187435657) (lf 8389615723) (lf 110511187435657) (lf 110511187435657)) (node (lf 25841275035655) (lf 3309923) (lf 25841275035655) (lf 25841275035655)) (lf 9445602264933595545776) (lf 105181121517887267174711324)) (node (node (lf 783713206245908618) (lf 3227907) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 61026049777679) (lf 1179664) (lf 61026049777679) (lf 61026049777679)) (lf 6107537483) (lf 1153045214564942032)) (node (node (lf 100615582834823) (lf 3522847) (lf 100615582834823) (lf 100615582834823)) (lf 7986405399) (lf 745559) (lf 7315742763))) (node (node (node (lf 1543626759) (lf 13724918087123332661300) (lf 1543626759) (lf 1543626759)) (node (lf 846763051944411276) (lf 3293515) (lf 846763051944411276) (lf 846763051944411276)) (lf 1135011022429913244) (lf 136903762026649)) (node (node (lf 10403029131) (lf 68727732019293) (lf 10403029131) (lf 10403029131)) (node (lf 1035927981531652230) (lf 3285391) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 11953940565910847266820) (lf 139103053652125)) (node (node (lf 114910844559501) (lf 3358983) (lf 114910844559501) (lf 114910844559501)) (lf 106114751783081) (lf 1679437) (lf 6778560549)) (node (node (lf 10330428896601853558792) (lf 3506473) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524816023607) (lf 7852433429) (lf 7584194667))) (node (node (node (lf 1122313) (lf 66528440279127) (lf 1122313) (lf 1122313)) (node (lf 87421577519247) (lf 3227987) (lf 87421577519247) (lf 87421577519247)) (lf 4228309023) (lf 8255135819)) (node (node (lf 112710479093893) (lf 8255365231) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879653513) (lf 3252619) (lf 11879653513) (lf 11879653513)) (lf 56630687899719) (lf 6510338079)) (node (node (lf 46732801122309) (lf 3227925) (lf 46732801122309) (lf 46732801122309)) (lf 483383) (lf 936861435992506508) (lf 2023655)) (node (node (lf 972861642219094152) (lf 3506479) (lf 972861642219094152) (lf 972861642219094152)) (lf 94300641405253634983526424) (lf 7986683991) (lf 7584211051)))) (node (node (node (node (lf 1106053) (lf 131407344877742) (lf 1106053) (lf 1106053)) (node (lf 102815008792731) (lf 3211583) (lf 102815008792731) (lf 102815008792731)) (lf 9150449853405299277976) (lf 53332287348809)) (node (node (lf 92918464454791) (lf 136905775554745) (lf 92918464454791) (lf 92918464454791)) (node (lf 3557072901) (lf 3318163) (lf 3557072901) (lf 3557072901)) (lf 175926223028280) (lf 51133398229021)) (node (node (lf 2080497671) (lf 141303956250849) (lf 2080497671) (lf 2080497671)) (node (lf 20133003300) (lf 3416479) (lf 20133003300) (lf 20133003300)) (lf 13490512069) (lf 193520556802136)) (node (node (lf 47830433718279) (lf 3326235) (lf 47830433718279) (lf 47830433718279)) (lf 12148056213) (lf 132506252353741) (lf 16174882985))) (node (node (node (lf 10000375941) (lf 141303419117745) (lf 10000375941) (lf 10000375941)) (node (lf 1279072873654468628) (lf 3260743) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 12550758555) (lf 103971162662587912732344344)) (node (node (lf 7379454317793297612932) (lf 8255266907) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 56627600613383) (lf 3424613) (lf 56627600613383) (lf 56627600613383)) (lf 1153027620096901296) (lf 139103053766861)) (node (node (lf 149534722342920) (lf 3318163) (lf 149534722342920) (lf 149534722342920)) (node (lf 11142328850567594852366) (lf 1376296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 50032947060747) (lf 876645)) (node (node (lf 118209782210711) (lf 3309861) (lf 118209782210711) (lf 118209782210711)) (lf 12416639127) (lf 1794263) (lf 8255266859))) (node (node (node (lf 4764917767) (lf 139104933028021) (lf 4764917767) (lf 4764917767)) (node (lf 990895282651824268) (lf 3440973) (lf 990895282651824268) (lf 990895282651824268)) (lf 35738356244511) (lf 136903761928345)) (node (node (lf 11476787339) (lf 1711436586065756252) (lf 11476787339) (lf 11476787339)) (node (lf 31338833174537) (lf 3457393) (lf 31338833174537) (lf 31338833174537)) (lf 112713432342661) (lf 9298167940976811278492)) (node (node (lf 7674638247921714299016) (lf 3178761) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 12249124504285601153092) (lf 1876133)) (node (node (lf 10330573028832560988168) (lf 3309867) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 35737953542185) (lf 16443449557) (lf 68727060930661))) (node (node (node (lf 22541666164743) (lf 13798705064517816729654) (lf 22541666164743) (lf 22541666164743)) (node (lf 122606218076303) (lf 3391829) (lf 122606218076303) (lf 122606218076303)) (lf 106115691405471) (lf 14967087323)) (node (node (lf 918820095354028164) (lf 7986864223) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3959808043) (lf 3375481) (lf 3959808043) (lf 3959808043)) (lf 6912794631) (lf 778327)) (node (node (lf 86321931657349) (lf 3162391) (lf 86321931657349) (lf 86321931657349)) (lf 1532087) (lf 6375956551) (lf 16040911015)) (node (node (lf 972878684850651272) (lf 3227955) (lf 972878684850651272) (lf 972878684850651272)) (lf 101717107875993) (lf 6376054807) (lf 62129856897071)))) (node (node (node (node (lf 1089541) (lf 202317723713644) (lf 1089541) (lf 1089541)) (node (lf 120409073885339) (lf 3408193) (lf 120409073885339) (lf 120409073885339)) (lf 8254906427) (lf 48934106505241)) (node (node (lf 110512261111943) (lf 16712114393) (lf 110512261111943) (lf 110512261111943)) (node (lf 10773348927599102173188) (lf 3473761) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 106115691389105) (lf 53332555767837)) (node (node (lf 87420906365067) (lf 1157563659344281824) (lf 87420906365067) (lf 87420906365067)) (node (lf 164933992267812) (lf 3539325) (lf 164933992267812) (lf 164933992267812)) (lf 14564270277) (lf 141302345490649)) (node (node (lf 47832447049751) (lf 3473693) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 123709085524113) (lf 1080990369708572840))) (node (node (node (lf 13221666949) (lf 68727597867093) (lf 13221666949) (lf 13221666949)) (node (lf 121506572230805) (lf 3408201) (lf 121506572230805) (lf 121506572230805)) (lf 106115557187741) (lf 136904298930391)) (node (node (lf 1812062219) (lf 139105067163867) (lf 1812062219) (lf 1812062219)) (node (lf 10847144912192706764806) (lf 3359079) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 42336097181701) (lf 139103322218709)) (node (node (lf 149534722342920) (lf 3416479) (lf 149534722342920) (lf 149534722342920)) (node (lf 105015240155279) (lf 1671244) (lf 105015240155279) (lf 105015240155279)) (lf 58829979607051) (lf 1925349)) (node (node (lf 13745439023113) (lf 3227943) (lf 13745439023113) (lf 13745439023113)) (lf 16577454263) (lf 5973385285) (lf 16040943819))) (node (node (node (lf 10134560903) (lf 139104664330421) (lf 10134560903) (lf 10134560903)) (node (lf 34636696870927) (lf 3359055) (lf 34636696870927) (lf 34636696870927)) (lf 4362592311) (lf 9150562459341049888920)) (node (node (lf 13624500363) (lf 141304224522429) (lf 13624500363) (lf 13624500363)) (node (lf 1333088032240467976) (lf 3178869) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1026937276964864197) (lf 6510338139)) (node (node (lf 1220629) (lf 3375377) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 1495254456089550916) (lf 1892455)) (node (node (lf 119307280507029) (lf 3440941) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119913) (lf 14832803989) (lf 8389533805))) (node (node (node (lf 22541129293829) (lf 136356019617974) (lf 22541129293829) (lf 22541129293829)) (node (lf 122608365592719) (lf 3473751) (lf 122608365592719) (lf 122608365592719)) (lf 105015911243935) (lf 14967070923)) (node (node (lf 25839664226315) (lf 1720442135784570974) (lf 25839664226315) (lf 25839664226315)) (node (lf 7181131819) (lf 3473785) (lf 7181131819) (lf 7181131819)) (lf 127007083520135) (lf 123710025195679)) (node (node (lf 117108257235077) (lf 3293463) (lf 117108257235077) (lf 117108257235077)) (lf 3825639445) (lf 7449698319) (lf 16175128745)) (node (node (lf 50029859676187) (lf 3424565) (lf 50029859676187) (lf 50029859676187)) (lf 106115288703129) (lf 103367511432038939215052822) (lf 909419)))) (node (node (node (node (lf 2483200005) (lf 17248952559) (lf 2483200005) (lf 2483200005)) (node (lf 981871590655615114) (lf 3522881) (lf 981871590655615114) (lf 981871590655615114)) (lf 11585104751532957843482) (lf 53332287332377)) (node (node (lf 92919001325701) (lf 17249018041) (lf 92919001325701) (lf 92919001325701)) (node (lf 125355601207428) (lf 3162467) (lf 125355601207428) (lf 125355601207428)) (lf 141300197728441) (lf 68725718556749)) (node (node (lf 96217938927759) (lf 3162371) (lf 96217938927759) (lf 96217938927759)) (node (lf 25841409253391) (lf 3441023) (lf 25841409253391) (lf 25841409253391)) (lf 14027399305) (lf 141302345474257)) (node (node (lf 10256777044239291965446) (lf 3408159) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 7986421815) (lf 1080978823225868432) (lf 1925227))) (node (node (node (lf 1006706695) (lf 68727329300565) (lf 1006706695) (lf 1006706695)) (node (lf 103914386137229) (lf 3539273) (lf 103914386137229) (lf 103914386137229)) (lf 139101174472885) (lf 123709622493385)) (node (node (lf 5033385995) (lf 138555311341754) (lf 5033385995) (lf 5033385995)) (node (lf 100616656707719) (lf 3539303) (lf 100616656707719) (lf 100616656707719)) (lf 46734412128261) (lf 139103322218653)) (node (node (lf 114908697059465) (lf 3482023) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781442908838841073806) (lf 2064508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 129206375243915) (lf 7852630117)) (node (node (lf 48929945346057) (lf 3375401) (lf 48929945346057) (lf 48929945346057)) (lf 9076653869361651826838) (lf 7852499029) (lf 15772246187))) (node (node (node (lf 13355835527) (lf 2023543) (lf 13355835527) (lf 13355835527)) (node (lf 10551960982613777399830) (lf 3490127) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 34638576082975) (lf 8255152219)) (node (node (lf 112710479093899) (lf 9445872513900345000124) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416524455) (lf 3309941) (lf 12416524455) (lf 12416524455)) (lf 1630279) (lf 6510338135)) (node (node (lf 46730922074117) (lf 3490065) (lf 46730922074117) (lf 46730922074117)) (lf 1080961229026295952) (lf 121510062301325) (lf 7986798631)) (node (node (lf 101715094446217) (lf 3359023) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023577) (lf 9003002018649834291348) (lf 7315693645))) (node (node (node (lf 40134925950981) (lf 66528440164409) (lf 40134925950981) (lf 40134925950981)) (node (lf 999903581552459918) (lf 3277145) (lf 999903581552459918) (lf 999903581552459918)) (lf 864796144299262110) (lf 14698504347)) (node (node (lf 1140973575) (lf 1720439936224313406) (lf 1140973575) (lf 1140973575)) (node (lf 10994736881380318601226) (lf 3195259) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 1646665) (lf 123160269340830)) (node (node (lf 117110136283269) (lf 3424537) (lf 117110136283269) (lf 117110136283269)) (lf 7852171285) (lf 1504253957554880526) (lf 16712081637)) (node (node (lf 50029859659787) (lf 3424567) (lf 50029859659787) (lf 50029859659787)) (lf 136901614280857) (lf 14564384919) (lf 7449927727))))) (node (node (node (node (node (lf 90117) (lf 131957436268774) (lf 90117) (lf 90117)) (node (lf 10404369013426366930954) (lf 3277113) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 9150449853405433594024) (lf 16577650839)) (node (node (lf 79791760533807327459983364) (lf 13872496543863466033208) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6778331173) (lf 3539291) (lf 6778331173) (lf 6778331173)) (lf 175926223028280) (lf 68725987057755)) (node (node (lf 2080497675) (lf 141304224686305) (lf 2080497675) (lf 2080497675)) (node (lf 128654538793098) (lf 3342715) (lf 128654538793098) (lf 128654538793098)) (lf 1477220814650114056) (lf 1585320401457348696)) (node (node (lf 17044108140551) (lf 3244315) (lf 17044108140551) (lf 17044108140551)) (lf 12685058213) (lf 123709085556937) (lf 15369576617))) (node (node (node (lf 10000343173) (lf 17248952529) (lf 10000343173) (lf 10000343173)) (node (lf 1279072873654468628) (lf 3293509) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 12819325099) (lf 53332287234073)) (node (node (lf 110512261177481) (lf 8389615707) (lf 110512261177481) (lf 110512261177481)) (node (lf 56628003282983) (lf 3342691) (lf 56628003282983) (lf 56628003282983)) (lf 1153027620231151800) (lf 123709890977997)) (node (node (lf 783713206245908614) (lf 3260675) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11142112669538808283150) (lf 1245208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 7181279307) (lf 1153045214564909264)) (node (node (lf 118207768879239) (lf 3178789) (lf 118207768879239) (lf 118207768879239)) (lf 93696104730989123407757334) (lf 185823505596500) (lf 8255299691))) (node (node (node (lf 2617368583) (lf 13724936101521842143284) (lf 2617368583) (lf 2617368583)) (node (lf 990878240020267148) (lf 3342667) (lf 990878240020267148) (lf 990878240020267148)) (lf 1135012671898681500) (lf 136904298930377)) (node (node (lf 11476770955) (lf 68727329366109) (lf 11476770955) (lf 11476770955)) (node (lf 1384489) (lf 3375473) (lf 1384489) (lf 1384489)) (lf 11953940565911115702276) (lf 9298167940976811344076)) (node (node (lf 114910844559497) (lf 3383707) (lf 114910844559497) (lf 114910844559497)) (lf 97318524493969) (lf 51132458688581) (lf 13134604257418382180388)) (node (node (lf 10330573011789929414664) (lf 3522857) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 31339772715033) (lf 102762974726248130400518164) (lf 68726792478797))) (node (node (node (lf 13745036271623) (lf 7986798679) (lf 13745036271623) (lf 13745036271623)) (node (lf 105014032031895) (lf 3277139) (lf 105014032031895) (lf 105014032031895)) (lf 4228243487) (lf 6107521051)) (node (node (lf 702640716170477700) (lf 8255365183) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416524425) (lf 3277175) (lf 12416524425) (lf 12416524425)) (lf 47833655336967) (lf 778331)) (node (node (lf 10182981059645553180693) (lf 3277077) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 168229171806260) (lf 990906280989769868) (lf 1892551)) (node (node (lf 972878684850667668) (lf 3522863) (lf 972878684850667668) (lf 972878684850667668)) (lf 106115288719529) (lf 5973401623) (lf 62129856929839)))) (node (node (node (node (lf 1138821) (lf 1974385) (lf 1138821) (lf 1138821)) (node (lf 120407194837147) (lf 3244351) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 66526963769431)) (node (node (lf 110510650499207) (lf 141303956299993) (lf 110510650499207) (lf 110510650499207)) (node (lf 6778429477) (lf 3375457) (lf 6778429477) (lf 6778429477)) (lf 21475369016) (lf 68725718605853)) (node (node (lf 3154239495) (lf 141303956250817) (lf 3154239495) (lf 3154239495)) (node (lf 164933992267812) (lf 3441021) (lf 164933992267812) (lf 164933992267812)) (lf 14564270279) (lf 123710025212113)) (node (node (lf 47832447000599) (lf 3375389) (lf 47832447000599) (lf 47832447000599)) (lf 16443154597) (lf 123709085556881) (lf 16711753897))) (node (node (node (lf 11074117765) (lf 1153054011731607728) (lf 11074117765) (lf 11074117765)) (node (lf 156136825397268) (lf 3293511) (lf 156136825397268) (lf 156136825397268)) (lf 16845856939) (lf 103972048137830297584173080)) (node (node (lf 7379454317793767399558) (lf 8255266875) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 56628540203047) (lf 3457381) (lf 56628540203047) (lf 56628540203047)) (lf 1613893) (lf 121510733389981)) (node (node (lf 149534722342920) (lf 3326211) (lf 149534722342920) (lf 149534722342920)) (node (lf 11142328850567594819598) (lf 1425454) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 58829040082955) (lf 876647)) (node (node (lf 963870386017198214) (lf 3326245) (lf 963870386017198214) (lf 963870386017198214)) (lf 16577405111) (lf 14631485652) (lf 7181262891))) (node (node (node (lf 4765048839) (lf 136905641074869) (lf 4765048839) (lf 4765048839)) (node (lf 1302559) (lf 3457357) (lf 1302559) (lf 1302559)) (lf 4362592315) (lf 9150593986187843240136)) (node (node (lf 13624270987) (lf 1711436586065690716) (lf 13624270987) (lf 13624270987)) (node (lf 31338833158153) (lf 3482023) (lf 31338833158153) (lf 31338833158153)) (lf 117111478853765) (lf 9298154428528259072156)) (node (node (lf 936845489248256140) (lf 3391755) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030849681) (lf 1495245658989871172) (lf 16443547845)) (node (node (lf 10330573028832560971784) (lf 3326251) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 35737953542169) (lf 14564368533) (lf 62129722662989))) (node (node (node (lf 40133852209159) (lf 136905775440055) (lf 40133852209159) (lf 40133852209159)) (node (lf 105014031999119) (lf 3473749) (lf 105014031999119) (lf 105014031999119)) (lf 106115691372719) (lf 14832853195)) (node (node (lf 918820095555379332) (lf 7986864191) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3154468875) (lf 3408249) (lf 3154468875) (lf 3154468875)) (lf 56630687883271) (lf 6376054815)) (node (node (lf 99516339658901) (lf 3211543) (lf 99516339658901) (lf 99516339658901)) (lf 12483739828) (lf 5033746447) (lf 16577781927)) (node (node (lf 1269787) (lf 3277107) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 7986667591) (lf 925807)))) (node (node (node (node (lf 1409359877) (lf 202317723713644) (lf 1409359877) (lf 1409359877)) (node (lf 102815008776331) (lf 3440961) (lf 102815008776331) (lf 102815008776331)) (lf 3959775259) (lf 66526426882073)) (node (node (lf 84122371432581) (lf 16712114361) (lf 84122371432581) (lf 84122371432581)) (node (lf 99517145063557) (lf 3490145) (lf 99517145063557) (lf 99517145063557)) (lf 141300197744825) (lf 68725987057741)) (node (node (lf 96216999387275) (lf 1157563659344281792) (lf 96216999387275) (lf 96216999387275)) (node (lf 20133543972) (lf 3359103) (lf 20133543972) (lf 20133543972)) (lf 119310502109321) (lf 141302345490641)) (node (node (lf 47832446984199) (lf 3490077) (lf 47832446984199) (lf 47832446984199)) (lf 4228325431) (lf 132505178546321) (lf 1117019166727536808))) (node (node (node (lf 13221798021) (lf 68727597867061) (lf 13221798021) (lf 13221798021)) (node (lf 103914386186381) (lf 3424585) (lf 103914386186381) (lf 103914386186381)) (lf 139101174472891) (lf 123709622509721)) (node (node (lf 2885804043) (lf 139105067163835) (lf 2885804043) (lf 2885804043)) (node (lf 10847144912193109417990) (lf 3424615) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 46734143692805) (lf 123709890928797)) (node (node (lf 18253750280) (lf 3424517) (lf 18253750280) (lf 18253750280)) (node (lf 131403519221903) (lf 1835104) (lf 131403519221903) (lf 131403519221903)) (lf 12175328519691929477130) (lf 1925351)) (node (node (lf 31337759301653) (lf 3260711) (lf 31337759301653) (lf 31337759301653)) (lf 12282290327) (lf 7852466261) (lf 16040943787))) (node (node (node (lf 11208302727) (lf 1135043461982748884) (lf 11208302727) (lf 11208302727)) (node (lf 34636696838159) (lf 3408207) (lf 34636696838159) (lf 34636696838159)) (lf 35738356146207) (lf 1794139)) (node (node (lf 7453250302387237781643) (lf 139104664395965) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1333096278779019272) (lf 3195253) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 1026932878649892996) (lf 6510338139)) (node (node (lf 15944596496389) (lf 3408145) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607889) (lf 114912724082885) (lf 7986864231)) (node (node (lf 101715094462601) (lf 3457325) (lf 101715094462601) (lf 101715094462601)) (lf 66524279119897) (lf 16443416773) (lf 7584194637))) (node (node (node (lf 40133315338245) (lf 135805122822326) (lf 40133315338245) (lf 40133315338245)) (node (lf 855771350710796430) (lf 3539287) (lf 855771350710796430) (lf 855771350710796430)) (lf 105015642808479) (lf 16846151899)) (node (node (lf 1140973579) (lf 1720442135784570942) (lf 1140973579) (lf 1140973579)) (node (lf 7181000715) (lf 3506553) (lf 7181000715) (lf 7181000715)) (lf 126458200129735) (lf 123710025162911)) (node (node (lf 117110136316053) (lf 3326231) (lf 117110136316053) (lf 117110136316053)) (lf 7852204085) (lf 6375923727) (lf 16711999689)) (node (node (lf 50029725442059) (lf 3473717) (lf 50029725442059) (lf 50029725442059)) (lf 136902151184565) (lf 14967054551) (lf 7449960495)))) (node (node (node (node (lf 4630683653) (lf 16175194321) (lf 4630683653) (lf 4630683653)) (node (lf 981886983818403978) (lf 3547567) (lf 981886983818403978) (lf 981886983818403978)) (lf 12819341499) (lf 66526426865737)) (node (node (lf 110511187370117) (lf 16711884985) (lf 110511187370117) (lf 110511187370117)) (node (lf 125356406513796) (lf 3195235) (lf 125356406513796) (lf 125356406513796)) (lf 141300197728433) (lf 51132995575837)) (node (node (lf 96217938911371) (lf 3187075) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637770743823) (lf 3473791) (lf 34637770743823) (lf 34637770743823)) (lf 14564270217) (lf 141302345441489)) (node (node (lf 87421443301511) (lf 3440927) (lf 87421443301511) (lf 87421443301511)) (lf 4228309031) (lf 1080987069898621072) (lf 7449976939))) (node (node (node (lf 1543577607) (lf 68727329300533) (lf 1543577607) (lf 1543577607)) (node (lf 121506572181645) (lf 3195211) (lf 121506572181645) (lf 121506572181645)) (lf 139101174472861) (lf 136904298930389)) (node (node (lf 5033517067) (lf 138004414546106) (lf 5033517067) (lf 5033517067)) (node (lf 100617059360903) (lf 3359083) (lf 100617059360903) (lf 100617059360903)) (lf 55530505150469) (lf 139103053717709)) (node (node (lf 114910844559503) (lf 3514795) (lf 114910844559503) (lf 114910844559503)) (lf 8781505959783715651726) (lf 119860459298954) (lf 7315693637)) (node (node (lf 48932092846103) (lf 3408169) (lf 48932092846103) (lf 48932092846103)) (lf 1515577) (lf 6241820693) (lf 1126030764498567338))) (node (node (node (lf 11208417415) (lf 8121147495) (lf 11208417415) (lf 11208417415)) (node (lf 10551960982613777399822) (lf 3539279) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 4228341807) (lf 6241869851)) (node (node (lf 86321394720901) (lf 1153060609606779068) (lf 86321394720901) (lf 86321394720901)) (node (lf 11342766217) (lf 3342709) (lf 11342766217) (lf 11342766217)) (lf 5839069255) (lf 53332690001951)) (node (node (lf 29139004465157) (lf 3522833) (lf 29139004465157) (lf 29139004465157)) (lf 1080969475564880016) (lf 121509793800333) (lf 6912794663)) (node (node (lf 119307280490633) (lf 3408175) (lf 119307280490633) (lf 119307280490633)) (lf 66524279021593) (lf 1761367) (lf 8389501005))) (node (node (node (lf 22541666230281) (lf 66528305946681) (lf 22541666230281) (lf 22541666230281)) (node (lf 999903581552427150) (lf 3293529) (lf 999903581552427150) (lf 999903581552427150)) (lf 864796144030826654) (lf 16846119067)) (node (node (lf 25840603766799) (lf 14093861976347205419070) (lf 25840603766799) (lf 25840603766799)) (node (lf 102816082649227) (lf 3219847) (lf 102816082649227) (lf 102816082649227)) (lf 40136939708425) (lf 122610177982622)) (node (node (lf 954848893111279748) (lf 3473689) (lf 954848893111279748) (lf 954848893111279748)) (lf 11363716797751741415444) (lf 1504262753647902734) (lf 16175112393)) (node (node (lf 50031738740763) (lf 3473719) (lf 50031738740763) (lf 50031738740763)) (lf 106115288604825) (lf 14967038151) (lf 7449927727))))) (node (node (node (node (node (lf 90119) (lf 131957436268718) (lf 90119) (lf 90119)) (node (lf 10404369013426501148682) (lf 3309881) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 9150418326558640242840) (lf 9076798002144061472918)) (node (node (lf 79791760605869319544422404) (lf 1693419988264353848) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 29139809902597) (lf 3244381) (lf 29139809902597) (lf 29139809902597)) (lf 175926223028280) (lf 53332555816989)) (node (node (lf 3154239499) (lf 141304224686273) (lf 3154239499) (lf 3154239499)) (node (lf 128655344099466) (lf 3375485) (lf 128655344099466) (lf 128655344099466)) (lf 1477229061188665352) (lf 193520556818524)) (node (node (lf 30238650343447) (lf 3277083) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 132505178579145) (lf 16712081609))) (node (node (node (lf 11074084997) (lf 17248952497) (lf 11074084997) (lf 11074084997)) (node (lf 1279072873654468628) (lf 3342661) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 12819325083) (lf 66526963769369)) (node (node (lf 110512261243017) (lf 8389615675) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239321546759) (lf 3375461) (lf 30239321546759) (lf 30239321546759)) (lf 1153027620231151792) (lf 139103322218715)) (node (node (lf 783713206178758790) (lf 3285391) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11142328850567594852390) (lf 1277980) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 5167996939) (lf 1153045214430691536)) (node (node (lf 118209782161559) (lf 3227941) (lf 118209782161559) (lf 118209782161559)) (lf 12819308727) (lf 1761493) (lf 7449960523))) (node (node (node (lf 4764852231) (lf 139104933028069) (lf 4764852231) (lf 4764852231)) (node (lf 990895282651873428) (lf 3375437) (lf 990895282651873428) (lf 990895282651873428)) (lf 1564735) (lf 123709622395033)) (node (node (lf 13624254603) (lf 14020088513050675347548) (lf 13624254603) (lf 13624254603)) (node (lf 31338833174565) (lf 3408241) (lf 31338833174565) (lf 31338833174565)) (lf 117111747322053) (lf 8265136760400524181660)) (node (node (lf 792713258540826760) (lf 3457287) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030849705) (lf 59928551710789) (lf 2007269)) (node (node (lf 10330573028832560988180) (lf 3244331) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 66524279136297) (lf 14832836821) (lf 8389501035))) (node (node (node (lf 22541129293831) (lf 7986798647) (lf 22541129293831) (lf 22541129293831)) (node (lf 122606218076311) (lf 3293523) (lf 122606218076311) (lf 122606218076311)) (lf 96111964126363120197550110) (lf 8255135771)) (node (node (lf 918813498284261508) (lf 8255299647) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6789194545579406164104) (lf 3309943) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6912925767) (lf 6376087583)) (node (node (lf 10182981059645284720644) (lf 3293461) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1499317) (lf 990904631520952460) (lf 1892519)) (node (node (lf 7969822186296669536392) (lf 3162419) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719513) (lf 6376054855) (lf 7584211047)))) (node (node (node (node (lf 1138823) (lf 202317723713644) (lf 1138823) (lf 1138823)) (node (lf 102814874558603) (lf 3350935) (lf 102814874558603) (lf 102814874558603)) (lf 4228341803) (lf 53332287348761)) (node (node (lf 92919001325703) (lf 16712130745) (lf 92919001325703) (lf 92919001325703)) (node (lf 6778298373) (lf 3408225) (lf 6778298373) (lf 6778298373)) (lf 106115691421873) (lf 53332555767885)) (node (node (lf 3154370575) (lf 141303956119745) (lf 3154370575) (lf 3154370575)) (node (lf 164933992267812) (lf 3473789) (lf 164933992267812) (lf 164933992267812)) (lf 13490512009) (lf 141302345490653)) (node (node (lf 30238650327047) (lf 3391773) (lf 30238650327047) (lf 30238650327047)) (lf 16443154581) (lf 132505178579089) (lf 1117024664420122824))) (node (node (node (lf 13221601413) (lf 2007157) (lf 13221601413) (lf 13221601413)) (node (lf 86322065875085) (lf 3342663) (lf 86322065875085) (lf 86322065875085)) (lf 16845856923) (lf 103972048106303450790821912)) (node (node (lf 7379454317793767399556) (lf 8255135803) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 56628540137479) (lf 3506533) (lf 56628540137479) (lf 56628540137479)) (lf 46734412161093) (lf 139103053766813)) (node (node (lf 149534722342920) (lf 3350935) (lf 149534722342920) (lf 149534722342920)) (node (lf 97318524510351) (lf 1572928) (lf 97318524510351) (lf 97318524510351)) (lf 7181393995) (lf 194620672491620)) (node (node (lf 963870386419851398) (lf 3162407) (lf 963870386419851398) (lf 963870386419851398)) (lf 12819292327) (lf 1744981) (lf 109412288176133265261412394))) (node (node (node (lf 79187223900077411688054791) (lf 139104664461525) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 17044242358287) (lf 3490125) (lf 17044242358287) (lf 17044242358287)) (lf 35738356211759) (lf 8265118743802991411352)) (node (node (lf 11476885643) (lf 1711436585663037532) (lf 11476885643) (lf 11476885643)) (node (lf 10920724715757726105608) (lf 3506545) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 125908377247941) (lf 9298167940976408625308)) (node (node (lf 936845489248256136) (lf 3522827) (lf 936845489248256136) (lf 936845489248256136)) (lf 106114751733905) (lf 1495254455082893380) (lf 16443547813)) (node (node (lf 84122774184073) (lf 3375405) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023605) (lf 14832804037) (lf 7584194661))) (node (node (node (lf 40134925950983) (lf 136905775308983) (lf 40134925950983) (lf 40134925950983)) (node (lf 122606218043535) (lf 3359063) (lf 122606218043535) (lf 122606218043535)) (lf 106115691372703) (lf 16846135515)) (node (node (lf 1171471) (lf 7986733119) (lf 1171471) (lf 1171471)) (node (lf 7181033515) (lf 3424633) (lf 7181033515) (lf 7181033515)) (lf 12027736550504451858438) (lf 6376054815)) (node (node (lf 117108525703317) (lf 3227927) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 7449862219) (lf 16712081639)) (node (node (lf 17044376608779) (lf 3309875) (lf 17044376608779) (lf 17044376608779)) (lf 136901614297241) (lf 5839052823) (lf 7584210991)))) (node (node (node (node (lf 2483101701) (lf 24696987758) (lf 2483101701) (lf 2483101701)) (node (lf 120407194820747) (lf 3473729) (lf 120407194820747) (lf 120407194820747)) (lf 8254873643) (lf 53332287332425)) (node (node (lf 92918464454789) (lf 136905641107641) (lf 92918464454789) (lf 92918464454789)) (node (lf 98967322140804) (lf 3514795) (lf 98967322140804) (lf 98967322140804)) (lf 141300197744817) (lf 53332555702301)) (node (node (lf 87420906365063) (lf 1157563659344150720) (lf 87420906365063) (lf 87420906365063)) (node (lf 1433647) (lf 3383707) (lf 1433647) (lf 1433647)) (lf 13490495625) (lf 123709890961617)) (node (node (lf 10256632915856673923078) (lf 3522845) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 3825655847) (lf 132506252353681) (lf 1117024664419893416))) (node (node (node (lf 7231862348606289805445) (lf 66528306045013) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 121506572230797) (lf 3457353) (lf 121506572230797) (lf 121506572230797)) (lf 139100906021021) (lf 119311441666201)) (node (node (lf 5033287691) (lf 139105067032763) (lf 5033287691) (lf 5033287691)) (node (lf 100617059377319) (lf 3457383) (lf 100617059377319) (lf 100617059377319)) (lf 55530236715013) (lf 139103322218701)) (node (node (lf 97316511015053) (lf 3449251) (lf 97316511015053) (lf 97316511015053)) (node (lf 7010555477762724118670) (lf 1966192) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 129207314784459) (lf 15705358564)) (node (node (lf 48929945346069) (lf 3309863) (lf 48929945346069) (lf 48929945346069)) (lf 16577388711) (lf 5973385237) (lf 16846250187))) (node (node (node (lf 10134610055) (lf 1117027413064843444) (lf 10134610055) (lf 10134610055)) (node (lf 10551816850382935736334) (lf 3440975) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 4362592303) (lf 6376104027)) (node (node (lf 86321394720907) (lf 1153060609606975708) (lf 86321394720907) (lf 86321394720907)) (node (lf 1333096278779002888) (lf 3228021) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 1026937276696404100) (lf 53332690034719)) (node (node (lf 29139004497941) (lf 3440913) (lf 29139004497941) (lf 29139004497941)) (lf 864788446912512144) (lf 114912724082829) (lf 7449927751)) (node (node (lf 119307280507017) (lf 3506477) (lf 119307280507017) (lf 119307280507017)) (lf 35737953443865) (lf 14295802005) (lf 68726792429645))) (node (node (node (lf 22541666164741) (lf 2039929) (lf 22541666164741) (lf 22541666164741)) (node (lf 999886538786652302) (lf 3178841) (lf 999886538786652302) (lf 999886538786652302)) (lf 864796144299327662) (lf 14967070875)) (node (node (lf 17043571204103) (lf 1720442135784439870) (lf 17043571204103) (lf 17043571204103)) (node (lf 32438747488267) (lf 3539321) (lf 32438747488267) (lf 32438747488267)) (lf 126457260597382) (lf 123160269373654)) (node (node (lf 99516339626117) (lf 3375385) (lf 99516339626117) (lf 99516339626117)) (lf 3557072917) (lf 7449862159) (lf 16711999657)) (node (node (lf 50031738724379) (lf 3522869) (lf 50031738724379) (lf 50031738724379)) (lf 101716973658265) (lf 14564384967) (lf 7449960495)))) (node (node (node (node (lf 4630814725) (lf 16175194289) (lf 4630814725) (lf 4630814725)) (node (lf 981886983952621706) (lf 3178821) (lf 981886983952621706) (lf 981886983952621706)) (lf 12685107371) (lf 48933972287513)) (node (node (lf 110512261111941) (lf 9445854497302812229816) (lf 110512261111941) (lf 110512261111941)) (node (lf 1368103) (lf 3228003) (lf 1368103) (lf 1368103)) (lf 141300197695665) (lf 68725718556701)) (node (node (lf 96217938911367) (lf 3195139) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123585067) (lf 3506559) (lf 61027123585067) (lf 61027123585067)) (lf 7969930299079227113608) (lf 1013431976714764496)) (node (node (lf 100615985504407) (lf 3473695) (lf 100615985504407) (lf 100615985504407)) (lf 3691307031) (lf 712789) (lf 8255283307))) (node (node (node (lf 2617319431) (lf 13724936103172250566708) (lf 2617319431) (lf 2617319431)) (node (lf 121508719730837) (lf 3244363) (lf 121508719730837) (lf 121508719730837)) (lf 139100905971869) (lf 123709622493337)) (node (node (lf 9814001136677396004875) (lf 2072701) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 127005875364007) (lf 3391851) (lf 127005875364007) (lf 127005875364007)) (lf 55531042021381) (lf 121510330736797)) (node (node (lf 97316510998665) (lf 3522821) (lf 97316510998665) (lf 97316510998665)) (lf 8781505959783715618958) (lf 128656552321162) (lf 7852564549)) (node (node (lf 31337759285257) (lf 3424553) (lf 31337759285257) (lf 31337759285257)) (lf 35737953558569) (lf 7852433477) (lf 68727060930667))) (node (node (node (lf 13356032135) (lf 8121147479) (lf 13356032135) (lf 13356032135)) (node (lf 10551960982613777367054) (lf 3162451) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 4228341791) (lf 6376087627)) (node (node (lf 112709673787525) (lf 1139548161054572732) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318121808009) (lf 3211639) (lf 97318121808009) (lf 97318121808009)) (lf 6912811079) (lf 794719)) (node (node (lf 46731190509573) (lf 3178773) (lf 46731190509573) (lf 46731190509573)) (lf 450613) (lf 990906280989769924) (lf 13208400242012120989734)) (node (node (lf 119309428007061) (lf 3440943) (lf 119309428007061) (lf 119309428007061)) (lf 94298575369917379513745432) (lf 6376071255) (lf 1957999))) (node (node (node (lf 40133852274697) (lf 1693419988264583256) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351717) (lf 3342681) (lf 1351717) (lf 1351717)) (lf 860289795624386718) (lf 9224371956933029609626)) (node (node (lf 2080514063) (lf 141304224751857) (lf 2080514063) (lf 2080514063)) (node (lf 129205167055019) (lf 3244411) (lf 129205167055019) (lf 129205167055019)) (lf 48933166964745) (lf 1843297)) (node (node (lf 954862087250813060) (lf 3490073) (lf 954862087250813060) (lf 954862087250813060)) (lf 12685090997) (lf 1504262754990112782) (lf 16175112361)) (node (node (lf 50031738707979) (lf 3522871) (lf 50031738707979) (lf 50031738707979)) (lf 136902151184553) (lf 16577716439) (lf 909359))))) (node (node (node (node (node (lf 141837671120900) (lf 131957436235950) (lf 141837671120900) (lf 141837671120900)) (node (lf 87421711769739) (lf 3473723) (lf 87421711769739) (lf 87421711769739)) (lf 9150449853405433495704) (lf 1777753)) (node (node (lf 84122371432583) (lf 1693419988130136120) (lf 84122371432583) (lf 84122371432583)) (node (lf 55528088969221) (lf 3342685) (lf 55528088969221) (lf 55528088969221)) (lf 21475369022) (lf 68725718605901)) (node (node (lf 25840603750407) (lf 141304224555201) (lf 25840603750407) (lf 25840603750407)) (node (lf 7315218469) (lf 3391869) (lf 7315218469) (lf 7315218469)) (lf 1477229061188648968) (lf 193520556818520)) (node (node (lf 47830836387863) (lf 3293467) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 114912724066449) (lf 16712081577))) (node (node (node (lf 13221568645) (lf 16174948529) (lf 13221568645) (lf 13221568645)) (node (lf 156136825397274) (lf 3211591) (lf 156136825397274) (lf 156136825397274)) (lf 16845889723) (lf 66526426767385)) (node (node (lf 7379454313395251101828) (lf 68727732002907) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540153895) (lf 3391845) (lf 56628540153895) (lf 56628540153895)) (lf 1153027620231119024) (lf 123709890977949)) (node (node (lf 1187857) (lf 3293443) (lf 1187857) (lf 1187857)) (node (lf 11142328842320922066958) (lf 1294366) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 58829979623499) (lf 843877)) (node (node (lf 118208171532423) (lf 3260709) (lf 118208171532423) (lf 118208171532423)) (lf 12416639143) (lf 1794261) (lf 8255266891))) (node (node (node (lf 2617434119) (lf 139104933028053) (lf 2617434119) (lf 2617434119)) (node (lf 990895282651873420) (lf 3391821) (lf 990895282651873420) (lf 990895282651873420)) (lf 35738356244527) (lf 136904298930329)) (node (node (lf 10403045515) (lf 1711436586065756268) (lf 10403045515) (lf 10403045515)) (node (lf 22542605918217) (lf 3441009) (lf 22542605918217) (lf 22542605918217)) (lf 125907840344261) (lf 9298167940976811344028)) (node (node (lf 936828446616682632) (lf 3522823) (lf 936828446616682632) (lf 936828446616682632)) (lf 106114751783057) (lf 59929625469003) (lf 1876165)) (node (node (lf 84628054252196339615170568) (lf 3260715) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279136281) (lf 14564368581) (lf 7315742797))) (node (node (node (lf 40133315338247) (lf 7986667575) (lf 40133315338247) (lf 40133315338247)) (node (lf 105014032031887) (lf 3342675) (lf 105014032031887) (lf 105014032031887)) (lf 106115691405487) (lf 104576584825608357357895706)) (node (node (lf 918820095555379338) (lf 8255168575) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1400875) (lf 3342711) (lf 1400875) (lf 1400875)) (lf 5839052807) (lf 6376087583)) (node (node (lf 10182981059645553156100) (lf 3326229) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1532085) (lf 990906280989720716) (lf 16577847527)) (node (node (lf 972878684850667656) (lf 3195187) (lf 972878684850667656) (lf 972878684850667656)) (lf 136902151184567) (lf 7986733143) (lf 7584211047)))) (node (node (node (node (lf 9262121092) (lf 202317723713644) (lf 9262121092) (lf 9262121092)) (node (lf 120407060603019) (lf 3375425) (lf 120407060603019) (lf 120407060603019)) (lf 4228341787) (lf 66526426882121)) (node (node (lf 110511187370119) (lf 141303956283609) (lf 110511187370119) (lf 110511187370119)) (node (lf 55528894275589) (lf 3440993) (lf 55528894275589) (lf 55528894275589)) (lf 141300197744829) (lf 68725987057749)) (node (node (lf 81604190059559036492267526) (lf 141303419248833) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 20133543978) (lf 3506557) (lf 20133543978) (lf 20133543978)) (lf 114912455598217) (lf 123710025179345)) (node (node (lf 47830836371463) (lf 3440925) (lf 47830836371463) (lf 47830836371463)) (lf 9002857885867424645268) (lf 132506252353737) (lf 1117024664420122792))) (node (node (node (lf 11074183301) (lf 68727597867109) (lf 11074183301) (lf 11074183301)) (node (lf 103914386186389) (lf 3375433) (lf 103914386186389) (lf 103914386186389)) (lf 9224227824150619963546) (lf 123709622509769)) (node (node (lf 1138699) (lf 13946297033705294348346) (lf 1138699) (lf 1138699)) (node (lf 10846928735012546469894) (lf 3539301) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 55530505183301) (lf 123709890928845)) (node (node (lf 18253750286) (lf 3391749) (lf 18253750286) (lf 18253750286)) (node (lf 97318524477583) (lf 1638472) (lf 97318524477583) (lf 97318524477583)) (lf 7181262859) (lf 1892581)) (node (node (lf 1253401) (lf 3211559) (lf 1253401) (lf 1253401)) (lf 12819292311) (lf 6241853525) (lf 16846282987))) (node (node (node (lf 9597689991) (lf 139104664461493) (lf 9597689991) (lf 9597689991)) (node (lf 34636696870935) (lf 3539277) (lf 34636696870935) (lf 34636696870935)) (lf 35738356211743) (lf 9150593986187843240088)) (node (node (lf 13624369291) (lf 141304224768221) (lf 13624369291) (lf 13624369291)) (node (lf 1333096278779019300) (lf 3539313) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 117111747289221) (lf 1826911)) (node (node (lf 936845489248239752) (lf 3244303) (lf 936845489248239752) (lf 936845489248239752)) (lf 132504104607913) (lf 1495254456089550922) (lf 15369543845)) (node (node (lf 101715094462613) (lf 3391789) (lf 101715094462613) (lf 101715094462613)) (lf 31339638497305) (lf 16443482325) (lf 68727060930637))) (node (node (node (lf 13745036271621) (lf 136356019618006) (lf 13745036271621) (lf 13745036271621)) (node (lf 122608365592727) (lf 3424599) (lf 122608365592727) (lf 122608365592727)) (lf 106115691307167) (lf 14832853147)) (node (node (lf 17043571204107) (lf 7449862207) (lf 17043571204107) (lf 17043571204107)) (node (lf 3959775243) (lf 3449251) (lf 3959775243) (lf 3959775243)) (lf 118210990497927) (lf 778271)) (node (node (lf 99516071190661) (lf 3277079) (lf 99516071190661) (lf 99516071190661)) (lf 3825639461) (lf 6375956495) (lf 16175128777)) (node (node (lf 32437673631771) (lf 3326259) (lf 32437673631771) (lf 32437673631771)) (lf 106115288703145) (lf 7986667543) (lf 7584210991)))) (node (node (node (node (lf 4630585349) (lf 24696987756) (lf 4630585349) (lf 4630585349)) (node (lf 120409073901723) (lf 3506497) (lf 120409073901723) (lf 120409073901723)) (lf 8254873627) (lf 66526963769429)) (node (node (lf 110510650499205) (lf 17249018073) (lf 110510650499205) (lf 110510650499205)) (node (lf 125356406538405) (lf 3539297) (lf 125356406538405) (lf 125356406538405)) (lf 106115557171377) (lf 68725987057693)) (node (node (lf 96216999387271) (lf 1157563658807279808) (lf 96216999387271) (lf 96216999387271)) (node (lf 34637770743847) (lf 3408255) (lf 34637770743847) (lf 34637770743847)) (lf 14564335817) (lf 141302345474265)) (node (node (lf 10256777044238889312262) (lf 3359007) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 3825655831) (lf 1080987069898653896) (lf 1117024664285675688))) (node (node (node (lf 1105927) (lf 66528306044981) (lf 1105927) (lf 1105927)) (node (lf 121508719730843) (lf 3490121) (lf 121508719730843) (lf 121508719730843)) (lf 106115557138589) (lf 136903762043033)) (node (node (lf 2885902347) (lf 138555311341786) (lf 2885902347) (lf 2885902347)) (node (lf 96218610196615) (lf 3506535) (lf 96218610196615) (lf 96218610196615)) (lf 55531042086981) (lf 123709890863261)) (node (node (lf 97316511015049) (lf 3457285) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715651750) (lf 2031736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221707) (lf 1876069)) (node (node (lf 31337759301641) (lf 3326247) (lf 31337759301641) (lf 31337759301641)) (lf 16577388695) (lf 6241820741) (lf 16846250155))) (node (node (node (lf 11208351879) (lf 1135041811574325428) (lf 11208351879) (lf 11208351879)) (node (lf 10551960965571011592206) (lf 3457359) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 4362592287) (lf 6241869899)) (node (node (lf 112709673787531) (lf 1153060609606975676) (lf 112709673787531) (lf 112709673787531)) (node (lf 11342766245) (lf 3277173) (lf 11342766245) (lf 11342766245)) (lf 1026937276964839556) (lf 6510338135)) (node (node (lf 46731190542357) (lf 3457297) (lf 46731190542357) (lf 46731190542357)) (lf 1080969475564880040) (lf 121509793849485) (lf 7986798663)) (node (node (lf 119309428007063) (lf 3522861) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023593) (lf 16443416725) (lf 8389501029))) (node (node (node (lf 40133852209157) (lf 66528440393785) (lf 40133852209157) (lf 40133852209157)) (node (lf 999903581552459926) (lf 3211609) (lf 999903581552459926) (lf 999903581552459926)) (lf 864796144299327646) (lf 16846119115)) (node (node (lf 25839664226311) (lf 1720442135247568958) (lf 25839664226311) (lf 25839664226311)) (node (lf 58827831894059) (lf 3187075) (lf 58827831894059) (lf 58827831894059)) (lf 126458200121478) (lf 123160269373598)) (node (node (lf 117108525670533) (lf 3408153) (lf 117108525670533) (lf 117108525670533)) (lf 7852171301) (lf 1504262754990112838) (lf 15503794345)) (node (node (lf 32437673615371) (lf 3359031) (lf 32437673615371) (lf 32437673615371)) (lf 136901614280873) (lf 16577667287) (lf 909415)))) (node (node (node (node (lf 9592613182896179576837) (lf 141303419363537) (lf 9592613182896179576837) (lf 9592613182896179576837)) (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (lf 12685107355) (lf 66526426865689)) (node (node (lf 92919001391241) (lf 2056315) (lf 92919001391241) (lf 92919001391241)) (node (lf 30239724216359) (lf 3260771) (lf 30239724216359) (lf 30239724216359)) (lf 869299194305118384) (lf 68725718491165)) (node (node (lf 783705509597364358) (lf 3219847) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 61026049810447) (lf 3539327) (lf 61026049810447) (lf 61026049810447)) (lf 1663051) (lf 1153045214564942040)) (node (node (lf 118208171548823) (lf 3490079) (lf 118208171548823) (lf 118208171548823)) (lf 7986405415) (lf 745557) (lf 7315742795))) (node (node (node (lf 4764803079) (lf 13724936103172250435636) (lf 4764803079) (lf 4764803079)) (node (lf 121508719730829) (lf 3260747) (lf 121508719730829) (lf 121508719730829)) (lf 1135012671898730652) (lf 119311307448473)) (node (node (lf 9597722763) (lf 68727732084829) (lf 9597722763) (lf 9597722763)) (node (lf 1035927981128999046) (lf 3457387) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 11953868503918762827780) (lf 139103053717661)) (node (node (lf 114908697043081) (lf 3547567) (lf 114908697043081) (lf 114908697043081)) (lf 8781505959233624260750) (lf 128657491845258) (lf 7852564517)) (node (node (lf 48929945329673) (lf 3457321) (lf 48929945329673) (lf 48929945329673)) (lf 35737953558553) (lf 5704818709) (lf 62129722712141))) (node (node (node (lf 7305658333200028598407) (lf 8121147447) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 86441664369572064459407374) (lf 3195219) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 4228309039) (lf 6376087579)) (node (node (lf 112710479126669) (lf 1153060609204125884) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589993) (lf 3228023) (lf 12416589993) (lf 12416589993)) (lf 4899528711) (lf 6510338079)) (node (node (lf 46732801187861) (lf 3195157) (lf 46732801187861) (lf 46732801187861)) (lf 483381) (lf 8117504253868195217548) (lf 1958119)) (node (node (lf 828746454143238280) (lf 3457327) (lf 828746454143238280) (lf 828746454143238280)) (lf 94300641436780481776877592) (lf 5973401671) (lf 7584211051))) (node (node (node (lf 40134926016521) (lf 1693419988264583224) (lf 40134926016521) (lf 40134926016521)) (node (lf 3557105701) (lf 3359067) (lf 3557105701) (lf 3557105701)) (lf 1581121) (lf 1810525)) (node (node (lf 3154255887) (lf 141304224751841) (lf 3154255887) (lf 3154255887)) (node (lf 129204361715851) (lf 3277179) (lf 129204361715851) (lf 129204361715851)) (lf 1477229061188665412) (lf 1585320401457348696)) (node (node (lf 954862087519248516) (lf 3522841) (lf 954862087519248516) (lf 954862087519248516)) (lf 12416622741) (lf 1504262754990080014) (lf 16711983305)) (node (node (lf 10404368998033204142090) (lf 3178809) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 136902151184537) (lf 14967038103) (lf 132507192090799))))))
set_option maxRecDepth 524288 in
private def p650785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x247c5134ce388e60daa670c3630e5a27ac66fcac1153d32b665689d899bb24e451a4ca590821cb46528ad096cf001c5b389ea86770cec5954cdb840e090a04fc09f19ab0d0c6694aa18eea1e04320889119aa1cd2493c92715122a8266cc641108e176266bc99d14af2b2c52b4cd58b5622c446a4cd382320512668ca8f0f132bbc51941df883e081c1058bcb03d2077c0cd819f033a003c2d5836b0b8e0e0c01a47858f121e1459483d7166d333e3ee88129963001c6588a1c8f0f2ca41ec8786999b03e40984c4f8dba23e24ffc3e106c6313c4ff4ccb80ce1414022813099932f945074cc78262331661a870497332e640b24cc399022542641c48719060952660c363125a27ba65fc7ef10291e1e3c38b34997b285c4cf8258997716d43058cb68d9b1b7c38246c98d9a169c3644cb988160daa65bc80102c932d65458cb3962a2942658caf7123132be5458704995b2c545074bd383c6301c1b283b717a532ae3848ca997ae204a64ac7eb1029110e64a8087029d10fe2218367087d329e396895d194b2bdc54c4bcb810e2f2a64fcc9f1645328e14e832a994304540074c198112306264fc637033e078a64ecac5102d326e1958c999026325e4ec8b15158532560a5814f02222f2a649c34706a62cac59a8c918fda203a5e3c76d178d20ae0988329183625423ffcb3510562cac3ff8b28991f01ec16a497d95e62a544be4c8d9512261a2c7c58f165d322e20d836a9913115c2434c878c0e189c3918591165d2f0e1be841b178532165e983871139320e5078c81962a265a63fc94312a131f656e886898bb080c62e85a298f70ee463ccb29056a2caa49ac70115162a3c4a18935132e25e46344c4b8a0e312a63bc921000d31d60988c7397ea12025aac78516a9316e003820318b62482638c921006e001a637cc370e0d31b6218843706d531ae1018989925a2622634c18504ba0e4c0e44a85950a1a82633cae114c106260c481c898cb0f642424c638efa1dc439a4c6194a22c545174c5f8c46189462ccc59165d3126624820318bb298462dcae1130531663c28b3698af19945df4c558e0a2ff65fe84889237246c44345938b262cba3c5c78b165127964f2836294bb1c245b088cc92370de42e0816712ba246c4f28a5d06c607ec2d14c5381fa04c25ccc96316fb2d9c003499f9276267a227c77b16f90636227818d04b920062d1895d15ee29723ffc8010ffe2e62628c1e1075207a2627caf713c9313640087ff0e69260657b8980814b02945944c4b8f0a2cba624c60d0c32168a623cbf5090d31162458bf7102d310e3848c41952624ec50b848a987f121c61ecbf5026130ee615848498731c2461bc131186b2a44619cacb12ad30c62458bf597ea255a617cc050e1130b62438c2b927e2862614c06905420724613c2d312f626fe56589be984b2f4c59b4c1198221c22611c91b14ba168a610c7d3183f204c5eb8704983b250c58988f698372c544ec4c19812a003a60bca190e0a24fc54b4c1593062b844f446c38b4a16a43614c138e0a30465eb8816981f2b2c5644c0d97de2a3a605c27704f204540d54c0986f22332603c1e303d201440d64c05952624ec50b848698070f6431284851803285c49d8a930e112ffe3818bfd942e2fee54a8a9297f3121c5fbcac917eb2b2c50a4bf383922fc65098bef95de25e25f6ca11090d2fae56782d3138724fc4e14be9919623dc5f3cb0517cb2c545894be38c762f4a5f0c63303c52f7e49c8ac9102d2f765628bdb96122c1a04bc097165d2f6640b86ff17af2b245eacacb15212d865b08b0697a722742e7874510ad2f46236819d07ca09dc0f18bcf8cd217145e6c5f30b552f2e049800e97930eec1eb8bc103bd2f1e3bc8734978b23d447b875310d12f0e1d2836a9783027c5944bbf9192232c39c8840977b260457b895c9777111422b8b27023209ea5dcc4a5095211a423683f306d52ede5db87230e421a9431d4bb78de21bcc31d8bb10e492ed606e87d316612ece59e853f01a20cfa5d8c6b10d4a16aa5d7c43d086a0daa5d6c18102a206c45d5c1df164518ee318863a9753054c0ab8b68974f083c1214ba5896212b45b4c00716d2168a31dc63b0b552e8e08b8113001d0bd617a810106512e8603b8075165e2e7e3c48b28973b1d7c2b185670f621d1c39a4b9b8f0e2ca25ccc77d0e692e5e3bf87730e692e56001801506260c243e082f88f0f1e1c59b4b81966e1e143c38b80972720bc4434b919322274e56589d2971723344438b8b160d2e3e0978b8d92b21fac49d8acd10292e2e5848aea97131c045c3c551151a2e165848a469707264c54a8b0e97032ca40408b2e96ff20ac59a4b7d8ede1cd25bdc2e7061d2de6550872c96a30ba41944b478d2e2d445a38a5d16ef2bdc568478b8f162cba5bac6a30b552dce07d812e96e31ce439f831296df001c494892696db1b7c3834b6b96a2001c5b4ca6316cf2b044914b6587c60fbc1b54b63844a2d743844b6196122a325afc7ff16552d765468b5b961226325acc707132e2c545454b578a6a158a5aac887166d2d4e31786390b552d4634286910b452d3e34b8702969b1a5c3844b4b889612125a4c6430c8e2cbc591808103952d1e2dc8842968b190c47f87249687175c1c688549683188427f4b3f8b0e131c2b34b3d819614fa59dc7d3102d) (q (ReplayFast.packedGroup 6 0x2cc406b8b2081bb2cc406e8b208b0f2cbc59085871661162e5988b330b162c822c2cb35165e1614598458996622cd42c48b328b1b2cd4590858d166118ee59b863b16651b063608b248aaf155c598455b8ab62cc2358cb330d622ce235fcb390d7e2c9235ccb2516721ae45994bb196722ec459947158e2a2cca354cb310d522ce2351cb310d462cca35ecb310d7a2c9235dcb310d762ce2357cb310d5e2cca386c70d16651c6638c8b328ab3156459846b596622ccc35a8b388d8b087c2a086fd0d891b1e37e88bd043e1b1a356cb390d5a2c92355cb310d562c9235bcb31164a1adc59946c9917a087c37e85410d9123464688b388e171c2c599470f8e1e2cca37bc6fd04961bda37ac6fd0de909b61368b268de72c9c3798b328de32c9c3788b328e4b1c94599471d8e3a2cca391c72316651b2e45e821f0a821b2a48bc8bd0dfa11fc4058916922722f443a847f1016244a48ac8bd08fe1bf443a8914976f2c9c59b8b39176e2cca1a4cb2b165a0d2459a434186822cb21a3cb2d16420d1c595490d965a2cdc4868b32869f2cb459a834f16510d4e59a8b2106a62cb2139c27b04e619d437a4dfd919a232c41988a506c537ee4428df9951e37de5778aec9beb1f443e986c196721b045984df3826604bc03d80fb068137c6099812f00f603fc1a0cb2906822caa6f7c63d0c6616aa6f6c07f00f62cbc322c645164537ae03e81329bd30dd40b24de78c86191c597807d1645379607e812e9bc703fc5bb4ddf8ce622ea63fcc7f0afd0cf619a833d0f66377a6f0c3f307ce0daa6efc75f1005350e42e885b09da168c6a18a26856b067415a83e9077137761fa816b03d1376e418882f1a7137664818bb10e41375641881570c3e37526ebc98d161225da6eac1cb12fa221a6e9c2a30542249a4f1c80f12622b3c68d893f927e278a6e8c55b01ba035c007808b09de14726e7c5b91b9b055c1154da58f0636926e5c4571b9303f4377825c83c307845914dc7902a37160978dc3959a370654a89589b7f05546764dbd9b6e21fc43e83d30c3e27ba498c80f158a24c45838dbb919623346dcc8a5114636de418883313dd34a605f8d2896eb1abc5ba4db58e621ccc3c74db38b061c8439186a316a536c66d5805b04e536be0a780dd194205324f7c9ef06c536b631287069b5709cc13c85ff035536a607d84631055369e34987049b4b1ddc39a46f98c4a31ba37bc6f70b521be26d1c30f06260ba4176827f050633826d0c3d70911367e66281329a1f0f946874d9d888a114c6cdc273164d102608d821308e209e2203c40906ca101a6ccc93f12fd365e0f781ed19d936560c3892294c7298c2d14d93946e232a13ac275164d36460c0827784ee2c9a6c7c90f0e4502960528b229b1b04440a54d8b830e184c0e44cc38faa330a221c443164d362650c8507127e28e26c3c48b1273285449c89570265361662381329b07354c0994d818d1607c41134d7f94962b2c5864a379142228c446493b927628da60ac363182a08126bec45501fe30fa6bdc453090d35e622a88f69a130f8c6844d7789ba14126bac7d51ae712bc2a849238b46298c56081831246001a6b8c57f18c214126b7c4dd09b6359c66f8a53170a153a6b6c1f103da2e926b5c4af136e15446b4cb851461359e2be8d350afd35964988b071199358e136826f06793586292852109b62da246cc8d91671357e1eb848a9abb136c2f185048acf159c5984d5b867a2caa48cc919000d32b665683288153002c00680a89ab3002c00680a699c72cac2388ce2894b12945964d5787da0fe41b54d55825a354e49f895a88e711cc5954d51945e140204ec09d0122003a19cc3391655353e4878909165a0f6459b4d4d8c4e072c5f8cbf109110cfe19f8b2a9a97147c2be4d49853a21641dc4c5b84ba096c0c18c5a92432b844904d15830a060c6764cc3905e2332492c9251a2902b6661825a815702b400480aa9a8f06646a2c5a312d6350e57d8a5e924f1cb44938006999312146648d3a9a831b3c38e4d3f81fe115463a48718a8a21c24dbc6270a0d24b649689b69a7b279c57d896a9a7723dc47c88a1114634e642e885b1119250e09589511286294469bc57f0afa137469ac4db19bd34ce63981329a631414697ccdd15e134b62be8c7f825a31fc5284d2b85660d8c4d78afb13cd078e0f181e900a234a6010800e9a4f0eec1eb83d916522c8c0f48d25811a02640074d2383c62c8a66fc5210a4622362d1872d19be298a438c4ab0a86176441688cc875722341d5876110e13486629845718e5347e3ad85049a3b1f6c1894d1b853e117c1954b7785d2116c194496990862ddc4b44d199a2e10e4219836b16ca342268bc4a9094a11a45b24d15953e1cb2689c46d07ce129a54eca9d0e59344626d857e9a1f0fc41b54d0d88d2082413b4d0b8a4214945d24d0988da129a683c43308d2128a682c14b029e044460c4d038d761aa42d54d018dc2115c12d4cff811e026c00749299252259267ec7d1102d33ee26d850499f301fc09849ef93de168c4968a6699ef249467ac9eb06c533ce1b58baf1092237a678c4c302ce33c4510496195c22582678c92512c533be3c4895499db2d9c1b14785966a1e1459748019002059a675c213085d32860888ca099d3095c673c93f134124ae003892d1255339626f8504923f) (ReplayFast.packedGroup 6 0x2c82106c20d1649084e1098b26842b08545934207964a081c593433386662caa134c269164d044e59581131641045e5958117164104465908111164d046e595811b164d0476595811d164d04565908115164d04665938b2b02322c82359cb330d662c92423cb37108e2ce231fcb2f0c7e2c8a320cb370c822c8a31ecb230c7a2cca09dc13b16410b861708b28826f04dc59042df85be2ca21a1cb2b16520d0c5904827904e2cd240ec81d16690d165958b35068a2ca21a8cb3516520d44590434b96562cd41a58b20869b2cb4590834d1651127624e8b2c8937126c59646a796661a9c5924b5796ae2cc2107c20f16492d4e5d38b248ac7158c598455d8aba2cc22afc55f16612cfe5978b21167e2cc25a2cb33166e2cbc5a28b388e3f1c7c59947218e422cca0eec1dd1645076e0ed8b228c8b2cbc3228b3283a3074459145118a222cba28bc517165d18d65918635165d18de5918637166d18ce5998633164518be599862f165d2d0e5978b531665144e2898b2e8a37146c5974647966e2ccc3238b228a17142c5974639966618e45974643965e2ccc3218b368c9b1bf40d784f90c99193e0d786fd10ea193a325c6fd09f221d4325488f911e2cda445c88b166d037e5928b3101be2c8211fc23f164908e611c8b24846708cc592423b84762c9211ac235164905060a08b20845b08b459240db964a036c5904135826a2c8206acb2501aa2c8206ccb3101b22c92352cb390d4a2cca410c8211669146628c8b2e8b072cc45998583165d16465998b2f0b222c822c7cb330b1e2cd22cacb35166616545904593966a164c590482990522cd2388c7111665225e44b8b36891f123c59647138e262cca38dc71b1665208e4118b34903f207c59a48cf919e2ce238bc7171665126624c8b2c9133226459b481990322cd247fcb37167223fc599490b966e2cd44858b2c92132cd459b8909166523f659a8b3711fa2ce2480cb37167224045964905966a2ce44828b2c92072cd459989031671241e5968b39120e2cca487cb2d1666243c59a4825904a2cd2437c8751685214e43a886e8f1b22f443a88528ca321d427c81af0ca10a5627c887510161e3210fc2c3052903ae10f81270a8203aa5cbcb2b17462c82073c21f0a82049c0734807976a2c82401c80b10051e4627c880b05861e42279c4f909e513d627c84f4862b0c54405880690af22f442b429785860a5a269c54109f2134a42ac87510a90cde19b8b2a8493092459248dd966e2e5c59748b7917a22da404c3151011201618a880b100922e645e88b88437087c10d42198496087c10c4245848a2c92120c2411649090e1218b24848f091c59242fd85fa2caa180c31506010cb61968b2a85f70bec59542ff85fe2caa181c3150605235e46e8b3891ab235c59c447f91aa2ce216cc2d916510b6e16d8b28856f2cac15b8b28857f0b0c15f432f865e2caa160c31505810af615e8b2a85730ae459442bb85762caa23ec315049611f20d6c24b035906ae0d781aa8883087c45e8440887f22f423f821f087d101643a82c3035e1012201c875058611fc2014433967210cc59648b5916a2ce2108c2111649085e10b8b2689231244596448d891a2cb223bc47f049611da198c3311655119e5958467165911ae596846b165511e618a824b08fe11e2137c26f164d09ae1358b2684cf099c593427184e22c9a24ac4951659124e2498b2c88f70c54125847f08f511d618a847f08e911ce2398b2688e32c9c2388b2a88df2cb4593846f165511b6596846d164d11a65968469164d131e59884c7165d13362668b30898b2cc42628b2e899f133c59844d189f2150426844cb89962cba264cb3109922cba284c509165d143e2878b2e922322f443a86fd1016244244ec89d166d07a60f48b2283cb079459141e783ce2c8a24fc49f1659129e2538b2c91bf237c59c48db91b62ce2254c4a91659128e2518b2c894312845964599901613e42a081270b31165e37e8541101613e42cb479589f221d440582c30f29166e37e8127101613e42cd4797858621d427c880b0f2d024659780911651028e5978b2101462ca209fc13f164104e609c8b2081372cbc04d8b2283b3076459141d583aa2c8a050cb2f164202845914097812e2c82049cb2101262c8a04ccb2901322c8a09ec13d16410b7616e8b28814b0294597409596520254590408996420224594414382862c82055c2c3035e049c27c80aa86b30c54405812705860d621abc2c308fe0c54405835685330b0c14c479390ea13e41618792880f0b0c23f8875035e101a3c7c2c310ea202c3c74b4996662d2459b45558aaa2cc229cc539166114f62a0853c97672ecc59545378a6e2cc229ac5351661154e2a98b30814f049c27c82c3014d03a610f854101d1038e10f812701c503962a0812701c9047e18a8127023d048618a824b024e04820a2c145164109e613c8b2684f709ec5934147828e2c820a6c14d1641135e2a084d682ff087c0bf417d835e05f20bdc21f035e05ea26ac4f909a918c65998631166d069e0d38b26835306a4593419f964e067c591453b8a8214ea37dc24b0df5049618a824b0249048e18a824b024e048a1adc315101611fc093835a86ab0c5423f82c3024e0d520a5c14b164105260a48b20829f053c5904bb9966e2c9c5dc8b2c81c32cc40708b2481af))) (q (ReplayFast.packedGroup 6 0xf646ec84450912284c50b8aef152a25e454981cb0e12054433f82489bb30f646ec8a1b152e36b436786df040e09e26ecca1912fe12240e581510482115c1034dd18b2a163434a8ba318162e6c1ec8c429b6b2dfc6d9c77b189936c62ca890316fd36be42d88f8956b2b2c55a875c8f4b2a345488b091596291c56487a4967315442568b389b57136402f47a58f7e20343d2854e9b4b2644525cacb1495363e5768aef1631363638c814c9ac719d410d4d5986ca0d9c19b833908ee04626abc8d511be19b445d4d3d8cc6305267bc0af001d279e57d89e706c52cde0cb8d3d06c52cd663182db1aad1e5e3ff858d0b2a2cd467b8c631ab21e5c1c288d511be22c42e886c5047605d45cb81448f2f2cd467b8b9b0f2e0f6459b4d5985b6306409c8d5785fe0ce267bc81b0ffd2cde3ff859517361b746d68a93152a2bcc5468b09148e26342c986210b1a0db41b28c63110a1e6459b885f175e1a54113822b02ae07d23cbc7ff10362e8c59a87ff0b2a164c2c68b9b06ca318c59b8baf07060b9415b87970d2a188436e86ff151a2c244c6822715162c545898a9714362864523879906da0d940f4864b0b5a171423f889f0f6e2eac0d681190676111424288f5078207d642e885b16721f643968d39153e07d467b4b398aa2153c2578cde966f23541c787b705ae0a4c5cb8338966b1ffc2c98b9b0b2a188436e882d071a21445938ba3166a192c0f44b35964e2e8c3cb4b2787b236b46fc88868f2f07a42fc8baa8f2b0e342eb817c8e5f1e5c39787948dfb1294254846716c909ce37e8273164d2c966fa8b24965b37cc5964b339be22cb2591cb231bde2cca595cded1665202e59b8de716650cf6405833d16552ca659b8de116590ad65918b2916560ad45934b31964a2c8c6ee8b28965f2cd45998dd91671113e59a844f165d2c865908b311ba22cba6a7cb2f1b4a2ca26a0cb351a9e2cca626cb35189a2caa692cb231aae2cda689cb37164e344c5964d19966a2cb46c78b32813b2cbc04e8b289a2f2cb45948b391a322c9a687cd41166534365928b2d1a1a2c9a631cb3518c62ca20f1c1e3164506be0d78dab164d34260d78db1164d338e6718b2699d733ac5934d07964e358c5954409965610245934d05964e36345904d03965a2c9c6848b2899ff2cb45938d17165133ce5978cff1645336e5968b391a0e2c9a66ccb27166236bc5904b759646343c59648759646349459444f996622dd459942c3901621d41618db481530b0c27c81af0151049e16184f9024e356266acb31166636cc59741df96462c9c59081df1649334e59b8b2319b22ce25e3cb35178e2cda60ccb2118322ca25e5cb2117962c8a550cb3916522cdc5508b2299432c9c66d8b24993f2c845948d05164d324e59b8b2519e62ce2221cb2308862c8204fcb2316562ca4590809f164d2f4e5948b2b1642335459348bd96422cac6698b2684972cdc12588bd17a62c8a643cb37193e2c9a642cb2d19262c82636cb311a062ce262fcb2119422c9a603cb230496301a625cb3518962cda5aacb2f16aa2cd25e8cb2716462f445964c59964a31b45964c519642321c5994c2598a22c8a605cc5f16692f8e45e8b3717c62cca5f0c8bd18492f2645e8c85166d2f065918be116652eee59081af18162c9a361cb2b17762c822a0c6fd0a8222f43614bb596462f245904b5f96be2cd2458c8b1167122ce4598b38845f08bc592423d847a2c92118c231164905d60ba8b2482ef05dc592486b90d62cda104cb2504122c9a105cb2504162c9a426c84d167122264448b36909f213c59c4845966e211459c426184c22c9a132c265164d098e1318b26866b0cd4595486d90da2cda21ecb25087a2ce2424cb3710922ce2428c8511671212e4258b36886f2cb421b8b24843b092c10e417182e22c8a0b4cb2302d22c920b6cb2302da2c920b5cb2502d62c8a0b9c173164505be0b78b22834b0694591419b9646066c59341cd839a2c8a0cecb23033a2c9a1f4cb2907d22c8a44ac895166d0f9659683e516450fee5918b2d07f62ca21f5cb3707d62ca21f6cb3707da2c8a1fbcb3707ee2ca21f8cb2307e22cb21facb2307ea2ca21fccb3707f22c8a200cb371652100459141d383a62c8a1f9cb3707e62cb21f3cb3707ce2cb20e7c1cf1645075e0eb8b2287ff2cdc59183ff16592e765ce8b309123224459b477f966e1dfc59742e385c62ca23bbcb2f0eee2ca23b9cb2f0ee62cda3c1cb2f0f062ca23bacb370eea2ca244dc89b166d224e4498b368ef32cd43bc8b368ef72cd43bd8b2e97432e8459a4b8197022cd23b6cb350eda2cda3b7cb350ede2cba40dc81b166910e659c843916592ebe5928baf167110ee59c8b2508762cb2469c8d3167108de11b8b24892f125c5964435967210d45924431964a10c459645158a2a2cba286c50d165d19265978b370c922c8a5d3cc5916690b5e16b8b288a3b1474597478196521e0459b478b8f162cda172c2e516510a4e1498b2887df2ca41f78b2c87c72cb41f18b2896cb2ca45b28b2c97472c8c5e08b2087fb2cdc59483fd16591df659a877d16512e6e5cd8b34973f2cbc5cf8b348ee32ca43b88b348ac3158459845658aca2cc20d0c1a1164513be2778b2e8347068c59144f189e22cba045cb2f01162c82047cb2f011e2c8a046cb23011a2ca2043cb23010e) (q (ReplayFast.packedGroup 6 0x3b2e15182d29d93053c0a680bf01d200240924e93809e04924e7c9cf062527667498328932f265c4ec825b06520cac0f682ed1ba53b1e761863b0d4e3b1637887209d871c9439186b30d4e3b0637985aa9d7f0fcc2544ebd894e12941f38c589d7716fc00d8166989302e46244eb98cc6197412b4eb785d20c3a75ac27f1a3927b64f683629d6730d43844eb18952344c62c4e5380c2394a757c20b04ed3ab63708ea09d5731642514ea981fe30e2753c6690cea0912752c16b1a453a8e07f8c6e9d4303ec6374e9f848e0914014817c9d3b08441234e9b82aa055c4204d6f9ade15fa74cc4410941291e01080e8946b2a345488b091596291c51a850509ba136c59c49cf85aa273c58489ba9d2f0f0c16949e595ee27925d6c0611759246657b89189d2b147c33e4c678b46319c51e4e9386560bb470d4e919a4605fc747c1e70046348a746c6470e493a162348e849d1710ec2544e8983d619f2743c4a91a26336c21c836a9d0b11b41b54e83841639ea740c54f19be39fe14182d49b231c040e486cf0dc2364273ec6e108c603ec12d4e7b848e09140148794937b2bbc4de4e798e661e4a3a7c74f09a9277e56589de94a315f428f856292af03fc22a87fd0dba121c5078a15142e2c545658a9514a2255c549857f026213f43834e7781fe04c273ac3d900fa34ca739c60b1ce31b643834e6f88aa03fc3fe86dd025e255c5658b1b142a2a4447c848910f21c1a736c5771cd7150c280438b87161d3414d4e6988ce11ac1b54e678672356c21183049ccb19ec10e453b9cbe14ea6b1c27b1ac6366a694c04f1a51398e5af87b7066d39860f38bab0b9605fa72fc5a710a9397626a85649a8b35140cb4e5b91e222fc4404e5985fa0cda72bc0510771395607e857c9ca701fc03d8e518c92079a727c07f174d39363e788129a2b04a44a9895716122b2c4c6899d0456089c12e815502a607b468a4e4b802616d45cc4e498ed20afa723c07b1c8b04cc721cdc31029390633688d49c7f2a244d44e3d83020a7402f4e3b87aa310a71cc7d51c6f1cf44664e35905a221a5a3c625010207240e582d5110a221c1d085ef02ae0a0c5a38d470da61c0a719c8a3119531c65708c709c63188c5d34e2f8c0e1c22716c08105aa20544de8aef158d38ae3128e298c461e2a713ca9115932b2c56488149c4b0c4c64ec9cf16123272711ca8d1c432c244e74e1f87b21e2a70ec7490531386e1758dd29c3323f45bf417b8baa05ea70bc60109ed38563788b229c2717fc5d84e118c0e1c92707c2070481286644f88d6827304e44818a1911f93836070800e9c1712ac2ae4e098e0e360e6c18a969c0f04cc5eac6dd12ae2f543834e0583360a4a4adca1b12b604ba701c93f163d04e609c8b9a92b325641898a9513a938063108625014937fe12480c1048937d610382449107210c4414477905a220a09cc13908ee30be22a8c2e9be31ad45cecb9d16fd30be2438a1514672b2c4ab871581fe04ba23bca19027230bc1be8385070e1ffc2c7858908ee16242c7836d18c60b6c3cc8a3303d22c8c38a88b108fd28ce03e8627146511de1b6836506ce1e5c23b8c62985f30bc631484f909e355a617ca1902720db41b283670f321ffc2c7858908ee37c4617807d146530be1fa8c2f16461c5445888da9be3181c31383f5185f30bc6ecc0fd1ab32bb4619812e985f079c0f4819f071a2cd65d888de95db2854644447796be1e6403082db1466189c43a82ff166a0cdc23b811a946704cc4ab895515962bbc50a8a331aee141c257872d153e2b044f58aec96cf1afc35685aa95db121c225845106c528665cf86dd0c421c1c54b8a1b027228644ad836d090e112c2288787825e04cc1b180f901e601cc5b3413986da0d9409c8c2f00c2028c5d18d591bb21e1c5cd86271a9a12245088a1316fe1ffc5848aef18c626345238aed110e22143cc87af105a170423f88d50cfe2ebc0fa84d10d6907d642f81f5044d378636786ef18be09ea6ecc4550ffd356640c8c2f174623f41ec89031bc237b42448a17152a2a4c05186271bcd30be6f0813917361e5c6ec8b9f18c637c448188190c42356433f8c2f1bdb111422a84570232356a6accdd90f2e235c3db8d5908aa37b26f9c6dd0c421c1a6f8c8d50f5e2dfa6f0c13906ca37843b882db1be21ffa6f0c2db02720d946f087711be30b0402b814c9bc3378448188fd173e37b63108dec9bdf035406d800e9bdb30146f3c6dd0e0d378609c84570232053209cc823027135e63fe8d789bb30e041c582e48f2f0df41c182e4827337641dd85950272164c5cd86210b1a1a543848a971436286424384550f2d377622a84869bb3165409c8593173618842c6869518852c9e50d8a190915134636e84551ba105d61fa8292827305d406a80db001e0d945d785930b2a04e45cd862118c6208c40d84d1164e0fd40b581e905260b942fc838b0c961afc46f4b2786ca2ebc31086dd07b21c1c5938a97105a286c46a8a190f6e122422a8d5889a30d945d782d700b60b6414986dd164e20b446f823b071d0a4e0b58baa82eb164c09c858d06ca0514149837f071205d41728b970ee2015c1604293828a0d945d783670482092433780c70d7e087462f8293006a1df42684dd197fa1c1a4bcc93f065504e62ca836500c230645d1813f0272302c6e88baf1736) (ReplayFast.packedGroup 6 0x18fc31a85aa954f131431f851c954b188c7684aa38fa22a860998a899b822b3440b4a0d8c6e2a820efc23303bd259e5068966935728344d549cb941a272a4b9ca0d12e529965448a6494f72a2453d4a4195122902515ca891455288e5448a2292e32a244b84a3f958228fa514cac11451269e56089a6938f2b044e349b3958226ca54ecae1153927c657089f086c72b841b14a9b95c231da54ccae115bd2a565708ad4943f2b8450f49a595c226924d8cae11361297e57d8a5e93d32bec4f4400795f6001a541cafb15f128ee57d8ad294372bec51d495f95f6257a503caf7140d26b657b89ac8747286c1d1437b94360dea05eca1b0179013650d804c803f286c00f499594362652526ca951499296654a8a5893272a544c94a8195962a02534cacb14d124de5658936923b2b2c48e4a7195de29c2530caef14c127de57789f692972bbc4a5494195de2502091caef02451eb658487ac8e872c243a146679612199a2e1cb090b8524f6584893c925f2c244974a7f962a29fa537cb1514dd27ee58a89fa93eb2c544fa4947962a251a499cb1512651eb655e87ac95032afc3d64a7f95761eb23aecab70eb929ce55c875c94e32acc3ae4a6f95621d723a1caa70e8529b6556874294d72a943a14a6995561d0a533caaf0e85298655487428e5b2a8c3964a5f95361cb2503ca990e59199e540866693fb2a0c33349fb94fe199a2f8ca710be127e653985f093ef29bc2f849f594da17c22e1ca690b8527ce53585c28b47299c2d149f194c2168a4f4ca5f0b4510665038418874727f41d1494d93f60e8a4a5c9f90745251e4fb83a286f727d41bd494593e60dea4a0c9f106f50d8e4f48362817b253405e493d929602f2026c947009924de4a2804c92672504026401f927a007a497c92f003d247649b801e824724cc00f4007923a001a090c123001a0482589c7d5162535361ec8d4c998b1b7c6624f118fae3c42550cc6d15413c9e07e8f649bc71ff46f141df845e077a5a4c60716913a1e7938f5c9643240474345598ab22c82708c6211c211b0e22a86c29a1f1b746874cbb8c4a32ea628c62518a12ed61ec8bb485eb116417a4f9387ae221a7abc3411ead1bf61a086fc9daf0d1c76b4e4b921a3b5a0dfc1bf1c952ede47f8bb6856b11cc15a4f918b0a2dfa7c7c6a916ad1ffe1a287fe9f1b03546504de9803237a20bdc03102f53e2e237833a9f13110c06b8bca9ef70f942368f7a9f0f3e1462c83e508da129a7c2c4a5095211a45ba4f8396c236ea7c0c57f0be229545778a6e9eff04740074e0d81b238327bec16d0b553dee0ce83b88d7b1af435585aa9ef305a41214f779b6e221a7bac249048e05a4103800e9ee722fc47a4f7198b20e446dd4f6f961a231a7b6c83311013dae33485aa9ed30a7c1694f67947a14ca61acc3516e53d9636f8c6e9247362c49181c89ec709fc16a4f61830e1b6c12e4f5f831e09727aec4a5094e10cc5ba4f5b830209727acc3fb09513d5e77386fd07c631627aac51f0a9d2486003892115f93d4e21c843306d5385e69c88849343181c3108722931b147470b81e092ff14740f0816d09ad06c67a5870303de07b45468a971612286c4c689a112fe08ac12e81b11e813d4630386250e493d3e69c8d3b1b1e22127a6c0750502273a7a5c22704b632044c54b13895e330c6bf855093d7118c38189eb1516216c3fc8997962a2c4a4bbc4a5094e0df42208369080925d64bb897516122c544c689971e93054c1154f478aa235a42834f458dbe36b27a1c5cb02f93d060e481cb030a060c0aa815319d9342e2a78d0b0aa13cfe25685069e7b06146dd4f3b89523bfc2524f3990be221279bc4a917560e140bf4af38d6e2bca589cb1311f13cd676980dd01ae2e5c799cbcb02993b4e0a7814b02262f2a6fec859160f13643024af3809e049406580c70abe3b4c2ea8242953f1c8439285f30ca22a4e2d386fa93d7189437086970e062a345498b09152a2c1c57988cd119620bc41888a3114234e43968a9f158227ac6fe8f31878e2212797c6211e5b3acc0994f2b9b6e231a794c1e917561e5c2fc82b7035912de48f84b71a8510c67738b7508ce10c42524f2788d6119c5ba836b087212a2792c0fd1e471b7c78b4f218a66065c51e896d95c225b2662c697198a379278fc41d06093c763108708986b30d45b64f1b8c4231ba78cc5a70c953c5e3498f158e0a3c4e61a812e9e2320bc14183130e8627445778aa89e1f0bb445087f311ee380c194491f8e5a13b448f8a9a9e1b13b41588a2b151226d2785c2a3053e3382773c4a91dce129a784c6930e1128865608a209e0f346c6d14f0599621302781c07b02653c06462887711e93b063788ec094cb29942d14eff874a10141b3847c9dfb153c2928523124d3bee1e38ef9830a072277bc5f30ce216aa77ac16d039e16ac33482769de705a41204e3f96460774353824492cb38fc4b24ef18a9e15442918525095e12c44934eef8e820b52776c1ed06f22e62775c46f094d3a661b4836508d63a62774cb5b12a5261e10282f9130e2a244e44ee788d63162772cd23180e3b8e301889c9dc301ec0944edf949e275e50d89d69dbb0afc19b4edb861e3b6671089529daf3af4233846b165231642544ed58506273a769c55f048600c426a4ed187fe3b3e25484a71d9b106c220836508f9)))) (q (q (ReplayFast.packedGroup 6 0x35ec01b8a11141e28547108c8118362f9412d825d06522ddc1958d791b5e23e433281ed0bde0bb41ce89211a8a065c4b58a83000e297c45784b3051a2dc43eb8a68924335ec5098bef07b2404c7f58921115d407e48d858d203d3fbe08686ef08c612145078c8119663fba80fc7fd021a118c80f814f00c22e8c1eb8fd92043283c5098c1b137a0b54140828313b1407e3fe810d0dde118c1ec8489141e284c6408c1b17ca2fbc12d825d06522ddc1958d791b5e19940c1818505d6407c7f58f4116de02044da82b0a03f0f642448a0f1902096c0f586b718b6090c03b81511a99404e6bd8a1116b63604809501d8d1638ca80dcad50abd19de3a387450ced4066043814ca02735ec5098df714222d6c1ec9013202f1f143eb8e1702ae1a741154df1920637c280ac8871bb62212809cd7b14262fbc5088bdb1c422a947f185a320230f647f5892b00d6248a7f5c15300ee072a552c8310d3a233248dc58d1fd62a9448d900b92163ff67fe8b7e92373fac2c6891b01ae3e7c55281171e66188c01b80df0dc236b45468a9715222a3c5ad8d9919ba37dc7fd900b120a2dfc3ff8c4d07b6020439b81cb110e141c800815302ae403e42184c3201b288c56c500b8d2e089c11581f1200f07b45d44ffb830e136c42e89f6954b3fac48d8f9f006e037c06b80dd0dc21634231810d0ffa3fec4858b7f17362f1c3cc87af0f622a9480390090cfe31b438085db152e2a4449f8ce714ae3374194825b0afa0bac0f88fbf0a6601e451e8507096627c2804c47f1f5a1572803c6070c460ffc7998bcb00aa079a552cffb0ffa043423186e10d2e2a943818f4b151a2a5c5488a8b03e207b45ad893f19ce295c5f2822b1a360cac12e857d11f20a8c2f78fbf02ba3e5a7fdc7fd021a118c37086210e0e2a5c5488a8b151e339c52b8be504b609742bf857d11f223dc0f881ef03da17bc26e87a710be3efc2998a3d12da2a744f88363032e0a340ab883507a6250233bc47f0aba237c33b8ff3884222ea4f5c4630dc21a5c4f587030f8a1f5c5468a8b16b62f94115822702a6055c0f6892b1a761fe43964feb8dc2163422b8ffb1fd63fcc70c4feb821a3faa802c79d061d3fee48d80df08ae1b847fd500391ee3fdc4508924a0030f4c7ffc15503953fde47c88f71a76217c45281571fee33d270cce191ffb2d7c5e34ffb8d2e3fe660287049237163448d814a9fef0f4c0e54ff5882e080a7f8cc7905c93fbe5f28ff49fa30f54244491b8b1a3fbc48d8b9d92162e745bf8779178e31343d885610b9a1354768c0090016049248dcfef01da1b842c686210e0e2a5c5488a8b19ce295c5f28ff5123624145ce8b7f16be3f44626491b8dc203b43108707152e339c5488a5715162f947fa8b970022044c7f38a8f1bee3b4448d4fed88c2117412781f103da36fc1e98ff09b7f3d040e2806b1b7d3b4608980ed029e3f4c56a83db0ac2221428f88eb0af9246e6cc8ce70c421b8412d825d1ec2060c0c2891b0d2e3fb4768491b829e246c7e94ff58ffa118c2bf857d11ee096c26e84df0a3e02e433187a70ac2158c2998fbf0b9a28f40088a9d0e6e13527f9c621180a1c1a7f8ccc113da290c5b784df0afe15e43f885329fdf163422b80ed0dc23fac2438a1717f61c1c3118ed29fd7115c3708fea923701841ed891b03953fb61e981b09fd71ff46bd8a0f142e320460d8cb317ca2fec680825d065615fc2be88f90e0e0e7c02384db0cc6188c30a8d449fd30f546e84fe79796053a7f2cb7d0d1e1a0c5314fe385d60c3a7f0c28106253f7e261819912e628927eec44f029e3f6e04580970a2a003c29c85609fb3114c6d04c438c42310a7ebc3d907ae2e8c66c4fd58f46232a7e9c14f0296044c60c4fd18e8e2cf27e7c28105a93f360f083f102fd2cf62b0866b167a052a7e5c6330e4525d67a5897503da07bc7a04fc9944233d27e3c7d110253f1603f8e449f8716942d385c71f831bec38e4fbf9256290c2994fbd953a13a454d4fbb8e0e1c14311869708613ee64a88c3319662a442bc870709b2181c28e4fb780fa26da7dac7250e4219c431d4fb380ae01541dc4e5780a6395a56ac04f15a93ec619a833b0ed2200a7d7c07d1c893eb6423884509a93eae3f487e316f13ea634886850b453e9e15b83fb011a1d263a482e49f4b01ec6c18f449f47002400680e29f43389c6d64f9f81ba035c007494584fe05541e789451f3b26fc16a4f9b9022368c7ccc9d7159d0e2e172874907160a6c21c88de9f2f299457288689f2b054c140801e9ecb240421d8ebd11b612a42138b289da31c0c54b8ce71d3b096c12e81ed03de06146764ddf80c2053a63bc32b05a626f44ee4a618f9a0a0c5304b159c4e1c12584cb6f12562de445485a295f711fc46f84211bbd2be62de84c295ef1aec3a74aef94c6168c5be897301de07b409789511902096c12b8461032d2b860d181a10b56316474e836a841b3164124824702d608341b546c78b8a1b1c2d4864c95bf308c2708a0695ab009c0074ad3812e003a565c8151583370c0984abf8f9220bc530c80f14c22b1a55ec15302523ba41154abb921a18ec3914ab98f021dd439a4ab78c262ace42e8884850f29945318b79050e2df2558c4c90acd1d3e2628566806700cc3a74aaf8b8e159a556c00900aa015c0ba8aab85ca2aa63a4829a8c7f) (q (ReplayFast.packedGroup 6 0x55c60c8037110a0b544438ab710be216c14181991b4625ac51d8a5f0f8a210a363ca131bee283c60d84550b1a05247eb814b1be2327c0768c5f172600443fe89d8871716341c586c7201616340a48e330c4632d41ea90238916408650b8b4797f6379a363c38b0b1a052471986232042242c36e87fd16fe33646898bb9178e2e0462c8f530f621a5c3838b47151a2a445458f9f1a522d6c66e8be5044e014428381eb0956366c2ae844508d21b1c47c8b2910b22f22810c58d029238cc3118cb5203f0f542684cb597360e2e0a4858d0716336465a811908de052c06b8f9f00a601446ad83351b362d7c7efc429060932d62c681491c6633640308b4701ae30641ed8f9f006e037c31186dd1b5a2a5c54889c31b32337416a82d31fd607240e585071aba0a0c14f81571fbd2d1e66c8e330c46327c0a580a901da2b5436e87fd0ac2159c28f867f0afa32d437f438b8b1a052471986231fae0e2c06f8f9f006e405c040848b1426285c5f789bd1bee2fec5a350178292035c2c68c1919b13e265af8c629c673e2466c4b47a0022d1a6dfc1570d2208aa54cc68514c90e2e2c68149071604640a5438b829216343108fd709a105260a4838b174d29de53b862c93d71a0c7194941840621a454c8982871705242c689eb0716243c7c88a29173e113c3bd87af0f6236fc06f80dd1f3e022c0a6805900aa3b3c4a08645154e3dda767c6b51ba925067678eff12ed0e2e0a4858d08ae0e2c514894101be03747cf8b97006e1bbc80c83d9090a28445078a13173e113c40c8e2119022f944de87991fee0a0413f82831d3a040c809cb6f20232de4804c7f71b5d25062c681491f9a0e2e22b81490716037c7cf8d7b006e283c5098c81183632cc5f286ef021a1ff412e825b11f236bc195832916ee17bc0f881ed05da15fc2768d43123e289c5168835000e25cc1468941073a065a4a0c3d9030a055c4a089e6a00b11747eec8a511ed27ae2c6814913d63f747fdc0dd1f3e2e5c045814c9fef0c2416782e7053a0ce27f7cd390f5240127eec58d029227ac7e6c14f02963d3e04b8b96945336cc7c849eb829216341c580df01ba035c7cf8037011628a44f58f3301da016402a87fd154e3ddc303863f1e9e24143548f91089e14443d8855c9e9f1b8434b8f4f0e053dde7e681e69e9f118c37086971e9607c45468a9715162d6c5ed893f19ce2f94115825d11f205442f7885f175635146dd83fb02ba1f5c4ec49eb945216340a4838b1f3e00dc06f84630dc218944f5810d120a3e445cf844f0ef60f6c3d787b11baa19fc0d84dd588fe236c2ae85d31b9b0e1c42a4a298b1a05241c58f9f011600dc06f8dcd145236c26e6cd7b142e2fec5078be51836320423186e10c4a05344f5870301da1a443428d011ec21ff46bc8a6503de0ca458082ed115d36fe2c68fdc9b631ff408684630dc235ec5078c8118362f94680825d06520cac5bb8d7911f219942f7804705da0e74457819712e62c0a514c7fd021a118c3708697173e3f645078a171902306c5f28bfb1a0209741958d1b1af223e438186650bde011c30b8d449237080c2768a2913090e2e2c68fdd0293163448d838b029224247fe41498716246c2c68149121e1ffc5bf8f350dde0f6c04087dd189a189c54f87370cfe1ad435b8dd512ee111469d8b17163e2d6c6cc82271b023fac0f6892282930e2c48d858d0292037c06e8f9f172e40644ba89030d6a36c45af8677189925d622b83d9090a284c3138df714222d6c6df8d81202d05262c6891b07163b4c31383d90dde25d422b8485141e284c6408be517de37dc7fd8feb1be236fc3e287d70292096c12e81f103de06147bb41498dde115c0768109020605245be8b6f00c23fdc3fb8b789b7f1bbc22b83d90c4e12145088a0f14262f6c6408bef1ff62a9480e85a320222e760818a6983da096a4bac58d0d6e3f4c79a814f029602a456a8566896719e4121438b923616341c589090dde04343fe84b316fe2f1c3d787b114d2037c06e8f9f006e2bcc76783ff12123b3c44d87250cfe0eec5cd8bc70f32118c5c089750c22187463b82a31e9607c40f68a65050e2de43eb89ce95e71ad4804497588c63b3c1dd889b0e4a19fc4ba87d71da929a6259858d07162e740a544b392360e2c484858d0966037c06e80d71f3e29a43238e8d17964064357805503ce07841fc817e94d31ff4086846317362e041ea9021090112ce48d838b0b1a24243fe810d0dde118c2598e8d029e13e45d18c890bb6283c6408c1b17ca09741958d1b11f2011c1518921832e21a44b98ae689670e2c2c68b9b07aa3fba1c5c91b0b1a12cc4878b7f0fba1d7c40487990e621e4c49080df01ba035c7cf8c19029a015c1c583fb0c4e29a21c5cecf0d6a0e2a534c10d0dde118c54f867f0d6a13e476785db1e960eec0f881ed03de29a40c28db71716221c3eb8aeb1e9e2d6c6e64a6984ba266c5f78df71fd63ce46df49218b1a12cc48d890f16fe1d7c40487310f26053c0a58df115e60b8c76744b38ffa043437784630b1a12cc30386270c1e186c490814f029a037c7cf80551af600dc0f08a11141e05445ad8c8118362f94110825d065635e4332839d1a8924863fe810d0dde118c0308ba307ae3f6463b8a0f05420a7c6408be504b609746bc86651a8912ce3fe810d0dde118c80f80df1f3e) (ReplayFast.packedGroup 6 0x158a874c6170e05439e38287070c1640ca872c6971e29438e0cd82c0a1c336fc7a48b68a1bf189479650db81da03f4671833aa19f114424450c5a18a0922863c0ed01fa3e2a750c869199722844784aef9d42332c0a48aef218e433c304861521b62f1a86ece0d1ee9436e3cc90d4a1b3122c24383c9077a435e22589eca1ab1b7403f81331b0a361c7dd895312a22554619845108960f242d18e21196626f4548836313ce33d438289c5135e195c86a857d0af21fdc26f872d0566432a86ac0f901e62df417c82810611433e36e8149218e01fc70450cd9f7640ca649c4871926122a7ddcd851b0e324e228844b07923302577d0c70292332c750807f1f76324c0998c33152225543c486dd219a41dc5e38799219e182430a870501fa1b7403f813312aa26f44a88cb30d0a3ea44f88a65125a28f486985790a66000c0028aeea1a7137426f8b790506434616a82d1072a0aca867cbc70f321b74380850518961a4434284dd09b6137c5778a65096a2de2866cccb0dba431c0a48ea100fe3eec649813318662a444aa8789137a188c38086910d0a2f1c62585050f32137426d84df1f5229944968b7905063bbc16883c30565324e485843b0d82237c46d8bc7112622cc250846b19253eee485807f1f75432e14182d09f771b746c18fbaa16b25ac0cb4fff975e237a751c3cf1ffd3a860a490c700fe332c85a8149199603fc48590c700fe1b743fe90c907fe3a840998c7f1a5a3a8c663895109b6195c30a86971902298c83b8e7d147e36a40f682ed0a653a867c38ea11b5212a40988cc70c120bac174843b12a240cc3418c811312080c73e50c98c463a8a863cccb1735431664386bca187338c08d833aa18309e46cd819f0de942fe30381e6a17b1c14384822b0bba1b4c30a837113dd42de22590b6a1771cdc6264c3f81fa115c61f50b990ea003c0b481e8a16f0f2c4f650b581fe04c46198a1512a22f9465984550dba1ff46bc8ea30912331c2bf88f90cb2182430a84dd07323e5a859c6df0afe421427e870098cf319c29950b18dba1c12857c00716de25ac4f68197114a217447a50ad878242ae2268488996b32d40cb50a9a0760aca853c2d5137a2552852c9ab1449428e0078169175542861eb8b26a0b7416c03f806700e618846f38a8d152e38846158d53090e122c09783cd078203cc5be8b6f19ea26a4206830f06121f5c148505b8c423cbc0998d850d061a3c4a98955186638843c48a15152235dc2458707079a0f0436b903314ca3304206830f0fae416a84fc92d056542760f48bab0bf206b284dc2b30986426651189b4a0ab41545485097893e09041048b74a10f20cc8434fe589b6137c7f2509592560a0c396509381da04aa848c07f211f0f5c6c3508d81fe04bc6198a151522122c24387070e120f341e084470dae33047d44f139e261c1a845c07d1e0625545f789bd0f1233c61ed850703960b5477785bf003609fc678507b88de066c83d4bad975a0972844c6dd0ffa378c37f8d1b0d0640cc6db8cc1210f0f4444350858afe0c9c26d82eb16d537ce7898df2a107111424f5081905e21f283fc21b1b3539e63988e78a0fb066c007507b823a366c104823320f32dd424f5077920a41d67ae8f8520e711b47a94ccb99960524838c62100fe381a837ca9720db354c73b506b82fe002408f50699066419e45288a119c1418e220849ea0b71f145bc4e239c461c2282cce21062540ce34786830b45332e66590330292418c030807d07f641746f98a8d152e2d6c6a9812f01da419c2379059093e316434b822720b608aa833c0ff029141962e5864aa0c718847038148a0c32a5c82fcd530e2941764828d16a0b707ac0a88d9b04f207a40cf864b0b4e1bd282cc07d00c20ad40ce876103ce17dc42950578e7a2be282accdd0a09414e5108a62a0470f5c3109022a0a30adc08e8d5a9997052431086dd0e0e2a5c5488d5319ba04cc66580731856354c826904116f9413e36c86d313dd4136243848b089611441e68cf4a09708241b54ea38dba3a8a824c27b084a09d2823c3bb091541163da904390de235a820c0f3025d40fe67a89a705213b6e07882eb1db604ba81ec48709160e4c22383cd13d940ee00389aea0732e4c4438b7914462be281bc16b06d540d626d888ca0670524310903196da2a5c817cd531bc930d63108c34a05b2bf4457502b81da04ba814c62116d9409e5fd8b6ca04b35ec50a8c3316e5405e5b68457180909c64e98a14829316340a4827107153fbe47b8fef11f13f5e6ad833b089e0aec17e836a97ff2ffc245438b99b2022c04b8f9f18be052a138c1490b1a0e2c138890906fb0df427c86310d8f1bcc391437d8e4a1c84378863a84e30e2c2c6814919b238cc363890f04e20464237814b094e129406b8f9f06fa306402984051ab60cd41b48b5f060909c62c681490716336413880d718321b1c4878d0596fe2cf63af87930e622022138c38b0d8e243c2c681491c663364682814b1be2327c56a8fd712ee09c43908b7f0ac21ec459e4fd78d6e159a363c58d029238cc3138cd900c23f5c363811902963e7c80b80370916284c5f789bd1bee07241698885156e0e7442d900b83320acc65ac9b312dd1b1e22a858d02923f5c71986270716336403084891a9a28445098e2117de26f46fb81c90d8e037c06b8f9f2002))) (q (ReplayFast.packedGroup 6 0x32cc51486ef01fa15f42bf851f09b6137c2ae867f0d6e08ac6c08227017243c451e85331b971f146aec8a1119524e63038cf10292017403f8509121e16245bf87dd189a04cc39b874712a625444aa8b5b19662f945f787891aee24e437780fd0afa147c2ae867f0d6e13e43198abd044e3fb480149398c0e25543c48d770a0e37dc4de8bef12a62f6c23784a707760b54442828110be40e43e2893899e3052402e807f0a1203fc3fe813112a225546408c1b196626f43c48de31a3633c451486ef08c637242be857f04b620ac6ae84df0cc602e4176853321ea28f416a896d06c60f3c0cb4cf180ba052403f80ff026225543c48509121e16243038507095633c45e3863116fe1ec427c855c99e30174284890f0b123412514c90f0b12346439286f309f124e6303850509b6137c49c87210be61bc459185ab07b633c42d681c9203a351a49cc67f1b750cde38e91370de605b40fc8aa703c21d8c0cd84f683f3023c6798e0d194101762848589089e2e9c3bd805d12063e440fbc7af0f623b3a02ec44f0f3244d43c28ba7173e14240a4805d227a28a202ec509226a1e145d38b9f0292357c5098df7227e113c3cc913d103226f45078be5190228447108b5b18561dbc2c4893900c201ec03280711b963fdc7888d0f00ba131489b845704ba096c0c081e703c205ac2018391074e0e9419b82e7061209fc85781f903ee43dc4f385e3216901762b3855d0a3a38343dc805d00b20ce2788cd5f141e2f9464087991f7212ac2628f11226e1bbc22b825b03da404a7dcc5671f723e8c071802913193fde038806500f6018407680fd01e63fdc4958283058e1c7439686f30de21fdc42d85ab14e613645534dcb8cfe1adc27c822b02a207840c08dcb033d44fe3038b430ca643da89ecd5f142637dc4de8a0f183628445ed845501fe1ff46f183290656346c17582a121ea0b5403d80711ba62df441790f3172629e443f85af22772174314513980c204a289bcec10e3940ee81d82b0a26b14242c48149121e3e4451487dd1a662e9c5cf9133a2262cda892c6450e49444e0308b2b00f61c9435b84f90d5e33542ff8f8f8bf63ddc264851c966f118c37780ff025225444aa8c8118362f944de8dc91bc60cac68d832911f217bc02382eb21ea0b541e883db166d34ce66a86f30de213e45a1872495df357c50a8a1718662fec46790e70dae1be681985150df1233e820813300ca01c449546f9a1ce1b442d145158c2e1c22284caef222628a437c88fd120a44a40a48aef0b0a444c51486f9120a2e7c3c288190ede113c47e86dd1882233c26284c90a22142428a91331f1e158c2d585390f72176c0079125088a368450a8a1718662fec38287070c2e34cc83d812e9a6700dc3428d33025e298c03880f316f944ce36e8fb9001e44bc83d9131986204ba83dc0ed01fa066c02f81e103ce0aec0b584029a6704cc6998955088a115c4de811d20f53ee600682ff017e0ce419d83ad057d233e62088cf19e63ee42b34c418cfe31043824fb9a25e1b047068fb90aba03b429a87b90c7e0ce402e851ca25f038c2458d870022285450b806518662fec09787050e0e03cc34886850c162da2467c2ff0a721eec467855ca2531b746d68a9718560f6424551258676015c19b46f995de1be45d3512387aa2c9a888cb6f21b1431e1ea8fd780f6361a37ccaef222628a40a489150dba2e7c40c8fd70c4a36b403d83db152e3c9c37c89c308de03b483dc2d3053a356a7ebc14915de444c2c28a29122a20648918b9f0ef61dbc22786dd218e44a433f8fb9098a132428885090a2a1e3414c912d1fae44442b186f70a6a14e42d59125001d3f5e51481491c1a04bc4a88c8120f644ac7eb805500ae079c19b82fd16e944b621b83f102d60e3a895c445092609740c081e69f73157428f853919e63ee4097512982922bbc2c291131452245422788192246431c893c6dd1e2944960d181e707561812888c46f22222dd41f282fd1f160cdc08e82bea18f03b407e90c708de0bf46ad8b752222127c70682bb18b1448e5cf86dd0d2e439438280f901e6431c5468a97151e0b9c5ad8e211aa637dc11583091e0604cc009827f05962e640df859f21ed448645188f0a23f34e443f4ccb87762212273c4e710ba332c7df511d8f3e14ca88dc9c3152d44666198128a22f054c1118dd70395444e889814901fe1b745778ba7089e1dec2c28e6f120a3e443d787b11baa445633f8f14a2270524577910b974e2e7c2c2910aa223444429a85390c7e33cc0f381e9033e3df2888c5610ac6144428a86bd221f067c0f3510d85d60c9a535d0f912a22a2c0968a6b0dfd442e07f812f22131b7407f90e50ffa25444aa8c33183632cc6fb8a911bc6346c2bf857d0e0e1c1487385df0a3e195c30b867f198236dc2b183d110fe383401b8d42a20f118c47c5105924a28dc67a885f11e929ae03080710c0e185c28e84ab220a20bc3eb828314d544164ec8e031a7543e660d90f8a20724fc18482c7064544064cf8b1ca1ff34ec58f893f1aa6276487ec071025133864198ce0a1f727944ae8164a1f32f9419488f705ce227c3dd50f7889e1e645d388851bb62d5287ac28104fe33b2879c82f0fae2332652c697061e0c4c11588cd05da0ddc39f85c1194943c64f8815d153543be19590ed93be2672875c239047a) (q (ReplayFast.packedGroup 6 0x3ab447d80ff1dc225446408c1b1966038c31180ab1b561b04706843b2116236c46f80ff0ffa1b742bf84d9219204842318dc91c7a0caa864c84908763a1486484a311662ca26d5c8fb01c6188c02e834f01fe3b846198a9112aa2fbc4a88cb3183601ec7518daaa21301ec7934dab81fe1ff436e8de31a3615fc3808cc109b63ea2071cead01c61b048a0843b11be20b447d805d069e03fc6d550c99d0639ec10488ba9b573b844aa8df7174e0f6c312888691f73ab402e834f228223ec6d54f69878a3da247dc0ff00fe04b44aa8df712a22f9460d8c810ffa1b7463f8d1b09ba136c26f90c90d8210ec46d88df113e20b488483ff1092128c74284451b92248447d51098c42221c47b83bb088a128a864c6dd01fe01fc09689511966306c6408fa31e42456478d83ff219218dc0cf8e8f014e079a864c3ff19b631b484484391092237a844ce8506d606741394dab9d5a038c36091410876237c706808f01fe1ff436e908902422dcc23189511902306c6598dc9065615fc0c0829d1b554226047858503364584227877b0a2221bc0f04f218dbe03fc3fe84631cfa395468d857f1b920ca40f881ed0bda01241768f2081c7017407f812f18662a444a88cb31836254c7108585069e1ff436e8de30afa346c5d3851f0e0e1c1430586170cfe1a145328a630aba27b451f84c904fe038c18980af22393ab602e834f22123ab403f90c89d5b01741a7910900fe450407f812d12a625446198b5b1c42306c6598a91211245a470680370dbe01fc07f812d12a2306c64087fd1d5a118c73e8d1b1a5a182430a8dc90cc635128b4c6df0d2e36047f6822b0e02182430a85a314c6259c51f8de922ba0c4c3eb8924a11301fc07f812d12a22f946598c1b21120ffc8b58fa3033645a42228e850ffa1b746f1836d1a3615fc47c89e709ba136c63e516b81fe4394706508980fe03fc0968c33152225546fb878912a2306c310850509b642228b4c4a3047208cc5d58d291b35422607f9088a2cf3a1425150f7a1ee45966fc86fe8a2318fc29a8510a21344245d351639d5e015413c516187fe066c0478e50a2bf20bc3eb9012a2bb1fec151857d064e02ec29945118a2218fc355855ca2b7078461281aca213017407f812f0b0a44241a750e58dba43928acc0bf023d455e6fb8884a2ab38847f6515393660aca8a5d14b04e618fc671820b22a305ac122514f833613bc8a5512f87ae44bc2458d87015e285c032807117f624ac382914d8e0e182c7d4514b83c209cc8a4c16b19c530f661e8d5ea28f183c55951459062186c443421f843e0e0c1b388bb11ad450e6718d9aa283209402e513d80fe3612882c4dd220944d636786e30e3a181c80a510590b629ba58ec4db10ba15fc47c8a59163924be039892e9b1336244f651038ff22de285aca65160222ba857cddd142e2fec5088b5b0dba08ac38181510c0e18946d890b48f3b1b743fe88f711f2217c6d1879d10ba00dc08290af0d221a1414390e186120c6416750af845605440868105215e1c0c3038625216b066c0f050af844e07ac01b86cf0dae1b4413a90e10335404e1418742a00709cc2f9827a9fef01cc5be4fed85da1f141874df18fe637c27b9cf7310f93ee643e8f919b1e23d2788c8310b853b161418312975b2a3454b8b5b19ce2eb41154e798d9e09da6c4c2eb16dd35f64eb91029a4f1ad446f4cf181e633b2623c20b04852fd645087a111952d5e3b282be92731914262913691d3147c2c046778d6e2c8c33b820b023604740078e0d1ef113362d384cd0aba159c29fc0c50a7d19de35b87111646082c13a81d10336383412145399d8a2c8a284cd0318b233fa0fbc5891e2228a20a4ce2113b5017628485890cee01743ff8149185e07da1d5c885110e23a4418882f220901760fb8509121219dc0a4805d0b12206463187710efa24e4030807d185e0eac6ec85388c0b311c09745398a72181489b84d5164600b45ab46058c7a175438e81e103d20b6468345398aba14d429c87b916461c74302812f18662854243848b088a349c678460581da436c19d83f504de079a1d5c4f90e2e1c346ec83aa89eb2fd464443ab833e079c1d583f50c0a338c82884f4927319dc40c805d029207dc6be89389a83189c6c4848a99e3414400749398a12162463189090292361c0998d85077635044a98955088a115c5ad878920a224e4678833b0236003c69384ab099e141c30391369a4f15742b3853500522c8c6934cf185fe1ee40078cf10ac537c617687c511421eb249cc67f0d6e13e438b822b033e0544691467780ba052403f89390cee0524284858903ee2dfc3bc8d7d189919de33b805c9273017428489090cef052484881f780ba14242c4890f127237c45bf8e790cee1624631877d03ed39e635a8589178e1ebc3d88af319e300b42ae46778a1216245bf875f0d6a1e4c73c8676927301740a48509121e162449c8b9b18c61e645bf87ff0fba1ec407f812f12a625444aa8b5b17b6320460d8cb30f123e446788a289f2303fc37784630afa15fc1958dc904b6198c05c84dd09be0e7429982b1125a290a678c60719fe340c62c8cf100fa3c4659186a31d8933c62838d770956157433f90f304562de42df801b1446130a49cc05d02921424487858900fe33c45bf87dd189a04cc3bc874712a6254449c8b5b17b6) (ReplayFast.packedGroup 6 0x17426a83530dba19fc8b64a5182160a8419544b38ac612cc2b34957826e44fc62f428780ba13541a983510b1a023c143877891d30a0c16742878dba45b433f85630ace147c25582868ef32e9c25fc05d09aa0d4c1a883d711d2017426a83510b1a0d4c8a0808f097d14de0a385670992317a25fc4bf15ee115436e8da1141e2f946bc889f0a6e2cfc35dc47f1b9a236a29bc6dd08aa36845078be51af2306c5088b5b097e0f5c3fe867f0d8231b429b86070c4a02846d8819f028e07840768c5f02a22ddc19583290022089415087a905d62a6c332902c897f0f5c22a87fd0dba120c5088a0f14262f944de8df71af223e445188a11bb623e442e88870c2e298c69d8a210fae0a0c3a182d5002e12fa26ac4d512ae442a26ac05d069e442c03f80ff0ffa1b74047813112a232cc2be851f09aa209c2b144d58ffa03fc36e805d069e442c03f813112a232cc2be851f18662a4460d8c811e362944047867f0d8231b435d87010c0e188c1ff8f21033e3a3c413877909aa158278dd10b12ae442c07f86dd00ba0d3c03f8f1aa217161407f87fd0dba023c88a85630a3e15f44ad8a5a94a329444ab910a94a30174413805d01fe442c1a7807f0ffa1b740478a50a2eb05ac21b824894a304c466389510cfe32cc52850f7919e439a5aac44f0f3243dc37f88a3152e2a2c547893f17ca37dc68d88f116aa2e4c42d8ce0a2e713642bf4ff388fe3fcc46f517180ce03dc0984ad381162b4a23ac42508e923066928e8e850f1ff436e8ddd22da2844507868f0d0637c46598be50afa15dc6bc81050216136c26e88bf118228dc1438742a2df05a462f516d8e0a45ae54b8c2b1bb945260c081e0a27f05a40f0512f914607c43334bffa292430229bc67f17fd12ce29b8bcb028e317c2678031096616aa29bcf8d0a6e3df286acc5f033609d2857c8a5114627ba701c7fd1bc6380c7054fdd88be0a7c63b4e0b88b63f7268ac2d505a60a8487a49a189b61844282481d83de116412d455b9c6a237a2abcd811119023e02e808f0b1245042ad835306960d4422a87fd1a2a155c35a8af30e4238441eb86cf0906283c5098be51bee44bc47b45579a2a01742ad834b0ffa0d4c22a80df06a220740478589228223ec5e3837d0dde32240868a0f21f2155c7da48fb8ffa11541eb911d090626843908a11141e284c33f8b5b1c422f6c5f28df721e63fb48a28e170dc623ea68ac05d0ab60d2c3fe80df06a20d4c047858922822e9c66a911d1ba9156e04785892282156c7058d14a0e3137463f4e0b9bb20df268ac05d0692156c5d38b9b00fe03fc09689511836378c4a98b5b011e16248a0837d1c161bbc231867f0d6e13e43518631157608ac68a85ff02a20ffc691455b811e16248a0855b0d6a37548578e0b80ba023c2c49141069e0d2403f87fd01fe382a2adc55b215e156c02e83490ffa41c22adcb9f21aa1e146af808f228233542c48a13142a37dc619913f0e4a13e42ad86f30bf603f489c851ca1ab01741a487fd21a945a642d885f0565458645088c695e71ad47da87250e42157431d802d0ce62bca8a7c07316dd44ce41788c6a25f221c44f882d08fd375635a87210e4a2d0c339867108fe37543a5855ca23b11541eb8483142238847f68a0f17ca2d6c36788f91b5e217c6d187d711f5382e09687210e4a255436786070f1234b4283851f1c15435604791410b1201741a78349217b44cc69950af80ba42446178344a0e301741a7834900fe03fc096895312a225547108c1b137a37dc7f68de31a3641c463f84dd1e0e1f5c4928cf520f709fc1e882d4a0e301741a7808f0b12450436786ef0dc61ba44d081f71b6e0f6c44348fb9a7623dc47c8daf0d3a229442f872d0456057c66040e381ee03c45be408fa28201740478353069604f47cf80e311f62e9c6ee86dd141e285c5f28bfb1af2227c38387050c0e188c33f8db10336079c449847e9f770a8c7cb48fb81c60174047835301be3e7c09e8351026a0d2c34b8ba711f61c145468a9716b630ac1138d7b090e122c0f58d9d07aa066a47dc6cf0dbe23ec3848a8d152e2d6c6158227090e07ac222827891f7181c311819b04ea09ec0f384251a491e760d3805e81c70174071808f06a6037c1a883d71f3e04f409a834b0f3a23a631084d08f3b01741a5835308aa20741a883d70916285c5fd8a13137a283c5f28cb3142238845ad8037089e1b7480487fd1af242bc3ce88f90cb21a4487c8d4311d1038e02e808f06a6037c1a883d7091628445ed869721e60d2c50b8bfb141e2f9422a86dd0e06185c3fe8d3a811f023c02e80e306920d145d3807f178e1e6436e8e090c12185486a451191be37dc71a408f91f60174071834506920f5c7068fbb2046113c89485112262023c07680fd229e41ea7ddd0710b093ab603f86211c1123ee47d805d01c60d241a286dd174e01fc89e81331f76361c70484510896254c619860916b62a447d490bc91f701740718349068a1b748974355919221fc42d8a3681c7017407188fb1d5a38341aa8b9b01fe04bc6198a91142a188481887070d9e121c245844507760f64046819b04ee08b45d5508d8c8216aa845c19b17553ab647d80e31d5a2e6c310908c9d5b038c1aa805c9c7b227c46d48fb80ba23ec0714dab84ba060c74e48fb86aa2e7a090c6070e05038e8a0805d069e))))) (q (q (q (ReplayFast.packedGroup 6 0x188433f86dd0dfe2a3c6fb8a9114ae2a5c6a98a8d170a150433586c90fb615442a784af095a148c2908d391996079407e812b1ade019c3fb8ef083cb11bc0f28d3f093d2ffe285867f17fe11546028f1c98af01fc2834bff920a142c310805d0cfe1f6c36e80ff0ffa1bfc5468a9715222e146a98a570aa204b427d857e922b1b4c36c8a648cd71714325450b8cfe315c33589150a1619fc36e87051b3e2a3454b806116b630ac6a9812f208203b407e80f91be21ab435f863f0b56067c0f0823117fd37c6826822b00262df266ac19f227d2d5603880651422285450b8b5b18662fec113812f0e0a1c2405886d30db229ae30b8b688cd719fc62b805d120a1b24285834910322e7c3b7844f1e4a11bc33581e51a7e37c424f811d16ea0f9417e8edc8cd718fc334866f1d5e34fc0eb849e8a1b046c7bf450b8cfe142c22a86dd0e0a2a5c6158da1173d142e02e867f120a150436486dd01fe1ff47e5882510322e7c2278cd51c06142c0f28d3f0a1a124c6f88df91dea0902286c49f088a3a140b5824103d2078c28680c514d5142e02e8b9f089e1b2433f86070c7e142c5aa866b0cde0eec5358d3f21053f2e3fe80ff0dba118c3828a9715222a2c6738a5717ca372412d8e550afe382c47c85ed00921484292885b123537e605f9159001203926f8c2790cd2430269fcc59047a2f4266ac67f18af2e7c5f1c07b21bd26fe4df8af0907301c414090a702591f5e37f8df91725171e2e389ec8f8b3da468a45c7944613022c4cc59093d07de1e2829f10be252a0f2c235046e08c4104909716ea098c691408f929a26fc7b4405d83ca16240fb8909011e079435b805d0b8e0d4c2c481f712120df427c85db0d6a0d2c22983510f8a32243fe810d0dde28445078f0f1902306c5f2825b14a2346c19588f903e207b415188691f2e2b7452f80070fae12d441c90128c630f5416a45c78b8e07940fb89090b12023e0478fb50ac5171e0f286b700ba18c435a834903ee0d1427c85db0cfe2f8c1ea848b142228545ad8bdb18663d24113822b1dc202c40ab815501f2171a5f1c05d0c620d240f2858903ee242427c8dd9145118c60f286b70c621ff407f81f70cfe24242c4837d08c61bbc3e2807d18a620ac4a9895116b632046598dc904b615f40c181f103da1eac7a48fbe8c63079435184f90d6a07dc48485890f8a315c31887230bfa17fc5f14c57877610041ff807f1a7d2f8e6918be3071a22723e2c1f7174d171e5be8ba915ae315a0fbccd50f8a07942c481f7011e158c2b3910b0e421c9454f85c71d8123ee367872083ef335402e81f706a21f141a9834b03ca162435a88fb0d6d372e591872299ab01740fb83510f8a0d4c1eb834b03ca1624047890308aa120c5088a131bee451466a85630ace147c2558df122be1ff489a8cc899ab01740fb83510f8a0794481835307ae0d2c22a8483142637dc8a2914714222f6c615867f21e60d543fe8cc90dc6298c6e587fd1bb6249426e82a314e51f1602e81f706a607942c4914119aa0d441eb834b011e158c2b3851f098a1f142298481141e32cc02e81f7069604343fe86ef0af933568a0805d03ee0d4c1a8834b03ca33526a0c1ed044d335635a86b719aa1ff488e47c59d8233520fbc05d1a820d1480881e50b1207dc8a087c5011e44bc1ec807d1a7d35060fb901103ca16248a087c5011e3f2c2558d41225f442c2b14d4180fe0f5c6a0510b8e421c943388b22a1af1fc43d65011a0222e7a866c2b1040632344da50bd9d86408e390901f8c723b02808c1f703ca16248a087c5218e44927e5c1e50b121f140478566987b01540074aaf96de114486b47c583ee017455780fd0f8a0d1422986048f8b2abc07e81e509f2176c0fb86b70d6a19fc6af8a11141e28545ad8bdb17ca30cc8798ee1187a3604113822b00ca01c40f68e0716de233422b86ef0f8a4042557d14103ee079427c858900ba28a41ec848b142a30cc557834501fe3f0e0948ef780fa2e7a557c1f703ca162427c914114520f647eb4a298de63f2a198c277066209d20fbc1f703ca243c2c4808f1452158c2b387250e423f0c77b4a2983ee07944878589011e28a43908aaf1d812cde3458abd8dce44ba0fbc05d03ca0d241a7890f0b121ff480f807f166e01740f286b70d6a0d2407f834f0b12243c80f807f025a254c7108fed12aa37dc3c4867f145207dc30383db157a141c6bb9038a03f1ff485e4f2194a2065a78dc2d305aa0a8c1418b789c6f1f5c71b4e078b820de465b4dcd80362e6259fc15316f91ed636886850e011de6226829f065516360ce8f528b0b349469144c784fe0dc416a44bf833609da143cc5f0142051a0f2c05d104e0174143834b069212fc36e8345098e01fc35d85852282023c2b1856709562f1c2c685350f6a181c311847f108e3eb444985ab004e00c461f819f03c91aee33f8d9e8b0b01741438345098e408c1a444c7974e12fc047858515ee017414386dd06920d148a083d71882158c2b384c7089e1ed435d44bf80ba0a1c1a58349068a12fc03f86dd1c0e18248668d9e8b1b1c1c6688c4a89ab082469244bf974e01741438349068a2bbc1a54287850e12fc02e84d506a216341a99141011e2cfc3bc8dcd0c46407a6e6c5630a3e159c3fe86dd1bba283c6598be50afa35e4076889f028e11fc0498fac967f) (q (ReplayFast.packedGroup 6 0xc141a3817908de241c25183bb0682349c36786f31d821fac64a8bb1159e2b0c6a989c317ca2ccc5ba863d081617e403081e11177175c46f45f9825a0b54169804301e643d41cd885f11f1026e2328305068e05e4237890709460eec1a08d27002217e476087eb192a16b45678ac3158e354c4e18be51bee2ccc5ba81710c7a102c0f08061013604b416a82d3228e010c079828321ea0a9c1cd885f161223ca2fcc465060a0d1c2378b5704f511961828347117605e4237890709460d0469383a908ca002400585f9141610140d583670b52086c5ab82789417067c0eb8a0997621c7a2fcc00907520eec48386f31d822ec40d58171192a2dd41f881d703a62b3c563840b0e4a354c4e18df70bf201fc2cc812d05aa0b4c267804301e643d42ec885f105a21fa2fcc00b0b06132c07385d9006a213414b4465860a0d1c0bc846f120e128c1dd83411a4e17e436782650fd632545678ac31aa6270c5f28b3316ea066c205800f05f610bc44f88f111ee217c2328a091416279c4d8827f05aa0b3c03291688bf305e4237890709460ea445d83050682349c1a38f77001a046c204827916ea033403d81ab0bf21c7c35a87d3026636446e0833f159a333a7bbc3a9001e04740cd81a704f210145d883670702086c76ec67b11b122ee0bc846f120e128c693830506821ae476e88bb0752323e202838111bd22ee0bc86b908de0c141a083471a4e241c2518edd1eee081c104807b077622ec0078037023a09ec7608c950b5a2b3c5638d53138637dc0968c8f05a603cc13f8281212522ee0bc86b908de0c141a083471a4e241c2518edd117609247bb820b041201ec1dd801101c23dfc7608c950b5a2b3c5638d53138637dc0968c8f05a6010c079827f21270a0c5b789b515b245a4421887e9eff1c7c3908599168522ee7bb820b04121ae446d88bb0e6221bc46f4f778d7239ec46f4edd88de2dd4717c209048a1afe0b481cf0b7714346cd4179860a0d041a38d270b7611bc0bc84a316ea38bc10486bf048a073c76e46bf84121afc35685ab033e3b765ab8d9a9c5f0c141a083471c5e349a0bcc305068e0d0469381791c5f32543f586dd159e3b74566476790be0f14442433183d22fec71742bb932a2b3a10fcb570fd6400c72281f980c2079a0bcc305093a0d1c1a08d270b7611bc0bc86bf0d5a2c942d58817033e2b3c6a981f90462348c5d585f300c2424c13d41f9833e0cc46cd85f3023a046c747800e82f311bc15d81f902f20914014816d02d6039408d80c304f2366c2ff85ab211219cc21741798412081c105822d01ca00840158bab033e06742d5817906d507e615d846f01b23834070811d033609ec6cd8675041208b45d581e303f2014c2f9864b0b921d9c7bd836b071e0a64398821e8ecf214c3b387330ed20cfa15dc46f048e08241058f75049245d408e819b02da0dac13d85ab057617f47bd45bb87b6189403d8f0317fe437c7bb8f7f12aa17a432a839d008e351c5f785bb0395447636e8f769b230a745ff4a9980f63c0c6198dc115222b346c887df212e429c5bc89151531429e3f28e44a12f1f3440b4d918d2218643844a999e0630cc548807b1c121c14306861915311dae1da876b0bfa21ca693d09708de24048608305068e0d04853911d07762ca4449842d0fd601fc78189551b8226f456682d31b2220443e98d268fbf1f7c3e088109a57072468f839d008e34aa6c8cf0318662a444aa878917de01fc3118d910392141c70486550b6e0e7402385e91a8d447623790c39202128a860c3ff0945429e237890111aa224c2515097920211bc46e84a3165241e644988b311a941362fe860304f5404642288d49fbf0da41b3800d02360bec8618e490669253e54d894e9e4b0f6c7bf417990a205e41c74f138dba341e3f58fa0860b0afc2378e03093e12941dd8901060a341c7898f2504f606041d48f7f16ea066c2148fcb866a39247c54f7f80f6189409981c917de2552792cf131a0e0c1423784a51202127c15f8e030cea0994367846f1eee2dd41f28429066a3e2c7248ead0012014c31f8f250b4a09ca789cd07060a11bc25289011c060afc13c86cf1e2641e47bbc07b0c4a3822789c46f1a0e09e46cd85ff093e0ea415f8305094a24047018367080a073c3678c950fd61bd45678acd1d4e3b766a98bfb119e453458a4d07857e2d5e0768b8e860b11bc2528901093e0afc70183fb0c4a0c143dbc0ed0dba3c4a182c46f094a2404701849f07f60f8c18287b704f234243678d070fba3e823dbcb6508de1eda182cb6508de2d5a15fc46f093e0afc1824b578f6e366a182c3e307f62d9408c846f060a1ede21482d906690c1608c8d0906790afe15f846f02320cf215fc2bf08de127c08c83a7060a2d5a3b4c0cd1fbd0c161d3800d00b6014c6cd827b028a10a433a830506d6086c3db8edc857f11bc2528901093e046470183351f160e9c3b482bf0012003402d80531b3609ec0a286751f6209cc80187af0b4a3c941b5821b1dbb0e0476e4f2586ce08242028f769deb1f7436e8fa097ff0f6c03d8bff05a5323e1dd8c8f16e93b7611a88d69c07241c2524bff93823704099450b88ae36820f2c50b0c42017433f890503ca01f478e8a8d152e2a445c28d5319ba35dc3ed812b01f23bc20f2c50b00ba24145ff834903c937c633486f483cb) (ReplayFast.packedGroup 6 0x2d8c1e483bd00da01e40408061077645348bd8b5b151a1c14384865f0c0e182430a8cb903ce07a4531816f033633dc5be517b80f201b41de83c9229a0b2c0408061077645ea8bfc7eb162945ee676822b0612054419889d4a29b388c113899116b6303c5088a8d102a121c47787049c470184040807900da01fc16582c9077a0f5c1e48b631c460eec8a6917aa2fb2d6c5c2822b0a9612b40b2517b8dba1c145468b5b1c42089c67683089ff31b747fc51799756079c2e586370b5532e630386090c2a079c532819d197227b2711c3bb229a422489a85ab0ca6082c897917b1c461ab422a917ca21b24fc8864e238776082c8bd805d22f21f6c6c48e23061545f602e87db1b120c2c4e689d518362fec19283230aea1bfa8bcc20b22da1b3c37f8a97127e11548bc517b8696046445e8def03360a4c8a151798ffa3624192514d80ba19fc34a8693211244d447e85ab041645b4339914d22ef119446d514d8cfe090c1238169175e317c0ce81451b360d2c22287fd1b124534192516da1aa090c1238169175e317c0ce8274a1ab37bc06d90d49b130ba46c4514d93b638841844845908a11fa5b1c3bb00c2020403c806d077a0f241eb8b63211244d42d58653225e405a813d027159944be304912ea283115c60286cca27f2cec06f513582da19040f4512f8c0e18540f381e90b4605ac0b4892b198202bc205911d801e06841b54ced882602dc67650e188a6043412d50d39196424e4e98b0ca11318dc0f381e91f5f068c0d28e5c9eff25c453281970daa09625f6c6db0c121c025b1cd971efe3ebc5b18bed089227b41128b5b151a42225f6cd9717d9422638487050bba1b545324b639b2e18545b14faf9efe365c7d7907f951a2d6c1134faf8e121c142ee86150daa32da7bfc6910d0a3dfc65b81650db618244ae870713ca2a5c2248c2c9eff1a143488d971efe11244f68a650db618243838ef515193dfe6cb8f77890e3c4e5088ef596b608825f6c22516b62fb23aac75509fd39760b581691a0f0dac007840b015e33b25ecc67f164a2f6232ac6550b6e168a5abc6e116da182c38287b78d02168a326cdf503c511965d78233047210ec232864d0f6e30946918061187e06723dbcbaf046608e421d84650c9a10f43db8dd903392cce0778b7c8f6f2eac0308d290f6e30fc593ce1504e91ede6948061026630cc50a87b700c2181c79347b79b363774671464d87760ea41d2864d01da44c2326cdd91b3511965d78391087608e4119843501aa036c6f780df179606840f08bab077634941d383e9074a119432685bb102a193e5938ace8b772e5c2dd834b16be3c7c19a464d8c0e00dc3278d9d1b36120c5088a0f1426388460d89bd1bee1934080888721c22dc414090f505d20c9418787c71ba5193e0768c5f0c9b114c30384831422283c5098a171c42306c4de8bfb06520cac17482eb0546368c3ec89d90c9a2db4322464d80f23452232c7dd08ca1ff42ddcb970696356a232c7dd0fde1f4c5cb833f16760cce17382bd958a3884187421f9b8a205a04dc46f013610cc7a9843908761194199890111a2126424d821f023216ec0ce8d9b04f619d410d800b019a030406783351f16052c0a282bd0142422440185970b4a1cc472e45bb823216ec1d9827b0d9e341a2ddcef51ab5087e789846f033a087a199c09b08763d4c219846f066619345ba819d03ce3a3c6918ead00c20544099895316b608840f585ba8c9b119404d843b0c9a0d0454c83468c9b119404d8f530c9a2d5c88e8d128c9b11bc08c8ead074e0ea46ad83351b361ecc3b4433388ca026c7a98b330b52169c19983471d0e193c68943338136119459985a70b5210ec21c84330f6e19345ba8eeb06664222326c64f0c9a2a643c547b788ca026c21d8b330c0e3d4c7bf87b71eed3dfe2d48465013610ec21c8f53086631e41d38a991dd60cbc8444f7788de356c1a08f7f0cea3ddc13d4f7f9b363dde54c819c9667119404d843b1ea62ccc1d4819d1d5a2a645ab40d185ce030c068830f0fa61592756c46f068e129a599c09b08763d4c219846f1efe026c21d843308de2ccc13d82770236086a599c09b1ea62d5c23286070d9e2ccc03d8e08966717cc2d586cf0c7e3ab43204465813610ec7a98433120e119476086f10fd63ddc83f8b3316463ebc31c507f88de3dfe08c83471b36129c10d83a7019a0cd2599c4650de62ec448387251eee1fac76085ad0de21b3c04d8f5316ae0e4421d843308de3dfc5998e4716e92cce64a8ac317ca2b3c6a98ac51c422d6c3f584a71666079c691806102a204b407680f901e6366c0f5821b0452049c2c187d30d120c3c189828321ea10347f74f7f813610ec23286f31762241c3928f770fd61bc47608f5316ae10cc2378b291a26394c423889d0ec23dfc4088acf1aa62ccc09681e701da1464093907e9eff1f4c7f985830e621e427bbc09b1ea6241c5ab846f0752067425383471b232e34781446581363d4c4838b57087611bc2328181075206a40ce84a717620d1c38f807b0c0e3c0c4aa8dc117de26f43c48acd038607240ab83db0c8618ec28286530fbe349e4d08a65199f26d4869446581363d4c4838b57087610cc237827b04ee046c10d86a508ca1c7a5abc3411a05119608c80ed165605e65c6812c813711bc232809b02f2143413d417988ca))) (q (ReplayFast.packedGroup 6 0x118c567893f0649418e03f80611bbe053402a81ad1bde0da41b283af20c5320e03f8061190604641a3814c8e9702040e88b230c8e18cc03f80610e963ab4885859506a6129c135814ca21701e40368d8901023854591807f22161c843528c950fa23b3a885cd890b161fbc3e988111d9f2b14710830a8e9701fc04080610e963b3a7e0cd89021a1fbc1934f77868e3a1a7b5c7d11c493b3e2ca8353094e05341d7805521391d2e040807f10f632545628e211eee13e4390910b0ce60c4c3e8847f0aba1d2c7674cf78d322da243dc87b1f32325243dcf770b150526040807f0eaa0b2c03083bb03d221ec0b78171029232641a3835319d232f42c54ce98e4a3dac3914c998952129c20d83af06d50526040807f0eaa01841dd81e910f600a40b8816f02d2060416482cb00da01e44878907121a0f141e88c990292365c0a280ed0dde32546748ace9933067c0ce8e851d8216ac1b58217081609e44f680ed02321fac5b78c95221a2b3a43dc08100fe1d5403083bb03d20b2c036807910f6067c0cd8c5f001e32640b983851d8216ac10a827908de3f044878907092a1fb40a6858b1f8e1f6c67b4fc189521c7c1a9917b09f132660cd800f033a067c1dd8e8506d6084c13c8ec10bae32644868e5d913a341e3b0887299330f141e88d0690f7020403f875500c20eec0f482c90596326443d836d07a2243472e87250e4617447b5c5ff1ed5397648685950b16397422283af0fd60dac233810d0656306c3e98ac3102139762538347197b1fbc3e98cf710213266040807f0eaa01841dd81e905920b2c1c88393078a243465e836b193210cc20d84a7068e0d4c3e8810d0fde326a64cc4a9068e0d4c72e817f19321c9439186a70bfe1bea64cc7ed0b1604343e98c991a3539762d285a70ba2460a65ec90d02d605cc1c2838d197a12a48c683471afb1f44641ccf7192121ee040807f0eaa01841dd81e905920b2c036807910f60d9c1b2816b02e60e141c68d7d0b56176c0d185ff001e02bc5b78a0507be320c48789071cba1c742c587d10fd63ebe34f89309cbb01e4036807f120e243c0a480610e323ebc05f8dde99071c8c25485951906162a6bec18100fe01b403c80610b5206b402a8e5d0d4a1a8c3348faf0e4612a42518595068e11143e78c91021a36246be8ace9f5f243c0a48d8c9cbb39747b9890f121a05240a6858b0dde325434f87cf158a2b0c5c290891a1505261a38d890fda118c3e8814906153dce25484a31e2711f41a34e5d920e1c7c33988d890f7020403f875500c20eec0f4818100da01e4789816d1f5e16ac353911d10f610ec48382470e4a0504745487b8102018403c806d00fe0b2c3aa81811e260eec0f4816d1f5e16ac88e86a70ca63f0472e81a11bde003c8c080af0f9e2dbc4958817140a27b45628ac3158e0f7c452845d17b62f946fb88c7119621ec43b88311ee61bb42d14e5d98b239741b5824700b6015420580df13da1f3c5b78817158a388418682e705d60d1c23383349f8301fc2ca8353121e377c11d87249e270eec0f4817f0b4a169c2d685d11e263f042ca890f0e493f068c88fc08293052419251918b161bbc37d87eb0d3e1f3c38f8815121a2b145618bdb17ca422485788c510ee23c2844c60f09b621744fa4f13920e460a641c347021a36243f787d3062605241934755859601b403c808100c20eec1de83d707921d5432381e703d205448448c8302e205cc7898d06a3071bec38f4f139b2e3c4c6444d07833a066c6834219801e08640cd4c838102018432381e902a201fc0f3806d00f232f46418365071a05bc8c1918ca31f067c2d5518d8c8e23fc44e87610c0621ca8c1ccbd0c8e460c2c5914d19121f441388312a30732f434f87cf102e2b145ad8bdb2306232c0cd800f015e2dbc45289ec997b191c02e85951212461470987230cd21b2a641c08100c2191c0f4817f0052054403f81e700da01e4641918d197a1a7c3e7918305770aec40b4cbd9b2e060432388ff231e2dbc4f6840b08920dac0d28bb10e3e121c3678cbca31f06042928103231e1b3c12b899d14ae1fac2be518f91fe060438f867f0446262c640845704a946363238ec1033e06741b5840b13da2dbc292918b141323fc504518b8d3e1f3c8c4c8170a9e461e5268acca307365c1124e138c8e23fc7468e130e45320e0c086470b16051c076913f229a365c641514da26e067c27c513f88ae115408c5089810201fc1dd875500c20f5c323807900da0ef41e49089226a16ac3539185059644fc8c1511d841e084488e513f81be453489f51858b2a242439251838c8e45ec8c0c6a70b161c743388562a2f71f4c711514d958a38847bb512f913a1d1442b4f778fa60c4a711cb3b19ef4164562475587760184040807900da0ef41e4875507ae422489a85ab0ca644bc7118ced9bce2d8e5488adf981e32523aace2307920ef4165806d00f202045b186950d221a143aa8ade997318247384adf95be32e44f6892914ca0594304822113222d6c6078a11151a205424388ef0e0d32e6177840d17323dda56fc3091972274471082210f122b1465b8165102a205c84b860912ba258c3cd8adf1442130c27f47558d0a1a4434a8ced06122744710878914222b142438815102e425c207879b13da33d45118a65124a130c3048754997326444e9830896c7) (q (ReplayFast.packedGroup 6 0x2e8c37f85ab015e2a5c5488653127e295c66e8a510afe136c49acba5189522561a9890b174e017469b88891dae1ff475e8445021a1b7c3118b810e0a24d454b8a911516339c52b8be504b63d842bf857d189e382c26e85250a422502444ced70ffa1bdc0868ebd0dbe10ec7b28e8b16ce0eec1fe8b2907fe0204213862311aa1c0444a8889152e2a446cc8a57039215fc0c08b069a6f19fc34986951ec934760c389f4923b3374127c06b19c909365cd835312162e9c31186df00ba1a543808a91152e09340408fc109623e52126c24f0dbe0d4c4858ba70d2a093438086070c460ffc7f284a900a205441c2822b193226440f38d1d00c20a04258891c80a30ffc2548d2303d2014464c83af035a0e1c771424d8dbe0d4c4858ba70d2a2a345488b5b170a295c66e824d07fe089c1158e9d096205742a887db0fb23ddc3fe810d1a6d3a760a881f103da12a434a8b7d12c60db40af8c9914c62eac26d80611d1b1824282496383da2df44b18d9702ca0e44746424d952e339c6cc8a8d16b61b7c34a80810c463a8c7f581c91d3a0934113424f8dbe0d4c4858ba70d2a11147f28623049e1c027f2c3ff094d093e54b8d99151a2d6c34a80810c46072412782269f831b7c1dd8fc1088a129a7e0c6950776292c68e8a8d16b612a4113822b179207b41b8839107862e64746cf530b3a1f6c6854d1d93be292c34a8bed0e02342c31187db0fb23ddc3fe810d13b12f261138fe504551d5607d813089f7150433542cb88ba27b2164c64717923a320a4c2cb0eaa052427d82c900ba241448586930c421b7437f8a8d1c4234726efc7fd1c1633d45be81050a4a15f2164c4fb02921d5416482cb00da01e47e08cbf158a2b3c5618e21127e2f943f68ddf20520f446c48325064e116c67a9085820a2df2814cf3712013f0627d81490eaa0b2c7e046a9972e045c3544f6b868e037c0a288bd172e045c0b48bab213a0ebc24f8f6b08753f063f58815159a2fec7b589012052026a6efc39322f521ee3e68b788d5305bc84e458d8946163413d44fb80fe1d541dd8ddf10f60d1c27d82cb197a3f04222875500fe0eec6ef887b068e13ec3f782c90d5203b46414e2395862052354c7550776377c43d8fc1091a111403f834709f61fbc03c806d059605247118f6b01020b24030814701ba3e7c06b86a90302066c36f810d21de0972354c3bb1756079c2e5817f06ce0db41c688df0cfe31b435486370be6086c1e282750dbe04346cb8f4a9cc30d941d78e609f830b2c27d807f0eaa0eec6ef887b1ed60d1c040806109463d4c65e8fc1028e1d2c0d08f9e9f8303b416584fb00fe1d541dd8ddf10f63dac2518f53068e1fbc40a83910eaa01fc1dd8ddf10f60d1c27d87ef1c46052404082c900da01e40308acf15862b3449f8cb317f60c9c17582ed1b120f44859819d0dba45e42be86531f7d388e03f87550776377c43d834709f60b2416580611c46037c0a380ed0fde20545628acf1c4224fc19584451f82128a711ce2309f538167028dee9dcf109c46d4ddf80fe1d541dd90851bbe0d1c7734ddfa10a0eec03f87550102377c27d81490596460a8c6c3731199388e3e982cb1c45460e2cb80df197e2b147108f37230310ec36084a3048e45d41d7842506d5421603f87550102377c27d814905920b2c03680791ed642147bb511d8d22298a842c3bb197e1fbc5678ac3127e32cc5f29085033a3d4c251844522f64472842c7ef0dbe04348428b14a23b0c941958d89021a0db40ce8cdb06d53f961b88d969bbf13ec0a4808100fe1d54164806d00f201841dd81e70c0e377c1a38fe5223a128a6b4c5511ad213fa88eccbf223a0db42228acf158624fc5f287ed064a36248bdc399189d4476742910d8fda442e7138b6c9fcb01fc1dd806101020b243aa814909f6377c09d81e70c0e2eac24683851fca3d4c1b587d1083e205c8138d9a9fcb01841dd808100fe1d5416484fb1bbe123409d83471fca38845628cbe9fcb0da40408755077601840f386071756172c0a482cb00f21fbc1c2881515862b346598bfb1fca05fc5b6800b1ac53f9621d822f0fa2366c18586df021a0bac2bf8fe50dfd418e34988cc9f8310ec79bc7d10625377e5d584a9094e1d2c1c28445083605141b580ed08d61fb4641c32b192e205227dc149010201fc3aa82c9059601b403c8061077601741a984a9094e111420d84fb1756079c3a585cb070a181c0a28e8506d603b4370846b0ffa3b441958f3713c23a2c5fd8a058d261bfa27dc3bb095201840c08c9906da0e1421c843703d21a5c3ed8607062627444ea8a4d0a9e15446858ef10a4a13ec36b8b6f13ee28141cc886107bd21ee040807f094e12a40308ddf029a1d2c64c83af04d601541c2909c8e972eac0f385cb070a00a40bf82388293020403f875505920b2c03083bb02922eac0f385cb0c8e0f141e88c830e9616541a98ddf095200a479b82388e970204030807f1756079c43d874a9d9f3624185474b810201fc0368079192a1d2c5678347127e36243f68327064a3f0407684451c2a09ea641c07f00da01e4487871b120e1f443a58347190a3624767474b80fe01b403c80611bbe05340148b9718be3f0464b8c94829302043aa82c905960eec0a486330c8e0f141e8874b121e1c6c483807f00da01e43e88c8320c60d1c6428d890fda) (ReplayFast.packedGroup 6 0x24d437f8a8b151e2f946fb8321088a0eac47b88a3114240541d18405120a01741a986df049a1a4c49a86ff15162f941908445075623dc45287a310ba2a4466e8a8d17b6094c4fd847707a62c1a4fdc8f700ba164c54090af13f612b44db81bd1e212a065ed837119862a0469d49fb914a42bc4f384ad1402141c0a483dc87571e8c190844500ba093436f8405120a1a4c1a989350dfe2a345ed8a8b17ca23841d587db1e010eae3d18321088a017412686df04a61014482869306a624d437f8a8f1bee2a2c5c0888703f720bc41888e110ba2f943f88cdf0756376c0fd89fa970320cc44347a387460c84222805d06a61b7c1268405120a1a4c49a86ff151e37dc5458be504a623e447a87a3114a42043968cc11eda0e8c20289050dbe01741a9824d0d2624d437f8a8b17ca0c8422288f5114a094c47c87a3151e37dc840872d19822a345ed87db23190e8e202805d06a61b7c12689050d2624d437f8a8f1bee094c42f8f31104611da190c05d049a1b7c1298405120a1a4c1a989350dfe2a345ed8a0515162f9454b8ce7093e0eec5c08ca7030a217c23083a304ba23e414e80ed06421f746ad4ca786a6017412686df04a610144828693126a1bfc5468bdb096d2a062568f108f8722843e185230fe22a025d6c14d0296022c6f74b8186a6017412686df04a610144828693126a1bfc5468bdb140a127c1dd8a8f1bee2dd4665840b10be221c4198b0799821f544044a0598b225fe1c884b78fb6202223bc6930dfe2a2c5f28a9119ba295c5468b8512c603b425b814f1da6018405087fd112a11da25bc0ed0d2637bc01b81170fb63bc423187fd0a9e1544627857f0a42148c42e84b692c7052c06a8f32926b189449a48099986232c83488cc880b093436f835300ba101440484a5094e10ec62c83bb07ca0e443ed86250e062a345478bdb1bee2adc6dd480980ba0d4c12684050dbe11144b1843b18b20e4423587db0ffa25fc5bf875f10121e644fa8f45126a1bfa4faca8d15162f6c5f289eb119a376c47c497f8b26188408686ff163a3e0a4b1c445049a0d4c25483a510aa258c1b584670ffa0d4c25483bb00ba093420286df13ea0fec312897e93eb0d4c25483bb00ba093420286df1e7625fc49ac6210142164c0a78935029925fe37f87d715162a3c5f28df71a7620c44434963849a0d4c25488550776111402e84050dbe094c1b683f107de18943818a9715222a2c5478d9919ba2f946fb8b9312c61f7462788f710be419a4b1cb9316fe164c04091450a0e072c69d8ebb0fe2329a42ac3a506a621541b383ef070211f46ab87310e662d7c5bf87930b2521561b5842711aa236c2e7874510a9101633f86930c82236c74588df094a109c1c083a516ea10145b246418d261a5421d447794ae337479f8d6684a7093442d84770ea209341a982530c0e18840508593029a053c49a894117ca19045cb8117005200b44c6494180ba1a5465749358c42164c050860700ba37bc06d805900aa1dec4bf4253849a01741298a8b15d224845028353120a332c74549218d2a1c0a129c47717ca094c4828f770c831fe4883425380ba1a4c37f824d151e37dc5f28cb30fee23e4478846108ba228c43e8db709ca27d4129857e88ef093402e862508ee2414349864088ef093423b805d0d261894320c6e10e062a2c5478df717ca216c37086250fee313c478846108ba228c6de84e51a3911de126885b06a6093432086df0c4a1fdc6d68a8b151e2f946fb88f911e2111444f84a111aa0eec23b48898c4a37ec6d64641849a017421d8f5307221a5431286df0e022a345458b5b1b7e3d24113822b03de07c40aa8cc11b2e168c0c184e910c227d2126c35300ba242c5d386df1a6e1904444824d09ba24843118b8120aa1c02490c6df1fca3ddc08687f90afe294c6598b5b151608ac38081510c0e0142126c05d06a634dc4858ba70c821b7c4448921126a1c045488941123a09324a0c05d12421f6432083531a6e242c5d386df111224d43808a9119ba295c54b8ce7151a2e145ad83ff1fca3ddc222810d0ffa096c12e857f1ace08ac024815d1d3924d636f86090c2a188c7f28f77088a04343e387d91e9624940f88a629243190402e83531a6e242c5d389210c0e18243118fe500a2054459c8da504552486444864100ba0d4c69b86df12161c045468a91170a33744908b8107fe3f947bb8445021a2eb2490cba700ba33947784895895e141a3eac7d50f861cb2444c35312162e9c36f805d1a6e1904444862317021c045488cdd123a35dc5468b8516b63bc444a805d174e26842ab489596b636fa2abc7d50f86155a444c6df07fe3f9425487050836111436f8a8d152e2d6c5c28ce711120dac3ed836d044e08ac6c08551096212b44b18cb702123d7a444ca8b17ca2a4452b8a9719ce111436f839108d604343fe825d0afe313c02484db09ba2482320c05d06a634dc36f890b174e3b5c75e810d0dee1ff4444889507fe12a421b8c590fb632641d88941160e181c32086370dfe24d42d58a8d152201845ed8a571756232c2be822f1d2b227c74a4b079a4605b489749358dbe017437f8a8d15222f6c52b8cdd13d615fc2be8ce509b6149449a494186a6242c75e889507fe12a421b8c99174e017469b88891dae1ff4222810d0dbe150411e80511756181c32080611796)))) (q (q (ReplayFast.packedGroup 6 0x25543c485049e2b1fac377857e9e2316fc00d8cb69e030f5c1ea86469a8b089c12a82210d3635140008cb69d8b1f347624ef989ba40d2776ce270e0d3b8e06e858715613036311808107b6072c60687068ea7179c3a9888c9d5709e413d820b231d3a7630586fe9d2b098c5b382449cfb22948698eb6852f002c14b80e70069213e7a9884e9c631a4c3ed85509bf737bc0a54da99dd2089a6d2c85d0bd223e269bc3d5091534761a7905c980330046d04ce594c628842604caf9d5e075c0ce8eaa994f3acc7814c7d94ca2c0262ec353029930f67f18eb7040930de13e9058986b1a9c6234c17840a287e2608a1f1305211647e884497931a5433f864104912efe6fb8a12974300246f78f7896af05a40058009179637bc84e824904820da4337821c966703b47ad4b07830a061c4f38c7c9477185430490af178a2efc51d8adc94ef01b467249419086299439e87390a42152249ac82503f229dc22b8da1142e2fec370894100ba1c143838695126929de02e88fd0d261b8460b8a76957b3ad45b88840956743d41894a77991207e24a0c1f900ba250447e86932281250602e81f907ae115c3708489142a285c6198bfb044a1c145b6868d0d02182c531891d025d0f768508a96844b01c409941f9836203f40fc8349128208941ee8b9b120a10c40d88a771e8925fe20888ae87bb08940fc894106920174349897f1cd22acc21883fb1216127c3708da718b22a3454783910fb62f6c6fb8dbb1012232c4f588cd0c161cac452883313ce28041ee90149567017434981b112822e6c5cf807d186e3c7253bca971aa63f0a4bfc05d036225044bf86930dc23bdc663497f83f20d244a08225086e2e6c1f7805d02d6127c3708da7088a2a5c673825b04ba07ac0c0824502ea348c27d80a4928307e411281b112fe250436f8349086204ac6198a911b5a38c438349418362017448286e1128125fe0fc8349044a06c402e807b08623c8c48249418d26331a497c07b0ea924861e18ef883f306c43708463125e2504097895312a230cc7108c81152239f412e818112fe24847a28b6d0c161c1430381f914ed24864bf86e10362118c02e8941025e2544640825d030239f44a98e21125e242c72989210cfe1a4c3208a7711b6237c2ed88470b5622c45e34a81816e104c62e4a77844a06c402e868114c6168c4c48a77082602dc1014a779b521fcc3fc892513f70a0c3ec830c92ff06c44a0812f12a2320473e81eb0dc2118c6198a9112aa2fbc4978225077625fc1ff83e700f631644fd8701039619fc0a8824493f7118c49781b1025e25446408e7d12fe38c41ff497f8dc206c402e812f12a2320412e8c3315222f941128f4516da182c1f28b750e0a2d5c78b8c59081619fc3408989120a236c101889f000a23d442f8d44928306c45cf8c35173524be02e868d12431b8478a81b090ab2df44b78855032d0b2e23082ca923b03d459948c993d229da42ac7fd1a351b5625885068323064484443a38fb615441158227119a2a942588eec864307c40f68d6d14c624bc5be42538fb640742a8822b119a12c4703424d871205fa112c1b101fa017434a812f18662a4436641fb8daa1c120d9c1ef044d06c602e824d0dbe0c841d181fb120a06cc112862512422a3c6fb81b10722217c2308f5311ea227c12941b180ba093419081b3044a1b7c3128921152e36640d88feb151a2d6c34a822b044e05540f681ef1b2e155e0358f4084a7189471a88d48363017436f824d0642089431281b303f6241434a83530b262dfc2278b5f021a118c0d84225836607ec482824d0dbe0c841d1805d0d2a0d4c7bb8f5d08c61ff447c885f04a611dc4908a8d152e270c5ad822b044e05440f681ef0449094e48283a51ea62152112cf5d1eee12a47a983af1756018468a8ba2836707ec482824d0dbe0c841d1805d0d2a0d4c1dd847712422a345488b5b19ba06cc7bb8f5d0952118c3fe8f5311f20e441d7885d0456089c0a8837103de07c45d589ed14ca018479f80a08367017436f824d06420eec23b8921151a2d6c54881fb120a1a541e383db0366118c3ff85931e9224745e441b3849a0f4c1e3805d0dbe0c841dd847712422a5c67382250366054c12c825d0212365a112c24d078e0f4c36f832100ba1a541dd847712422a345ad8a9719ce08944f68d990446094c12e81c300722e846cb425383e224845468b5b030e36fc53241fb849a1b7c19083a300ba1a5412981fb077611dc4908a8d152e2d6c6738557078e0f4c46487d5198208960f7845d044a06cc12c48c980ba2f6c1e388088aaf017436f824d06420e8c0fd83bb08ee24845488a57152e339c5468bdb170a2a2c34a825306a6155c3d18809072e422459c47a38fb601722abc05d0d921a542c980a1029e05341d5863f0aae0024014897f2139155e0768b970dee118c3fe825b11ee15f4293c1eb1d2911de1a986070c4a18840508593029e05341d5c1e903ce02fc0148c3c87472f944a041fb849a1b7c129832100ba1a540fd860b0c2e1c145468b5b170a2f6c2ab854f19be330c02e41fb80ba1a544908a8d15162a3c6fb8b9317b60eac1d1888700ba20cc4188d3b03f622121d5cbdb00ba1f5439688a1118a20c41d584059566168a1d5c52715790e8e230845d198220cc46488e311010c8612686df06a6017420289050d26) (q (ReplayFast.packedGroup 6 0x1f343e082e7239a40ac19a4cc58682129c48087d1198a471c89e503186820fec2358e69205e1f343e887c11d0e241c48086e12396473c15b82e5071207a43039030a39f1b848e5909d02d637948e6c6e1186637045488acd0d9a1c1c40a86850d22182c3f2888ca39701847008e08a05f205c8178acea38f0184550513d8682162463c831321a309f417247838c8a0fec0f481690f063fc2838c00716de289c5bc84ed105e21742ef887c9fe30d041fd8b311cd2162414d8ff09cab14743a384d68fe7243c3f9475b8eb6012c48f4db38d4e1acc2d549798a9a153c2db84c0832341c44bc86ef01fa02b46ec83490fe601fc096895312a238845c28cb3220636cc72a8b79124a434475a87db19ea3bc434c86870d3e29940c88e4aa1a3376405689790fe603f403f812d12a638848818951196639544928db312aa26f4640834921a209fc67a839108c23d4c89e82d3073a372289ec3bb0951434607e807f025a254c71091030e5a24b44aa89bd21a1395637787f10a463952881c2830fb20c4a838c9790dde03f405687f71eda37643f94f6d80fe41c26d9c9790dde03f40568065025a25444aa8cb30f1237646d987f709d215fa6d9cf6d0fe7163c6d987f29edb32cc00286ef09be15fc2bc87f1124a2a744e2850305f212b42a2830d19be09fc0c78cf5054a24ca091c2810962048a4bcc1f912f23db422b91029edb1b845078a15142e32046198bfb025e0894382870701de247434686950d0226141018f6ca20736845d34d458b7a13024bcc1f908ae44f23f9c34916fd03ee25884ad13b229943f940ada33a017407d8463015a0954377897897530f2424049798ffa01fc0968d2d18fe254c4a889550a4a148429184df09b613747108c1b19662e946f18d1b21ea25bc3ec8f0692df27646b3872d02460584660486f88761f6c6d1428f8c422e6a12ac28f04aa118c07d86ef0ffa04bc4a88c811836096c43780b7065121be056806700e62df44c2896f0ffa1bbc03e919d00ba118c07d8dc904b621bc10185a10a42065c72a839d12f2296a437c3610826065c19484db0ddb21bc4f0428f815a0954033807308c603ec09789511902306c65986ef04b609740f68b6f136a1ff42bf832b09ba0e741584255a33a0174056846301f62ea4098895312a225545ad8c8118361e248cf828f06c20d7c0f7881d04aa1bb48818d449eb3243c1a78f58a20701740c191c72206141c3138b9aa20712bc5d282f50fe71fcc8814cb5895e1f642a6428f81f6118c5d4919d015a04c44a88c81233e306c37787fd1b92096c195828f073a02b407d813112a232cc60d8c8108c61bbc3fe8dc90afe0cac02484dd0562136c65a511f85160ddc88f51c98c3a141a8e3ca651e7f187479f46e784aa104c37351c58cca23da866c75b0a052ea68ce805d015a03ec09889511966306c64084630dde1ff46e48e550afe096c415832b0a4a148426f84dd08260e74866494397563984190c02f05c90a3e02e812b12a232cc2bf84db09be07b45d289550f12254c0c28ba90a0e18744a183211b2a299414789eca3872dbc4e451c19752004c04251bf8d3e1f6c46544b78d3e12da8dec69f045502b637780ac90ab16f42d8887c89730a8c6e9872d00e241ec66040ad81f604bc05680fb12a23204231825b03da207412e919f12aa2f9460d89531c42467402e8b9f174e113c3cc87fd1a360cac47c8047054643d478387d91ba634e4038815d0972048a056d19d08c603ec056860503f102b68ce80ad173d1d563aa805c815b1ff4377919d0b1e017423180ad00c201ec5958ba710aa243c39287230d4e1acc37d8ce90bf61d560f0851d02d21dec26b40ad81f61d544158951015a320460d8cb304b60974528832b1caa15fc20982a30a4217b448d48558ffa1bbc23180fb1b420f5c8de8a0f1a42320460d8be500ca01c412d825d065246e405b8854a37b24bc1ea8c72a377079c0f4816d02d216ac0d1800ea373217437688f8a36f217c1ca8884a36b1f3440751b382da07a2373c2550dce09728d8cac1197d46be50a8c0f197d46b603d878aa357055c0aa89eea3530ec468351a7890e28546078fc69527169454951a59582204a8c3c813230e15428d1c76309ed1b9e3738202a34342cc58d519f83e21b9c12d506990ba41a22f7c5ef032d46763f68e4316e502b605b80ad025d466e3ac881511f22f945614f6d8dc2115c7b6421d8852033410e4adf88ae368456f8a1490df29642bf474d8e9a21ba822c7312089466633c821c9f5b002c0678fac9c4732cc71150a989be13748544fad9f5a15928cbc7310e661e428cac7e7124d1a763f5869ca3272fdc4095191916a16aa042c919129202128c7c81500b91a763778e548d171a2c34e8a64a3070f1c1e989eca2f7060c12e50ef89be35c2869cb0d2167303c4094af99062414c57c50818dd6136c6b850698dda061c47c910104b9364e5528d92a0b3271c67a4d4b9a9643e282acdc1159a32fa629cacf1aa6314a81ac07f18a540a64de8df705a645a443f4fd58fca20527e1c5030a0a16c42614fc18fd63e767218c529f2b216c5394f838fde0ca27bccf9d12f53db66808259123a178c5314f678d2e304a6aec7bd1ab93d967de8f669ebf1ef4406479b8f363f527adc7eb00b93cee3e488169e631a5c58a4f23890e2b265648a149e2f) (ReplayFast.packedGroup 6 0xffc0d0920b00a30a6c7f284a9070a10dc02886070c8e0b2634b8c10836306841b2836707fe06c448791cf08fa3f9214dc7d10f45068616483a312021f441ff829b093e0b24480890d0746200c48d8b53029e1d2c1d581a100aa18dc220836903592d4e16483a3121a24041ff829b1006246c07687eb0dc23a243c5859710262b3c5618acd19ce24fc6598be517f615f4652851f0b122ab489a8b530226225c85c4e8985920e8c486890107fe0a6c24f8803123603b43f586f70dc2204c5628acf15862b345ed8ce7127e32cc5f28bfb13d63c542be8ca50a3e162489a8e890c92161c0f381e90d260694117823d119616ac44f867c9d13147c3708ca501da1fac2cb84dd09b6137c5a98b97002205a47b58c250506181c8f186ff0d1e298a5a9c6f70dc2118c90988f70302069444f825f0d7a3a242d5491b81da1fac3708093174602845e58b97015e118c40a8c83158a2b3c56182a3053e2f6c49f8cb317ca246c4f583290afa47ec62787ab10d214cc435ca4115c9200e16483a30fd624341ff829b0dc22404908880d158a2b3c5618acd17b6270c49f8cb317ca2fec4f58ca50b12258c1c8919b028a01840508bcb0b2e2d4c9098803053a0b44169827f07be280480289e690070ee46ad833510d61ecc401521388c604346278d4906552d4e1c887eb039a06941d986bd04862d4c06685ab066a16b42318fbb189d466e24f813f2335484624f8ba3028a1d2c42b81a0a3371d2c0d0c589034237ba48dc6930dc2205c5628acf15862b345ed89c317ca2fec46588cd12361bfc3f286090c2a28ec41d8a3692371b8447c89eb0d261bfc4668a3b0c1218541bb83731f2e466c167429b8592240448683a307fe1114734829b0c9202840f38181075e0dac205878b0fa21fb4370878110af204c5eb8ca48f0304343f68813159e2b0c673893f19662f9412f832b14a23c542be88f90172198c15185eb12350a6e16483a31cd21fb4222890d0dc2240414d8815159e2b0c566893f19662f945fd88f911ee228c0868d1b1f76185434786fe8763219451b429b859239a444b83ff1746079c0f483af07620b943c0802f05350ec602d877505810b261ff8fe5095239a420d847d07620b243f68857241f181c88586469f7704348fd8fbb1905483628f88d3821a15f242bcfe51cd20ffc254841b08fa0ec464c8051113a1d142eb88571d223a2a164c3ff0362165432387250592234c44e520b86ca0d9c1ff8f5312023dca76fc3131dbe1542904c84314ca2b6281fc01b06ea1d0481f4e8185523a025c4c695171208ac4c88b5b14962a342a885b10e012e262da85bf1711481e2d18cc104fe32f2902c6810a42153a3fac5230fea15f2107c20f01aa091a18ec31d063615f2240c44d09020e54195520385420c9a855c3bd215548061158227040a30544c1815f13e147fe03e8f17026547f61ea8ab8a3f71fbc26d86d70afd3de613f8f78a3f3227c23f4c27853e0f0c6138920a3ef0b4419282811b113de61e78f791d4547d640b8bd70e0d47ce65487068ecb1d94172511f86de447a8f8d1ef20962c8c2d581e903ce05c40ce821904260daa8f7d04b041641f28f6c2bb044d46be8d78488a3d7293c5258c2b161a120c1e08808a3d3243c1fd8e8523670d3c253507d964646cc2d54cdb920e336a825c19f0c66079a7fbcdb304893e9640a8bf709113dfe0f481e702de41f2714cce304f609e40ce904a95db0f04867487b825e04cc01c8ff689eb2a5c5488d53181e1f7c7ea909716f238a427a812f0266063c01c80ef00e22dba27ac457180a30fc22b8e290dc22db436690310c2e13d4576812f181e00e43ef8fa50912283c6408be510f629947bf88f90fca425c5bc4f7f8fbe425c69c487b8fbe185c37086590cb623dc47a87e510be205c7bf887a9f4b2bb460787df08ae0f0443c8817102a1f343f28b7912e229940cb86590cb623d488082589c531b847d28dad1c522a5c22b8c2b18c937163f58dc51f8d1fce0fc87f2a3cf195c3318222a3cb23c442d885d09d9478e5be852f124938a60c791e31c512476097813300de24727a2c07d154138a67a28e2916d9478e54b8d53025e03d4077818f026601bc4958a91181e478640b87c10f9a477e7ea872ca3bb089c5c8cb910625476e3e88a88867303b419c51d38d221a148e951d98e5a217c66049cb85f2272c39651d78e0e1c1430b868514c542360768334994b1a5c38247e98fa232943f4881284ab18dc846418f84aa063a8eac7d31921092e3238bb10ba2092a4b2c29112ca05928e9ca65102e1f34841cfab102940c630586db0e0d07ee34181fa9b93181c70081e71aab0b9402d8765058133160768d54874707e4487418f86820fec662805d03f2473c3f9890f1eb210c42538e870d3e111473480fd1e520184095895312a22d6c5c28bdb1902094c1d1818f1b9133161a083fb2062129c8418907198a38848e8cac519f93ca61b283851e51473e48686470952129c02883851cd1420e6628e21158a27545fd8dc1139a32041a08133210633f44808e86a10701841a083fb19fa1b343708b6d0fbe181c30b860b03ce060440b87cd102a1f945bc8a650cb61a1412c843b210533161a083fb2062129c66291cd920e471e3e8902e998b0d041fd9031094e127c3708cc51222472c7a9843b18f20b9413e83130612))) (q (q (ReplayFast.packedGroup 6 0x10b4732525590b2313a929c19d040e366a928c7610f21493e13d833b066a06747244dfd821a1bbc78a8dfd244d49360b68ec0a497317c6cd52499c920cea923c45518a9491622b8c54a487162c32388990e49490622b923f8fd63e9291ec5a5034605fc0f051af88aa46ba91dc89f24731b7447b523788aa1b7462a4aff924a2bfa3cdc7bd0f36204a2fec4530bf948d63a2889ca4671fac726523184aa16ac917c17303d1389e36e81e70c0e389c37f4ac98fde2b22916c16f175548ae34987cf182143e687c8ac29ae71f2c6b949f3895a18740ab89f291fb23f423f52298dc2489e3f691a1220d3b3e87a8ecea44b2d9c5d788d8a44705541154b3f84fe0c4a294ccc119ea168c8f38529167d48861a3814aa43f18843118050a3330924121841f2331487630e815703952fce1ea80811a6e18440c38bf29ebf1f8c7af521b93562b6a90cc9010dc21fb490bc7d123e5485639887330529484e3139014a42322cc23f51f9a3f223da164c7d10591483e2f38884a417188477651e3922a1c1a8e7c05d164a159a8cdc04b008a0caa8cbc81522462b3a8c0c3ff22f144be310862307fe066c8bc50b58b8208aa831c8f71fde40460f88659044d4016159892d0e593eee3118eec9ee7205427f893b159932a602e867f18da1c243e88ca89ed72fbc0c081c497d70f6c5f5880e9e27299456c8a63138e229445082f9101e2b147108bdb061623341bb884097cf232c5f388f09dcb2b144074e899d8a3e648da4c29830630a2381cca90e052e461408b911e9138f60f88685044d2b265648ddc9c2727c44318a9c9b1f363c47c4ce9975642741d982e4994b1b7c58a4bf98fd62fe264bc7eb00a22fe640a845717f1301e22b87eb17f2204a5f6c34315c72e8c0a24603959235ea2f7c6071dd9174e20091351662079c8978603076e1dd443941ad8742065a0d0c2a3053e21a2028c051069a0d4c1a381a1121a240437087d108c61fb40d685d3102a2b145678ac3159a388467389c3127e32cc5f28bfb1c1623e447b88a30efe17bc570859d10ce3eea570d0330b46185437f45ef8bde0404495828100f20b443c0c319061517be4c4897308c6346c19482eb040617bc12f477f820e0a8464143b19146168c75a8d75076233022e9c05103420ffc0d6835312021f444868347069a192405081e70302174a26bc51d0efe135a2e9c7ed08c61b8408687811026325c5bb44239952369a0d6c051068e0d4c0d087ed120224343708f30834301441a981a10fa21f4c0d68ae10b16174a0d6c05106a60d1c0d087d10fa606b41ff843b164a037c21184a311b6237c12381e7084e39947d680a095c32b8402883530dc20d341a381a10fa206b43f684630f820ffc40a8b1515c62b0c3488685030232cc5f281e711f202841d08fba95c71b8440a8b15159e2b0c348868519ce2f9412c88f911ee07bc2f090b495c301441a9910d068d108e06f918086031fb477641ad8fda483a0d0c1a100a20d4c30381ad068e1b843f691f2841b38f447b41a1834201441a9834d07fe2b840f38e8f1a4602841068439087605fc2d388470ba2465c7f9420d80a20d341a983ff15c2079c0508bcb026e04f469181ad03420d1c25184450dc21fb44098ac515862e145f2910711ee216444f889d2022465c42488470f223a443a8820d06d20e4418088db0cfe2d9c360823117b2176c069861510d2147c7cb8ae30a9222a42578924841b1fb42518813158a2e141068f730cfe1b04118842317c33d540694ae180a20d4c1a381ad03021b8423187ed10262b3c67385fd821a0972125c313050224aa0d8c7ed19521b320d6c1a100a20d1c1ff86470ba6050c0a081e70496180c1db8bb11ea606b438f84a308fa2a4c1b381b115c1092e028834703420d341a9824b19222b3c49f8ac51c420ffc323889d232e1d1439a8751068e0d4c3f7810d1e0e0d322e9c64707fe384c39287230d721ac45d885fd1d22212444e424b8c8e0ffc05085911c26079a0d0c3ff0342092c32481fb0ba62d4e44e85d7225d174e1ff824b0c9202840f38603076e1dcc439424b80a20d4c1258817159a2fec2e9860716d91e8e3d582eb0a65174e02883530496205c5618be5158a2f6c0d0834707fe2d4c3d1889d17c220b42eb85d303d2050c09e90630acd2d4e1ff912f0f47216437084630fda23e2125c1a100a20ffc323824b0f46169489786030bfa246e0f381430e451e8e323805107fe36cc39281430282079c89a912f15c20edc0d6424b8c8e068402883ff0f46092c8978e91076e06c674881b102fe00240d6424b87fe068432387a300a20d4c1a683470b5a092c38f87250d9e162c08687ef192232f434f8ac3050632cc6b747a38b4a44bc3018e90836307a46918c070286169467441a180a20d4c1a683ff06ca0db40d884a3070e0e1421b81fb0342191c77241fb87fe192405081e883630d941b38f1300a1068634b8817158a2b345ed8bfb119a1c240fd8bed105a181c30a889d14ca1d843c88ad90e6e2102028c3ff0342482c0d880510362068490587d10342243437081b124163d9c3d181a107fe05ac44b81e88f4706c40d0920b06da0d941ff8061174602845e5829b0f4624343708817159e2b0c56689c317ca2fec652858901aa0834222867f0dfe182430a87eb189e23dc857839f10070e6416947a38362) (ReplayFast.packedGroup 6 0x3acc25384a318b23d4c1ac87d1004e160c679850f0d3e046c13c8ec10e1617643f5882d1c9a2f7446640278fa201842cc80a709f20044013871f0fd63b0440685d9158a2b3c4168e2117b6354c463830f025a229445080b301f246ce8e182f89dc3243c8d94eb3814a075403083fb033a067c2cc84f91d661f446628ee1245f1fbc07f91a4998b1c4c92b8279198a2b3a8d1c5ab164648ba88ac36b0426085c43a91f0a1bf0fec0f38bab0c0e385459186470c7a1c6c77090d1094609dc13d8385042a41aa868c0ff0fde11147428c9506da320c5678ac71aa624fc6fb812d065246dc03980671b113bde825907d23de1bc460b827705263a1260bc19d0336316486e478387f6079c0cd904b182e1e0c2c18939143f468c28e478387f6079c0ce8c171d6607a40a8819b20961e0c068871f121e24343f58fc7158a2d6c7108b8517b610242d58527166247bc62c8ef71ee9149e3ed869f237e08a4293854e88131f6c0a885ad02e605b40b8836b0d3e003c2048229203a15446618a1f187903463ed819b1d820994136817302da17540b891e901ce1a7c00787eb10262b147108b8501a22f82759c9071ea61c7c13784a28f07305c3ed87830e4a3b842c787ef1d66204a3c1c7db121e1fac7e38ac5159e38845c28d531e6e005400e812d0aa203fc34f8782982f0fec8258bb1182e1c642c78ee10fde03fc7e38ac5159e43447108d531e6e005409650d1982e1c6477080ff0b1e1fbc1fd81e7209607a42e885ab0cde194c76084f917621f6c6d9867f02a2066c5628acf16b638845c28d53127e08a479b8fe30aa204b461e8741010a260c01e89a506560a44222836d04f205fc827c00b023d305e1fd904b03d217442d586531d8213e45d887db1b6619fc0a88d190e46243492b8ac516b638845c28bdb04523cdc18785510a9e2a9466180b90826007460b4389888a1254742846f07121fb465182e49def3a141d582789d672b3c6a98eb30e2a2b1471087d31fc23b86237834107f6129a759cd531c7b01bc099484d8866241c23484a51d821ac42d686cf1176213446d88b30e6a1d4471e805d0692163c07f87fd00fe04b463f8d2d12a6136c710910319bd38f6483843308d212946cbc35901352f462cc852114eb18a46118a7491773b043588433120e237a2f5cec10d62241c21d85eb041222ec12245eb88763b04358890711be17ac48ec8511d0917ae4838ec10d6210ec46f85c90e4a24742d686cf0db612941dd8b6516ea050403d85eb12a625444aa8dc11c4232cc4de8acd192a01741a4858f01fe1ff476591031acd247645d82488bd717ac1a4834f01fe3b822f5cec10b5a1b3c483809b0fd603fc096806300fa01bc69987d319222b3c561893f19662f945bb857f0fea15f4290852512562c0c2d188af0bd623c236dc43b0945131e2368369033a09dc33781a482b719fc21d8f5308660e440ad84c70db631b45e8809b0fa624743f68edb0da61b644098ac516b6388475b920097a310ec7a9843302b6131c33f8bd1069241dc6058eb31b2d307e36e870097a32f44519ca3313212f4621d8f530866056c263867f044e08ac0f5815117a236fc60f8d979e0637ac5cf4c1f9ea6302c21d8155072230cc5488c1f209e1c0260fcc1f17363c0c4a88c1b1bc5307e31290df194e3bda48ec09b0fa61fb460f46db88763d4c219815b098e16942d486c500ba026c36d86cf01fe445236dc1a90b5211b40d244c788da1a943588bb11d8206a40d2c27704f6031c10d415b887210cc7a9843b0db6056c35286b1034a2ec20adc91d08761b6c0c78f53072219fc5b981b3044e08ac6a08e3d21a2255461989bd15221c242da8a65098e056c4f644c79b2e019426390faa1a304bc09980f500e2365e4958d9702be168a48ec43b0db6063c7a983910cfe176c2ce8bb118da07e43e9891d16e72644596cc331bc924760d9822b1bca254c7108313167e0a0487d46db9ea60e4421d867f165a176c5d890d10c1a1b6c0d9822b0e02055454b8cf51aa62472596cf53072210ec33f91ab132230cc8688b73165943465ad8a8d0d992cb67a98391087610e4219867f0d6a1a943588bb10bb606948d5926313221fcc61989d30fa62cb4781813306260f8c63c806121a106965918b75034a3a42931d1ab132230cc6f551ab8366089c11581f123550c1e1838550a4c30ba42238328a4bf067c0ce819b16ce2ebc6f78f74a4bb1f1c291854e9fcb0d4c0288e851fc909c61e4848b04e22cfa92dc6d10e0949660718a62a2bb36cc760871e94771ff4627480598f20daa23dc71f04f2082c31d43b1914a0ec2129c69f04a503ae3108a3a81cf039c00580ea862b0c54399880488f311e41b4847a81f712bc07d472b8e56457288ad1150d6932a665484f8940b281421d44b381be12ca58ec6e91639432648090c89f5b03047d6484f909e0daa0f2c1e512152bce47f8af2955b013c556523d801248f2091c07902452be639e8af8a227160c8894dd58b06375292bc817121d27ce34d89f2a1b703f478a50898dd242220fbc45f03ed0afe1a382be9cc30e9473048fb8dba23ea266c73109993f7e07f90da9273160c49c4a0d912e28321d5cd2907553f4e2388fde86fb162c1be4d3f8b22449211bc2371a7d34ce2c18d329f4f0d0c7e9438b8b0e0e2a126c3411f4d00be017824c9ccb)) (q (ReplayFast.packedGroup 6 0x2e146fb925d240a4052873c6dd0d26167c30b86ff151a2a3c5c28df721cb497480a50938a9e49b42bc4f5581c633d2047c29f10be117c0474e5f85363ad484988cc9c9f288478589250982216c3fc8551149a1d72535c3fb093e128c488834e8a830da41118c59060a11a40ec8f7d0a8229ac6f88244971314743b1898c94d705b40b485ab01ca19cc061842e8a833df40cf85f30a82366c1228df90d7e0eaa0ecc3690446316418284691e0a2e243678a6b1a3a41dc4828349094603fc72f816d02d2073c0ee81d91c9e091c33f8b670bf643946198a910dfe18847aa50e5825a01fc7aac8270ea929ae234830504460da462c8f05013629ac72fc241048a2d9c0cf8df91b3529ae07f87d317121b3c0b681690fde204c5628acf15862b345c28d5319662fec096857f0afa00fc72782470cfe2d9c2a886ff0bb6005c5354e4f9bf203946cd80c3033e46442174b8984f209dc0cf8b67048a091c0b480bf01c9088e11187d31712026c609ca890e292e26111830508d21dec367827901da44ba4b0c89f237d1dee3e9865f8d2a304a32ec3fb0682244477542238d2a11a420582230022197414d865f07f60d3c253890b0dba1c145c48a8d16b62e145ed822b044e153c90288cd01720814419898312c20592362cb870e291976234843320ee3c141a4834f24d624142198367089e1dec45986c51cbe2352111c695060a11a42058e4f086641dc7828905069e0d2425183bb04461f643e3865d01da449a32ec69504f2366c367818103361c146cf800f152e2a3c0328071015e270c0fb8dd321ea0b3a111c4691c9e10cc83b8349069e3c1420587150d2a254c6198b5b1c422e145488b3f0aa2153c38287090cba182c30b89f11e22260c11185250409393e0738695060a11a414d865f07f60d3c24f841d1c9e03b48724e4f84f2366c367819b0e0a003c54680d31c0f2e147aa4b878536254c4aa8c3316b638845ed8df7152208ac187831317ea2a9480e8b4d223e006465d465f85361a5418284690816197c1ff890b094e0d2476d8b8712a62d6c7108b850456089c75a83130aa2153c14085bf0cc605945decbbd04092e1e72781328cbf1a5432f812f170e03b44ea827917f61b3c87b465f8536254c6198b5b1c422f6c548822b044e0c4c4668b4d0e0a197c140860b1c0d2e1e14d831305060a041878695026604bc032807f01da02cc13c892b0d9e28948738b8909822e1a938c69513aa274c6e0899317f62c34112822b169a40744668379197549be39888b69efb091c12086690a823df2936ccb3148947b6290852516d129ae290852514d544be3e7821e9e0b24048604c17833e1af460b44238f9e108a519c11f1b350c161b382090426085c8978e7307f60c1451986970d2a365c02e4a33841207ac1098217225e0c141b38e7307f628cc6cb829b23d928ce10483670426085c8978e7307fe0c1424e83fb0c7e33cc20f842d03d60d2478285ab033e07840a88a3304453c1602e863f19e607ac2d692630432003c0f0803702a217442eb822311b226444c9829b1866292c5878cc31db608947828550a4c701740b884cb0ef60a5a739c63f19e6470c83981e70b5605c410c46c580ba241446d88d50b9e1b12182c469041210a420f84a5093e0fec1ff81eb060a089c4c88b5b18662a34099812f0e121c1403880ed0c2e182c367827b0336493c07186d314c50c1634b86910d0a241418287ed1c8a20540388acf159a354c5fd812f01c639cc531512f8412107c234912f093e12941fd83ff00fe18849318f2ca4d701fc3108ea8a4c71a5c48283050fda3f12897c209083e085c109842d08d20d9c935849d24c621d41a78341225e499c34886850fda391440a8eed00e62b3c36c8d5314c6038c0975267a0c21c22931c469041210b420f926b00fe498c933526b894643041fd807f1e5e19fc34b88daa25f181c897907303d2003c0b885aaa4d321d46798219014e013c13d526780ba242c932c6951e5d498e5518d96a38733cc31f81e8a227013c08f50738b4a067c74846298fda0ffc40a8ac71bee2b3c49f8d53158a2e145ba840b077603fc0968d1b00ca01c403f91130f9e153c2a885210a4a148c4958b6f202a29f44f685b10c5220cc42e887e8a3321343f6851916562054759d06d159d146648387230e3e2ec435a904b0b321462740c63d0d621c7a426c9071d8238543588725109a2dd448ec8df123a128a5eecaa3120e026c1ac84a720e612a23edc02700c201744878bdd033a074c0ea8ee1094e128c68c83491ea61b3c07f87fd0fb604b463f8d2d12a625442928e2118363adc68d8f0709d22aca5eec027121e28a402e806104ee366c7608e1501da16b43928ec30cfe2ec42e887db1a460eec1fd83ff025a254c4a889551c422e145ed8c1b137a37dc187854f203a02ec0bc8cf302361ff47658f0682f315448a38ba51d020b4a013c0270b1e05e413b8d9b1d8238543858bdd07f63b825eec04f1a5203b402e8061024e029c08f8ad502e204b41a485d90486254c83b882d17b61a7c3ed88cc82f3009c2c7890f00ba01840ce81d303363b8425384a3024e0d2462c8f5301fe047c34f87db025a09e44a989510d9e3b047108cb3220616b43fe8d6e804f0184013871304f203b40bc4027804e366c07687d180c205e2013c19f033a074c0cd81cd03aa) (ReplayFast.packedGroup 6 0x2bc2ea89ed0f8a147451180170ec6130439b878e92930c742c348e981b20afc01d87ef063618840508083069a150440a8acf13862b145c28e210c16185c303840b063a252437a88b511d125262d2819f1f1d23a66f888da863b1a543e9854f240a2cfc2a8852514ca308c3e289ed143a005c14f88e909810c6e40a8b4715990c5e42e88ed1b91020e01d82bf08d2150406c840b093e1fb41dd83fb102a2b145678ac3158e2b3471089c3127e32cc5f28df717f6332c0418887110a20b442f831705a60b3c00a8f6506ee320c4f680b300722dba18bc541057e1fb418b923b0dba1bfc33f88d681071fb440a8ac317ca32cc30b862107161b7404182a106320c5c2bf857d189e14846a140838c4220545618cb3159e24fc4e182d3059e005418d8a511906020c059894886370c6c18e857f007e2632665cccb064e0c9416982cf08be00e400a8f650c42020c0828949923225227b2c887110a0ddc42e88ed198237267d486fe99970a84151829f199627b46608dc9110a21747d48c1e9b9328ac30b860b0c42245453284ed071614842bb4ccb84fe0c2264ed23d04e5263630b860b0c4247b41c54861919a232c419882f0f523c2a364c7ef0d2e263201dc2bf053632fc5628e2116f61a5c23485410d920a6c15f8cbf158a2f6c465889f119a20cc55290f3159e270c7108b5b158e00ec3ebc911094500ee06c854108d210bc15f834d08160eec1878fe30f8a07ac1768f0b059e0a044998229007607dc87d46c988d2150448884a4857f11a42a080d9068e0afc24f84a512220ffa32ecc9d061d150606c846908160da420f8f53083a1504364886103361f5c08c83471f160cd4724865c8faf11a420f840b01b20da47a985410d9232ec13c86cf10c2067c34b829b0fde3f1c5628ac3159a2d6c7108b8517b632cc5f28bfb1d3a1bfc3eb831304fa0a041fd834d1b911f5e31080a10d2e43cc14d88cb154a3f8c3eb810b16fa24ac5318a250ca6198426085ab0aee152426c8587154d32ee34b80ed18be00443f7898d9f8e2b145618acd16b638845ed8cb317ca2fec60f87d785361a5c46688330fae1b4465d822a8faf0a6c34b87d690c31a5c14d924b04ee366c00886cf01da04643f78fc7158a2b0c7108bdb19662f943ebcfe3119a232c879857d0afe1e9c3308df91ec91b2620f80d908d21b246cd87d702311b2606c8469083e0d4c7b384a707f6150420e842106d23d4c0cd86c902323f2a364c353094e075c0e7819b1fca1a5c3648a8d1e3a164c0a6844318be1dbe016876f13191b260eb81cf033e017436483530d2e0a6c7108b8517b63fb42a8854f240a2a94879851f10e216ac33e86cf04da34e40a685930c42459466547d788d2036420f83531ece129c7f283fb06d201747a985410d2e0a6c205924b04ee1b3c3eb81e10052110c2c986210dfe28d45468a8f00da2e146fb8d0b1de2218466547d78d9e0eec34b829b0c0e1bfc3eb8a8d15222a2c7108bdb14ae2f946fc88cc9fcb024c0e9924a9ecf0da47a980d90a821a5c20e840b093211dc36e86ff151a2a445458e2117b6295c5f290f305362334782c05d06a637e408c88191f1537e614d830f154a40743fe8fef08be0c6c6db84b717ab13942bf454181b20d9c2a08a6b92163f92499c313167e08a41408b98905332341028228904716cc3f5829b01da046462f857d0afe346c7f180110bbe42bc903883b1ec915061b481d986063d4a06cc0d903b20174181852f81360c1607f87ef1b8d0c0e14d821f8dba3d9a06cc21f03b20174182846906d2316460b8d9b01b20c0c48883ff0b120aec1ac830d82d21432181cc171b3601742518f8506b2047435f8e0d048103662348c171b3603b413b86cf06d2316402e840b0136365c36081e50fde162412282470776325406c8e0d10722b145678ac3006e38846a9893f19662f940968d1b0afe15f403f8303085e227c47891e510b6289c4f3800704fe0bac297830d0f9a297a181c42b0605087e0ec830508d20da41fd821f18b2305c2c482771b360d0415d816d0a821b040f2824701b20eac2f985ab116a10bc181c3030e62410a2a0c21f060a0fec1b48c5903b2305c2348d9b00ba16241a084a30a82079c53588968a831fbc076829b09d3204c5678d5322710aee1208d291755087e1fd81d900ba087c55182bb00c2054427481e8843f076402e809b03ca1c5410f8c331b821b743058a91159a474c38242bb85361a5c15d822a83cb11a40f244e983b201742348607043e088c38a89531b822d6c7108bdb159a1fa40f242238592026a10fc1d900ba2f5438a865d013507962198f0483b30c14234854104ee067c25f827906d2088c62c81d907f6127c1a08df9023e091c12080c902da10bc33685aa83b30c142348541097e09dc13c8369044631640ec8169039e0744007849f09460eac08d83591052079412341d9860a11a42a08277033e12fc13c836904463164120824522b207640eb85c5093e16ac196866d085d0766111830506d2316412084690a8209e405f80e5005a004425f91591a5209dc0c080ed03b21a4c14d83ab07760ffc10f83491f0e1b748738823025a254c4a8895518662e144de8a910aa2153c74e8eef19be47b415484e91265208e36e86930536019403f90f70c1647b484984d91046147287bc6dd0d260a6c37f8a8d151e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159603087830aca1302204c46900760af4760827703020da4064831d1ea60a6c21080ed121e126c24c890d0fd63f1c5628acf15862d6c7108b8517b6354c1878313154a04b413e801500c207a40a884090d3e149c18382290a9e330c3c184c1017215960328cb088130184659819f0b56194c0c08ec109f245342c1867d211201fc033851f0b4629943b2857b12560a5426e82f30e6e2de215ec36901920c747a9829b01da00ec2d682bd121e126448687eb1f8e2b145678ac316b638845c28bdb1aa60c4c80e812d002a01840f381e90302066c13681710ba2003c38e80af0812160c844806716d110262938408857b00ec23482bd0aca174469181e904da009c3914565807611a438f872504da009c0f342bd8b5a0da4064831d1ea603b401d83bb07f60ffc15e81510ba21c942b287eb1045159614d805d0b1e1a7c03f812d12a625545ad8b8517b626f46fb82290a9e407405c8178857b0da406483fb1ea603b401d82bd025a018403f81e11a6609b4391912f0b1d0af61b480c907f60ffc1dd85ad0b4a3d4c14d803b12a625546e08b85137a37dc56682bd0e3e1c8c33f84f9192a153c290858f0a4a01fc0bc42bd807611a41368c950fb60782064c0ed007611a415e8ec11c2a09b419680c903c201840968b8d0fb5032601d82bd1d823854136832d08d219b425183fb109a43041dd8f850b5a1b3c076831d02e217542e887250192003c01b811d0ffa208c02e858f00fe20e46968d6118fd032605f80cb0192046c21787fd113e159434f829b06b246fc5f3858f161a216c42e8a4b167119b601d82bd1d823854136832d0de21b3c18e8469121e243448387130e1a1fac33681710baa23a400780bf019603242af842f0d3e1f3c726889f116e2b145618799170a2f6c5f2854f118a23c42908dda91d303b40278059023a079c28e83fb00fe46c23e8c51f0abd19b607687d103c10cb60888c5f179605c40f042bd81da0c7401d8469081609dc0c082bd065a13a4487890d120e1fac33681190222317c5e5801111d2181c32281d7093e0d3465f829b158a2b1c71087891bee07dc7f18a77210e3b3a474c1e90e3a0fec40a85910b162b0c844869f0f9e278a336c03b08d209dc19684e9121e1fac483890d057a03b418e866d093e0eec1fd81d70e3a208e40a8ac5159e2b0c5638b851aa632cc6fb876f825a01fc2c1869f0f9e15442a785210a4640542d88bd10bbe1ba42bf466d807611a413b8181093a19b40f480270e391d8e09391128cdb00ec48787eb120e2434076831d164619143298815158a2b3c5618e2117b6354c0968b2b00ce01cc1a0908905363f8c5528b688a4f1a7c3e7854f0aa204b425884ad00ce42248f644e98946075c38f432d857a11a413b819f097e03b401d840b176213e4293866d065a128c86083bb07f6075c391912f0b1e0d2403f811f025a02bc4aa89bd0f890cb627c8bb101da243c19687cf0fd613a2336c03b08d209dc0cf84f9057a149c5d8867f097e03b424f84a507f6074c0eb890f0e321f3c3f58815158a2b3c5c28d530aa204b4255807f143d149e01d819f09f22ec433f80ed063a11a4205811902222f2c293849f094a0fec1ff890f0a831f3c3f78813158a2b0c7108bdb19662f944f18e89119a1ba46fc452782760cb425181d70e450cb624e871703d10af62348277033e12fc18e803b06ce073c24f84a319b6243c29384f90ba21f3c2d5817f0cda002c21782e7065a047c15e8c848a4f00ec2348277039e128c486890f03a20eac66d849f039a12fc38e813b0a4e169c0b885d5001e032c064842f116e15942cc82c30f05149e01d846904ee074438e813b121e1fac0e78cdb02a2067c25f831d06ce16ac0bf800b0a4e160c08f8341053601fc6624527863a1f3c40983c5958a2d6c5c28bdb0a4d0c7601d846906d2316410480d91a1a09e40cf8db31fee091c0e781d10755036676086f301b1020e0418c5f249609e40cf8ec101b305b47fb403b88d20da406c803b18b208240418c5f249609e40cd925f1bde3df460b408381b63bca01dc03b01b20d4c83b836714d611a42a0849f0106017434a86dd0dfe2a3c6fb8a8d170a0eec5ed829b13d6439215fc29b00ba0c3c17386950dba1bfc5468a9115162f6c52b8be51e09020e30386210142164c0a6844318be0454014876e8077150406c846908160afc01d83ff03ca127c14d86970fda0d344098ac5159e2b0c5668e2117b624fc6598bfb1aba27ac46588cd113e0c74041830f05ce10bc675821704ca2f2c8bc408387fe11a4041819f033623a40498279042e09542d5817103d10c7634b86dd10461bfa041c46904f609dc09b8217230100ee15f846901b2102c01d8083069a1fbc40a831b158a2b3c56186070c2e182c3108e21170a270c65980a10ec60f144a4831d04f607840768c5f00621b748b9851c863b102c05083c51292067c0cd88e9063a26366368f9f15610f16205836707760f441e2907303d2079c4f6819b14ca194c2d5817111d3317c007821304f11d8e04180d9069a0afc3f7831b0c16185c303840b06ce1d8c1dd83d1078a41cc4f68a650ca61bd23b1c0d9057e1fbc18d86210142020c1a68815159e270c5628b851c42182c30b8607158e102c1b3894911d212740f481e70302066c13681f7028e3e7c01486950fa6003c0bf8b3f0aa2) (q (ReplayFast.packedGroup 6 0x39c2a785510a3e12ac0698297001d07960bc80c9007611a41b48367121e07941aa819b04d20fec24f9115083a09e43f58e151f8e1e0c5628e211e6e09f41728765242a0b047d8426986aa079401d890f02f2032418e8469192a2b1c6fb8ac319662b3c6a98ac5170a1fac0cd819f06ce09a413c8213042e10a48f88219164616ac92783bb039e03fc096876f00fe132c5c44269992a2b0c6598acf1aa62b145c287eb0d9e3b0470a87130e1a0f14096826900fe12ac49c869f0f9e15421e2c5ad192a2b1c6fb8ac5170a03fc07c80f31fa6003c008817116fa2dbc0f48a79136a0eec1e2882d0bb2132c26791470d3e1f3c68543c59bee40a443f888700fe44ea1aac1e50076243c064831d08d209ec6cd8e1503d607840a88c951dea2b12134c57f025a136403f851c83cb00ec48780c908d207946cd821319e61cbc43a41e580c205e4064831d007611a4205818103a6127c20f841d04f20a6c5ee87eb1d82204c43a80a50b5a2b145678ac3015e42247108bdb1aa60c3c80e812d14ca03fc4e48fb10f320be20bcc0c9063a00ec234840b02f20794134890f121a1c4c1aa8f33029a38cc057821317461a7c3e78d9b24ae3f4c2a08181197a2b1c08581f721e90d5601d817904d2243c3f58713121a079476085ad1c2a032418e846908160d3424e83470536203c5628acf15862b1c5ad8e2117b6270c80e835500c202845e58f6920f6084c6608d9b0b460604844435585363f8c0f381e9028e06040cd81511f3e07dc59f869f182a08a2134c1e5007605e470a8ec101920c7423482691b3607ac109841f17963e140f081510ba20a6c3928c850b162b1434f8b5b045109a60f2803b02f2385476080c9063a11a413484a70536074c0e7814d0e1616542c592330d3e2b145c28bdb0a9e21c42a8426982f209940c081e50076385437986cf01920c74234840b06a60a6c3f5826907fe43041be841d1c9a1a7c5628b85065a153c0f4851f179604f4069432d86d20d9c6838b5284d30d4c14d8347069a32145628ac3158e38845ed8cb317ca07dc13487250cfe13e446690f31bf109a63f585910b1642247d741e5807605e476085ad1c2a0c74205890719b610cc0f28f7711761ac47c2872507760fec3fe882d0bae34fc1a981430b161f4c40981e1158a2b0c56381811c422e148448df703ee2cfc43f8cc110b6168c3448b3882f3032401d846904f609e40cf82170b5605e44838e8082f311a406482790076085c1098bcb16460f1413d819f093216ac0cd800f02e2107c0bc8f850e3e1c8c1a385cd028200d413e8cbc82f311a406482790076085c1b38213179647c41ff8b23078a0c740eb83fb077609ec0cf85ab0336003c0b885ad030212743f58f33028a36342c88815005a17647448ac515862b1c4168bdb211237dc1aa40c9863a00ec07680c90426085c20f826904c22c8c0bc811918be2f2c1968e8f230216ac1fd85db078a1fbc2048421120d10262048f8488430a6c0eb89e2881304ec39143c58b2a34620ebc67f0d3e10220bcc03b0192085c591826104d2084c0f580ed063a11a41b38179121e243448387eb078a0eec1fd829b03ae203c5628acf15862b1c5ad8e21170a2f6c6a98cb31bee2cfc189901d154a0a043b7871d0cfe13e411485db196d0f16747926903cd075e3e78b2310262b145678ac3158e2e146a98cb31bee04b403091f103c20eec3b7871d0ba21b2a0bcc4690192107c25183fb03ae00ec10b8b2304d21c8c7c280ed1b2e05e414d8583102e01fc56041d7819209a401d821716461c7c20f8f8504c2084c18e83670692444c08f81e1001217440bf41798192107c7c2846909460fec076912f1b2d0326076831d007611a41b480c91ea6108414d81791c2a2c8c32386330c8a12fc13b818103ae07540e883c50a6a129c2a984eb0fd6204c5628acf15862e146a9852689d70c7434f803b0c8e1914303829b06ce47a41a48b2b025a3d1c4a98955096238845ed878903ee0c3c59f85051b1212dc2758dba8aa7017427c87eb0cfa1c8440980cb0aaa154c562800f186e00d229ac179078a0da4064831d08d200ec70a827703aa075c0c08b230ca612fc32286471ea60a6c21080ed121e126c38b87eb0cfa495c28f80cb158a2b3c561800f1c422e145ed8d53196600441878313154a04b4293857b04fa422459580670a6a1d942d1873512561cdc1798ef8878b00ec0bc86331c2a032421083691ea603b408c83c509f2162c719849b0e410f16234803b1c2a09dc0eb864716460a6c18e840b0d3e0af4253834d0a820d4a15ec71724ae19f47038ac482f300ec2348179078a09dc0cf82bd093313e4204c58b0e390f16760826d06590af60bc81111796317c08c836901923d4c076831d007611a413b819f057a0eac0f4815102e216ac204849b1fce1c6414d83c524ad1026391813b094d0af61b4831d1ea61a7c01d840b07f60ffc24c87230a8216520bcc36901923d4c14d80ed063a00ec234840b06ce0af476084bf04ee067c2d5865308121c7c391867f09f2208c3ed91e90b1e01fc096895312aa2d6c7108b85137a37dc18785510a9e12b405d88c503d20eec0bc83fe904700ec15e8ec1081211a413b819f0e3e13e441180c8918b1eac05d815102fe08a40058205130a271c08f82f8904703b41b4912f1ea519b614d85252311) (ReplayFast.packedGroup 6 0x1fb418d4269a0ea1234742803b16ea09a42d5817310a207a41c7802505320b7215dc7ed1c890a6623682990e62213a134c02720ea0324246846f1d0a00ec5ba819f1a46079c1c6806111be19fc106c6dd01fe331a064c03b16ea03242518f53033a10e436d83531d5a009c3f6820d0b4e3a443038269011e131c13b8c5f027604d409b81eb0cf21b745d581510062157c34a86ff16ba08a2134c6cf0cea19c43348d9b249604ec09a8137175600c42af86950fa61c0a106c1a5041a2f34748420d8b4a1bd20f2cbcf1a46174474840c9869a00ec5ba8e85091a03240b98851123a0e3c2e281e901260a643988d56819300ec5ba8ead06a61fb40138e85088a079433f80c90b5631b43e98813158a388475b820c843709ac9168c5e841b0d4c3e98ead0fda204c5628b850aa2194c92e83530fda1f4c4098acd17f62b0c5f284450dba313c47b86ff115e17842d88c7c819319fc3f685a90192028440a8ac3159a2f945fd820d04331b7462786ff10b2181c310889c841b028433f8f1d1091079601d8b751d5a0d4c3f68027091a111440a8ac317ca1fb436e820c81a31a5460f40c98cfe1fb42d5819f1c4d009e013890720e9009e483803b16ea009c75680c91d8208642ca87ef0b1616441a6813b0282050c3e9808f209632442228e85091a2ec42d58ac5159e2b0c563836d22ea1c7c3298e21170a24fc3238eb714a203440c0908903ee342c4f6869b14c903465d58275071a3b72064c027120e00ec5ba863d0d621c9448e8f5308da06747ae814303cd009e483803b16ea032476086f11c2a1ac439285eb123a3d4c236819d1eba079c7478027043600340688d9703c9034601d8b75019238544838ec10d6224747a9819d03ce11b41708f5c8193241c01d8b7501a2128c0648d1706820d3c14b826905750b0e43a81d5042a09d215dc0c9120e00ec5ba8d170e3e2ec4170904a852f1914052878284d3181c8688646843328a45d8872082f3434432240d1920e032468b834f1d0200ec5ba8f53087610e40ad848d033a3a44390808f04ee1914063887521bd03264838e8100762dd406880c91ea610ec21c846d033a06947ae8277042a365c1a4906b02f1085e004817e81930344483803b16ea128c742846f019214640bc838d02de2cd48258a29009e0796053858e82f3348c5d587630c8905c60b582ba81a3241c01d8b75011e3a142378439019209d428c8e8101a216a48258bc11452163c093821b02d503465d885ab0cf6236a064c9071d0a10e47c2846f00762dd40cf8bb10e421464413408f80762dd42c6403b88d200ec0648179011e241c66d843307f62134505827a811f05c4068817903ca00ec047890f093a0d9c10b91f100c22f720b8c1e5053600ec047890f01a2243464a8ac51c420c3c173849b019211a413c842f0de20b0c45b40d183ca023c24e803b121e05e4064831d08d20da41b38341222a0a6c3f682791b3603fc3678e150e1a495c5628acf158638845ed8d5319663f8c1898fed203a04b42bf857d00c2005401f81e901a23efa047c1e502f20c7401d846906ce023c1ff8647218241cc20f832d03d201843ed8bdd05c1023e0f2817901920c7401d846906ce023c20f82791b360a6c3678e15030205c48f483410fd63f1c07f8ac5159e2b0c7108b8517b6354c6598fe306263fb480e812d0afe15f40308015007e1e0c2938fbe82e311a4064808f083e366c0cd8181007609e470a8ec102f20a6c18e81e5092e1074205821900ba1f6c1a4869f01ce07a407f8171052e2f840074219807611a4064808f083e09e476085ad1c2a05e414d831d03ca125c3f58c9517ba3a24562807f00e238845c28d33061e0c4c34f83070cda1592047c1e502f2032418e803b08d2102c25183bb07f608643678e15011e366c0f5826906921fac64a8ac5159e2b0c5ad8d5313862f942fc806100fe078469981510d3e08a2134c4690192023c6cd81eb02f200ec10c8ec10b5a1b3c25183fb07760c7420580ff0ffa09a402e869f08122c446a9899513ae24fc87e82291d6a346c87d440985361a7c3fe80ff237e43cc46688a121fe20cc22f8cf5215e12dc7b684e51072393a134c03b02f203fc23484a307f609a418e408f82f200ec10c86f10d9e11a425183fb0776032418e81810336074c0e78265011e1022134cc95159e354c1348cf91a6509a61fd869f0c51023e3fe80ff08d2102c14d808f052e1a7c2a7925d0a4a09a4173830f139a27444e98c1b137a07dc5868327198612e2134c367085e49bc134440982f200ec10c86cf08d2128c1fd83bb03ca0c74205834905361fac64a8ac5159e2b0c7108bdb1aa6270c5f2830f0bf20b9c03f842f12c234ca10cc46909460fec0f2817901920c7401d840b04f609e42748181033e074c0e781eb0426085c33f84f9043216ac073829b002216b42e6803504fa0c4c4e889d51c42274c4c98ac5161a08a4466883321f607dc40b834883cb00ec23481e5078b0ffc1aac90d094d07960bc80c9063a00ec234840b06d20d9c0f284a5094e107c20e829b07760fec13c8d9b0d9e3b040c0819b03a6073c7e580ff052e023c34f80e70a9e18a42a8851f0956034c0079263006a01fc13e89ce811f1ff407f805d1a6601fc7b6808f1f3509a614d869f04d10a5e5278a491aa6275c0fb812d06263f8c03290f484d3))) (q (ReplayFast.packedGroup 6 0x2dd41a984771d0a11bc1988595088614d4694821a8a6b3a1401d8b75121e0d4c25483850b2a110c62e8f33018214d45938d228a6b09bc0ea872288ef0d4c01d8b75094e243c198853508ee164a29ac11906a6146401d8b75093e009c62e84431e66021c5d1844101860d947e5447780762dd41a984a7121e0cc408c847700ba127c3208519004e207c36e8f8b1ab61bfc14e8a8d15162f6c66185350302422414d8d930fee441229acd9b200603345e581e68663009c14d83308a4f172c017433180762dd423b835300ba009c198851909c7111434986dd0dfe2a345458bdb17ca138a28cc03b16ea127c2c484eb846e077c274c19d1742492a271c7fd0d26313c42e885f1b750cc6013805d0d2603a61a987fd01a300ec5ba80e9094e3e142228e85070a0e1c1b684bf01a2204c25c833115990346013803b16ea034225fc0271cfa00ec5ba81fb097e38845c283131fc615446ba801d095a11a225fca8d162e0862234cb5b170a2f6c90288cd10822b4456c8981125208140b28228857f2b0c5668be517f60862074c027007603a40ce836b06da0afc4858813158a2b0c7108b8517b632cc1898fe30aa240744668741003a16f44208ad115b224646118a23021647ec26042bf8dba00ec5ba8027122211dc73e86ff151a38845ed90f3057e2332074c02700762dd4074849f08820e145d58d23012610a662f900281d3009c01d8b75088a3a14247836d01d2242c4098ac516b638845c28bdb0626154480e88cd04fa1d0441685bd071e21040a88ad1045206964c08c3c81d3009c01d8b751222034623b86dd011f1bfc546915513e9009e01d8b75004e023c482890101361fb421484690fa6204c5668bfb097206945d581e701a2181c742849504360a4c0b781450d2a03a406086ff0d9e09d20d2c1a5004e023c482809b0fda11a43e9881315862f945628b851c4210a4480803b033a497c1b5869506da3adc2a784bf15fa0d8c42f8c4e897f12fc267c6d30cc223da25fd239062f1e9c45741a5804e023c4828901013610a423484b90fda1f4c4098acd17f62b1c6fb8ac5170a388401d8b75088a116c22f84bf01a206747a9849f034a0d32068c027011e2414480809b085211a425c87ed0fa6204c5668bfb00762dd406841a5833a497c1b58695167e3dfc2a889ed1982181c18b86ff10aa2452068cbab03ce181c2e580d10b5617cc13d81a522dd034606884c782d2082c92544bf811e241404d845f08b611140138901085211a43f687d310262b345fd8ac5170a38840058111097e0d3436e84c724be132e103924a898f1a5459f92050aa21bfc66085b10c16168a25fc027011e2414480809b085211a425c803b16ea127c0a28f53033a1d2a25cc7ed0fa6204c5668bfb158e1e24567893f13862b0c03080a117962e8c83d8f690c4202bc2838505112a12c425684b908b627b46608b6f122a138c3db86fe8973466c4ec8d89064a347c6e984db0ad62c2453f446d8b2e145a234c08f004e1b74482809b0fda2404905808f004e10a436e890501361fb401d8b750142161c776860703ce067c0cd8f9f131a0a1a214c08f120a026c3f68815011e241404d8421a0be2b3a196c02b2259099e13a8bcf048905c61338170841b348c0f38e8f02da05ac00785ab06d6413472b417f9f661d8442940c98bde079a047c02700762dd483a80c9041a1b6c2518f530872067419685a71d22181c0bf8695011e1b3c33a87011b362a5c076895a811f009c01d8b75041a1b6c0bf869520ea03242518f53033a023c13b826981da07ac6d4812e82ff009c19685a900762dd410684a308721b6c7a9819d0b4e3a44134864b20ea032402e809b1b2e02945d5817f0012002c210811f011d108633a8a32865b09a483a80c900762dd410686db09463d4c0ce8027034a1b3c196864100ba365c8e58bab03ce172c5e6432d8d9e0a6430385f30e0216ac54b85cb1aa62eac170c06102650a6669181e702a201841158ee9026509a683a80c900762dd410686db09463d4c0ce802704d209548bc8d2300c2054409982e112a6365c5ad805d0d2a08aa134c03b16ea08342518f53033a10e436d90750192009c2d386531d22181c14c805d1b2e09a214cc69505320d3c729813312a630cc5ad8a91044e1c040f58e788533026c3e9829884d3083401d8b7509463d4c0ce84390db6169c5068e90841b41d4742848d041a0e3413488de85331a5414c42699d0a08341c69075091a390413442998fda204c5628acf159a2e146a98bfb0aa204cc09787090e0a005c2d886d924b10836013907501923a142468269063611bc01d8b75053207a403082bb04190a66303802720ea0324742848d04d20c6c2378299065910268308de687ff1a543e98caa865b017434a9266841b017434a820c8637082c0b586ad048909a683a848d1d0a00ec5ba826902d60cb418d8d22865b067c74a431b80762dd40138e8520ea123413483070192181c18d806108de19fc754431d952e307a010c02101c90c6e013803b16ea41d42468e8504d20c1c030816b019209246fa80210636039402e431b857611ba183c16b052607a40cf826304aa18fc335824484d311bc83a80c9004e09a430382550c7e0c1c03f8073069e1fb477688150da61b645678acd1aa62fec097870901c64472183c30724ca0172183c46f0533) (q (ReplayFast.packedGroup 6 0x1bfc075829f1005033604180270d2e11bc14d805d06a60342047c03b16ea3a1410d836d08de1114020802701060a6c5d58d231796181c32382550d2e085413a86cf0dfe1ff45468a9117b6303c4668cbf105a017448584be810700ec5ba80831d0a05ac21b808f05262f2c06a8e0e811f066c1318def0481020e020803b16ea020c047819f033a066c1b58def02d609041058207179648c2047c04100762dd42088bab098e4602041c03b16ea04da020c041010602843108331019e48ac0134083804e0104198808f00762dd43eb80cf004e010434983310f9e023c01d8b7501060d341a38cbf158a2b1c5ad8e21170a2f6c46588cd106220cc066813789d63162066c69308823f8c75b83130a9e0e141408661175604ec0c081f6810701041988027019e1f3c04785190106053408c87ef197620347cc8eb6810700ec5ba8027011e1464220838503d2033c198846d0083009c067808f0082146434f803b16ea129c24f80cd20960cc43e78441070a468c5d581e90de2191438d814d04c20af490a88b8808303341988027019e1f3c047803b16ea0d341a38137093632143f68ac5159e2b0c5638b5b1c422f6c49f8be501061a7c7f18eb7154a2cfc189901d050204ec0fb845f1a3636940208b688277305487d8228810747bc0414137868e0d3401d8b75019a412c067808f0662128c09b91ef1b6613a462c413780762dd425180270f9e11041c28bab03d206043228817158a2b1c5ed87ed0a7103361988027019e1f3c03080a1010e2e8c09b819f03aa033409d8347027a205c5628acf158e2f6c4e18f6908523b0c3f784768853009c3e78817158a2f6c563849b0fda11dc6d98f748277033409b819d03020cc4050809318be2e8c0438bcb004e033c3e7808f00762dd42218963094e030c34f92571f962b145618ac703ee2f6c8448dba819b04dc0c083310142024c62f8ba3010e2f2c01380cf0f9e023c01d8b750286129c28c8cfd0e261a7c5618ac70fd6422413c8931019a07dc92741378126317c047803b16ea09ec09b81430e26129a09bc03b0126317c047827b1d822dd470a8d2302e60dac1c88ba301420cc4067802724662b145ed8ac70fd62f2c92580c10822110c23b8346819f023c01d8b750276162c719842901262f2c09e8137096e492c13d80cf1d8238543578d230baa157a25bc3310276162c719834d004e0d1c3f7829b101e2b3c4e1842900c23da483d80a115862f945628bdb0302067c60b81d5154a126480e86cf2112382c4f74429866204ec2c58e33069a009c1a387ef0536203c567893f158a2f6c561808f00762dd482584f91dee0aac5528147203a03b45bb8d1b006206040ce826d06d61c741b6864513da422453240318b16051c62f904b09f2079c5d58e15164600c413b86790abd04ee047803b16ea04ec60b84111756079c0b484288823024c2658bca8277023c013833100762dd434b82ab0276018404980a118be1884208819d06d60db467e8ac5158e2b345ad878917f6141c28286ff09b61b3c36882791e2207ac11444118c4209ec36786ff1522303c65f89111d590aae06b8f9f033604546b1413b8276051462f801101da0e2c3108331117a009c34b8cbf158a2b0c5638acd1c422f6c659878917f647ec37f86d10c421a5c14d8fe3119a2a9457c8a630a0e2d0401f8b7c8277009c34b808f06620d341a3829b0fde20345628acf158e2b345ad8e2117b624fc3c48bfb1fc6232c8798aa50276051c0768c5f00221b2420889d8827704ec2c386210dfe29dc367827903d624ca047c027066211bc3f684b7011e050c24681411f8e2b345fd82ab0b16161c36e84b90c422d3a155c08f096e11bc19887ed004e3f1c5618be5158a2f6c710829b028212340a1834d088a0aac25c901d1d123fb45528d39189d12e6742803b16ea05ac8ba83070cde0902155c08f096e11bc19887ed004e3f1c5618be5159e24fc5628bdb170a2b1c1a6814102863a14222803b16ea16448258a51055636cc8ba42ab85361a7c23b8d0b1b4a07da047c4b700762dd4742821b06da11bc19887ed088a009c25c81451c0a023c3e7869f0aa6164482591a30ca620345628ac3158e2e145f2854f0aa235cc29184ad1a7234ec77c88f30dd228dc85782ab14e1154e013803b16ea3a1425c821b028a3814198844508de12dc047869f0f9e1fb4068408f8fda162c1c586dd0c421a5c14d808e897312dc742836d08de0cc43f68445004e01840508ba3102a2b3c5618acd13862f945fd8f690972162c36e8c4f11ee382c42e88a319822b8225cc3311746018423787ed004e028440a8acf13863da45628bdb158e12dc09f8e85097211dc7c3871922e912e623784b9066112de25b8e8506da11bc19887ed088a009c7e38ac3159a2f945fd86dd189e23dc705885d10be3304857903321d112de01d8b751d0a086c23783310fda009c25b904b234605343788495069a1c84391829b1b6613e43378645101e09d45628ac703022f6c29cc1f708ed12de23783310fda009c03080a1174620545628acf158e2f6c4e18f69096e125451484e11b6611dc27c44e18a721c9223bc29b08ed12de1988ba300c211bc3f680270142205456789c31ed22b145ed8ac700762dd4742821b1c66258c3e78477896e1a7c6dd885b05461384538421b82222f2c10d43318076) (ReplayFast.packedGroup 6 0x3341a4803b16ea11bc24f8c59033a3bac4879003023621d409d40cf80ba009c01d8b75019a0d24775890f0d2611bc24f80410106033c62c819d01ee03b408d811d025a1b740078c331d1e2a4409040f7819a0d2401d8b7508de127c62c819d1dd6243c069cd9b24a6082c801820c819f2e1c09940cd80820174013808300762dd4066834f019e3d644878ee1052e47a46818f87088a0db4069895305c20e141c187970eca438c5d540d38d3e2c4c14d8e21170a2f6c7f183131fda1544552901d003a0a444d18a071232308c3fc80f71639033e020805d004e0a6c041803b16ea1a4c0698b871db604bc09980f700c2076c5468f090c0e033a0edcb5b170a2f6c1158551154a23341bc8dcc81a701740138693019a0d3c14d808301a6181c36e86ff151a2a445ed8a570436076c43a80a5040e086427d84370489086e02e802701061a4c0698607019a1b7437f8a9114ae2a345ed834f053600ec5ba813b04320d942718588843301740138693010600ec5ba8e8506d6127c0688391140a03b46dd87f917a904ee1a7803b16ea04ec1498bab1d0a05a424f800f045e2ab46cd413b869e020c01d8b75033a0dac62c8589060e029c5cf40d3819a010402e802701061a4c01d8b75026e01847008ea881a300ec5ba92530b11033e3628136819b009c020805d0106033c06980cd00762dd4068860b0c2e04ec85841fb825e0894071413b85362a3454b8b5b1c422e146a98eb50a9e04bc099822501ee03c40718061037e298c8f3813681a3009c020805d0106033c069829b1cfa3c245468a971aa638841128eb501a104de0f481e702d603a60ce836a81a7010402e80270536033c73e80cd121e03fc3fe80d30e46163c03f812d12a625447108b85183632cc75a85510a9e35d468d84ad0a4235bc4f686e914c9034e487805d0082009c041803b16ea1b3c76085ad01a6163c39285d11a4607a413782650fb5034e03f8f6d162634b469a8c7e819f0334020805d004e19fc349869f0d0e1a644878ec30e3e163c07f87fd0d9e01fc0968d2d18fe254c2918e2122063be2066c05d004e033433f86930d3e3854591890f041632bc7c38e85091a4542066c04100ba009c14d80831cfa033c06688331cbd0336322805d0c0e0a6c5958f47095a12c45918653019a28e42828e7712aa26f47b489ed09b62992067c05d053639f430380cf1aa6275c75a906d00e20346784812f151e038c6fb876719e9033e303831c819b354c4e1812d1ed23d52053c5a91e31020e02e8041004e020c3238693019a2e6a041c04101063a1402e890b004e00ec5ba80a702d60e3434f80eb033e0a62053c90b00762dd40418e85014e2ee41a78041004e321c69181e901d6098c030882d019e09040f18127174d033e02e829b0d3e04cc6b28952814f0e141c38c8701d5020e02e80411216009c01d8b75094e128c1a780a706ca10dc1c283870d3e321c04180cd8c0e191c324807f1e59029e01d8b751216129c1a4834f09460174020802706d611040ce82371ca6033432080a70c0e095465786cf20de1bfa053cd2303ce3a3c1178d9b009e029c5d340cd8c8e023e38f924d1a45020e44e876d10e5010601d8b750082023c04183531216129a041c0270536205c02080d1026e0334047802701060a6c01d8b75158a2b0c0748e21170a2f6c5f280a103f63f8c0f3819f033a0dac1b692311efe0e1410a8111094609e448687ed0d9e19c434b80cf1c1623342d9830f05ce034c06b83130aa22dc400e8468826f03340478083004e00ec5ba834d1746127c0f48385088103a602080d10106009c14d8ac51c423f8c066808f00762dd409b81e903ce067c0ce836b24620e1432984a3121a03a4067807900da18543048b68826f0104066808f004e020c01d8b7500c203a42518441070a0e1c1b28c871cb903a656789c3158a2f6c02080d1004e020c14d890d0d2e40746ae88cd019e185430489e9184629945008ad11e3646341ef839521962102068c0cd011e01040138083053600ec5ba8119068e0f1424f869708820e141b281fb1a4607a40cd8bcb174602bc7e5881705ce2b1456686dd1c422f6c5fd830b203a232c37f82830c2a18243f58f12819b010444b80cc819f1a5c14d87ed195503360208083004e191c34b86490c0e023c14d803b16ea129c75684a306a611041c38cbf158a2b345ed8bfb11961bfc47380d0811f020c0138041053600ec5ba844508de023c0cf81370d2e033c06680eb0c920344074805c81a31a5c14d87ed057e204a066c083004e04dc34b8041011e066c01d8b751d0a086c237829b121612543f680d11f3e1b740668144819f020c01381370d2e11bc742829b105a0e1c46680cf161a1fb485941378082023c137819f00762dd4742821b08de009c041829b0a6a243432387ed1026075c5628bdb119a20b4075d1a91139023e742808f02e6010401d8b7501d6125409b86471d82246a09bc083004e1a5c075849500820a6c2378e85011e0e1406787ed10262b345fd8ac317ca0e34222803b16ea1b7406682191ca103ae0208027053611bc742808f070a033c3f68813159a2fec041803b16ea3e1448686970dba033485f86fe819f01041a9890b1f09033623787fd0106009c34b8e8506da111414d806101422e8c0668c91158a2b3c5618acd17b6270c5f28bfb189e)))) (q (q (ReplayFast.packedGroup 6 0xee00580ad00fe00ec4838e871f820d22027c7d3154100ee01d80418fd63f1201dc00b00ba0e8c34f819101fa1bbc0f7845d1e95009e78582d080270d24218400d8e461c7c2cc86b48017047c0418041009e0034005802700762dd400987ed0276018403f807100ca079c0f4904b01d20674057836b16de0db48d18173102a1bc410a8ac5159e2e145ed893f02f21f3c34f854f0aa207540768d1b02fe116c4f641d58fda09e4222817f8d3e03fc291832b1c72374a0bcc5832299004e08f800d00762dd4237801303ce412c074819d02360dac8d182150de209e20b8d08901f22da209dc041023e013c041803b16ea2f7208fc041004e020c08f8aa281d3079c7bf80e8823f0104027806500e20184006803b16ea079c0ce836b1efe02bc0f481510016009c34b8083045626444c98c0f161e3cec3cd91951029013e0208083009e0034005802700762dd414d801303ce07a40c0819f033a05441b58f7f02e602bc2d5865302760a5c08f8cbf01fe2b145678ac31c422f6c6a98313154a04b48b88015125642242d1413b8082002c013829b01061a5c11589911866274c607812f061e0c7c409411f80762dd4006801303d2079c0ce836b02e6067c0208083052e3b04486871f0e46166427c40138082020c0098026809f003400580830082009c01d8b7508de0d0424f8441070a07a4009c0611545003604180270082181c0058013001a191434b8b4d18222a5c54887c90f7a354c6078815026601c403290412329003600980830e5e0032009c00d0106004c027803b16ea047c1a0849f004e0104303800b0536110440b8ac515862b1c5668e2117b61e245fd8313154a2d340b28e15164604ec0ea88750586031c13b413b8ca60e0c1c2836d17561d940c082950e6e0a444d190891845004e027803b16ea047c1a0849f0106009c00680410c0e002c3228697169a2a3414d8aa323b611045ad8bdb154a04bc113822b06da00e405880131731047e02086070016020c013811f0c8a2d345468a97152238846a98c0f05363f1c187831f025d047e04180270c0e002c164800d0106013c01380410c0e002c01d8b751c2a2c8c31e8cbf158a2b3c5638e211aa61e246fb811f06d60db414d8fe306260c3c8b881650275047e1b2819d04ee09ec10a9113023e085c5d5416580e60074283413b96de36244d4885f05221cfc43e404f8106009c00680410c0e002c23787ed0536204c5668bfb169a05e2006c083004e191c00586970c0e1c245488c0f151a2f6c7108b5b0fd2088a005c0830082009c01d8b750536002c303800d009e0594349817104aa082c0bf819d03a20dac62c8ea7048204ec25180e5111e0cb20bfceaf0fd61b3c3814171902e2b145668bdb17f6244437f84a30db23dc20b2c00d001603dc090819d18b10346059830e819f16dc41888cc809f002c0068c170242181c04180270536013c13d86cf23e9033642e90ae809f033c11b803b019a0dac005800d182e04840418041004e2dd406884a702ca0a6c3f58813158632cc07681210dba15f428f804f0416081c117863f1756166c80d404f85361fac4098ac3196603b409086dd0afa147c0b28277048617cc2e5804e82cb34a43a5404f85361fac4098acd17f6181c37f868f158632cc076857d0afe2b145ed89eb17ca2b3c49f8e21048605a40b2804f0c9105961c8864b02ca05fc00741658fd603b4057811b06b22ddc0b28a3d0a661e646a7416585360d8c4f884e705120c4a090ce151d5e2c8a068c0cf046e00ec066836b182e003400580830082009c5ba89110c920954445820b1d5e3ecc3388e0d0b3643ac12140cf807603341b58c17001a002c0418041004e2dd424f84a301ee244412a888b04161aac7bd8d9b048e015c8ac832e819b305c006800b0106009c01d8b75086e05ac14984a301ee24440678d2921890036041804100762dd4742846f086e05ac066800d01a2305c14980cf10ea0d647c340d180163a1421b816b004a009c14d808308de1fb44098acd17f6181c7844025964618cc1058ff6801b002c013829b010611bc3f68813159a2fec01d8b751d0a10dc066816b0c0e081c6ff867f179e09d40cf8c1f1fed002e0208083004e0a6c01d8b75026e0184005922f08dd002e01d8b75026e0104006819f033a066c60b81cd06d631642c48121004a002c6ff85cf225a387416e4025808200840078f75004a034209dc207048202fc13c41218b56082c75382411d5602fc010400d80762dd409b80610082020c013829b1a463a3c0b5836b001a003c92980ed02361fbc8d2404f8b3643aa006c137001a013a07bce15164618cc757820b03a23fda027c04f041a082c6cd40d18b9e44b2067c03b16ea348c041802704ce082c591891104a903361358170810700ec5ba80cd08de0d2424f80cf00c2020c62c80f7033a046c08e90a28107010406880cf00c20174013803b16ea03341a48eeb121e1a4c237849f0536020c5c3844124e204bc1b28385061e03b45d582e703363f2a068c05d004e00ec5ba80cd06923bac487869308de127c14d808301a211041b683850242181c7848a8d16b62e145ed822b044e15442a78aa5203a46fc00d8165017222945de41218d2607a469180a503023c745468a8b16b62e145ed908904a50346066834908de00ec5ba8121026e21d408d80d08243) (q (ReplayFast.packedGroup 6 0x3240a084a90746241c3f686e1102a3bb45678607243e339c050810d22550506064802f00160494231803f0076014424784391ea632641c881cf041e018410e86ef021a088c0a085950d4a07946e542238ffa32545678ac3138624fc6598be520f62ddc2be88f7198219845818316843b002c01d81f9243e4432107c00b007600fc09280c91ea6123c21c8236839f02841188e60819300bc092800b007601447ae83a30446241a017c125007e002c01d834d174608ec0fc86e1039e1fb40178f5d093e10ec21c88d11ea603241d982e515521dec771402f8476073c01d8ba3069a049401f800b00a200bc21d8b570dee08740ba8bab03ce18fc107847d075a2aaa107c6ad041e109421382470cfa037c822853c843b00bc21d803f0076002c5ab834d174604941d7847d1aaa0d9c554402f824a002c11d81f90fda073c370803b00a22e8c1a6803f049603241d7847d084e355401781e9213a015410e40c997460322125c03b17460d3401f848f08723d4c64c83ad128508ee01d8ba3069a049401f800b120e12a42538e8b08723d4c11bce61193208c6768874b028900be3a6802f0ba2235a0e7c00b03f204943f68815001600ec90f9026824b002c01d8f770746241c3708231243e08dc8f9823700763ddc483800b0462487c0e7803f068e049437083a3047603b45cb81130022201c7f38597049606043838a971522339c52b82570afa3c5433180b90f3e137c7df424b80762e8c00580511756079c0b790651cd20dac2fb8c7a847700ec5d18347001601445f6814d0b2e035c7cf824d056e0a5490a875f1ccd08de005803b1eee1fac1d14231801600ec7bb83a3068e241c370805b0fa6197c01d81cf17460d1c01f800b08762d5c09d8b97043b145c0a641cf801600ec7bb89070dc20e8c1a3803f00a2073c24f84451cd211ac1b6821d0142016c35481450fd608c40b582930fa603546f781e92386060440680370c0e194c3568ac5159e2b0c56682451c42339c5f28bfb03d646e437f825f0d1a040c12585a284631fac37086950e0a1e945468a9115162d6c6078be5101a313c3e5885b10be1cb40d98cc0843b00ec7bb89070016487c1d182118dc21fac77641cf801600ec7bb83a3120e1b841a3843b0ef6016c3f5921f1dd904962198467093d00fe01d8b7507f60f9401f80931796021c092834708ce2e5c17d92490669049601d803f179602bc005805107f601845ba840b077604943f68815159e270c3e24125807600fc05083fb001601441d181f906a61654682405b8b0e3cd201fc03f07f6002c01d8051024a05040e782370dc2016c3bd86910fd63bb490f860b0b0e086c79a41cf87f60504005803b00a22dd4219840b0776241c69f8f770dde1fac0868cbf08c62b3c5618ac7138624fc6598be51bee0ca478a88f705d6227c3e288d909fa38d20a0c00b007601441d181f906a63ddc2ca8d051a7d049601f83f10076002c0a083a303f20d4c7bb8595176205340a78633247a02fc09241418cfe2dd420583fb001600ec028805b120e2ec435a8f770bb61f4c23187ed101e2b145678ac31c422e1449f8cb3167e043478a8a5102821bbc913414190b6217c4f68a2b167213b202dc6e122fd00fe005803b00b61ae45b381f90dc22f64303803f1bde08ec0d181e0807f002c02d86b903f200ec02883fb164a205c5618be519662b3c49f89c319ce1b845ec8617243e181c5b385db0d822dd4219840b077600fc1a3849108c61fb491d810d06520b9c21781eb0462452412f403f828a1fac0768f150afa148429189e913e2289c57e88af23ca00fc02582d280b7002c13083a3028200ec5ba849d0fd6241c028842d08660eec40a8ac71bee016c3e988d701be20b40a78887243e161a02dc00b04c20e8c4838211028200ec5ba8425093a1fac1fd8051102a2b0c659843308160eec0e7805b01bd073e01d800b049205140b4816d03ba073c5cb85ab0dee37f202dc21d0fd620545668bfb158e37dc56789c30dc207ac6f780db045a00dc1318b97066a0a7402d82cf03c209fc14186070c7e1bfc44391470d1a1a049044263902a2b0c5f28acf127e270c6738ac51c421b8423192292372217c131832904be0bac0c081970f8a07844b5863f00f2001a131c10121ea1e04167426196ea0504216843311b505065ba84330282124c773414180762dd4219824701be09140ee8ba1001609841318f5d1eee0d4c0a084630fda1f4c39291a12475098e5ba842b1166227c005803b0746241c24e87d30dc21fac40b8ac317ca23dc2318b971f61098601d8b750866091c06f800b11b610bc1d182e70fa61972129c88510fe185c421421196ea10cc005803b116a084412380df11b60e8c24987d3085e0ccc40b423780760d4c0058051069a0d1c111d10d243e185c30581b184361a543e981b084371b7c08687ef102a2c545678ac30d0a24fc65989f113d215f42bf8a3d144e1cac3d1920309d9086617687e30651085e7108b5b04560c4c0a8827d071d00ee0058de5001600ec5c681f881df03d40778b6e842b10ec861420d8d021c120eac67f164a30420c7c4f516d905fe4f88a8482f30b9c846403b801600ec0c7413b86820fec0f48b3102d239a47f8858918f21d2208fc281212900ee005803b015a1fcc041c7eb01fa371a01dc00b015a00ec02083a30025) (ReplayFast.packedGroup 6 0x2c3e9805700ab015464840578b2a1fbc2c8858b021a002c3778463062a00ec1fe890d1d1639345618ab91966352a01dc6ef0fde0434313803b00d643ba028c3fd121a12a2009c1bb0026014402b80df041e03241a982308193043400587d319222b1471080c9120e3adc75a8463039d03263e98c91158e37dc5618cb307b6043410187210e4a3d443678b430fea194c80a80c88463004c0dd805100ae083c06f800b07b604341d18b7f04061f7422784630e421c947a8879915262d0c32982310876316414d901507223d345758af51c4224fc437872713b108c633a800b09523a9c1bf8e9e844726ec4ed907b05aa2ddc10ec2831e15083e02c83a306a6341202bc0130016053c1a98057002606ec028814f06a61fbc086800b041e241c14d81250dde118c6428f0f159e2b0c56392270efe270c49f8cb31bee216c5bb83290afe073c175907100ea41ea107c00b04061c843928b430c7219d41238243086e05f2101cdb30d661adc31787230bf639520ddc0db1da2051a028c90d002601441a980590c861c943918db30d661adc2fd84d680b3002c02bccbf00ab118c04087ef021a2b3c5638ce7138624fc3c48b771a362944195832904320bac68a83cf1e1636244f684b5191a141c0dd86e680a305340a78def00b200dc06f84630ffa2434009810d001600bc1dd889b0e4a19fc35c8db30d660a6c2ed84d7007f02046858c77149e0a8c14f89d71b4500be06f84630ffa1bbc486810d001612a47458c59047e0a6c1c887250c0e190c31d80810ca642046b884dd1f3621bc4e689d118361e2407d8c4a80270d340a6814f1da237bc02b802f07fa2434009402f869a053c6f7803701be118c3fe86ef021a00bc5cf87d31026489c5678ac310ba216c42f893f19660cac7868f14805f0d340a78def006e037c0a68ed10ffa0434005803b074600ba01dc62708c61ff4377810d0fa6204c9138c83159e2b0c563885b10be0ac449f8cb317ca37dc4d78b77043215f447b8a8314be279c290831707a62e4a017c00b0c4e0d340a6814f1bde015c01b80df0dde318c3cc801307760f8c5b283ef18b21294212802f0e422a4c74f402f8cfe1ae46d9829b0bb6342c5228a49196637dc2be85212029004e1a684a905ca10dc554400b801600ec028803f074607e41a9859516fe00bc00989630406053c6f7805500b2083c59e83fb1559083e89286450d661d52101c0a1167a2e8a017c02f0536002c377803f00ba00bc34f83a300760d4c0fc859516fe1f74028820f0fe61ffc589820314a62c5c10e8b11161a275c525830f0a9e154405d84ad1ade34ec084845d08c22aca10ec69f16261bbc55291bf1ade34ec45281090206118412890f523b9080e34f8e21170a2f6c187831324ba153c80e8aa5237e02ec20a82f90502271454d89f100da0424101420f807e0174017800b0dde1a7c01d8353074607e42ca8b7f0fba0144231810d1cfa083c7108bdb061e40745528cc31fde2c7c58d893f14ae0cac6b78861173d083e0058463007e00ec1a983a303f216545bf87dd00ba00bc02889db162e0cac883829d0eb2217c4048b1113ae0c4c783827d07f62e8c17242038c1e42020f2c281059d05863758d1082771b7c42b403f8fd6002c377802f0076014414d813b08c6043440992271e1e2b145678ac310ba216c42f8e21127e32cc5f2832906562ddc2bf857d11ee466c3308db902c200fc75a81ce82c30a74175802f001600ec02883fb069a2e8c17282b1207609f44d78a1b14be1e8c25d8abe827700bc005803b00a20d1c09d81611da6080c0f283fb1746053408b8b97005600a4674420380760d1c7698963022e37ba0f2c7eb053620345628e211d6a2b0c5f28bdb170a1bbc34f901d154a3a2418985511fde080c14084c114460b2a09dc03b068e00bc14d87eb00161bbc028813b03ca244442b843083cb1fac14d880d158a16442c581e504071fac4068ac317ca2b145ed86ef040623e48dc8d3b10be083a101c7eb101a2b145ed86ef08ba1184101859d041f1a646dd42038fd620345638df715862f945628bdb04061a1c10788f1118e21746db420f917e238c43f887d07a2183c85742038fd620345638df70f122b145ed88cb1aba36ec4518ef90c1e451c0a48504827700ec1a3802f00160fec5d1813b1eae1bf474c84a71e52322a09dc03b17460fec017829b0fd6002c02889110e3616442c5813b03ce1a7c0c0880d158a2b0c5c28bdb21122ce46858dbb09ba216c1568a6e83cb12bc8af41cf8f9e1fb44078acf127e2b14194832b1a3608641508f0b1b1212ec8af41258fd60a6c4078ac5159e2b0c5638cb317ca37dc092416180760d1c79a4125927e1bbc231810d14a2441c70591b911ee3c3c1948d1b10b6228c6dc82eb007e16046a1891f20e212f48af403f85d643d43d18fbf147a0d8c4f883d102c20dea017c00b00760144092802f007e0d4c064c10d0dde1fb4231877f102a320c5678ac3054624fc6598be5065208645bb857d237223dc17586610191050630b868d0dfd03264578afd15362a744f88835097a298201fc02f00160494231803f007601440648e8b0746241c3f686e1102a1dfc5678ac319ce24fc6598be5220e46e442f84630dc223dc08683290afa02ec20a84cf062e2bf4580896d191a065c101825e8193049401f800b0076))) (q (q (ReplayFast.packedGroup 6 0x2404311907911b9031e34a8c20812f00ec04b86251131025e04b867f0c4a00ec1fe80c7017f01ec0998c33152242c204bc62500760ff4063807b07e6025c7428ebd165208241f38c590776302c74f8245048e05440bb813312aa2fbc0e081811b3602fc00783590239031e60586251dae188c3f7803b07e6025c7428b2904120f9c62c83fd0776186430686dd03623a7c33f8b2510262b145678ac3018e2e144e18cb3028604920d8c5a50b4e1bd45dd40978c4a025c0098ed6812f1b84312803b07fa01ec04b86bb07ce316410740978c4a00ec1fe807b1546302a01dc03b18160c0c0d8403b981606c471582dd00760d1c36e8c0b0fd606c43118607102a2b0c659842301be025a01dc6dd18161fac0d886231c5600ec65f8423018d06c63128c0b0c0e24040d887eb062a3b5c0098215088a3a1440a8849158622745f29254862b18946058e2b03621fac03d8315102a314c04d4315920246746cb8eb08363302c0d88f5307220c5218ecb5b23550c56311862511ba1e6430c860d0fd61b7440a877b162a2b0c3428cb317ca088c4f88b01147a086c18388f112fe313a183c7571f2d086e2bb857f016a14ca0d8cc0b0c4a24040d88849060e237a0d8ce2b1816189448086230c32183410d84a11cd206c4742421b9c56302c31289010c4618643068a990dba0d1c3bd821b22cd0c1e33f82fb8fd61b7458a425784ae3ae40f68c6685bb0a6c164c07b15410b0e3f387e116f1025e2c3814b012e2e5a15fc6d10d061c1215ec6dd1b4d0a5e46f90c911b50a569028ce50aa1087610182d5043a0b4a142c0f31a161a1c5d242679d8642f43178db284c71fdc32b8d3909ba29944f88b01147a14cc2a182630a0628e45178cdd1aa6270c5f28a6f15e2099c73b8ccd14ca26d48f682af07ae43f416a887f0ade0a149048db911e1099e32b836108a20f04479887f117e0c5a131c06700e647b212fc05d0a863be430784ff0bb6002c69c805d0a4a0d145178cdd21122bc40c0825f120604e4671812122ba05b48a383bb1a45097e66e8af1145e42245f28a391aa61ba412f85710fee2de4096826180ce453a12fc60f1b4a396c2258451079a21ec67a42518c1e42246a8424d8aee294c52a8b850a9a2e9430789f68497148c450824b0c1e136c42e89f7163223c2125c8a105362e942a68a4514962f9453f8b0d1a760bc446384511b6d090663f8d2d0a463be211fc69f045640fc2a8423194462722111c6190c1a2992107c89311bd08360a991e6838f11ac19a83a7094d05663f791968287183430c87ef00d201d48f687d30afa204c0828acd16fa2fec1068a62824b1f4c9028a650a9e148c78d40c7959a2fec5618be51966002c06f838b0b0e031c33f86bd0dfe181c312809718be051c569808b040e0494222848d09221254627824110b21e5444e412598be06bc0d4924a812f161c04b84c9028e14740769172818f161c06f8ac319662b3c6cc80c7028e03b462f857d09921f42063c38b01be002c0308ad3012e3e3410381510f2a091c24b848d086e316424d924b02fa06041db85cb113a0f6c31281c68027002c009803b03f100fe52b8c0f0afa204c28f8b250ac500ee36f810d08c600ec3068b591ec100ee08686df0fde118c01f8329221a2c5440a8619159e339c01d825a80b31e843d58057902615f452c8acc8077196c540402f869a00bc0518055002607e43f7800b0dbe00ec21183fd12023a2a02ac0df0b0e053a01fc6df13c2277c52c899f17f62c6c2be825b1bce23dc2678417189100ee23186df021a18946d69069151a2a5c5488a8b19ce295c5f2825d04b615fc2be87f5039e23dc8838183082e02e442d8d4318b6247c3468835097a05642e1402f802607e43f786df0016188c1a681f91f420ff490c92171d15004e086800b0026018401d805d07460d4c2ca8b7f0fba00bc04480951832028c5cd82e31bde1bbc2548e8b029610dc14d80c7007e19fc3908243152605f201fc00b0c4e35c426e84df140a2c345258ef0805f00ec2ca83a306a62dfc3ee805d00260184086800b005e2e9c5698097175a113c28d83db01aa031c23187990e4a19fc3598c770546088c5ed8a05095209041bf817c805f00ec2ca83a306a62dfc3ee805d0026043400580a91d26052c6f7820f005e00dc75e8bc70776226c449846317861ebc39288d50cfe36cc14d85db007d00ee00980550146016418a84630dde02246f78c190fde043400580570296032c09287d30076204c87c8ab8824b1adc2b1405580b2004c02a8ad30b222eb406a80c702861adc0648247024a10ea0a1c0590026015456980af23aa2b145678e21127e08fa02ac14300aa162a0a1c013001602a4749814b00aa037a02cc7ef00260d340a1813d00b2296c567823100aa1adc2b186ef241908c60098143069a475435b80c9024a241c6ea40598026050c1a687ef00c204344eb89c3127e016456980af046208fe3e9810d0fde08dc2318d1b047729445594231846e002c35b8d1b1a2a0f6c064c90d0c861c9202ac00b0fa60152009c10d0016004c2ca858b0b221fbc064834d01021f4c6488acf15862b1c4e1893f19661e240b081cf04623cfc2d14231846e080c11883c3198108de22c8b5084630b54169828305020a7c4ec84591981080e1e78f62839f1484372857c8193004c2ca85910b16) (ReplayFast.packedGroup 6 0x20417b813312a225546e08c8117de26f43c48acd040603f43ef87eb0dde06d44088f6d18d2141c39d892519ea095e0f7845d04b506d630e805d010204cc6e08acd0fbe25543c489a101fa26f44a88cb31902254c5ad869d1e2a095c69381b523cd139e3488a6485ef016402e809b1202002c21d82f689c71d443c842f78d82237c46d8e7b1f5a399202cc00b0102017427180590c4e0f6c65f87ef158a2b3c5638e2d13861e246fb838d1d96141c4d09087110e007457c90572072229c2968a1d0f7a1eb417b89e485334154497405980ba138c10b890d05320df400987ef021a1bbc2318cbf19062b3c5618ce7127e32cc5f2919f04b60ca40b08431220e07b402c853310d60682271c00b01020174271862707b613aa271c4e3042e002c040805d121a13ec2c58ed705361bbc3f58817158a2b3c5618ac717b636644e18be50f1240744d084fd1242141c28284e70d1629942de88cc89fb0174040829b102e2b1c3c489a1158632cc56789c3158a2f6c3f586070c3a1c94531867f147e3574693821a89f7138c14d805d102e2b3c6a9903489c7002c27183db0c4e017404084eb8536205c5678ac713861e246fb82d31f9e141c2828b93110a451468f84c300960e7c50e89ad056513a6079812c89cf13745728ea1199d138e0058217121a0174040829b15420df21c6c29f1d2d071e08c846f068e12947568c59074e071c6ad87b31e3d0a66005805d01022a8a10bcf5b00ba20545668bfb001600ec6f341a9885a38320d3cacf102d03d68c98d3680af1abc35186b50d6e13e433f80571d8203d40d480ed034e2e3c02e41a98016069c23785db00ba09e40f5829b044e26444c98c33181e2c3c6f58583157643cc6c987e5101d069e2c58119244103d633f84f90d6e1ad435180570d5e3b0407a821700ba06a414c84eb071a069a14cc67f09f21adc35a86a300ae1abc76080f5218e085a0d4c5db01da138c2738605025e122c1c98953079613a20d3c4f90352069c33f86b70d6a1a8c3578ec1042e06bc0f58227132230cc6f5858305310e3627c867f0d6e1ad435186af1d82085c2ed838c89d7085c2ed8269071b11142738486842f10fc14d8b23033e13ac10b826984ee09a413d4217888a338c24383f51422348c1c6821689d7138c02e42998d6a13e435186b70cfe0a62274c29b16b638845ed8227061e232c332846c85330a6c02e85db09c60a6427387eb041e204c6e1831e89cf0a6c5088a1516b62f6c61982270456232c8208303026637ac33291c085332c8c514819f0532244c20044e38536431c591819f05320eec2458d871422285403280711c422f6c6198c0f1d8a1e6c8209195102503d602e86b50d5e015c76084f90b163e9c14d87eb2326121c69b819f0d85015e35a80f509c6162c02e83470296053c076811315aa158428f829b0dde1fac02b44e389961ad226bcd5f012e2852265c05d098f1fac25fc457234d12f62c58fa689770f6462241299912115c37787eb132e283a07acb730d6e1ad427c85db0cfe376411381ed1b0208ac0d9800b0972055c07a806314c6271c09489531c422f6c14d830f17ea0be2152c3c3054a0b4a25cc2270456360480341a38346023402f44b7816204ba25ac00b007630e200cc37500322002150c2a100d20b4a251c5e50a0912864868d32893b448c54b449b869a129a24bc15507962fc40e24495920628a45d884e08923191c47f848d176e321c0f485ab1762211c2ec889d0a1e1d1c928448d8b52191c3788a088647374c19283230ff6042c493447793da3054494852522f911b620980b71829110e22a8a3a851f04cc221828f0f0a1c2454b8c2b173611a6099812f01e21166130903c851f04cc3c2807f051d110e03f8784888304bc09980f104c110c637788d2885f2e5c5f6437386e60f241e68b9b0f9e0dbc712442d811a066c0f3442b9c52109e08e8426802f005c0424427823642e21b9c36f06e60db41dd800b07a60f3c213842b1736002c11186930f9e2972215ce85121a129c7708d7d0681109e00583cf07a60db41dd842b121a109c7348341094d109e00583cf07a62e6c00583d3079e109c3e787ed21a64632215c00b07a60f3c213822303f21f3c3848b61231910a614d83131db204ba213c6930d3e24347ab80ad121a00bc7ab4425895e1d0a211c4870916112c1e68cc0882b136c2ee8504882301741fdc5210dc634b21f8c2eb12790f966718e2e87bf191c8c243d196b62e14113854b0cc608121e2c3bd0911005601c89d718560c4c187848b090e0dbc00a80b3155d0ebe1a983959772344c7a9438788ae31921c1c1f91a390dee03b86d483fb167c4218ad1140e24644f288a90a6207f4333436588aa313a199c45518e61c520e0c7eb0381088e111805d00761fac3118625232e1e2a198c3570f150cbe06f814684471b7401d832f0e0a1a0411186230c4a2e9c1078bf716750cbe01d86230c4a06c2196c3cb077e33020d8ca97185606c218fc303026604bc037831581e62dba181c06319990b763f387e11249083e0a18487216e122a106c67f0e0907667ea8b7883830f547d241b19a6e1e2a0bbcb5b1c422e141138f49062615442a787410982198c8294143877e433a092ca2314ca08342604097981e33f201dc6250076025c1f38c0b03b2302c04b86dd0fd6189401d8b291e62)) (q (ReplayFast.packedGroup 6 0x9ca11ec6bd047a321a0eac05d05360cb40ea808d10ea38341038ca1070a07348a1432d8802047408d8e0d2172003c12a8169188d075648b86dd0fd6174c30391f2801b13ec25d81d500360cb403e83ed00360cb4360805d11fe237c46d88471cf619ec760863b001912ee25d84fb860a017225dc05d03aa1b0400d835b04460ae636e87eb1bce47cc54b8c2b0571116603e83ed87b2361a15cc7c10f9a01f415c90a70e590d6e86e82b7023a02340cd805f02ea075c714820b041217ec18581370b56172c5d541d580ba0a6c1f681d500fa48ba0eac05d07da0d6c0ea86b70536006c86e80ff0fde02347e38ac5159e388449f8c2b062609f422a832b09060a741dd82e487db075402e801b09860cb635b90dd011a066c0ba83ec83ab01740ea832d09f612ea196c29b1db60cb422c8aa28977017414d81d51db6006c07f87ef10262b145678ac3159a2f6c6a9893f185632cc5fd887b24c2122c24091fb057e27fc531868f2319083621681e71c1a3dd40cf86bc83ab0a6c02e801b041a188425d8aa323ea075403086cf21ba04740cd81751c51083614d805d0986083227dc05d098701f4551420d8036100400d805d0dba1fac8f988130c0e2b342168bfb1c1a08347ba432d8c42284c50a8a171bee303c5fd8815102e3d7c78e87070f92230c341868f0ea621f215cc4870916112c19641a381be091c1038c190412082c12490dd063205b418580e9022a0ae42d585f5034512466378dc10dae2b348e944158c8e1c7a1f6c19b02b2338c0eb80f7065f08b40f04319848e0924104903686170fa41fa836a83af338c08e8d9a8083088c6764027922e174a00dc05d0036009c1eb92410036009c1eb805d235e006c01383d700ba010404086270631010602081190036009c1eb805d065e162c0eb8c95159e2b1c4e18c2b0f12120c222844b08a20c2c0a3839b1f3e0aac70a819b20910c2e00d802707ae01845e582d520f63f3c057830a8737162c0a38f9f0556066c1b383690806079a197c01b004e0f5c02e83238c42122c5098a15142e37dc6078bfb110e221440a88170e0e3c7439c85b90fc21b443a94319992a1fac5678ac71c5a270c3c48df705a635dc53b8507110e46dc159801d2132415a185c28319820e6c5128fc283af1adc08c858b09c219dc197415984923dd40b6816b023a034e7608e28810f325402e4027804e01745fc801a80b31fac7914033902e3cec3de91de804f006c013805d02b2006c013808107aa01743f588151c5a0a0413f8283159e2b1c4e18c2b0f120b4c241844b08a233d44d98a211f86137426f82b2804f017400d803300820bd40eb805d003600cc02082f524be1b0406f80d3010e0d5c3f78cbf175e2b145678ac307220fb471089c3127e30ac6598be503be2e8462f81451b3a110c0308bcb14a2120c05783c9004e01641748325058a0c2a02cc9e721ea2b74168830b00b20682013c7ef14a21f043e6802705d20c241408322804f43d401342f591fe0df20ebc7eb0dba205458a8eed159e18246158c931f51034e08c925f0d82037c0eb8087175e10d41f6847301a5021e7ba8247010e082c1048d2522f1075e47f86470d6a1c7c760805d02da12440eb83ed175d075e12482451c1a082c104819b04aa1612020c04100b900ce02e801b0536205c5678c2b1bba00ca02cc31923f500ce02e801b00660a6c40b8ac70f122b0c6598acf18562b145ed8e2116b6046402c858b0c8e1fac17a832f203a1054283850514ee136c261817b061e2cfc36780b71e22075c11444c38536130a1cdc2d505a6120c140839b2151130e2458487077a112c559441580ba0a6c40b8ac517b640743f58647158632cc7108b5b082a0594068817b061e3b142bd86cf016e0bcc0eb8ef90b6a08a220ac05d00360a6c40b8ac517b640743f58ac70f122b0c6598acf18563884245848719260ef42258a25148629f4559800109be140c2d884c30e5218ac20a821a865f162c35b832f226e2f2c0b68f8c85eb01743f5801b102e2b0c6598acf18562b147108061029201b40a384831f3e0374222845108960c4c0cd90f51bc205ea02cc01b00ba0a6c40b8acf18562b345fd8ac517b627ac02c417b82ca03442be416581760c3a02cc6dd1972324c570403380fe2a8c02e401b80160164019817b02ca006c0dac6b5120e162c54f401b82f6002c01983db0c4e016404086df1b5a30345488a8f19ba37dc2838887003616fc39e8379201d05960bd800b00660f6c313808100ba06d4614892f184e25444aa8c1b17de26f43c481cb05aa3edc0b283751dde16fc2618a1d144624644f28fab05e906d60bd800b00660f6c313808101fa04c44aa8bef137a1e2449081cb05aa0b4c7db8d7714ee059477785bf213505ee02c805d01361fbc005803307b6189c0408e2d197e2b3c56389c30f1237dc28388871dde00741bb85bd201d00ce02c803302f60d640da4467903a43b411b435980ba1fbc48082990d6a162c7da8af30ac50a66005803b221506d6005817b00b224041be803300ba1fbc36e8fba82f7017401980591202002c1ac8299072900ce02c89010016017404d81b5068e3b5c27586b50b161c847da8a930aba00cc0bd8467094a10ce25384331651119e233846b1cd22ca47a98849071d13ae02e809b05ef002c01d8210836b016402e809b0016) (ReplayFast.packedGroup 6 0x3425040b1803601740068583176e0a6c3f58813159e354c0588132836b00342c186b7066d021e0438acf1aa630ac24583bb05c203be00686430ee600342c181e72096066c8a6802789ee2a9a00dc01b00ba002c01d809b05361fac36e91f28037068c00d8026810b410409780f90109006e00686490036161c08c80a1028e3e7c0cd81e707f2338c64e401b80ba1fac36e8f310035009e09d805d0dba009c07781b51bce1c1410688cf18662854649420d8b5e003453e8a870c5a168435041b5952e2a446a98c0f119e4782077c05d0fd60a6c077881317ae0afa09dc00d0b0e028406f8119028d03be02e87eb0536204c5668bfb15862f946598acf1aa61b746f388cf0e0a290c81985e10bbe23c4450821a804f0034324805d014a10041068137004e10d202fc00d071500be006878a8037017436e87eb001a2c5440a8eed0d0a1a445618cb317ca23242f085df189e23c42bf857708960c5c0798b0114821e9c299400d80be085c00d802f01de002c00680ad0369017e00d802f01de00340568358803703bc00d834100be04ec135421780ba003407782f682c32d8c09a413b81de00bc275405f81de0ae4005402f80be003410b810d00ba1fbc09d8fc7158632cc0b080ef003600bc14d8ac517b62a947108fe3159e24fc231901d08620864633413b81de017c02e800d0536085c00d802f0fde04ec1a683fd00a22434766849a842f03bc00d805f069a085c135c58b1f4e3e7c04481170299087e5b782c2842f017400680ef001604d404bc0971521077e0208c9683b3060c03584df126d069e06f84bc826b1b7c11187068063115c01840ef80ba2fe40064031890e301c50a87cd0f82303c01881d880bf017414d8a891bca0032018cc3f00e603bc302400d80360034018803d869a085c10f4031801a006c02e81a700be0bd410f834308aa1fb440a8acf1856120c1dd83d91746412c0ef826b00623e7c09a82ab033610b470a9048806309ac02f801b001a087c02e81a705ea0d0c2c584550fda20545678c2b09060eec1ec8ba320960f348568ac70f1224fc0a3803101da317c13683290656004424c803d1b1109ae00d800d034e017c17a821f00ba0d0c2c584550fda20545678c2b09060f641dd8ba32096077c1e690ad158e1e2449f826b028e3e7c06e819b085a398423a8b2684d703b462f826b16ee0ca4195801103ce27b41758b6f007b181c26f803d0a09077e2c586b50965017e02f81a38082017202fc05d034e017c31083230fde20545678acd18562fec0d187b5207a3c7465c84e68347006c0068ba30d82497c0d18baf086a0fa409b8bab03be41942f9916c8647017402f801b001a2e8c1a1809f1f3e037c15b819b06460eec5da842d0a4e0b920f9d0211bb9017e0f9805f00361004006805d034e2e8c303860903ce497c22a8ddd1ff2285460791d280bf006c200800d1746046404f8f9f056e066c216805f0c6e1dd427943cb92260f2a207c29b1d6d069e02e8ac9003600341a181a7043f162c66c8c9f01123e7a0d3c05d001a006c020809f0536087c06f400d80ba069c65f800d0016069c03e8eb2834f00340d34355868211bc1fe8354881b354c615846887db1f24899400d80ba00341f0cc95159e354c615848709162bb422583cd0f0d0f2e51484f909c108f6564805c801b08f4006801b00ba018403e880b0802079c825819d09f21fac058829b11fe12348d185ab06d6211c1dfd2111fe502c625d8812801b01741df80b1001601f401d800d01fe37ac24884b4877f02c40d3c05d001601f4551809a816313ec0d38459034e188402e800d01623cbc0998aa10d0a1a444aa87cd0f821e2477c850481630034310805d0036019c03980b1102a3bb46e38acd0dae15cc0798bfb1ee624ac32a8f1c81630c8c1e683c10c4202c478e87070f6a32e4348856d0aea298c2d18605025e2df46608953081e103449e40b1951a2a5c5488b5b1c42354c6158c0f025e122c84b8817079a1f048ca84b7016602c4348830912ca08820f9cced00b9069e00681a7044601f46f58d871b0a254c61983bf0796112c5ad8a9113da36fc8f141a780ba003400d81a71b0e04cc6c2839312a637042258b5b1c422b344ff87df06de0dc418482210456196c05b8986834f019c03981f307da0f840d344bb865a2b3a1f6c8151dda1b641f643e18f821f343f282dd0e5a2de4501892b096e1a4448a8707151a2a5c5ad8e211aa630ac097848b090e02c4059839304420c241ba83e0896f1c245468a9716b6354c25b822683e701cc03386090c2a0fb43ef8815102e1f340f943ed958a2b3c5ad8e211aa630ac097848b090e0e4c22589ff06de0dc4184822b01662daa0f9c7e505ba1cb45bc8a631256245434281f320fe1c120d3c1a7065b354c00a812e83ab18ec38f400d801a002c03e805d03aa0aec04d41d5801a0174046c4c30015003602e8ac9003600340ea808d057301f411ec05d01a71fac722408d8d6e034c0468677085a42e47068ca1070a05b4760842a81a71adc1fa8bc30616107c35f82431c1a066c0eb408d8d6e034c7068239011a422a069c23d10ea328408d838502da034a11ed1ef2096090c83e838502da1bc4671915d03a209da0eac1d504460ae402e41d580ba07543108cec83ab003400d8401047a0cb40ea843d175e338c15a819d10da))))) (q (q (q (ReplayFast.packedGroup 6 0x410484b821f1f8d00fe02a8009000e017400680850b061bbc22b87eb007e28546324009810a1adc006858300ba099c094803d120e1fac14d8813158632cc00486cf0e223b04262809d1c1a024428e811d09b202c208ec46f06820adc08e833c813b003404285830acd002602e8129007a0034042858304ce1fac483829b10262b3c49f80550d6e1c745a1820b013a03fc0048e0d0122458c247849307120912004c20b186a091c21b848f1e8609e4004904e813b003404286b70b061c745a1820b0c5e04a402a846f06823abc13c811d0236143470681ab013a30d463c83e3064104a60948085001a160c02a86b70276028c06f85368277001c1ec83328253017402a800707b20034042858304ce1adc0898ec10de2244c262813b1c1a0adc08e8d4f025215743d881f282770034042858315ed044e00383d9001a02142c182670d6e017438e86071686082c0898e0d023a09e413a844519c606046328913087a284c1228bef02a20712089c20b186a091c0a883850916338c5098f6b1d5d032e760891315ed015604286b7001a160c08980df0ac60034052811301be02142c1814700aa191435b871d019619c416f91ba8227002c6ec80d7801a021432281b4810b017406b816101ae1b7c02e8085000e002c1eb8c410276077c089848b142a285c6078bfb212e205481882dd23ad044e00680a10b0e037c0a38113172e13240b491990abd04ee0c780d681c3003426480e1239d035e02e8041010a002c02e80d7000e0f5c8d740dda1422b3a06bc007010a002c1eb805d001a04a409d848b142a30cc60790971faa1f7c39688cf0b0e028408c814701ba035c7cf82ab03360d9c1b4924b04f6100c33a8e728277002c042800702762bbc36e805d010a001c0068c950fd633b417d8acf1586182c30b817f1aa632cc5f286590cae233c47885770afa28b442d80f909d90216042805d03461fbc14c81df80ba1fbc6bd81df1429068e0d182870686003402d42b999ae15f2143c08505721b7c14342b9810a063c00541f383e62eca0c7c0fd0dbe0174003818f180e115c3f584f50572182c30b829b0d9a05fc32d86591a02440447b42b980ba001c0c7845709ea182c30b84870d9a28543428c0f14ca0ae20d4c09109de06a2143c05d0446001c6d68a971522354c6078e3d20820c0c84b8b6f05863bb2042c1a3010907ce3dc833e83530adc08e879c810b021400581f303520a1c7cf800d0b0e38cc30382df08590a1e042805d03521fbc00685871c660a1c15d82bf195218d40cf82df1d1d0afe0068ee28577003426480090b0e38cc05286070a3a1ddc16f910f09ed06a627d8085810a06a215cc815212e0b0a0d4c00d06860e2a042c05d010a33b4003860b0c0e017400582fb192a2b3c61582b909163ea41dd81a885732bb4211423788963302042c05d19da001c305805d00163d6c40a8acd17f62b3c6158d53158a388400686dd05f619fc11b848723ae04cc22589c7172a021211bcacf1856001c0058aed0c16181c5668bfb001a0294598835b19c608dc2458487026e0f34225843519821be2136cb31085508de18582090d7e090a106c26503c1077e607918e832f114c7d24129888a48fa077c3cd091502c63f780ff0afd021e1ec91ae806701ec15d402f8fde0a6c2108812803732b424340078036003402e87ed046e19fc003800b010e0834231810d0dde004c0ef86b50f160a6c5c8880f158a2b3c5ed8ce7127e23346d5883b13b1001e11b867f003601743f68455005e043437780ef09f21adc2ed8129191228445078b5b1902306c2fe8b9d06560e84023875910d22b74572800712e23d240cb402f801a00cc2c3805d0036115411b867f0fda02c432184f90d6e1ad42ac84871422283c5ad8bdb1836357401791930f922374136814701da317c7c1832b0022374c05b822684db00342c38fda846f0034043858703be032410686ef00360434231805d0fda09b40178fd1141e320460d8be521c217f411b832b0432441c6bc8665030e0a8c0d08b0715ba2a0c52f88af0f9209c2136c00d03be190c043858700360174050802f06ae053c0a692430755083600681df010e006c02e820d06620e2a0efc0ef001600ec36e805d0602006a077c05d010e077c058c00d010e161c00d805d008238cc1ab802e810f006c0568033041a002c11184088067006c0568455006600bc00d80ff010e01ec1ea8c748067006c2048223003603fc019405784463fa2019c01b08aa1b7402e87ed001a30b452d8a97163e15fc2be8de70e0a133c058401b803603bc00680330c86160c06484f90ab2015a00dc0ef001600bc03d805d1f82006a10bccb30af103be00680330b0603bc35a8b4481df01743f584bf003501a64e282f8806703bc275805d003603bc0058217026a2a446078a971b322a345ed8b5b04d61b7c01d8697053635047a488cd005e425c0198f3105ba24ac56b818300d23a6c0e1426b868e00342c38bad1e9e015210dc3410dfa129c2358f52842f006c077800b0076442401741b1914a0be2077c01b001a03bc0d8813481df01740778c97003503be00680ef0036088c8d68f2681eb115c3708dd081df006c02e800d0fd6388c34e90db194a195c80b80b18bbe16bc464401b801a017400d820d01620bd41c587eb06860a6c07a837d001a028444c80ee841b) (q (ReplayFast.packedGroup 6 0x120c5df90148133001c07f87fd163a39dc4a9895112aa30cc5ed8c1b19662f943c48a150656120c1b9809901a2037c26e90cd0a8a15ea06fc007056224b43ea40d1800e36ec34c90af11e621dc4634099800e1ff458e84df0af602646dd85450a05026600385430a05024606c8276810b0214003800d008b1f4c7a2800a801b0d045cd905d000e0a6c005807d0c4e00343498f091ad62a3454b8a91170a354c66e8e31025612c404880450a0902460038d771df90036003800b0c4e01f42378341121e3d5c67f84a71a061a7c1dd8b65083e107404880ed001a04ac6778d768123342419a4085810a013e0038b3b009e2b3a042c34517361dc4631877d16be1164042813919c6024406580ed1be60d145af8ce30196240c04c40cb8676356c17e88048133001c286811b0132412c5d88853056a0dac17e88b30f7614ec23f409185b239641854085800e2e6c14d80850d2618847848f2f065a2a5a042c00717360d146318459010a0a6c5af877d01221a7c21f80cb01be11142438d850c0a28440338e2101a2076a065c0ed0195037e828833b1ab60bf417f8c7905b60b5c074800f06d618f40b7878d071d032e003829b085204bc3028953089611445ad8b85047d0246048844519c636140b58061186a412c8d14091a0a20244591812103a230d2062cb79140e25c4568819906ba0e844414091812242e408d82071942493413c40918d661a9c7608eab1646109a027c0070fa60cb4027408585360c2c2389047142228547108c33061e0b9c815833b189a1cdc02f406382ca0be202fc3bb00ba100402f840b0536122c6c38a11142a01cc7108bdb18660c3c189904104c226a44e4829105f220cc8b0405f87760c2c02ec07d1b0d00be0038523114229fa006c00d0255009e0038627095e2e4c69789b6801b001c4a98955170a2fbc59c81891de1002622588eb11ca330441988811bee2c2c463400780be021400389070019001e02f800b00ba009c3f78009000e00bc1ed829b101e3d345628acf158e38845ed89c31bee3f8c552901d007b0a8455b8b68806700cc005402f80be00bc01e800900ba001c02f829b0026009c3f7810d0016118c83486ef1e1e203c5628acf15862b1c7108bdb19ce24fc5f28df706262a9412e832b11ee447c1ce90ae805f0174017802680bf08f4013405b9bd20882006c00d1baa001a013c00d010a160c02f80df000e01743f5802708ae1bbc004805b090e283c5f288f910be23dc50a8c0f236a46e45098df7142238845ad83d9202246ac7f785b90b5e221a02dc05f004e1bbc04280910d6a01743f58007001200342c1800b0142115c02d8343090e0f5c0898a0f14261f343e08c8117ca26f47718b9d1b5e23e45cb8b7910be051c7cf8037200a07945b7405f804e020c02e4027810a024435a805d0fd600342c1809b004e017c1a180631a6e28445098a1516b637dc60791b5101e1f04065871d1d822bdc7cf813d0189032e004800707ae0214006860716863e4c44286531b9e34e2062c00d010a160c003805d0e3a3b0426284cd0a3a13c43c7406380be0d0c08c8085001200342c180070c8a028489b871d0736338c137817303c1009e048805d0136001c01383d91b0e122c0378063142a30cc607904112564782013c091010a1ad400685830c8a44dc49c85a70b4a021435a8009001a160c57b855d1f4614fc062873319e6009a048c00d010a160c04880cb0996037e1a38ffb001a02142c18fcc8197024414d805d0fd6001c02f8343068e464c6af409180120a6c02e87eb000e3f1c8178ac5159e2b0c0658e2117b6354c5f280910606391c187901d154a410471e812f063e11bc1a082e716fa03b44e48a631f621ba442e8799036223c206bc85b23b1032e00680850b06001c02e83cb001502c67108da2813b362c4be8ab6807f21fc47088c6802736045c1901c801300340428583000e0174004801301be383401b803f00160f6c03d87eb192a3f045678ac3158e099c6a989c317ca37dc483812d09d23f3c1698ab701fe24ac5b789b5205245a441885a30dc6448201fc0b100ba004c06f80091b22035a009c0850d6e00342c1803f013a038413580130195038604e805d0fd6002c004807b1f3a0214006803f0d6e160c065c74f1d81027604e80b1800e00241eb924100b9027601f8085001a160c003805d0196099a01fc05d0012021435b800d0b0600fc38e87eb013a015413580fd16562b2a01fc00700ba00241eb803f0fde065c04ec0850d6e00342c180d70e3a2d0c31c820b186a091c1c28ab102f900fe004803f013a02c4070811380ba001c22b87eb23263682070c085001a160c07091cf172e144c0a340b1801a021404e8645001203f459581311866285469b403f8226035a004c05d007e02140048055034e47347ab4055815a004a01fc00900aa001c1ec803f023a037a01fc0b10d9e01540048007010a1adc0068583007e114c6328a0f142a320461990e103d61c5405181bb048e090c1c2874f02f902c600480550162037c003812987b2047607e913081630154004800700ba0034042803f08a631945078a151902306c5f28c0f0fde04341948219236a4984175809d1686194c377900904b631ac396409d810a1adc00685830e3900fe0048085034e03f401f409180ba001c1ec848b142a30cc6078e3d0606) (ReplayFast.packedGroup 6 0x8b4048400181320d1422c829b0012111467183f502d60004030806705262cc4825907d0302181c01286530f2e0a74631879900be037c1e0801501ca05fa00ac85d09b61ba458e801513f10006003800919c60db4222829b08b2000400f8b13015e167442e86e903462f9c66480f901e622941e0816113d902be06883c102fe02bc66640d1890605f450a80f92231007e003801f0c1e217426d86e911f22c6458d878914ae39b200fc0070d321a1c14d84590b46299449689671312058c0428483078242bc66080af025a13a407c81ff12562e94157801f01a20bc43e18418803f0a6c417828d003e299a068cb791a723be44798ab5163502be4a9895117b62f940684085800e1a1c34c85a30536284450a8e21170a30cc189812d09d203e4142892b0a9a0a3429180e88003001c0048ce306da111414d87f70fe20214589872d135602bc778800101f20a444ac812c815f47ac00340858fe21fdc22c800919c605ac1fa836d088a0114057860f10ba136c37480850782046c07c80f302c22de44f6882f114a3ee20b0c00709b625c45b781950962094208dc007025a25444aa8cb30f1239ac2bc4085800e011422c8009088a338c1b683f502d602bc34c86870fe21fdc14d8483010a2844396825f1c422e144d583130a9a12c414840af800e1a6434387f10fee0a6c0708a6516f220bc04283c1215e231c5888b0d1aa6292c09685710a990216003882f0d321a1c14d80df0906181c5088a0f142a078c6918425186602bc0c0828d02e204b2004c29b08b20d14022808500c2019c004904b23de41f432986f11d5e09e4136818101da1434303802b05ca318c14e879900be046c072818e8237217426d86e91f010396003869900e6019c14d85a3125603941b983c11982112c177830f139a274c5f28b0d01a1039606f844b0235017e003806705361fdc02f818f1de2217426d86e9149617c202fc07300ce0a6c02f885d09b61ba419689f880bf001c34c87f7007e299407091ed06e60f045bc854d215e20bc5258f6e8013001c0428459008a0eec18583f50816082435f80e500120584589805e82fb001c685817f149e114461d4161800e11641a286870d32046c307885d09b61ba40b0857f0aee3f7c29190bb04bd058652a8a571bee2c6c72d411b800e1a64343807300ce0a6c8f685a3125a2624495820101e605842418451055e36dc660811b095e32d41458a4d14d9046e00386990d0e0a6c0be88c716222c3405e8a57023505f600386990d0e228447188e7146e3be42be8a590eb905860038a11141e2e1449e8cb3196a046e1798ef90af5002600383bb00ce0a6c3fb80091de2293c5258c2b161a120c22888088013001c3f887f7077601cc033829b007e183c26d811b08a2002439684af172634bc27f411b800e183c34383bb01bd00fe00386990d0e1fc43fb91ed01c229942a68b791492292c4178df7161a00fa042c34508b202140c4829b008a065c4a98951186638845ed8be5142a0c4c0b0829b023611440d1817d1b75068e26d86e918fd046e003848306e60f0408d417d800e1a64343844b08a205f20cbc345010a1164022812d02c303b47c48160831f001c685817f14960f04228885f1299062602287dd02c203b41d5812d0c0e2c8c090895112aa194c0c087890a0e05be3fb87f1211203820b0c00720a20cec0618021217247bc70a8278810b001c14d8459068a01141dd830b07ea102c10486bf02c22c4c0728085031204b4208895318662e145ed8a150aa2232c24184ad02dd062600380ed01f238a46cd86cf1d8206042d68cc908a205fc3079089145e29146bb8ef082ff001c6dd8d7f1a15039600382090186107401080e501ee33547fb4161800e11641fa830b08160eec14d83450cfe1a1c34c83e5083a02140b0895312a225546198e2117b62f946fb8a150626120c228817f0b4605f466080f901e60a24495417f8c1e21743748e5a82fb001c14d85a31b6e3304463828b02df239c1204161800e116418583f50cfe0f9420e86990d0e082414d8345025a13a407680f91fbe38a46cd8c4d0d9e060439b824b1a723be4126825f01d3098c66f40858fba1fdc3f88fdf025a254c6198bdb142a120c22888e5118e20bc6704045800e03a4005807d010a011401d817d02c225ec54887090e0e1a043468bc902a205bc0e183970bd2351c0248f1722e105f6074800b00fa0114003800b007634746c18f08808b03a4005807d008a034c00380e9001601f4042834f121e345c34f829b0266254c5ad8e21170a3d241158227062635d42a781550522198c0d289a2808b001c074804502e70d3c487850882df01f411181ca82c3001c6198c0f17be11043e590828277103454b8f1c81e3001c223844d0c42103451c8a971e3a1c1c340868d027605842a3871512a630cc50a903d191a098410080f107e105860398067081a2bd476d8261125640f44f685a314220f342f38e21110204f61bb83128277361c1e689ed09462992098c0ff000e25446598953170a1cb429187f50a9a153c2bd85e50ca90476104830a82372c7406841138d721c82074cc2f01090266003845501fe1ff458e809900ce01cc07489db14220ca424190ad06e63622074c007053638845c2830f1a160bac3438cf68133115473b80991866285485640e1800e12bc256888c81bf))) (q (ReplayFast.packedGroup 6 0x1b3c37986f120fa0eec2418e5b08a221744718f2a802f01c407780330132205c5628b851b8a2a8407480f301f2005a163c64f1f8d00e601c82c380e2471c0194039807201c40198099102e2b145618b8519660b0c06881b103c629d42ef85dd0fd615da161c071001600cc04c8817158e37dc5618be50072181c07780a503760b0c33f81e301ca29d42ed85dd0bc2244c3f5871f11e21bc445f907d077621fa161c1a7037601c40198099102e2b145ed8b850072181c07484ab0b6229d42ed82c31b8a03e40ed42c3801602646d988cd105a244c8ae816d0bb100e6019818900e2026440b8ac5159e2b345c28d5317f6034401c812e837f0bd4154820a81df03bc019807101ef0264164800a81df00cc26b807081bb037440b406580ca3332067c5b1034e24ac17a8a250bc21304417887e80e32e7c038800b0066033c487858f01de0d243f9846f12ee099a077c033015a099c072837a819f002c01d8189194d01c65cf8033053603bc2c783d700e2376413381bf089e209440c87991abe28445078a13142a30ac7108b8517b62f944de8df718660c4c1308fe1061e0a0c173839b0672019416383a11256069c17782c301ee03441cb80d7143a033c0d88947110a178c61143a1944a1cb416187f710b636bc2b48a7286730b4c096829d06710e6e2258451072f0a6c5ed8069019e0e3e14d8e2100d20c4c1308fe10e82171a0fdc57911de15ea034c29b1c422e14130830f01ee0d8c0b2819500d106fe22a87fd01fe120c5088a0f142a388460d8c3306260cac1638e7680e300cc07283d7218e357c6c386451422284c50a806100e201945ad8df7186608ac097815101e607a461281db1256100c13a836d037d03be0198b9f07ba0af201cc56f0e0900ce0198039204a00cc01c80ef03f639bc1294383838a1452129c6b91206163c85e403980720e0c01986dd04a60f5c6d08dd118aa28543058617035630cc46785a284a703bc5cf40b5861604da01cc38f142a30cc5098df714222e1471080ef0066112c2288b9f070604cc097803900660f5c11280b504fe0c4c1848163016646ca05accf5198228845be8adb016602d416e82c302c6035c129438f81de00cc3c2848a8717088c0e4438381de2e7c0fd858f0d72240c892807b006642f41eb8d2086d306ac92d435b8e0e1c240e28914860b05040d58a64841b3b0406c816d041905ae1eb864f1929056e7ea881302d605845bc403383f600cc0ad835b001600ec182807b07b62f8c09981ab038a25546198bef137a2a440e58dad0db2006600c82d486b724142c780ad04cd00ce182803302b50c160ad8305173d056e1ad81fb02b60da41b9c43b03f224141a4846f09490da6005803b00f63c9c04d415b80160d6c03d815b1f82026a1adc1fb06ce0d6c1c14367920e3d5a199c1570c3e072a0fdc36706e60ccc0be8be300160f5c22a92471b42300436986d9142a185c5318c3303f50cce1b9836706d20f5c199436986e602b41b3800b120e1c546e08acd192a163c1bd867f06d10e26170821c86f701ec1ed871512aa26f44a88c1b12a62e141708de304390dce1b3837306f60f5c0be848b16aa361a1bec6e124890dee1b3837302fa002c01d8ca686e70d9c077858f02b60f5c1b98fd709290dce077815b06ce115c6d08b2d142906fe42d81bf1109056e481858f0fe60d2423784a502b60da6811872481df0d9c1b483d7192a1fac5678fa51c8a354c615844b08a201c4032812f01de33c21b4cd9100150d9e5cf835b809e020c2974007a30e001a1acc373000d0d068de8006867b11dc003433787a2001a0bbc177000d0cc671880068247048c00340c7818e001a0a0c141000d0af615e8006852b0a5400341cf839e001a196cec9000d0c8e1bd800686430ffc0034301912a001a17fcd73000d0086010800685fb27cc00342f5a3da001a178c529000d076e0ed800685c3497400340e781ce001a16fc541000d0b764fd800685b7481400342d992de001a16bccb5000d03ee07d8006858725e400342bfa206001a15dc3b1000d0ad676f8006855f46fc00341918322001a155c941000d0a4e55e800685173c2400342899aea001a143c809000d0a166ef800684eb1f54003426fa316001a136cd69000d09ae51a800684c7291c00342619d6a001a12fcd0b000d09466b78006849b3bc4003424b9e8e001a122cb13000d07d60fa80068483134c003423f8b2e001a11ec6cb000d08e659c8006843f35b4003420b99be001a100cd67000d07fe6b5800683e7150c00341e58d36001a0f1c699000d077e2568006838b1a3400341c38a8e001a0ddc521000d06d6344800683631a1c00341ab8d02001a0d3c525000d06962578006832f14ac00341958a46001a0c7c4b1000d0626349800682fb1a5400341718fb2001a0b5c7cb000d058e3e3800682c31efc00341218fa6001a08ec549000d046e2a5800681ef153400340e98aa2001a072c69f000d03462a78006815f2e9400340998f9e001a000c007008a039c00040918dc64712033cbe51b4a422202fc7f709ba3e52000c0010d72240c022806708aa39d402f871f1646119446d88b118c5019e022800112060d1409c8ce308b21ae402f871f08ca03da02fc6b91d823854232816d01b20474326402587f6001a00fc6e30af900560bf83c102f9002609081e10472) (q (ReplayFast.packedGroup 6 0x4b40d1802512a625444aa8e2118361e2415f82611d6e346c4f68cc114ca04c40ef861d09ba140205ac3491c9501ce000890b1eae02b40b9404780020234485808d01ca002c14d801700fa011c0998b9112a625545ad8e21170a26f41138261061e034405c84130cc6064460a820513060a9454d4047811a00365cd80018196011c6c280cb00e6003400080b501e2005a065c001002e1884023800d026630cc548828b12aa37dc3c489bd12a62e1405a800b01960f6c765830118ae3c941c691ff0542077c2f68d47018a06ac17040cb8002005c3108047026630cc548828b016a089468e40738002011c1188016808f003400080b5002e01f403f800b008a039c0238c33142a03c42434047801a005c03e800b008e01cc0008621044a0a3c09781c50356038c2068a63152e39c2023c01700fa002c61880b5002e01f403f804501ce0034005800100e6188409780e301e2103409d8dd115ea07140d5920f14c5003600b800d212208947c48001002e003431080b5044a0d1402381390dba1c1c54b8d53025e03b467180cb18c5011e006800120b6005a006c0170002188405a8225001601f40068f0312aa47fc7928bff0f1217b40238d1f073a402a055d0a90a0900d636981fc8003000400b807f006a02ac1eb845501fe1ff473b883912a2255460d89bd1cfe2762055c0350002005c03f800b07b603fc3fe812d12a625444aa8e21183626f468d8de31d9608740b18da2810b063c28140358002005c03f908f0069017e02f871e806b089401a89030002005c03f80b500160d24237862707b6129421d8f5302660e444a989551ef247fc5ff8bef137a1e2426e84df09b60ccc7f58e7f1a56401410590a911560bbc0b190d6806b000400b807f053600d41eb89cf010a284c4aa848300ca13a4228844b21e90216000801700fe00d41eb829b139e09fc1408ed5137a1e246fb812905a6072c8a281bf010a04b40a180ab12a2137c02386e31966140c0b7857a810b00043c481cb006a04a400b807f07ae0a6c4e780f901e60054042830c8157005c096814312a2137c10b405f9d8205b410681591bfe008201ac0b500be0a6c000801700fe0894005890f069211bc31383db0156129c2528c59139e0e9c1d4827d02f21e240fd8c5704f609dc255850d045e08cc01a417993a225541878179025907ee05a8ec10b5a1b3c02f8225121e0d2423784a518b20e44000800b07b6005c14d8f4d00fe009c31389bd0f120b4c28289a1049e42a40df817f01e600fc696405f8536000400b807f01ca0914099895312aa354c7108b8517b61e247f0830f01a22a941578bf5017622944e5805f037e072e00b807f0c1e33ea0b3cec11d55050e00b812d12a230cc6598a150906112c0fd8cf509ba454a094c01707ae37dc8a2914700fe26f4169885f08a20a9c43f8483105e283c50a8a3717ca30cc47a88f30aea04b207ac14310be455c5094001816a089400b8001016a005c022822501ce05ca05ac0ad01fa02d46ac800a816b02d41ed80170c4e01f407a813317fe25545f789bd0f1224840e581c905aa315c68f818306ea0acc75d895f135d03d605a83db002e01f407e812b12a225546a98c8119662fbc00b86271fd601f480080fd0dde059c22e8daa816b02d411281f907b2005c31380f4816b02d418f812906cd0c7e00b807d01fa04ac4a88c810dde095c00b807d01fa04ac4a88c8112aa2fbc31386ef18d240044f6878912a62d6c4d085072356077c0da8a6482cf005c31380fd00fa1bbc634900113da48747f58d8b1e8229946d581ed034e06d40e788e513f902d600b807d044a02d418a83d901fa04ac6198a1502ce11242424167844a02d418a83d9002e01f407e812b12aa005c313807d17de37dc0e48887030a20cc4f2895d02cd0c561d18f5684eb0e8c3ff40b581ca005c313807d01fa04ac4a9895516b62e145f7878903660a248008d771df633d4660892504ea02d2186c3d7169643d2118c17d1e5d089600b83e103a5083e4838cfe83a7074c00b408d811a005a0e9c00b01a701f40694167802e189c03e8bef0f1237dc0e58323228a059a08dcb85066e069c08d415b8876002c3568e8311bd03be115903f01d101be11884c0802f005c0378ba68107088c1ad820e80f70fe40e9914280df01bc03d87eb0106390c097822500ca0c52041c15b159e30ac86c407b810603bc04d8017001603fc3c5807b23610c0e11183d501e90b0e5f28a4481df005c0778ba681ef242476340ef81de03dc0374137826e44d40f484711d820c3475540f781321fac4098acf1aa630ac032812f044a03cc88840ef81ee01ba052c00b031200ec7964071952a2712037c0170f1500ce377885b09ca01bc4784017806601c48e3801680df22946de846111f1005e0528033058603940f181b100e21fac7e38ac71bee2b3c6a98ac51c42005c07780990606304c0978aa108de03cc030806f227a24ac1dd8ab70b450b0e03880330fd63f1c5638df7159e354c5628bdb170a005c04c8303063e0b0c6e28aa1000e03cc037892b144a38dc164cb790982216c42a42c3813202d60ca80d0814b005c1ec80710066026462240178586005a01cc1bb0239005e01c8071001603bc05280330132005c33f81b10312039432287eb016a3f1c2058ac5159e2b0c5638bdb18562f946fb89130e3e) (ReplayFast.packedGroup 6 0x4e14d800b0026039437781650fd60b2c02783fd121a129c2228e6917d20db445088a51dca2d6c5c28bdb1a8208ac7a482ff119a170474d8ef91b2a2b4456c891913ca308c50380770212184443389f9055a0132165c7eb0536002c00980e502ca0564051803101e603b4097801123a22d6c5c28bdb045603a455288cd21e60de42608a1d1446308c165906886830564012824101b604ba19fc8a120290ce6260900d05250cde5088ddc815f01b418780e905d602ba196c2231c7502ee18780d10176272a006c90f0256002c0068eff09510c7e14889a513890c366018b9a85fb0adc0ae415397b62d6c0c48dbf0456054c0aa8cc113da2894646811b1c6e130217dc159014603c2178c8cb118e02d41bb8cc085b3347c153861d215d00060008bd285ab000457142cd80020eba0e3c001038d0afe000849a854b0004217429780020f7a147c00106590a2e000924a84f7000492f42778002325a134c0011741095e0008dfa848300045d6423180022b4a117c0011d590896000916c842f00048c2420d800216ea0fdc00112ad0756000913e83a7000486a41cb80023e9a0dbc0012031068e0008ed28323000476b408b8002022a08bc001022d0456000811482f3000462f40db8002036a0b7c00117950596000834c8113000404440a180020282051c001014505760008dee82b700045dd4159800216420a7c0010b2905360008592827f000409f414b8002327a04fc001013d051e0008dec828b00045d141438002306209dc001068504de0008350826700040a341318002052a097c001172d04b6000834a825700041a9412980020d1a08cc0010231049e00088bc82470004361411180023e32087c00118a103fe0008bb481fb000408840d58002035207dc001021d024e0008092812b000404a40f980020512079c001029903c6000814e81c70fdc671407780ee01ac5b740d38002164413340cb8302352205fc4851992284c6fb9144813306ec59b408f86b22e0203fd089134206dc55b40659b260a1c0c5908880bb262c4c98c81161e3cf412e404f8c4e026407287eb101a2b145618ac717b61e246fb90f3119a232c6ae901d154a22949098ddb1df20f1c6de8505036e4222022c3c71e7100c6000890d0c86164439287230cd22a4c11e4025800216447e64017958a2b3c5ad8b851b32034449082f0801b0e8c2524001808a005c02780011b0a01fc0064001808a000402786dd002e1144225800d00fe38246cf8d870c1218540d583c913dd00860be82fa800302fc018805d000203f4484801701e201fc022802108aa39dc07f87fd12a625444aa81a3004a388460d8cb30f1203ec6f1877914a20ca419590cd05da0bac87a805f0d7210543678ec11a5a0b642d6816d19a60bd439b80110481017e14d83128043000407e8031017e03dc484805d0c8e019420a805f00423b045d7884708e6038a032c00101fa00c405f80f700ba191c3858db3033e02b40654021817e000407e890901e201743238031002e1054760816d00ca04dc047812704ca0082032c031000203f4484805d082a3b042d686cf017e191c02f829b01ee005c078807f077634945e18ed50816107406980f313a227544de8dc1025a13a403280ed21ea0b3414e833510420cfa079c29b01e20c4c1308cc101e61fc43fb872c81e7005c078807f01e643d407c84df18fd03ce00b80f100fe05940798d2c81a701740008d25081603c400b829b008a01fc1dd8ed506ba11442418a11142a38845ed8c33061e3f84274806516fa2dbc56b89c91082458417c40bf808a005c078807f026630cc50a89511836255405f845501fe378c3fe84811752068c012882b14a23624660812302ba168a05fc0fd00ba00c40788001017e125400b807f0266254c5ad80d30cfe1c2c5d8822b033e05441348bc107f2338a069c0fd00ba00c40788001017e12544848647082a3b043798847025222740758bc7104e1dac069412981e20174018800101fa02fc48484151d82211c24683bf1a4903f602780448043008412140f1808a00040278b9a81cf0d6447b88f9114a0e644ff40e381c622745e38827076a034a071c3a7178e209c069ce6311f9032e6718e2904ee143410488c0817f011400b807f0266254c5ad834101ca30cc50a8031090e122c1c9844b06b2436464680b98236063c0ef90fa816b078c0d885a2815b0fe4752407d86de0ba44ff405d808a005c03e83d500b901f6000807d173502361918daa80fb034c00b404783be4722018c017006201fc0234063861e0344170806280630004022801700622e6a039c0e5036603ba023cc3f008b002c0398001008e01f40e980451a3a023433f80be811b10ec48082970015011603e800b00e6005c073817d017e011203ec00b00e6088c00b807d1e4d01ce000804700e60234052c9010d7217ac0ad81d4811b0004023890100e60e5400b800b00fa074c1a480ff025a0d3c4a98e21057e25544de808d079e2cfc13f815502c60c2416681231c3502360e98001008e24040398395069203fc00b800b00fa1ff401281a3069e04b44a88c1b1a36378c4a98e21057e30cc6608adb0b4620f417e40738002074c0238901002e002c03e80ad016a03f4377812b12a232045cd82570321011e00b800b00fa0294000808d008e0a6c00b800b00fa01cc05a80ff0ffa)))) (q (q (ReplayFast.packedGroup 6 0x68c1d5804e804b1fac16380138536002c009802503121b7401d86ff0062020413540318062009436e8189001600ec37f8a8b17ca1ff47058013011e04ac0fc8a8d16b62a3c14d814d006636fc0a9817707860a7c22f818b10ce252a018c025011e07e436e8189001600ec37f8a8d17b62e145ad829b007a0464237807f121600c40c8407f804a1b740c4800b00761bfc5478df7152233745468bdb15160a6c03f82be811f023c012403d8252009436e8189001600ec37f8a8d17b62e145ad829b03f2053408c846f006600c680e82af119a22940b94025802600940a7812b121e00c401e8d05011603dc0728013006200f40058081053639f404b8b11161a275c4e18a4b19ba09841c680e901a2268466081df0376168a04bc29b002600c401e80250256243c0a78d05011603dc04c8e7d178e1e64005901d055e025c4664099834a0a0c15a40978536025c1ac83c320ce330426e8adb1082077c30e826c812f02043fe829b043a273c4dd89b9138209fc7108b8512763c2c07489a103be038415d8ef914dd022e0058055051e02a47498263026100f601880250256053c01e80e500aa00ca02ec9c3043900f614d8031004a39f45d3803d16222c3458589c3149637dc045403d80160094095890f00262e9c0a7803d04ce25dc22283db00620a6c7a6844f0f321ff480e88cd21e62a946ed805d156e22145328a63021e288436782c91a760b0c074405d8ffa0a6c5758af515d238845c2893f17ca03444ec856f1fdd00f600980250062243c5d387fd0256002c14d86ef00aa0034231810d12ee41a420d805d08fa0e448d54031804a243c0a78013001600c404b803d0cfe039439087250be6194454985cb0222071a04bc12b1ff900f60058013004a00c4040829b07b6189c0138b8b106200f44658b0d160a2c2c66e8df7049e01fc022817e807b228445190151df234c2018c90f0256002c3f98341174e11bc4bb40258026002c14d87eb1f8e2b145678ac71c422f6c4e1893f0f1200947f08fe3006202044d0838d040600f446580b51256330422d8a50807b02044d0829b114a42bc559861d14ed00c614d80130fd63f1c5628e21004a3f8c7f08ac71bee2b3c4e1800b02b200c433f81e3036203241ed803c806300c40ac80130fd63f1c5628e2105363f840128bdb170a233404b8643121a1c8c76080e91d8a16b419c40978fd6004c7e38ac71bee002c1ed8ab7159e270c5628bdb0536232c6ae8dbb1146229419f821d037207da018c0250fd6004c7e38ac317ca1bbc02a810d1c16039416f80308117002c00983db05420a6c06880e905c206ec80a821d00ea033a019c24101fa05e411880db01e100963f580131f8e2b1c3c48acf13862b145ed8b8500160a6c0948033004a020410189a101162434725822f01ca0abc1dd823905b20b4a045c00b002602043f58fc7158e1e244d08df70536189c02289311aee2fac127909f01690096019846f023204a43f580131f8e2b145ed8b8500160a6c0ac8025068203cc07282af0462022c07488cd114a03042de81af07220e3a019c0130fd63f1c5628e2105363f840948ac70f122b0c6598bdb170a2d6c00586ef02f600cc04089a1012e392c0728099055e08ac17f88cd0b823c4a04bc00b002602043f58fc7158e37dc3c4829b0c4e01140558bea806704a43f580131f8e2b1c6fb8ac317ca2b145ed8b851c422d6c005829b0682039404c803103662a941708ec501760e5c69c8033054e29ba009c00b0026062436e803b0dfe2a345488a8b170a2f6c52b8be5012e2e7c1028b9b0536062446688330ffa1b740c4829b06620a240c781df1a76094422f810b0509081600986dd0312002c01d86ff1522025c0fc8b9f19ba2a345ed8b8516b62a3c545829b023211bc4f588cb119a22940b98f57121637dc14d824f00fe097a0b9cf490456089c068837903d6069c60a82050722260c63881ae812f004c047c6dd0312002c01d80970dfd004e0b2800b0536004c10987fd055a053c0b9890f029603946818b9f17361dc46318627048a1e640478b8517b6407455282cb01e603b40bc811500560b0417283bb24262bc452b8cdd04a2093c374825e8597004c15681730536002c10980e5173e2e6c0478bdb203a09146318799154a3be431387fd00c20b8c2828ee1145e33742228af100ce0afe0228dba811f189c14d8a3114a62bac58b824f0646011404782850dd205fa156c2130ffa004c0b2800b05363f1c5628e21170a2f6c156807307fa243475882bf01ca3a141898007119a0bfc1b6801d03be0a4490d8840855b059414d82fb009e05e400880db01ca1e2c18990f3000e2334552837704eb0a4485284c08427004c0b2800b02320d54237804f00e6053c4878ee101e6340c5b280890286084c0d740738c4e0a6c3f5880d158a2b0c5638e2117b61e246fb824f00fe0c8c022808f1b76078c05a90af135624ac66083ed05de0a44188404f82b2028c079401382ca002c14d86ef0026015418a8e4b06821fac313880d158a2b0c5638bdb19661e246fb824f00fe0c8c0228dbb03c602d417a892b009b040c2be40138dde0594005829b01ca004c3fe8463021a01340a78b9f051e2e6c0308627163a01746b884df0971013608684630ffa1bbc14d8fc71936489c562839f16b638845c280730625004e009814f04e9) (q (ReplayFast.packedGroup 6 0x28546598be5181e324409b8b9b05f600cc0ae86ef086246e418980371fde0a3417a40198032007471080110026003c22a87fd0536120c5cf835910262b0c5f2840f198202d437488f910ba1e2a00cc1590022039400787fd053600645078a1517ca303c6488137173600cc42f86ef220d0066009800f215a1e2a008c013001e11543fe829b002200640188e2117b63f8c46588a500ca283c60d823a8033004400c8013001e11543fe829b06ba0ef4855829f1422283c5098e21170a2f6c60d89bd1fc23f8c46588cd14a222844518b7d16de2b5c78d82cf015e0a0c2ce806710810046009800f08aa0a6c0188bdb007e01945078a1517ca303c012801080cb004c6ee800e807f0a6c0188bdb1196228c4668b851c4200641ae829b0026003c7f184550ffa0c4c14480e9031e077c14889a3134e308c48c8ad702162c74420403180260cdc00740278026003c22a8785090500966dd82870dd2402200cc29b003200747108b8517b6232c46688a5004e0a6c7f082611f920092013c29b0026006400e8bdb119a003c7108fe31fc22e1422a87fd2156283c60d8a5112322874012c0e916e2351200cc29b003a38845c28bdb119a04f400c401d8026003c22a829b14222b142418c910f09006618980e90e7e16f400e8274802332445cd400f8026003c0c480111ff100560b78093040e0a2c13c819f039a37c408840118026112c2288011001e062400a8a8d0579005614d8e21170a098482c80628023003c0c48011002a00c45cd4015801e1b740c480250536188437f8a8d15162e145ed8be511962334879900910620a1c51b908903260932008c00f0312004c22281d508ae11440188b9b001e1b740c480250536188437f8a8d15162f6c6dd85db21120604139400f8022003c0a7812d002a068c01f815d01ca00644848647052e1c8c334823d0b4a2a4c2e7811901e605bc06080c300f603ac013403f822e06da00cc0250022004c1eb800f029e04b400a81a30536026400c8119036e03cc0ae806102de273c06080c30502009c22284831422284c5c28bdb137a37dc0688aa505a6451c0df402782320cec19a8d9b0766392200cc0130536115c37784831422283c5098b8517ca37dc0689009228a451c1054015801e053c0098011004a0f5403f8081002a03dc22b8bf31fa2284c5f789bd004e19fc0f181b1042e00645a4402780260a6c22b8fd114222e1450a8bf304be08e408482a903b10056008807f004a020400983d5001e04b40a7829b0c4e009c08c8257006e273c7a6827f005200540d880b5007e24ac015848301be283c179802e8057114411b4029934234bc55b40278102004c1ea80270c4e0a6c22b86ef1fa202fc07a8a110fe21fdc5ed80df03620a1a007c0130022009414d87eb102e2b14014802b00ca01bc038867f234e04643238445089601a40b385d710960444714816f03c2066c1328269001d01c60088025005601bc03280290536004c40b8ac517b61fac46588cd114a20b48d380698232191c222845102ce1acc0b685d9095601a2037c0250536205c5628bdb170a38843f580e5167e09bc15782ff000e0c3c17088cd034e22940ef82f900e22102032c29b0026205c5618be519662b3c6158ac51c421fac22b86ef090623dc0bd83bd114a2acc26f81090afd00ae14d80dd002500a614d8013102e2b1c3c48acf1856270c5628bdb0fd60f540408e2d09060b4c4d082030506114422582f105b2419a008c013053604ec037814f005a03940328145034603cc076811903aa04bc08b86ef002200a40158f4b19d207bc0f683bb080212145088a0f16b62f6c0ed8c8104562a940c68c0921f501960378b9b002601bc0a7802d01ca04ec012829b0c4e0f644ba82450232052c07980610112050c06080c300e611142428a11141e284c5ed87891aee0192039c119027606bc63c833480df004c3f58fc7159e2b0c6158be500de00c40f180e50012115c377848311ee23e41ac80e707820332004c145013e05740cd817519c60022037c7eb1f8e2b14710802500de046401880730cfe03940168097027e02240a18095040e04441238795070a338c0474097823204ec14d800102ba017c18782b704fa0b9c17280e3066900c601287eb1f8e2b145ed829b11962294018408f835e366c13c83eb076e1c4c387889c80df131c009403185363f1c5628bdb119a2e1471082ff000e017c031818f06ee0c7a016c13b039603540ae8143022e03ca012c013004a0624016832d2282028408c8031025a05340794031804a0624037802d973e009436e818905361fac7e38ac5159a38845c28bdb17f60cc43c5805f1d3a050471b801d052900960ac8025006204b41a0807f014219140d180f3023204bc08b8029005a456c0f086010a3901fe0728013053634dc5c88271142230ac5ad8e2117b6089c115805f061e40744668413016e17041418bf505f2271454a8fbd06c627c470982930dd2062c30989f88063004c01281590fd63f1c5628acf158630ac5f280310c8601bc33f81e31a1e01fc24188f7077a22941c7407f88a2112c1c7406f8fd63f1c5628bdb170a388414d88cb119a22947f08ec5000e018c2de806e809f253c07d40318fd6004c0128fc7159e30ac56283d70736120a012c013006200945cf403d8276046402740318776387c09d81590c8a) (ReplayFast.packedGroup 6 0x1fb40908813159e30ac001800f1bba002c0b28d17120e088c1904011832e1eb2001c02f1736000c000802f026e003c0088145007a1bbc015804d0c4245ac383404d828a04dc0a789030d7203c407987250e4205745918675155a119471f402b801e36c40a7828e8023000c000802f08c6003c6328a1717f600f4313801116da053c48186b9153d0046313846318ca284c5f783d91fd6118c6328a0f17ca306c64087fd0dde04342fe9009002200ac1958185207500f65cf802f80021fb43018002805b0584454802e805704045344013836a079453240038002118c007800b02ca000c0268b9f120a053c3fe8b9b18c61bbc02a810d0c4e1e64834828f00c20b8c2548f530722004c015802d133226745ad8a5719ba46ac21881f30a0d00b61e98463233e20748c180d714ca05c40f281fe805704343138d7109be009c015899d1336295c66e8bef039e0c8c19989228057096c40e821f1e82141c66e897a8027189c47c8023163e2c641e98ce70f120232001c00100aa00043f680030dc2031a008c10722f5001600285568007002c00087ed02ca003c008812100060ff40288f5307220eb43c5880f158a2b0c5638b5b1c422e1465987891d6e0c4c13e80ef05ca06d40f280610dde04344d09227060e3c52001c0010242002c3f68463001e1bbc0868813244e119c64d8acf1586216c42f8ce7127e2f9412e919f043223dc0c188af056226c457e4001801e04ec0008013009a04e401e811919c600ac0a28127000609ec6cd9003065d000e009813b007a0464015814501e605340078001009a04e467186dd02fa1c145468a9716b630ac11381eb04f2366c2ff8181033a1bd41b5840b17362bb4329817d0dba1c145468b5b045605445c282e1044e2a3c6fb8a8b0c424224053920103d2000c0d383bb067a0b5c0af8e168057003c009813b0002013409c803d19c6046436e82230e0e2a5c5458c2b17ca00ac02f8335005a356c3ee8b5f189a23dc3b4889f04f2366c2ff8b6718ca2112016c13b009a04e402f802d1036051a02fcce3023231e41b582091a1100ae000800f0276004c026803d02fa0c3436e82230e0e2a345c2817d05c22d6c11392231522295c228844b005627b4646811b00be2e9c0d2872d0fee13742bb81a71a79017e36e82230e0e2a345ad817d244600ac56d8451089627b45c282e11b7e2a3c6fb800f07b210142d082db055605c406b8880807b004c5cd801300be018c016814d028a003c09d8001009a115c09c86dd0c421c1c54b8ce7185612141dd803d01b605a407c8b3301fd00f60a2813b054a2aa401e406380262e6c0008135152e30ac007813b00260e1c026405f801e04ec0008013009a115c36e817d0e0a2a3454b8a8b16b638845c28c2b17ca06cc6a08485173608ac1b882e120120f046608cf50e5a271c0b882f901de0c42026c1f920b9004e000813b001e004c0268119013600b464a823f00b6028c093827b02ba05d40eb81a9046608d48a5405b959e2b346158bfb010501360908c070fd60a64000402199821012009c021000100260dd83168003003c004800f0026000402c403f801e1ae447f91f8807b0bf4172403980721ea4187403990be330458180d7115e069432c8038806f069c0264031998227b45738077134221a2017c9ed06c6299457e81df03ca0c5c08e4027834e2e7408182b8804b01dc7a0897b19ba093c1918b6e8047363c44240138276241c008821b17861bf2000c00f000200260a789030ffd0006222800f0276004422b803d089611440ea8121192a2b145678ac3158e2d6c7108b8518561e240008009002606d40f28313061e122c1b7802b13fe11b42d18221037a2682009c67f11fe048423d8ec10de6211c5bd813b06760cd47d887af18f24892004c8ff19661fac090803d0046002435c847b0d9e3b040bd85ad0fd60484009806305c20bfc2d084db0c2227144e480bb1c2601dc68f8a6e80470c4c009806301d203442d089c9207e069c4144001801e04ec222801108ae32545628b851c422d6c090844b08a200041e683d919ea27b400489c71252018c189830f036a0794236805a8003003c09d84450022115c01e8c95158e37dc5628b851c42048422581d5228e0c4c187801305ce19fc19d83351f621ebc63c82b70f3200940048baf02ba092446b800100461e52012c1b503ca447c00ec02b0b45004e03180e901a227140ef81bb13e1004648384a71c060f8c7a9400f8026003c22a801103123fe200cc4df02161bb45284011803200440d880e503c6004c00784550ffa0a6c00e80651422283c50a8e21183632cc6078fe11fc629446488b7d029e298c37484db00ce15fc08680f6803b006400881b103c619fc009800f08aa1ff414d801d1c423f847f18025141e285460d8be5181e29446488b7d14c61ba447c885d0c86085a012c159003200440728013001e1154241802707760f547808357014209041d580f0803300440d881e30026003c22a87fd053600640328a11141e284c50a8e2117b62f946fb8c0f1922053c5cd8067004a00bc41988c71142447c02f402f816a2f940d881e30026003c22a87fd053642bc66088c711e60ba40178dda804b19fc009800f08aa1ff41e0885f11e623e445f8d0f0c0e220200cc159002203940d881e30026003c22a87fd053600747108019141e))) (q (q (ReplayFast.packedGroup 6 0x5e0028adf0001004e1af88ae801b0004002845707ae3e92002c001001e002c1ed800500760034095890503f2004c1b9843b1d1600cc2528081088a3a141b68381002e007c46f867f0dba1ff437f8023151a2a5c5488a8f10b6270c66e8df7054239fc1918507110e077c0fe9208803f0004005800d025600140fc801300660204007837300763da44df8044802f0034095800f120a004c745800503f210ec2528e8507020e942228001001600ec1ed85db0db22174912889f0071004e002800d03f2002c01d800107b6003c0be801301023c740168a8d152e2a445478d9919ba37dc7f5838b066614141809147110e011444280491a8e1d5c01a4013800a002c0be800d03f2003c482812b007600041ed814d16fe36d436e87dd1b5a2a3454b8a91151e2d6c7108b851b32270c49f8a571bee488c170888905422adc022885b002639fc1c583330189004e030807501e63624076832705ba1d6c2bf400d8016001401d800107b6003c0908817158a2b3c56389c30f1237dc55b8887008a221442d800d01021414191830104060b4c283804b007900360058005007600041ed8121102e2b1c6fb8885156e2b345fd8ac319662b3c4e1800f0fd6084436e809b0282014437f82a10356350c2bb819505ea01d478d4005801600040078907000a04ac006843b0d723a2c70183a5191d0036002814f0256000400583db001e003400b80810c4e00a401280ed02321ff4009845b16ee31dc4ed89dd13c20a8c710878914b23adc283801f02c60382009c3db01021ff47ee8627002627b413f8945106e41ec4e789c102c624ec6bb8b788027004c3fe80810056007c53281df0a0e092c51c816300b9007e0dd801e8057294c52d8b8513860e22012c13101e602a41314017829e241c008862f0de63462008c14f17622cbc80f8724801b00140a7812b001e241c0008b7f0fba1d7c00687930e6e1cc43a280250cfe000400580810c4e00b401583db013a1bbc008845d0366008c013898f10b62fbc1998016805b3a8c6eb9222804b2bec390401783de117437781b31e96445c4c5810916123072008ccf5004a07b40818037034e35c452d80bd09ba0bcc492400d800a053c095800f120e2dfc3ee800b00020f6c3f9844f0dde0434147800d08c61e64834846700c2146c7a9821d0e4a0e444dd867f0639001600789070002002c1ed8121000a026c3f6880f158e37dc008843b0d72034c313855a8023000400583db0242003c002809b0fda203c5638df7156e2b3c4e182a10f122b145c28e211d6e2cfc00b80810c4e0c8c3e2821d071a36240168010802f0484007800501361fb440789070016056400b810f1ea21ac476040178002002c1ed8ac71bee2adc5628b850242221c442804d10b603a406885bd0e7a082a002c1210002003c483800b07b6001421d86b9002e189c40b8511158d005e02a812906810016090800100160f6c02080810c4e205c7bc809d158a2b3c0268b5b1b3206cc1998005002d01060ac800b02420004007890707b6205c5628ac71bee2adc020861f1ea219fc0bb40418002002c1ed8121102e2b1c6fb8ab7158a388459f8b8516b6221c022804d0fd60102026c00100162b1c6fb83db110e2adc0908ac51c422cfc00781b503ca3b149044041824206cc00380d113da1cf42de8124807b077c90481ab0069009601289ec80733e44442402b800201144be8920800300ac0008b9a8007053c5db40018002003c01581370006417422a8039007a1ff436e803f04f600cc3108041090628445078a171c42306c5f2806717f6110c8048d790dfe0504028885f035626d4580804d115e1ca47f7404d8ffa0132028c3050dfd01060a283bb01fe079c0b4906502f217cc16a822d03a500ce0a68032807f0f6411184d0807b00ac01c817d001e04dc001905d000211542438a1717f63c745cf4039805604dc001814f029600e40ae8089022a03ca01cc02b0006003c0a7849500022e7c3138903026e41741ec8455090e28445098b5b170a37dc01c88fb0cfe488c11582e102ae07d44424039801e00ac09b800320ba000422a848714262fbc5078be5183628445c28e2116b61ff46d78d7911f2217442f813720ba053c24a87fd07b211545cf86271fd600f401c82e916ee0c94082810b207500f631392232002125c0da81e500d6351a01cc85f007233040b181710e5900ae0018001001e1fb401e805108aa00ac0208121192a2b145678ac31c4230ac5f2836509060c3c189839900f900ae01e8003001e00ac01f81450802017a01fc00f005600f40018063001e000c01e8051000232545678c2b08aa120c01586b915862f9447f87ed007e1b3c38f863b08fe22c48fe40638d7223fc4238ec111221c7a028c16507fa2c8201ec0010fda04844098ac5159e2b0c5668e2118562f945fd803d00a20d9442e885f0dba050422a8483079a21e437f81ab0b463adc6604051800600ac00786b900a2051402f83e906162ebc18c820901b2074a02fc27b0d7247bc0f38e15044901460008087007b00ac00087ed0242204c5668bfb15862f94567893f0006003c00581650876083c36e822302821bfc33f81ab007a11147428c4f06da217c42d885d14ca26d44f6804d85d22ddc192810b056100f60b2800b093e2d941f783e304123a7c2d2802f8b4e1bd40ad402b8002) (ReplayFast.packedGroup 6 0xa0c13f89a1037e33d42be85771366010c26e82b28023002c0028001001e115c3778017003609dc00887f10fee2e9c010802b1422283c50b8be517f60da45b680e10c2a29945808ad915ca2de40b89013107e0d7400940118022005c377800b08ae009c014802b141e285c6598be517f600dc47b836916da18542d189891fea009c00b802b142e2fec1b4802916da18542d189730016115c5078be5189e320400d86ef1a02096408481ac8057322400540298036001413b8ba6804f006c00b8005001609dc22b8ba70043301465c40118016004400b401b802e002c1818000802f1bbc0058457000a00040078017004e053c14b80210cfe1ae45d887fd021a35ec2ed846700363d2c5088a0f016e0bb40f88b5b18362f941158a5111ee43c4816402797f2002a011d23509c621a200bc00f000a1bbc00584570002005c0a78021021a3f445078c8118362f9487087fd0bfa0ca419588f911ee024420b81870f5206844578a8315b900860968e18802f002c00083d52481002e002800f0016240400b82cd0fd6008401d86dd192a0c84566843b17f61bfc33f8027042a008c1f98b290b4a082474f40278016008401d86dd001e00144808017059a32545668bfb0dfe19fc5618be50fd60c8421d84451d0a23dc424889f11b1008e005802100761b7400780051202005c1668c95159a2fec37f867f0fd60c8421d821507ce0fcc5948209005e3a7a010c00f000a240400b82cd0002026c0058bb7024232540ac8ac5159e2b1c0408e21170a270c3c489a1071a080c02380a51d6e27bc00fc1b50376034200bc01705ee07e200bc00f000a005c08684630ffa0154377800b0002119c00f8027004204ac0a7808a8043000408684630ffa1bbc0028121102a489c64d8ac5158e0a7c1518e210f122cfc018401f801e001400b87fd021a0154377800108ce118c0058ba702b22d14090867f1762204c9138c9b0bb62b140d0829f16b62b7491189e6802f240409480171cd210e475f4017920210cc701401380262f12008c17d228100361768163061d0016000800507ae003400b84550dba1ff400886210046217c42d885d0082221c2418a11141e284c50b8e21183632cc4de8bfb14a2050437f81ab0042298c83d883700f2421410040118052003c00880050002005c006803f04f6007c019814d014200ac30381fb03ce0784099837f080608b41d28d9a8057005c3fe800d0dba001422a800107ae003c015802d0082221c01184831422283c50b8e21183632cc5f28bfb14a235e40a086ff00a206ac58080211a860d7c0048576805b001400b8455000200341eb885d088630ec58f402b802e1ff400686dd000a115400083d710be008a010c0050002005c1eb800f0042482417482dc8053005c0068001000a0f5c0be9236802f00440068001000a0f5c00780170c4200a4096802b005a09ec36e803d088a338c1b680390082221c5fe81410dfe06ac9048483142238845b8404198762bd201cc005005204b4006800107ae005c0168621002200ac36e800f04f600f42228473175e338c18d85db10ba2d9c2d5803910a2286201ec1191b36400c00a832f024d00b60008017001a00141eb817d188500ae0069129000900a6000800507ae048440b8acf1856120c0068017000200141eb86210242205c5638df7110a217c8a38acd17f62b3c4e1844b11da01444da89ed04fe41ec167806d22d1005e0088119003e04b40a68017014203ca00bc00d000a007c0968011006605f4196800080230004002800d00223f6450b8bfb141e2f9460d8c8108ae1b841eb837d07060c0c81881ab0b4625cc22187fd0bfa217c7904011801a001422b8001002e24d437083d7002218846e84011829a00aa006c001000a0f5c00780110d72003400f814f1206094c24a81131d86384404086cf1d8200a42d685cb0b9200b422a87fd0046216c2418a0f1426306c5f289bd0f1229446bc8e7f06462c2408289d8805b0464096813101e6095c06d8053005a11cc7ff402d8222083446f402583c204440b7400d801e004435c8001000a0f5c22b802508f200b4006814f12061c943908e110d9e17cc3fe810d15261bec01186510cea19cc42c88db175e11942418243141e07740e88c1b19460ee2016c005004a11e40008457001e004435c8159001a240c89287250e42101c63287fd0dde04345a18a0f0ce6320460d8be511b617f4195910701962eba006c0250fda0032012c00f00221ae40128017029e240c09687250e4217cc54985ab0ca219cc8bb81a2804b0014008800107ae0d04920812c8023000400283d7001e007c0a78011005a12540408627004a11546d08d4d01ea284c0ab815517de26f46fb81c9054218c48a3888703321cfc4b44025829e125408c812d004900b60008011000a0f5c0208fd91422284c6158b5b1c4237dc01680350ffa1bbc01e4041800a0004008800f003e240c0a783d7025a142c5088a1318562d6c7108df70dde00b401a803d0fba2dfa01ec0050002142c5078be5142238845ad845720c500d60b8828316e20694533402d8c36079485a88868023003c00f8903029e00b4008862f0d8d00b6007801f029e240c01580050002115c2858a11141e38846408c1b17ca1ff4377810d1b5e119c47b8329233e3c1c3d488af02e22bfa015c12d1b69007e000816b0009)) (q (ReplayFast.packedGroup 5 0x4c006801711ee313c1de83c910d22b7457289e7115622b452f8a6502e2071404c401f89b6182400485770dfe28c40e180b0802f05241de83c9162e2c7c71089c3127e29448fb82c506120ba417682eb1e1605c4559400d8042003c00280110002002c00186dd000e015c00d8013002a007c5088a0f1426285c6158e21183632cc5f289bd0f122fec6278a510046005c0068759064a0cac16782e9016643d2006c86915ba003401a8a5e802f136c30480168047001c000801f141e306c010800f000a004400580030dba015c00d801314a22f946278a13137a1de41cf8865020a0c94176811f059d006e21e801a8043002c001800702fa3fe200fc00b000e1222009c0010016000c36e800700ae003c008827b002604b400ecce30079006e13d831b04aa02b200bc5770dfe07cc27f4015800a2e9c009c00b000e0162004c4db1d19001e00186dd00160014000844508aa075400487dd0fe21fac3fb8ba7025a356c19d829d05ce004c003817d0e0a2a3454b8e2118560b74649872c80270f54111808105a6446c38340098016112c22880030dba004400080090026001c0be8705151a2a5c5ad8c2b045643642458c8d079202e2003c011001607542228003000a003c13d80151b36400c00340138016000c36e80010446127438340098016075422280030dba0044002800f174e325402d80a10c92031c13d8d9b000f13540f340038022002c0028001001e23fc00187eb102a2b145678b5b1c4230ac00486cf0dc61ba40098017082a048433f86b909060c3c59f8007077a11b47888228802f004c000800b001e004400281c10005004e00486cf0022002c002800f0246004c323819f1411004e00486e90dc60004005800f0022001400187eb176e056440a8ac70f120f547168081008e09fc00e40098002002c0078011000a000c3f58bb702b22054563878915862f946598acf18562b145c288ff002623e447b88591fa2191c00b801b16022b9400f800908160d846928022803f15dc26e83c510d1005e0078011000a000c3f58001176e056440a8ac317ca004c47c8ac70f1232cc26d85e110c615dc53b8f73034e06540c781a5124d004e000800b001e004400280030fd62edc0ac8815158e1e245618cb3159e30ac5628b851c421154228844b0242004c00b90d900372edc0ac8a7b003601b426f8a770a06077c315401b8c8e000c0908bb702b223fc12f867f082a3b042d68a65003e09ec0b68024802f1e2426d857f0aee069c00b804f00f2021200bc19509b61e240368a770086140c2f081a503e629c405d4013902a2b1c3c48ac319662b3c4e183d51c5a020402382d30502) (ReplayFast.packedGroup 3 0x1e0004002800b0022000c36e800700121ff43f5812d00ae008413d801b0039002600380030dba004400580050002003c02b80150042006c00980190002001400580030dba001c00780150042004402b801b0026003400b8c4f02920ef41e480090eb21374431802513ba27844de878914b20b4428185770502077c17a40098002000c00a800d0292008c00f8cd1001100963ac84dd064a47dc6c489c1031e24ec281401f8002001400580030dba001c00780150042004402b801b002600340a483bd00460024630801e8047001c00186dd0002002c0028057002a008400780110036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok650785 : (runProg 6 (evenMask 217) (s650785,get4 s650785 0) p650785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  intro h6 h16 h22 h24 h30 h39 h40 h63 h64 h80 h116 h118
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u25 := Z1254
  have u89 := Z1255
  have u103 := (R u39 Z1977 39)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u127 := (R u63 Z3211 63)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s650785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2820,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z641 u9 9),Z3582,(R Z641 u9 9),(R Z641 u9 9)⟩,Z1440,(R u105 Z2211 105)⟩,⟨⟨Z161,(R Z3075 u64 64),Z161,Z161⟩,⟨(R u22 Z895 22),Z3735,(R u22 Z895 22),(R u22 Z895 22)⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),Z2331⟩,⟨⟨Z314,Z3303,Z314,Z314⟩,⟨(R (R Z1090 u81 81) u86 86),Z3871,(R (R Z1090 u81 81) u86 86),(R (R Z1090 u81 81) u86 86)⟩,(R Z1840 u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z512,Z3441,Z512,Z512⟩,(R u89 Z1318 89),(R u39 Z2003 39),(R u116 Z2669 116)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z692 u6 6) u16 16) u30 30),Z3637,(R (R (R Z692 u6 6) u16 16) u30 30),(R (R (R Z692 u6 6) u16 16) u30 30)⟩,(R u89 Z1480 89),Z2240⟩,⟨⟨Z185,(R u63 Z3107 63),Z185,Z185⟩,⟨Z942,Z3773,Z942,Z942⟩,Z1654,Z2354⟩,⟨⟨(R Z350 u103 103),Z3321,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1167,Z3893,Z1167,Z1167⟩,(R u39 Z1873 39),(R Z2485 u80 80)⟩,⟨⟨Z546,Z3467,Z546,Z546⟩,(R u25 Z1357 25),(R u41 Z2090 41),(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z2970 u57 57),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z718 u80 80),Z3668,(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1551 u86 86),Z2265⟩,⟨⟨(R u65 Z225 65),Z3166,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z988 u81 81),Z3823,(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1736 u33 33),Z2375⟩,⟨⟨Z395,Z3340,Z395,Z395⟩,Z1232,Z1924,(R u49 Z2532 49)⟩,⟨⟨(R Z586 u16 16),Z3514,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1401,(R u41 Z2127 41),(R u22 Z2738 22)⟩⟩,⟨⟨⟨Z141,Z3007,Z141,Z141⟩,⟨Z761,Z3701,Z761,Z761⟩,(R u63 Z1572 63),(R u41 Z2293 41)⟩,⟨⟨Z291,(R u63 Z3222 63),Z291,Z291⟩,⟨(R u116 Z1034 116),Z3854,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1773,(R u63 Z2392 63)⟩,⟨⟨Z479,Z3415,Z479,Z479⟩,(R u25 Z1261 25),(R Z1973 u118 118),(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨(R Z613 u80 80),Z3542,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1418,(R u41 Z2173 41),(R u39 Z2790 39)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2839 u103 103) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z647,Z3608,Z647,Z647⟩,Z1446,Z2228⟩,⟨⟨Z173,Z3082,Z173,Z173⟩,⟨(R u22 Z900 22),Z3756,(R u22 Z900 22),(R u22 Z900 22)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2338⟩,⟨⟨(R u39 Z318 39),Z3307,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R (R (R u22 (R Z1116 u6 6) 22) u24 24) u30 30),Z3875,(R (R (R u22 (R Z1116 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1116 u6 6) 22) u24 24) u30 30)⟩,(R u116 Z1847 116),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨Z521,Z3449,Z521,Z521⟩,(R u89 Z1322 89),Z2070,(R u116 Z2673 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z696 u6 6) u30 30),Z3647,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,(R u89 Z1490 89),Z2245⟩,⟨⟨Z191,(R u63 Z3119 63),Z191,Z191⟩,⟨Z946,Z3778,Z946,Z946⟩,(R Z1658 u80 80),Z2363⟩,⟨⟨(R (R (R Z374 u6 6) u16 16) u24 24),Z3326,(R (R (R Z374 u6 6) u16 16) u24 24),(R (R (R Z374 u6 6) u16 16) u24 24)⟩,⟨(R Z1172 u24 24),Z3901,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1880,(R u49 Z2491 49)⟩,⟨⟨Z557,Z3495,Z557,Z557⟩,(R u89 Z1370 89),(R u105 Z2106 105),(R u49 Z2699 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2985,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z723 u80 80),Z3674,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1556,Z2269⟩,⟨⟨(R u65 Z232 65),(R (R Z3181 u30 30) u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z997,Z3829,Z997,Z997⟩,Z1751,Z2379⟩,⟨⟨Z402,Z3351,Z402,Z402⟩,Z1236,(R Z1945 u40 40),(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨(R Z590 u16 16),Z3524,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1405,(R u105 Z2146 105),Z2745⟩⟩,⟨⟨⟨Z149,(R Z3023 u57 57),Z149,Z149⟩,⟨Z765,Z3708,Z765,Z765⟩,Z1582,(R u105 Z2303 105)⟩,⟨⟨(R Z298 u86 86),(R u63 Z3228 63),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u22 Z1044 22),Z3858,(R u22 Z1044 22),(R u22 Z1044 22)⟩,(R u39 Z1784 39),(R u63 (R u39 Z2399 39) 63)⟩,⟨⟨Z496,Z3422,Z496,Z496⟩,(R u89 Z1277 89),(R u39 Z1988 39),(R u113 Z2614 113)⟩,⟨⟨(R Z617 u80 80),Z3557,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1428,(R u41 Z2183 41),Z2794⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z2863 u24 24) u40 40) u52 52),Z35,Z35⟩,⟨Z654,Z3615,Z654,Z654⟩,(R u25 Z1460 25),Z2232⟩,⟨⟨Z177,(R u116 Z3092 116),Z177,Z177⟩,⟨(R Z907 u17 17),Z3761,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1637,Z2342⟩,⟨⟨Z328,(R Z3311 u127 127),Z328,Z328⟩,⟨(R (R u22 (R Z1120 u6 6) 22) u30 30),Z3879,(R (R u22 (R Z1120 u6 6) 22) u30 30),(R (R u22 (R Z1120 u6 6) 22) u30 30)⟩,(R u116 Z1858 116),Z2467⟩,⟨⟨Z531,Z3455,Z531,Z531⟩,Z1341,Z2074,(R u116 Z2677 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2958,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z704,Z3653,Z704,Z704⟩,Z1529,Z2255⟩,⟨⟨(R u1 Z205 1),Z3139,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z960 u17 17),Z3784,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1725,Z2367⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3331,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1182,Z3908,Z1182,Z1182⟩,Z1891,(R u113 Z2507 113)⟩,⟨⟨Z567,Z3501,Z567,Z567⟩,(R u89 Z1380 89),(R u41 Z2119 41),(R u113 Z2719 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2991,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z738,Z3680,Z738,Z738⟩,(R u63 Z1560 63),Z2273⟩,⟨⟨(R u65 Z239 65),Z3200,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1012 u24 24) u52 52),Z3842,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,(R Z1759 u97 97),(R u39 Z2384 39)⟩,⟨⟨Z459,Z3392,Z459,Z459⟩,Z1246,(R (R Z1950 u6 6) u40 40),Z2575⟩,⟨⟨Z595,Z3530,Z595,Z595⟩,Z1409,(R u105 Z2150 105),(R u22 Z2749 22)⟩⟩,⟨⟨⟨Z153,(R (R Z3047 u121 121) u127 127),Z153,Z153⟩,⟨Z770,Z3721,Z770,Z770⟩,Z1593,(R u105 Z2313 105)⟩,⟨⟨Z303,(R (R u63 Z3232 63) u64 64),Z303,Z303⟩,⟨(R u22 Z1051 22),Z3862,(R u22 Z1051 22),(R u22 Z1051 22)⟩,Z1801,Z2412⟩,⟨⟨Z500,Z3428,Z500,Z500⟩,(R u25 Z1291 25),(R u39 Z1993 39),(R u116 Z2661 116)⟩,⟨⟨Z622,Z3566,Z622,Z622⟩,Z1432,Z2195,(R u63 (R u39 Z2801 39) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u116 Z2871 116),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z666 u73 73),Z3619,(R Z666 u73 73),(R Z666 u73 73)⟩,(R Z1471 u30 30),Z2236⟩,⟨⟨Z181,(R u116 Z3096 116),Z181,Z181⟩,⟨(R (R Z932 u81 81) u86 86),Z3765,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,Z1645,Z2346⟩,⟨⟨Z334,Z3317,Z334,Z334⟩,⟨Z1160,Z3883,Z1160,Z1160⟩,(R u116 Z1863 116),Z2475⟩,⟨⟨(R Z538 u9 9),Z3462,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u25 Z1345 25),(R Z2079 u103 103),Z2681⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2963,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z714,Z3660,Z714,Z714⟩,Z1539,Z2260⟩,⟨⟨(R u1 Z212 1),(R (R Z3153 u121 121) u127 127),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z970,Z3792,Z970,Z970⟩,Z1730,Z2371⟩,⟨⟨Z386,Z3335,Z386,Z386⟩,⟨Z1197,Z3915,Z1197,Z1197⟩,Z1907,(R u49 Z2527 49)⟩,⟨⟨Z574,Z3508,Z574,Z574⟩,Z1392,(R u41 Z2123 41),(R u113 Z2726 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2999,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z747 u16 16),Z3686,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1567,(R u41 Z2282 41)⟩,⟨⟨Z282,Z3207,Z282,Z282⟩,⟨(R u116 Z1024 116),Z3848,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1765,(R u63 Z2388 63)⟩,⟨⟨Z474,Z3397,Z474,Z474⟩,(R Z1250 u86 86),Z1965,(R u49 Z2590 49)⟩,⟨⟨Z605,Z3536,Z605,Z605⟩,Z1413,Z2169,(R u22 Z2753 22)⟩⟩,⟨⟨⟨Z157,Z3062,Z157,Z157⟩,⟨(R Z774 u80 80),Z3729,(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z1603 u127 127),(R u105 Z2320 105)⟩,⟨⟨(R u39 Z307 39),(R (R u63 Z3236 63) u64 64),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R Z1068 u17 17),Z3867,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1818,(R (R Z2433 u103 103) u127 127)⟩,⟨⟨Z505,Z3434,Z505,Z505⟩,(R u25 Z1298 25),(R (R u39 Z1999 39) u40 40),(R u116 Z2665 116)⟩,⟨⟨Z633,Z3575,Z633,Z633⟩,Z1436,(R u105 Z2200 105),(R u63 Z2805 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z2834 u103 103) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z643 u9 9),Z3585,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1442,(R u105 Z2212 105)⟩,⟨⟨Z163,(R Z3076 u52 52),Z163,Z163⟩,⟨(R u22 Z896 22),Z3741,(R u22 Z896 22),(R u22 Z896 22)⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),Z2332⟩,⟨⟨(R u39 Z315 39),Z3304,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R (R Z1091 u81 81) u86 86),Z3872,(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,(R (R Z1841 u40 40) u52 52),(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z517,Z3445,Z517,Z517⟩,(R u89 Z1319 89),Z2067,(R u116 Z2670 116)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u116 Z2883 116),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z693 u6 6) u16 16),Z3639,(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,(R u89 Z1484 89),Z2241⟩,⟨⟨Z186,(R u63 Z3108 63),Z186,Z186⟩,⟨Z943,Z3774,Z943,Z943⟩,(R Z1655 u80 80),Z2357⟩,⟨⟨(R Z351 u103 103),Z3323,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1169 u24 24),Z3896,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u39 Z1874 39),(R Z2486 u80 80)⟩,⟨⟨Z547,Z3488,Z547,Z547⟩,Z1366,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z2971 u57 57),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z719 u80 80),Z3670,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1552 u86 86),Z2266⟩,⟨⟨(R u65 Z226 65),Z3175,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z989,Z3826,Z989,Z989⟩,(R Z1737 u33 33),Z2376⟩,⟨⟨Z398,Z3341,Z398,Z398⟩,Z1233,Z1929,(R Z2548 u52 52)⟩,⟨⟨(R Z587 u16 16),Z3515,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1402,Z2143,Z2742⟩⟩,⟨⟨⟨Z146,(R u63 Z3016 63),Z146,Z146⟩,⟨Z762,Z3703,Z762,Z762⟩,(R u63 Z1573 63),(R u41 Z2294 41)⟩,⟨⟨(R Z294 u86 86),(R u63 Z3224 63),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u116 Z1035 116),Z3855,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1774,(R u63 (R u39 Z2396 39) 63)⟩,⟨⟨(R Z482 u9 9),Z3417,(R Z482 u9 9),(R Z482 u9 9)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R Z1974 u118 118),(R u116 (R u113 Z2604 113) 116)⟩,⟨⟨(R Z614 u80 80),Z3543,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1425,(R u41 Z2174 41),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z648,Z3609,Z648,Z648⟩,Z1447,Z2229⟩,⟨⟨Z174,Z3084,Z174,Z174⟩,⟨(R u22 Z901 22),Z3758,(R u22 Z901 22),(R u22 Z901 22)⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z2339⟩,⟨⟨(R u39 Z319 39),Z3308,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R (R (R u22 Z1117 22) u24 24) u30 30),Z3876,(R (R (R u22 Z1117 22) u24 24) u30 30),(R (R (R u22 Z1117 22) u24 24) u30 30)⟩,(R u116 Z1852 116),Z2463⟩,⟨⟨Z522,Z3451,Z522,Z522⟩,(R u89 Z1323 89),Z2071,(R u116 Z2674 116)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2890 u118 118),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z697 u6 6) u16 16) u30 30),Z3649,(R (R (R Z697 u6 6) u16 16) u30 30),(R (R (R Z697 u6 6) u16 16) u30 30)⟩,(R u89 Z1491 89),Z2246⟩,⟨⟨Z192,(R u63 Z3120 63),Z192,Z192⟩,⟨Z954,Z3780,Z954,Z954⟩,Z1712,Z2364⟩,⟨⟨(R (R (R Z375 u6 6) u16 16) u40 40),Z3327,(R (R (R Z375 u6 6) u16 16) u40 40),(R (R (R Z375 u6 6) u16 16) u40 40)⟩,⟨(R Z1173 u24 24),Z3903,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1881,(R u49 Z2495 49)⟩,⟨⟨(R Z562 u73 73),Z3496,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1371 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2988,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z724,Z3675,Z724,Z724⟩,(R u63 Z1557 63),Z2270⟩,⟨⟨(R u65 Z233 65),(R (R Z3182 u30 30) u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1003,Z3830,Z1003,Z1003⟩,Z1753,Z2380⟩,⟨⟨(R Z403 u80 80),Z3363,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1237,(R (R Z1946 u6 6) u40 40),(R u113 Z2556 113)⟩,⟨⟨(R Z591 u16 16),Z3525,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1406,(R u105 Z2147 105),Z2746⟩⟩,⟨⟨⟨Z150,Z3034,Z150,Z150⟩,⟨Z767,Z3712,Z767,Z767⟩,Z1584,(R u105 Z2307 105)⟩,⟨⟨(R Z299 u86 86),(R u63 Z3229 63),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u22 Z1045 22),Z3859,(R u22 Z1045 22),(R u22 Z1045 22)⟩,Z1785,(R u39 Z2400 39)⟩,⟨⟨Z497,Z3424,Z497,Z497⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u39 Z1990 39),(R u113 Z2616 113)⟩,⟨⟨Z618,Z3559,Z618,Z618⟩,Z1429,(R u41 Z2184 41),(R u63 (R u39 Z2795 39) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z658,Z3616,Z658,Z658⟩,(R u25 Z1464 25),Z2233⟩,⟨⟨Z178,(R u116 Z3093 116),Z178,Z178⟩,⟨Z923,Z3762,Z923,Z923⟩,Z1639,Z2343⟩,⟨⟨Z329,(R Z3312 u127 127),Z329,Z329⟩,⟨(R (R (R u22 (R Z1121 u6 6) 22) u24 24) u30 30),Z3880,(R (R (R u22 (R Z1121 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1121 u6 6) 22) u24 24) u30 30)⟩,Z1859,Z2469⟩,⟨⟨Z532,Z3456,Z532,Z532⟩,(R u25 Z1342 25),Z2075,(R u116 Z2678 116)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2959,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z705,Z3654,Z705,Z705⟩,Z1530,Z2256⟩,⟨⟨(R u1 Z206 1),Z3140,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z962 u17 17),Z3787,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1727,Z2368⟩,⟨⟨(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),Z3332,(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40)⟩,⟨Z1184,Z3910,Z1184,Z1184⟩,(R Z1896 u33 33),(R u113 Z2511 113)⟩,⟨⟨Z568,Z3503,Z568,Z568⟩,(R u89 Z1381 89),(R u41 Z2120 41),(R u113 Z2720 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2993 u121 121),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z741,Z3682,Z741,Z741⟩,Z1561,Z2276⟩,⟨⟨Z244,Z3203,Z244,Z244⟩,⟨(R (R Z1014 u24 24) u52 52),Z3843,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R Z1761 u97 97),(R u63 Z2385 63)⟩,⟨⟨Z470,Z3393,Z470,Z470⟩,Z1247,Z1951,(R u49 Z2586 49)⟩,⟨⟨Z599,Z3531,Z599,Z599⟩,Z1410,(R u105 Z2151 105),(R u22 Z2750 22)⟩⟩,⟨⟨⟨Z154,(R (R Z3051 u121 121) u127 127),Z154,Z154⟩,⟨(R Z771 u80 80),Z3724,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1596,(R u105 Z2314 105)⟩,⟨⟨(R u39 Z304 39),(R (R u63 Z3233 63) u64 64),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u22 Z1052 22),Z3863,(R u22 Z1052 22),(R u22 Z1052 22)⟩,(R (R Z1812 u97 97) u103 103),Z2415⟩,⟨⟨Z501,Z3430,Z501,Z501⟩,(R u25 Z1292 25),(R u39 Z1995 39),(R u116 Z2662 116)⟩,⟨⟨Z627,Z3568,Z627,Z627⟩,Z1433,(R u105 Z2197 105),(R u63 Z2802 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u116 Z2872 116),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z669 u73 73),Z3620,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u89 Z1474 89),Z2237⟩,⟨⟨Z182,(R u116 Z3098 116),Z182,Z182⟩,⟨(R (R Z934 u81 81) u86 86),Z3767,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,Z1647,Z2347⟩,⟨⟨Z340,Z3318,Z340,Z340⟩,⟨Z1162,Z3884,Z1162,Z1162⟩,(R u116 Z1864 116),Z2478⟩,⟨⟨Z543,Z3463,Z543,Z543⟩,(R u25 Z1352 25),(R Z2081 u103 103),(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2964,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z715,Z3663,Z715,Z715⟩,Z1542,Z2261⟩,⟨⟨(R u1 Z213 1),(R (R Z3157 u121 121) u127 127),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z979,Z3801,Z979,Z979⟩,Z1731,Z2372⟩,⟨⟨Z389,Z3337,Z389,Z389⟩,Z1198,(R (R Z1919 u97 97) u103 103),(R u49 Z2528 49)⟩,⟨⟨Z575,Z3509,Z575,Z575⟩,Z1394,(R u41 Z2124 41),(R Z2731 u118 118)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z3004 63),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z748 u16 16),Z3688,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u63 Z1568 63),(R u41 Z2283 41)⟩,⟨⟨Z284,(R Z3208 u118 118),Z284,Z284⟩,⟨(R u116 Z1025 116),Z3849,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u39 Z1770 39),Z2389⟩,⟨⟨Z476,Z3399,Z476,Z476⟩,(R Z1251 u86 86),Z1968,(R u49 Z2591 49)⟩,⟨⟨Z606,Z3538,Z606,Z606⟩,Z1414,Z2170,(R u22 Z2754 22)⟩⟩,⟨⟨⟨Z158,Z3068,Z158,Z158⟩,⟨(R Z775 u80 80),Z3730,(R Z775 u80 80),(R Z775 u80 80)⟩,(R Z1604 u127 127),(R u105 Z2321 105)⟩,⟨⟨Z308,(R u63 Z3237 63),Z308,Z308⟩,⟨Z1082,Z3868,Z1082,Z1082⟩,Z1822,(R (R Z2434 u103 103) u127 127)⟩,⟨⟨(R Z507 u73 73),Z3436,(R Z507 u73 73),(R Z507 u73 73)⟩,(R Z1314 u30 30),(R (R u39 Z2000 39) u40 40),(R u116 Z2666 116)⟩,⟨⟨Z634,Z3577,Z634,Z634⟩,Z1437,(R u105 Z2207 105),(R u39 Z2806 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z2837 u103 103) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z644 u9 9),Z3586,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1444,Z2221⟩,⟨⟨Z165,(R (R Z3077 u52 52) u64 64),Z165,Z165⟩,⟨Z897,Z3745,Z897,Z897⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2333⟩,⟨⟨(R u39 Z316 39),Z3305,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R (R Z1093 u81 81) u86 86),Z3873,(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,(R (R Z1843 u40 40) u52 52),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z518,Z3446,Z518,Z518⟩,(R u89 Z1320 89),Z2068,(R u116 Z2671 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u116 Z2884 116),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z3641,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u89 Z1485 89),Z2242⟩,⟨⟨Z187,(R u63 Z3109 63),Z187,Z187⟩,⟨Z944,Z3775,Z944,Z944⟩,(R Z1656 u80 80),Z2358⟩,⟨⟨(R Z352 u103 103),Z3324,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1170 u24 24),Z3897,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u39 Z1875 39),(R Z2487 u80 80)⟩,⟨⟨Z548,Z3491,Z548,Z548⟩,(R u89 Z1368 89),(R u105 Z2101 105),(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2983,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z720 u80 80),Z3671,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1553,Z2267⟩,⟨⟨(R u65 Z227 65),(R Z3179 u64 64),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z991,Z3827,Z991,Z991⟩,Z1749,Z2377⟩,⟨⟨(R Z400 u80 80),Z3345,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1234,Z1930,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨(R Z588 u16 16),Z3521,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1403,(R u105 Z2144 105),(R u22 Z2743 22)⟩⟩,⟨⟨⟨Z147,(R u63 Z3017 63),Z147,Z147⟩,⟨Z763,Z3704,Z763,Z763⟩,Z1574,(R u41 Z2295 41)⟩,⟨⟨(R Z296 u86 86),(R u63 Z3226 63),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1036,Z3856,Z1036,Z1036⟩,(R u39 Z1782 39),(R u39 Z2397 39)⟩,⟨⟨(R Z483 u9 9),Z3418,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u89 Z1272 89),(R Z1975 u118 118),(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨Z615,Z3553,Z615,Z615⟩,Z1426,(R u41 Z2181 41),(R u63 Z2792 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z2861 u40 40) u52 52) u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z652,Z3613,Z652,Z652⟩,(R u25 Z1458 25),Z2230⟩,⟨⟨Z175,(R u116 Z3087 116),Z175,Z175⟩,⟨(R u22 Z902 22),Z3759,(R u22 Z902 22),(R u22 Z902 22)⟩,Z1634,Z2340⟩,⟨⟨(R u39 Z320 39),Z3309,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R u22 (R Z1118 u6 6) 22) u24 24),Z3877,(R (R u22 (R Z1118 u6 6) 22) u24 24),(R (R u22 (R Z1118 u6 6) 22) u24 24)⟩,(R u116 Z1854 116),Z2464⟩,⟨⟨Z529,Z3452,Z529,Z529⟩,(R u89 Z1324 89),Z2072,(R u116 Z2675 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2946,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z702,Z3651,Z702,Z702⟩,(R u89 Z1492 89),Z2247⟩,⟨⟨Z193,(R u63 Z3121 63),Z193,Z193⟩,⟨Z956,Z3782,Z956,Z956⟩,Z1723,Z2365⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3328,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1177,Z3904,Z1177,Z1177⟩,(R u39 Z1885 39),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R Z564 u73 73),Z3498,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1378 89),Z2117,Z2705⟩⟩,⟨⟨⟨Z113,Z2989,Z113,Z113⟩,⟨Z735,Z3677,Z735,Z735⟩,Z1558,Z2271⟩,⟨⟨(R u65 Z237 65),(R (R Z3184 u30 30) u64 64),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1010 u24 24),Z3831,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1755,Z2381⟩,⟨⟨(R Z404 u80 80),Z3370,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1244,(R (R Z1947 u6 6) u40 40),(R u113 Z2557 113)⟩,⟨⟨Z593,Z3527,Z593,Z593⟩,Z1407,(R u105 Z2148 105),(R u22 Z2747 22)⟩⟩,⟨⟨⟨Z151,Z3035,Z151,Z151⟩,⟨Z768,Z3716,Z768,Z768⟩,Z1585,(R u105 Z2308 105)⟩,⟨⟨Z300,(R u63 Z3230 63),Z300,Z300⟩,⟨(R u22 Z1046 22),Z3860,(R u22 Z1046 22),(R u22 Z1046 22)⟩,(R Z1789 u33 33),(R u63 Z2401 63)⟩,⟨⟨Z498,Z3425,Z498,Z498⟩,Z1288,(R u39 Z1991 39),(R u116 Z2659 116)⟩,⟨⟨Z620,Z3560,Z620,Z620⟩,Z1430,(R u41 Z2185 41),(R u63 Z2796 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z659,Z3617,Z659,Z659⟩,(R u25 Z1465 25),Z2234⟩,⟨⟨Z179,Z3094,Z179,Z179⟩,⟨(R (R Z930 u81 81) u86 86),Z3763,(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,Z1641,Z2344⟩,⟨⟨Z331,(R Z3313 u127 127),Z331,Z331⟩,⟨Z1148,Z3881,Z1148,Z1148⟩,(R u116 Z1860 116),Z2472⟩,⟨⟨(R Z533 u9 9),Z3458,(R Z533 u9 9),(R Z533 u9 9)⟩,(R u25 Z1343 25),Z2076,(R u116 Z2679 116)⟩⟩,⟨⟨⟨Z87,Z2960,Z87,Z87⟩,⟨Z706,Z3656,Z706,Z706⟩,Z1536,Z2258⟩,⟨⟨(R u1 Z207 1),Z3141,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z967,Z3789,Z967,Z967⟩,Z1728,Z2369⟩,⟨⟨Z382,Z3333,Z382,Z382⟩,⟨Z1195,Z3911,Z1195,Z1195⟩,Z1905,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z569,Z3505,Z569,Z569⟩,(R u89 Z1382 89),(R u41 Z2121 41),(R u113 Z2724 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z2996 u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z745 u16 16),Z3683,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u63 Z1562 63),(R u41 Z2277 41)⟩,⟨⟨Z275,(R Z3205 u118 118),Z275,Z275⟩,⟨(R (R Z1015 u24 24) u52 52),Z3845,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,(R Z1762 u97 97),Z2386⟩,⟨⟨Z471,Z3394,Z471,Z471⟩,(R Z1248 u86 86),Z1954,(R u49 Z2587 49)⟩,⟨⟨Z600,Z3533,Z600,Z600⟩,Z1411,(R u105 Z2152 105),Z2751⟩⟩,⟨⟨⟨Z155,Z3052,Z155,Z155⟩,⟨(R Z772 u80 80),Z3725,(R Z772 u80 80),(R Z772 u80 80)⟩,(R Z1601 u127 127),(R u105 Z2315 105)⟩,⟨⟨Z305,(R (R u63 Z3234 63) u64 64),Z305,Z305⟩,⟨Z1056,Z3864,Z1056,Z1056⟩,(R (R Z1814 u97 97) u103 103),(R (R Z2429 u103 103) u127 127)⟩,⟨⟨Z502,Z3432,Z502,Z502⟩,(R u25 Z1296 25),(R u39 Z1997 39),(R u116 Z2663 116)⟩,⟨⟨Z628,Z3570,Z628,Z628⟩,Z1434,(R u105 Z2198 105),(R u39 Z2803 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u116 Z2873 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z670 u73 73),Z3632,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1478 89),Z2238⟩,⟨⟨Z183,Z3101,Z183,Z183⟩,⟨Z936,Z3769,Z936,Z936⟩,Z1650,Z2348⟩,⟨⟨Z343,Z3319,Z343,Z343⟩,⟨Z1163,Z3885,Z1163,Z1163⟩,Z1866,(R Z2483 u80 80)⟩,⟨⟨Z544,Z3464,Z544,Z544⟩,(R u25 Z1355 25),(R u41 Z2085 41),(R u49 Z2686 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2968 u57 57),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z716,Z3665,Z716,Z716⟩,Z1545,Z2262⟩,⟨⟨(R Z218 u6 6),Z3158,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z980,Z3803,Z980,Z980⟩,Z1732,Z2373⟩,⟨⟨Z391,Z3338,Z391,Z391⟩,Z1199,(R (R Z1920 u97 97) u103 103),(R u49 Z2530 49)⟩,⟨⟨Z579,Z3510,Z579,Z579⟩,Z1399,(R u41 Z2125 41),Z2736⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 Z3005 63),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z749 u16 16),Z3697,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u63 Z1569 63),(R u41 Z2287 41)⟩,⟨⟨Z286,(R Z3209 u118 118),Z286,Z286⟩,⟨Z1027,Z3852,Z1027,Z1027⟩,(R u39 Z1771 39),(R u63 (R u39 Z2390 39) 63)⟩,⟨⟨Z477,Z3412,Z477,Z477⟩,(R u25 Z1256 25),(R Z1971 u118 118),(R Z2600 u52 52)⟩,⟨⟨Z607,Z3539,Z607,Z607⟩,Z1415,(R u41 Z2171 41),Z2787⟩⟩,⟨⟨⟨Z159,(R (R Z3073 u52 52) u64 64),Z159,Z159⟩,⟨Z883,Z3732,Z883,Z883⟩,(R Z1605 u127 127),Z2326⟩,⟨⟨(R u39 Z309 39),Z3301,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1083,Z3869,Z1083,Z1083⟩,Z1827,Z2435⟩,⟨⟨(R Z509 u73 73),Z3437,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u89 Z1315 89),(R (R u39 Z2001 39) u40 40),(R u116 Z2667 116)⟩,⟨⟨Z638,Z3579,Z638,Z638⟩,Z1438,(R u105 Z2208 105),(R u63 (R u39 Z2807 39) 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R Z2838 u103 103) u127 127),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z646,Z3594,Z646,Z646⟩,Z1445,Z2223⟩,⟨⟨Z172,(R (R Z3078 u52 52) u64 64),Z172,Z172⟩,⟨Z899,Z3749,Z899,Z899⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z2337⟩,⟨⟨Z317,Z3306,Z317,Z317⟩,⟨(R u22 Z1102 22),Z3874,(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R (R Z1844 u40 40) u52 52),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z519,Z3447,Z519,Z519⟩,(R u89 Z1321 89),Z2069,(R u116 Z2672 116)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u116 Z2885 116),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z695 u6 6) u16 16) u30 30),Z3644,(R (R (R Z695 u6 6) u16 16) u30 30),(R (R (R Z695 u6 6) u16 16) u30 30)⟩,(R u89 Z1486 89),Z2243⟩,⟨⟨Z190,Z3113,Z190,Z190⟩,⟨Z945,Z3776,Z945,Z945⟩,(R Z1657 u80 80),Z2359⟩,⟨⟨Z353,Z3325,Z353,Z353⟩,⟨(R Z1171 u24 24),Z3898,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1879,(R u49 Z2490 49)⟩,⟨⟨Z556,Z3493,Z556,Z556⟩,(R u89 Z1369 89),(R u105 Z2102 105),(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2984,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z721 u80 80),Z3672,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1555,Z2268⟩,⟨⟨(R u65 Z231 65),(R (R Z3180 u30 30) u64 64),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z992,Z3828,Z992,Z992⟩,Z1750,Z2378⟩,⟨⟨(R Z401 u80 80),Z3349,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1235,Z1932,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z589,Z3522,Z589,Z589⟩,Z1404,(R u105 Z2145 105),(R u22 Z2744 22)⟩⟩,⟨⟨⟨Z148,(R u63 Z3018 63),Z148,Z148⟩,⟨Z764,Z3706,Z764,Z764⟩,Z1581,Z2300⟩,⟨⟨(R Z297 u86 86),(R u63 Z3227 63),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1042,Z3857,Z1042,Z1042⟩,(R u39 Z1783 39),(R u63 Z2398 63)⟩,⟨⟨(R Z484 u9 9),Z3420,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u89 Z1273 89),(R Z1976 u118 118),(R u113 Z2612 113)⟩,⟨⟨(R Z616 u80 80),Z3555,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1427,(R u41 Z2182 41),(R u39 Z2793 39)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R Z2862 u24 24) u52 52) u64 64),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z653,Z3614,Z653,Z653⟩,(R u25 Z1459 25),Z2231⟩,⟨⟨Z176,Z3090,Z176,Z176⟩,⟨Z903,Z3760,Z903,Z903⟩,Z1636,Z2341⟩,⟨⟨Z321,Z3310,Z321,Z321⟩,⟨(R (R (R u22 (R Z1119 u6 6) 22) u24 24) u30 30),Z3878,(R (R (R u22 (R Z1119 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1119 u6 6) 22) u24 24) u30 30)⟩,Z1857,Z2466⟩,⟨⟨Z530,Z3454,Z530,Z530⟩,Z1340,Z2073,(R u116 Z2676 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2957,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z703,Z3652,Z703,Z703⟩,Z1497,Z2254⟩,⟨⟨Z194,(R Z3130 u57 57),Z194,Z194⟩,⟨(R Z957 u17 17),Z3783,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1724,Z2366⟩,⟨⟨(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),Z3330,(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40)⟩,⟨Z1180,Z3907,Z1180,Z1180⟩,(R u39 Z1887 39),(R u113 Z2506 113)⟩,⟨⟨Z565,Z3500,Z565,Z565⟩,(R u89 Z1379 89),(R u41 Z2118 41),(R u113 Z2718 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2990,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z736,Z3679,Z736,Z736⟩,Z1559,Z2272⟩,⟨⟨(R u65 Z238 65),Z3187,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z3832,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1756,Z2382⟩,⟨⟨(R Z405 u80 80),Z3385,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1245,(R (R Z1948 u6 6) u40 40),(R u113 Z2558 113)⟩,⟨⟨Z594,Z3528,Z594,Z594⟩,Z1408,(R u105 Z2149 105),Z2748⟩⟩,⟨⟨⟨Z152,(R (R Z3046 u121 121) u127 127),Z152,Z152⟩,⟨Z769,Z3719,Z769,Z769⟩,Z1587,(R u105 Z2309 105)⟩,⟨⟨Z302,(R u63 Z3231 63),Z302,Z302⟩,⟨(R u22 Z1050 22),Z3861,(R u22 Z1050 22),(R u22 Z1050 22)⟩,Z1800,(R u63 (R u39 Z2402 39) 63)⟩,⟨⟨Z499,Z3427,Z499,Z499⟩,(R u25 Z1290 25),(R u39 Z1992 39),(R u116 Z2660 116)⟩,⟨⟨Z621,Z3561,Z621,Z621⟩,Z1431,(R u41 Z2186 41),(R u39 Z2797 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z660,Z3618,Z660,Z660⟩,(R u25 Z1466 25),Z2235⟩,⟨⟨Z180,(R u116 Z3095 116),Z180,Z180⟩,⟨(R (R Z931 u81 81) u86 86),Z3764,(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,Z1643,Z2345⟩,⟨⟨Z332,(R Z3314 u127 127),Z332,Z332⟩,⟨Z1159,Z3882,Z1159,Z1159⟩,(R u116 Z1861 116),Z2473⟩,⟨⟨(R Z536 u9 9),Z3460,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u25 Z1344 25),(R Z2077 u103 103),(R u116 Z2680 116)⟩⟩,⟨⟨⟨Z88,Z2961,Z88,Z88⟩,⟨Z707,Z3658,Z707,Z707⟩,Z1538,Z2259⟩,⟨⟨(R u1 Z211 1),(R (R Z3152 u121 121) u127 127),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z968,Z3791,Z968,Z968⟩,Z1729,Z2370⟩,⟨⟨Z385,Z3334,Z385,Z385⟩,⟨Z1196,Z3914,Z1196,Z1196⟩,Z1906,Z2522⟩,⟨⟨Z573,Z3506,Z573,Z573⟩,(R u89 Z1383 89),(R u41 Z2122 41),(R u113 Z2725 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2997 u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z746 u16 16),Z3684,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u63 Z1563 63),(R u41 Z2281 41)⟩,⟨⟨Z277,(R Z3206 u118 118),Z277,Z277⟩,⟨(R u116 Z1019 116),Z3847,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R Z1763 u97 97),(R u39 Z2387 39)⟩,⟨⟨Z472,Z3395,Z472,Z472⟩,(R Z1249 u86 86),Z1959,(R u49 Z2589 49)⟩,⟨⟨Z601,Z3534,Z601,Z601⟩,Z1412,(R u105 Z2153 105),(R u22 Z2752 22)⟩⟩,⟨⟨⟨Z156,Z3056,Z156,Z156⟩,⟨(R Z773 u80 80),Z3726,(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z1602 u127 127),(R u105 Z2319 105)⟩,⟨⟨Z306,(R (R u63 Z3235 63) u64 64),Z306,Z306⟩,⟨Z1057,Z3866,Z1057,Z1057⟩,(R (R Z1817 u97 97) u103 103),(R (R Z2432 u103 103) u127 127)⟩,⟨⟨Z503,Z3433,Z503,Z503⟩,(R u25 Z1297 25),(R (R u39 Z1998 39) u40 40),(R u116 Z2664 116)⟩,⟨⟨Z632,Z3572,Z632,Z632⟩,Z1435,(R u105 Z2199 105),(R u63 (R u39 Z2804 39) 63)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u6 6),Z2874,(R Z61 u6 6),(R Z61 u6 6)⟩,⟨Z671,Z3635,Z671,Z671⟩,(R u89 Z1479 89),Z2239⟩,⟨⟨Z184,Z3105,Z184,Z184⟩,⟨Z941,Z3771,Z941,Z941⟩,(R Z1653 u80 80),Z2349⟩,⟨⟨(R Z349 u103 103),Z3320,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1164,Z3886,Z1164,Z1164⟩,Z1871,(R Z2484 u80 80)⟩,⟨⟨Z545,Z3465,Z545,Z545⟩,(R u25 Z1356 25),(R u41 Z2086 41),(R u49 Z2687 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2969 u57 57),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z717,Z3666,Z717,Z717⟩,(R Z1550 u86 86),Z2264⟩,⟨⟨(R u65 Z221 65),Z3164,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z986 u81 81),Z3806,(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1734 u33 33),Z2374⟩,⟨⟨Z392,Z3339,Z392,Z392⟩,Z1200,(R (R Z1923 u97 97) u103 103),(R u49 Z2531 49)⟩,⟨⟨Z580,Z3512,Z580,Z580⟩,Z1400,(R u41 Z2126 41),Z2737⟩⟩,⟨⟨⟨Z139,(R u63 Z3006 63),Z139,Z139⟩,⟨Z750,Z3699,Z750,Z750⟩,(R u63 Z1571 63),(R u41 Z2289 41)⟩,⟨⟨Z288,(R Z3210 u118 118),Z288,Z288⟩,⟨(R u116 Z1033 116),Z3853,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u39 Z1772 39),(R u39 Z2391 39)⟩,⟨⟨Z478,Z3413,Z478,Z478⟩,(R u25 Z1257 25),Z1972,(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨(R Z612 u80 80),Z3540,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1417,(R u41 Z2172 41),(R u63 Z2789 63)⟩⟩,⟨⟨⟨Z160,(R (R Z3074 u52 52) u64 64),Z160,Z160⟩,⟨(R u22 Z894 22),Z3733,(R u22 Z894 22),(R u22 Z894 22)⟩,Z1606,Z2329⟩,⟨⟨(R u39 Z310 39),Z3302,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1084,Z3870,Z1084,Z1084⟩,(R (R Z1839 u40 40) u52 52),(R (R Z2456 u40 40) u64 64)⟩,⟨⟨(R Z510 u73 73),Z3439,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u89 Z1317 89),(R (R u39 Z2002 39) u40 40),(R u116 Z2668 116)⟩,⟨⟨(R Z640 u9 9),Z3581,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1439,(R u105 Z2209 105),Z2817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p650785 ok650785)
