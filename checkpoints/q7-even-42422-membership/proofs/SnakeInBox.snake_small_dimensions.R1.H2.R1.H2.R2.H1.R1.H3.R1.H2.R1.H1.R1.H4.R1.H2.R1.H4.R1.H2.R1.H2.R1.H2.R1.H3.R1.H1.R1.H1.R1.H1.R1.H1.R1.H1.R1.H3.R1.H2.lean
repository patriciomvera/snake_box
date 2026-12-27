import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s700171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445854497302812229816) (lf 57349) (lf 57349)) (node (lf 10773348923201055662084) (lf 3260771) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 35738221977645) (lf 1810525)) (node (node (lf 110510650499207) (lf 9445881521099197104318) (lf 110510650499207) (lf 110510650499207)) (node (lf 102815948431499) (lf 1966192) (lf 102815948431499) (lf 102815948431499)) (lf 35738356260921) (lf 141302345474265)) (node (node (lf 96216999387271) (lf 3227925) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766673) (lf 58829979623499) (lf 1080990369708572840)) (node (node (lf 119309428007063) (lf 3424567) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558569) (lf 14832803989) (lf 202317723713644))) (node (node (node (lf 13221568645) (lf 139105067032763) (lf 13221568645) (lf 13221568645)) (node (lf 25841275035655) (lf 3457393) (lf 25841275035655) (lf 25841275035655)) (lf 139101174472877) (lf 139103322218715)) (node (node (lf 7379454317793297612932) (lf 141304224686305) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11068532865973856059428) (lf 1153027620231151792) (lf 7315693637)) (node (node (lf 97316511015049) (lf 3277083) (lf 97316511015049) (lf 97316511015049)) (lf 12483739828) (lf 1679437) (lf 16846250187)) (node (node (lf 10404369013426501148682) (lf 3473729) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 94300641436780481776877608) (lf 14564384919) (lf 66528305913909))) (node (node (node (lf 9597689991) (lf 141304224768189) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531652230) (lf 3449251) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 69823350956063) (lf 69825498701855)) (node (node (lf 909820593553129611) (lf 3227907) (lf 909820593553129611) (lf 909820593553129611)) (lf 11142112669538808283150) (lf 125907571875973) (lf 7986798663)) (node (node (lf 116560313360516) (lf 3227941) (lf 116560313360516) (lf 116560313360516)) (lf 16443187381) (lf 16040681615) (lf 68726792429613)) (node (node (lf 34636696870935) (lf 3244363) (lf 34636696870935) (lf 34636696870935)) (lf 136902151184537) (lf 123709622493337) (lf 69827109511255))) (node (node (node (lf 40133852209159) (lf 69827243532351) (lf 40133852209159) (lf 40133852209159)) (node (lf 12416524453) (lf 3359103) (lf 12416524453) (lf 12416524453)) (lf 106115691307167) (lf 14967070879)) (node (node (lf 9887797121270329458692) (lf 3178761) (lf 9887797121270329458692) (lf 9887797121270329458692)) (lf 8781442908838841073806) (lf 14430036103) (lf 16175128745)) (node (node (lf 118209782210711) (lf 3522861) (lf 118209782210711) (lf 118209782210711)) (lf 3691307031) (lf 1794263) (lf 132507192090799)) (node (node (lf 122606218076303) (lf 3359067) (lf 122606218076303) (lf 122606218076303)) (lf 12685107355) (lf 6376087627) (lf 206716307161204)))) (node (node (node (node (lf 1138821) (lf 69827377979451) (lf 1138821) (lf 1138821)) (node (lf 95119098552453) (lf 3424615) (lf 95119098552453) (lf 95119098552453)) (lf 68723839311917) (lf 68725718605901)) (node (node (lf 84122371432581) (lf 141304359002353) (lf 84122371432581) (lf 84122371432581)) (lf 837765199746654346) (lf 175926223028284) (lf 140752589668568)) (node (node (lf 11745239183) (lf 3211543) (lf 11745239183) (lf 11745239183)) (lf 132504104607913) (lf 12175328519691929477130) (lf 1925227)) (node (node (lf 972861642219094152) (lf 3211577) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524279136297) (lf 9003002018649834291348) (lf 24696987758))) (node (node (node (lf 882795696851320965) (lf 1135045110511911098) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 56627600613383) (lf 3178869) (lf 56627600613383) (lf 56627600613383)) (lf 1135012671898730668) (lf 139103322218701)) (node (node (lf 122891) (lf 141303956250817) (lf 122891) (lf 122891)) (lf 96768634470564) (lf 46734412161093) (lf 6778560549)) (node (node (lf 11812348046) (lf 3440925) (lf 11812348046) (lf 11812348046)) (lf 3825639445) (lf 7315497029) (lf 68727060930667)) (node (node (lf 119857371897994) (lf 3178821) (lf 119857371897994) (lf 119857371897994)) (lf 136902151184567) (lf 16577650887) (lf 13724936101521842143284))) (node (node (node (lf 10134610055) (lf 139104664395965) (lf 10134610055) (lf 10134610055)) (node (lf 1333096278779019300) (lf 3187075) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 34638307647519) (lf 12913153249393756520478)) (node (node (lf 368651) (lf 3293443) (lf 368651) (lf 368651)) (lf 11142328850567594819598) (lf 125908377182341) (lf 1958119)) (node (node (lf 47830836387863) (lf 3162407) (lf 47830836387863) (lf 47830836387863)) (lf 12148056213) (lf 130856783528134) (lf 1957999)) (node (node (lf 34636696838159) (lf 3162451) (lf 34636696838159) (lf 34636696838159)) (lf 9150449853405299277976) (lf 136904298930377) (lf 13798705064517816729654))) (node (node (node (lf 22541666164741) (lf 14093884496544902529118) (lf 22541666164741) (lf 22541666164741)) (node (lf 6789194545579406164104) (lf 3506559) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866543) (lf 140202699579551)) (node (node (lf 17043571204103) (lf 3293453) (lf 17043571204103) (lf 17043571204103)) (lf 97318524526761) (lf 180324806475844) (lf 16712081637)) (node (node (lf 13745439023113) (lf 3457327) (lf 13745439023113) (lf 13745439023113)) (lf 12819308727) (lf 7852499029) (lf 17114734831)) (node (node (lf 855771350710796430) (lf 3318163) (lf 855771350710796430) (lf 855771350710796430)) (lf 16845889723) (lf 104576584825608357357895706) (lf 206716307144760)))) (node (node (node (node (lf 2483101701) (lf 67627146502203) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 3260781) (lf 99517413499013) (lf 99517413499013)) (lf 8389107765) (lf 68725987057741)) (node (node (lf 110511187370117) (lf 141304358969569) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 141300197744829) (lf 876647)) (node (node (lf 96217938911367) (lf 3375385) (lf 96217938911367) (lf 96217938911367)) (lf 8855234388183685070992) (lf 13758980235) (lf 8255299691)) (node (node (lf 972878684850651272) (lf 3473723) (lf 972878684850651272) (lf 972878684850651272)) (lf 66524816023605) (lf 6376054807) (lf 141303419363505))) (node (node (node (lf 4764803079) (lf 68727732084797) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912192706764806) (lf 3162487) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 35738356244527) (lf 1135030266232520908)) (node (node (lf 2885804043) (lf 9482770506747171700928) (lf 2885804043) (lf 2885804043)) (lf 1433647) (lf 46734143692805) (lf 1876133)) (node (node (lf 3556974613) (lf 3359007) (lf 3556974613) (lf 3556974613)) (lf 7852236853) (lf 13758972100) (lf 68726792478765)) (node (node (lf 499739) (lf 3211591) (lf 499739) (lf 499739)) (lf 106115288703145) (lf 123709622509769) (lf 136905641074869))) (node (node (node (lf 13355901063) (lf 1153060609606779068) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335525) (lf 3309947) (lf 101716168335525) (lf 101716168335525)) (lf 96114251527134608856891438) (lf 123710025195679)) (node (node (lf 5167521797) (lf 3416479) (lf 5167521797) (lf 5167521797)) (lf 105015105904807) (lf 56630687899719) (lf 16577847527)) (node (node (lf 10256777044239291965446) (lf 3424553) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1499191) (lf 130856783495310) (lf 62129856897071)) (node (node (lf 10551816850382935736334) (lf 3293523) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 8254890043) (lf 9150593986187843240136) (lf 140204444672183))) (node (node (node (lf 40133852274697) (lf 14093884494345342271550) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827026571307) (lf 1294366) (lf 58827026571307) (lf 58827026571307)) (lf 140200551833759) (lf 193520556818524)) (node (node (lf 25840603750407) (lf 3375377) (lf 25840603750407) (lf 25840603750407)) (lf 106114751783081) (lf 180324806475784) (lf 16711983273)) (node (node (lf 1261021641035644936) (lf 3195187) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819292327) (lf 7852433429) (lf 140203773485231)) (node (node (lf 999903581552427150) (lf 3440993) (lf 999903581552427150) (lf 999903581552427150)) (lf 9224227824150619963546) (lf 14832853147) (lf 16712130777)))) (node (node (node (node (lf 2483200005) (lf 140204713140459) (lf 2483200005) (lf 2483200005)) (node (lf 1026915284316102788) (lf 3285391) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 139101174472891) (lf 6241820749)) (node (node (lf 110512261177481) (lf 141304358772929) (lf 110512261177481) (lf 110512261177481)) (lf 4094009381) (lf 141300197695665) (lf 1925351)) (node (node (lf 6420178585566483398790) (lf 3490073) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 168229171806260) (lf 15772377291) (lf 109412288176133265261412394)) (node (node (lf 6107160603) (lf 3350935) (lf 6107160603) (lf 6107160603)) (lf 35737953443865) (lf 12618104422856248573974) (lf 68727597867109))) (node (node (node (lf 2617434119) (lf 14020088513050675347516) (lf 2617434119) (lf 2617434119)) (node (lf 127005338443943) (lf 3309943) (lf 127005338443943) (lf 127005338443943)) (lf 35738356211743) (lf 69825498701915)) (node (node (lf 13624270987) (lf 3162371) (lf 13624270987) (lf 13624270987)) (lf 61026049810447) (lf 117111747322053) (lf 1892455)) (node (node (lf 117108257235077) (lf 3490079) (lf 117108257235077) (lf 117108257235077)) (lf 93091568025198314593222676) (lf 16040681671) (lf 68727060930637)) (node (node (lf 761917) (lf 3424585) (lf 761917) (lf 761917)) (lf 136901614280873) (lf 119311441666201) (lf 1117027413064843444))) (node (node (node (lf 13745036271623) (lf 69827243729007) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416524455) (lf 3416479) (lf 12416524455) (lf 12416524455)) (lf 140200686117051) (lf 17114603743)) (node (node (lf 368645) (lf 3547567) (lf 368645) (lf 368645)) (lf 131404458746027) (lf 14430052551) (lf 16577781927)) (node (node (lf 100615582834823) (lf 3244331) (lf 100615582834823) (lf 100615582834823)) (lf 7986421815) (lf 745559) (lf 13503584177088541573222)) (node (node (lf 10551960982613777367054) (lf 3490133) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8254873627) (lf 9150593986187708924056) (lf 1144050661371723958))) (node (node (node (lf 79791760533807327459983364) (lf 140204578693311) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736881380184383498) (lf 1572928) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 9371810785588751483038) (lf 23623114846)) (node (node (lf 87420906365067) (lf 3490065) (lf 87420906365067) (lf 87420906365067)) (lf 132503030849681) (lf 13490512009) (lf 16174882985)) (node (node (lf 101715094462613) (lf 3326259) (lf 101715094462613) (lf 101715094462613)) (lf 16577388711) (lf 16443449557) (lf 16040911023)) (node (node (lf 55528357437477) (lf 3539297) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311931) (lf 16846119115) (lf 16712114361))))) (node (node (node (node (node (lf 90119) (lf 2056315) (lf 90119) (lf 90119)) (node (lf 10773348927599102173188) (lf 3309923) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 4362575925) (lf 53332555817037)) (node (node (lf 92919001325703) (lf 9445881518900173848766) (lf 92919001325703) (lf 92919001325703)) (node (lf 129205167038635) (lf 2031736) (lf 129205167038635) (lf 129205167038635)) (lf 1441187619047702584) (lf 1153045214564942040)) (node (node (lf 9731956871) (lf 3277077) (lf 9731956871) (lf 9731956871)) (lf 132504104607917) (lf 50032947060747) (lf 1117019166727536808)) (node (node (lf 119309428007061) (lf 3473719) (lf 119309428007061) (lf 119309428007061)) (lf 35737953558553) (lf 16443416773) (lf 202317723713644))) (node (node (node (lf 11074183301) (lf 140204578791643) (lf 11074183301) (lf 11074183301)) (node (lf 56628003282983) (lf 3482023) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971885) (lf 139103053766861)) (node (node (lf 7379454317793767399558) (lf 141304224686273) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 97318390292645) (lf 1153027620231119024) (lf 7315693605)) (node (node (lf 96766755192968) (lf 3326235) (lf 96766755192968) (lf 96766755192968)) (lf 1482805) (lf 5167996997) (lf 16846250155)) (node (node (lf 102815008776331) (lf 3506497) (lf 102815008776331) (lf 102815008776331)) (lf 94300641405253634983526424) (lf 14967038151) (lf 68727329300565))) (node (node (node (lf 10134560903) (lf 139105067245789) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 3473785) (lf 1384489) (lf 1384489)) (lf 34638576082975) (lf 69825364451359)) (node (node (lf 139275) (lf 3252619) (lf 139275) (lf 139275)) (lf 11142328850567594852390) (lf 125908377247941) (lf 7986798631)) (node (node (lf 1237015) (lf 3260709) (lf 1237015) (lf 1237015)) (lf 12685058213) (lf 14966907023) (lf 68726792233005)) (node (node (lf 52228882915351) (lf 3293515) (lf 52228882915351) (lf 52228882915351)) (lf 136901614182553) (lf 136903762026697) (lf 69827109511223))) (node (node (node (lf 40134925950983) (lf 69826975227999) (lf 40134925950983) (lf 40134925950983)) (node (lf 11342749833) (lf 3383707) (lf 11342749833) (lf 11342749833)) (lf 140200686117039) (lf 140202699612319)) (node (node (lf 1171471) (lf 3211529) (lf 1171471) (lf 1171471)) (lf 8781505959783715651726) (lf 15503777927) (lf 16711999689)) (node (node (lf 963870386017198214) (lf 3359023) (lf 963870386017198214) (lf 963870386017198214)) (lf 7986405415) (lf 14631485652) (lf 140203907735783)) (node (node (lf 105014031999119) (lf 3391835) (lf 105014031999119) (lf 105014031999119)) (lf 16845873339) (lf 8255168603) (lf 1693419988264583224)))) (node (node (node (node (lf 1138823) (lf 68727732002907) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 3391851) (lf 125905692598437) (lf 125905692598437)) (lf 8389140541) (lf 8389369947)) (node (node (lf 92918464454789) (lf 141304359002337) (lf 92918464454789) (lf 92918464454789)) (lf 1053944579064430763) (lf 175926223028280) (lf 140752589652184)) (node (node (lf 96217938911371) (lf 3277079) (lf 96217938911371) (lf 96217938911371)) (lf 132503030800529) (lf 1486246157188947978) (lf 7449976939)) (node (node (lf 972878684850667668) (lf 3277113) (lf 972878684850667668) (lf 972878684850667668)) (lf 66524279136281) (lf 1761367) (lf 24696987756))) (node (node (node (lf 1105927) (lf 1144052309766652090) (lf 1105927) (lf 1105927)) (node (lf 30239724199943) (lf 3195253) (lf 30239724199943) (lf 30239724199943)) (lf 1135011022429913260) (lf 139103053717709)) (node (node (lf 221195) (lf 141303956119745) (lf 221195) (lf 221195)) (lf 103365905588394) (lf 55530505183301) (lf 13134604257418382180388)) (node (node (lf 11812348040) (lf 3473693) (lf 11812348040) (lf 11812348040)) (lf 7852204085) (lf 12249124504285601153092) (lf 62129722712141)) (node (node (lf 119859250946186) (lf 3260741) (lf 119859250946186) (lf 119859250946186)) (lf 101717107875993) (lf 14430036119) (lf 139104933028069))) (node (node (node (lf 11208351879) (lf 1153060609606975708) (lf 11208351879) (lf 11208351879)) (node (lf 1333088032240467976) (lf 3219847) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 69823216672815) (lf 12913288357382577635358)) (node (node (lf 630795) (lf 3318163) (lf 630795) (lf 630795)) (lf 105015240155307) (lf 1026937276964864197) (lf 2023655)) (node (node (lf 30238650327047) (lf 3211559) (lf 30238650327047) (lf 30238650327047)) (lf 16443154597) (lf 122059348295822) (lf 69826572574827)) (node (node (lf 52228882882575) (lf 3195219) (lf 52228882882575) (lf 52228882882575)) (lf 1531963) (lf 123709622395033) (lf 13798732086115580952630))) (node (node (node (lf 40133852209157) (lf 14093884496544902529086) (lf 40133852209157) (lf 40133852209157)) (node (lf 1400875) (lf 3539327) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 17114587295)) (node (node (lf 25839664226311) (lf 3211535) (lf 25839664226311) (lf 25839664226311)) (lf 106114751783085) (lf 1477220814650114056) (lf 16175112393)) (node (node (lf 31337759301653) (lf 3506479) (lf 31337759301653) (lf 31337759301653)) (lf 12416639143) (lf 6241820693) (lf 140203907735727)) (node (node (lf 999886538786652302) (lf 3342687) (lf 999886538786652302) (lf 999886538786652302)) (lf 12550758555) (lf 14967087323) (lf 16712130805)))) (node (node (node (node (lf 172037) (lf 13946306041455445753914) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 3162479) (lf 125906229502117) (lf 125906229502117)) (lf 8389107757) (lf 6510321741)) (node (node (lf 110512261111941) (lf 141304358969537) (lf 110512261111941) (lf 110512261111941)) (lf 3020251173) (lf 141300197744817) (lf 194620672491620)) (node (node (lf 10671480967) (lf 3408153) (lf 10671480967) (lf 10671480967)) (lf 8855301943827497287824) (lf 129207314784459) (lf 7449960491)) (node (node (lf 1269787) (lf 3506491) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 7986667591) (lf 17248952497))) (node (node (node (lf 1543626759) (lf 68727732019261) (lf 1543626759) (lf 1543626759)) (node (lf 10847144912193109417990) (lf 3211639) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 35738356244511) (lf 1135028616763703500)) (node (node (lf 5033287691) (lf 9482770506747171569856) (lf 5033287691) (lf 5033287691)) (lf 34637770743847) (lf 55530505150469) (lf 16443547845)) (node (node (lf 5704458261) (lf 3408159) (lf 5704458261) (lf 5704458261)) (lf 3557072917) (lf 14765629642) (lf 68727060930661)) (node (node (lf 761883) (lf 3260743) (lf 761883) (lf 761883)) (lf 106115288703129) (lf 136904298930391) (lf 139104664461525))) (node (node (node (lf 13356032135) (lf 1139548161054572732) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 3342715) (lf 92919941079177) (lf 92919941079177)) (lf 96114251522628260181950494) (lf 15101321431)) (node (node (lf 368657) (lf 3449251) (lf 368657) (lf 368657)) (lf 96218744414351) (lf 47833655336967) (lf 16040911047)) (node (node (lf 87421443301511) (lf 3457321) (lf 87421443301511) (lf 87421443301511)) (lf 4228325431) (lf 1071978770662473870) (lf 69826572574767)) (node (node (lf 10551960965571011592206) (lf 3342675) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 4228341803) (lf 8265118743802991411352) (lf 136905775308983))) (node (node (node (lf 40134926016521) (lf 141304358985951) (lf 40134926016521) (lf 40134926016521)) (node (lf 32438747488267) (lf 1376296) (lf 32438747488267) (lf 32438747488267)) (lf 140200551768223) (lf 193520556818524)) (node (node (lf 9961376916589078724614) (lf 3408145) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 97318524493969) (lf 180324806459400) (lf 15369576617)) (node (node (lf 1261038683667218452) (lf 3227955) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 12819292311) (lf 12544308438262509764628) (lf 16040943791)) (node (node (lf 1351717) (lf 3473761) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 14967070923) (lf 136905775325369)))) (node (node (node (node (lf 4630814725) (lf 140204713140443) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682362613892) (lf 3375473) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 139100906021037) (lf 8389369941)) (node (node (lf 110512261243017) (lf 141304224751857) (lf 110512261243017) (lf 110512261243017)) (lf 59927477723173) (lf 869299194305118384) (lf 15705358564)) (node (node (lf 1187857) (lf 3522841) (lf 1187857) (lf 1187857)) (lf 1499317) (lf 14698504331) (lf 16846282987)) (node (node (lf 3959644171) (lf 3375425) (lf 3959644171) (lf 3959644171)) (lf 66524816023593) (lf 14967054551) (lf 68727597867093))) (node (node (node (lf 4764917767) (lf 14020088513050675216444) (lf 4764917767) (lf 4764917767)) (node (lf 100617059360903) (lf 3342711) (lf 100617059360903) (lf 100617059360903)) (lf 69823350956087) (lf 53332690034719)) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (lf 61027123585063) (lf 125907840344261) (lf 7986864231)) (node (node (lf 117110136316053) (lf 3522847) (lf 117110136316053) (lf 117110136316053)) (lf 12685090997) (lf 13624729743) (lf 68727060930605)) (node (node (lf 1279072875734843412) (lf 3457353) (lf 1279072875734843412) (lf 1279072875734843412)) (lf 136901614280857) (lf 136903762043033) (lf 1135041811574325428))) (node (node (node (lf 22541129293831) (lf 69827243728991) (lf 22541129293831) (lf 22541129293831)) (node (lf 11342766217) (lf 3473789) (lf 11342766217) (lf 11342766217)) (lf 106115691372719) (lf 15101321375)) (node (node (lf 630789) (lf 3383707) (lf 630789) (lf 630789)) (lf 131404458746023) (lf 15503794375) (lf 15503777959)) (node (node (lf 118207768879239) (lf 3260715) (lf 118207768879239) (lf 118207768879239)) (lf 4228309031) (lf 185823505596500) (lf 13503584176538450182190)) (node (node (lf 87421577519247) (lf 3539285) (lf 87421577519247) (lf 87421577519247)) (lf 94905178124558541550600218) (lf 1794139) (lf 1117028512710705334))) (node (node (node (lf 79791760605869319544422404) (lf 9445881521099734106334) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102816082665643) (lf 1638472) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588483047582) (lf 23623114844)) (node (node (lf 96216999387275) (lf 3522833) (lf 96216999387275) (lf 96216999387275)) (lf 106114751766697) (lf 13490495625) (lf 16711753897)) (node (node (lf 119307280507029) (lf 3391797) (lf 119307280507029) (lf 119307280507029)) (lf 16577388695) (lf 14564368533) (lf 17114718383)) (node (node (lf 29139809902597) (lf 3162467) (lf 29139809902597) (lf 29139809902597)) (lf 4094124077) (lf 14698504347) (lf 136905641107641))))) (node (node (node (node (node (lf 141837671120900) (lf 69827377979499) (lf 141837671120900) (lf 141837671120900)) (node (lf 10773348927599370608644) (lf 3342691) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 68723839311925) (lf 68725987057755)) (node (node (lf 110511187370119) (lf 9408965512754617893054) (lf 110511187370119) (lf 110511187370119)) (node (lf 129204227498123) (lf 2064508) (lf 129204227498123) (lf 129204227498123)) (lf 1441187619047702584) (lf 123709958095064)) (node (node (lf 96217938927759) (lf 3293461) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833297) (lf 58829979607051) (lf 1117024664419893416)) (node (node (lf 119309428007049) (lf 3506487) (lf 119309428007049) (lf 119309428007049)) (lf 66524816023607) (lf 14295802005) (lf 202317723713644))) (node (node (node (lf 13221666949) (lf 140204578660539) (lf 13221666949) (lf 13221666949)) (node (lf 30239321546759) (lf 3506545) (lf 30239321546759) (lf 30239321546759)) (lf 864795044787683500) (lf 123709890928845)) (node (node (lf 7379454317793767399556) (lf 141304224555201) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 103915460059301) (lf 1153027620096901296) (lf 7852564549)) (node (node (lf 9731948680) (lf 3375389) (lf 9731948680) (lf 9731948680)) (lf 4094107701) (lf 6241755211) (lf 15772246187)) (node (node (lf 120407194820747) (lf 3522881) (lf 120407194820747) (lf 120407194820747)) (lf 106115288719529) (lf 16577716439) (lf 13724936103172250566708))) (node (node (node (lf 11208302727) (lf 139105067245757) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174537) (lf 3506553) (lf 31338833174537) (lf 31338833174537)) (lf 69823216705583) (lf 69825364418591)) (node (node (lf 3020038155) (lf 3260675) (lf 3020038155) (lf 3020038155)) (lf 11142328842320922066958) (lf 117111747289221) (lf 6912794663)) (node (node (lf 17044108140551) (lf 3309861) (lf 17044108140551) (lf 17044108140551)) (lf 12685058197) (lf 16040648847) (lf 110016382146554406048989228)) (node (node (lf 52228882915343) (lf 3342667) (lf 52228882915343) (lf 52228882915343)) (lf 9150418326558640242840) (lf 119311307448473) (lf 66528440279127))) (node (node (node (lf 22541129293829) (lf 69826975096895) (lf 22541129293829) (lf 22541129293829)) (node (lf 11879653513) (lf 3408255) (lf 11879653513) (lf 11879653513)) (lf 140200686117023) (lf 17114587351)) (node (node (lf 17043571204107) (lf 3293449) (lf 17043571204107) (lf 17043571204107)) (lf 8781505959783715618958) (lf 1035945575462789254) (lf 16711999657)) (node (node (lf 963870386419851398) (lf 3408175) (lf 963870386419851398) (lf 963870386419851398)) (lf 7986405399) (lf 1744981) (lf 16175194343)) (node (node (lf 122606218043535) (lf 3244383) (lf 122606218043535) (lf 122606218043535)) (lf 12819325099) (lf 6376087579) (lf 1693419988264583224)))) (node (node (node (node (lf 9262121092) (lf 69827243630683) (lf 9262121092) (lf 9262121092)) (node (lf 99517145063557) (lf 3178861) (lf 99517145063557) (lf 99517145063557)) (lf 4094074925) (lf 68725987057749)) (node (node (lf 110510650499205) (lf 141304359002305) (lf 110510650499205) (lf 110510650499205)) (lf 1053944578930204810) (lf 175926223011896) (lf 843877)) (node (node (lf 10671480971) (lf 3293463) (lf 10671480971) (lf 10671480971)) (lf 132504104607889) (lf 14698520779) (lf 8255283307)) (node (node (lf 7969822186296669536392) (lf 3359035) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542185) (lf 6376054855) (lf 17248952559))) (node (node (node (lf 1006706695) (lf 2072701) (lf 1006706695) (lf 1006706695)) (node (lf 56628003266567) (lf 3309941) (lf 56628003266567) (lf 56628003266567)) (lf 1135012671898681516) (lf 1008927827197329612)) (node (node (lf 352267) (lf 141303419248833) (lf 352267) (lf 352267)) (lf 103365704237220) (lf 42336097181701) (lf 2007269)) (node (node (lf 1220629) (lf 3490077) (lf 1220629) (lf 1220629)) (lf 4094074917) (lf 121509793849541) (lf 62129722712109)) (node (node (lf 221205) (lf 3293509) (lf 221205) (lf 221205)) (lf 136901614297257) (lf 16577650839) (lf 139104933028053))) (node (node (node (lf 13355835527) (lf 1153060609606975676) (lf 13355835527) (lf 13355835527)) (node (lf 1333096278779019272) (lf 3244411) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 69823216672799) (lf 15101321435)) (node (node (lf 139269) (lf 3326211) (lf 139269) (lf 139269)) (lf 97318524510351) (lf 1026937276696404100) (lf 1892551)) (node (node (lf 47830836371463) (lf 3309863) (lf 47830836371463) (lf 47830836371463)) (lf 16443154581) (lf 130855441318030) (lf 62129856929839)) (node (node (lf 52231030431767) (lf 3227987) (lf 52231030431767) (lf 52231030431767)) (lf 4228358203) (lf 136904298930329) (lf 140204444672231))) (node (node (node (lf 40134925950981) (lf 14093884496544902398014) (lf 40134925950981) (lf 40134925950981)) (node (lf 32438747504683) (lf 1179664) (lf 32438747504683) (lf 32438747504683)) (lf 105015642808479) (lf 9371954918371161194654)) (node (node (lf 25840603766799) (lf 3244303) (lf 25840603766799) (lf 25840603766799)) (lf 97318524526737) (lf 1477220814650114056) (lf 16175112361)) (node (node (lf 31337759285257) (lf 3522863) (lf 31337759285257) (lf 31337759285257)) (lf 12416639127) (lf 7852433477) (lf 16175194287)) (node (node (lf 999903581552459926) (lf 3375457) (lf 999903581552459926) (lf 999903581552459926)) (lf 16845856939) (lf 14832853195) (lf 136905775554745)))) (node (node (node (node (lf 303109) (lf 13946297033705294348346) (lf 303109) (lf 303109)) (node (lf 125905692565637) (lf 3244399) (lf 125905692565637) (lf 125905692565637)) (lf 95509714830349899919687724) (lf 8389402717)) (node (node (lf 92919001391241) (lf 141304358904033) (lf 92919001391241) (lf 92919001391241)) (lf 59926403964965) (lf 141300197728441) (lf 1892581)) (node (node (lf 11745222791) (lf 3424537) (lf 11745222791) (lf 11745222791)) (lf 483381) (lf 120410282221707) (lf 8255266859)) (node (node (lf 2080595979) (lf 3244349) (lf 2080595979) (lf 2080595979)) (lf 66524279119913) (lf 5839052823) (lf 140753663541424))) (node (node (node (lf 2617368583) (lf 68727329366109) (lf 2617368583) (lf 2617368583)) (node (lf 100617059377319) (lf 3252619) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956091) (lf 1135030266232471756)) (node (node (lf 10403045515) (lf 9482770504547611443392) (lf 10403045515) (lf 10403045515)) (lf 25841409253391) (lf 11953940561512800755716) (lf 16443547813)) (node (node (lf 10182981059645284720644) (lf 3440927) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 7852171301) (lf 14765629636) (lf 62129722662989)) (node (node (lf 499733) (lf 3293511) (lf 499733) (lf 499733)) (lf 136902151184565) (lf 123709622509721) (lf 139104664330421))) (node (node (node (lf 7305658333200028598407) (lf 1153060609204125884) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766245) (lf 3375485) (lf 11342766245) (lf 11342766245)) (lf 106115691405487) (lf 140202833862871)) (node (node (lf 630801) (lf 3482023) (lf 630801) (lf 630801)) (lf 131403384971431) (lf 56629748359175) (lf 16040911015)) (node (node (lf 100615985504407) (lf 3506473) (lf 100615985504407) (lf 100615985504407)) (lf 3825655847) (lf 712789) (lf 69826438324271)) (node (node (lf 10551960982613777399830) (lf 3391829) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4228341787) (lf 9150593986187843240088) (lf 140204310323415))) (node (node (node (lf 40134926082057) (lf 140204578889919) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 1409068) (lf 58827831894059) (lf 58827831894059)) (lf 7084410014100092207262) (lf 193520556818524)) (node (node (lf 9961448974183116652550) (lf 3440913) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 132503030849705) (lf 13490512069) (lf 16712081609)) (node (node (lf 1261038683667218440) (lf 3277107) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 16577454263) (lf 14832836821) (lf 17114718439)) (node (node (lf 29140078370853) (lf 3490145) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026797) (lf 16846151899) (lf 141303956283609)))) (node (node (node (node (lf 10000343173) (lf 140204713140411) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 3408241) (lf 1368103) (lf 1368103)) (lf 106115557138605) (lf 8389369933)) (node (node (lf 6198790635083801870468) (lf 141304224751841) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234853) (lf 9445602264933595545776) (lf 1876069)) (node (node (lf 1140973577) (lf 3195163) (lf 1140973577) (lf 1140973577)) (lf 1532085) (lf 15772246155) (lf 16040943819)) (node (node (lf 50031738740763) (lf 3408193) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023577) (lf 14564384967) (lf 68727597867061))) (node (node (node (lf 4765048839) (lf 14020088513050138345532) (lf 4765048839) (lf 4765048839)) (node (lf 127005338427527) (lf 3408249) (lf 127005338427527) (lf 127005338427527)) (lf 35738356146207) (lf 69825498701911)) (node (node (lf 13624369291) (lf 3195139) (lf 13624369291) (lf 13624369291)) (lf 61026049777679) (lf 112713432342661) (lf 7449927751)) (node (node (lf 116558434312324) (lf 3178789) (lf 116558434312324) (lf 116558434312324)) (lf 12416622757) (lf 16040845515) (lf 62129722466349)) (node (node (lf 1302559) (lf 3490121) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 123709622493385) (lf 2023543))) (node (node (node (lf 40133315338247) (lf 69827243728959) (lf 40133315338247) (lf 40133315338247)) (node (lf 97318121808009) (lf 3506557) (lf 97318121808009) (lf 97318121808009)) (lf 106115691372703) (lf 140202833862815)) (node (node (lf 5167751173) (lf 3457287) (lf 5167751173) (lf 5167751173)) (lf 7010555477762724118670) (lf 13490512007) (lf 16712081639)) (node (node (lf 118209782161559) (lf 3309867) (lf 118209782161559) (lf 118209782161559)) (lf 4228309015) (lf 1761493) (lf 140203907735787)) (node (node (lf 105014032031895) (lf 3359063) (lf 105014032031895) (lf 105014032031895)) (lf 12819341499) (lf 6376104027) (lf 2039929))) (node (node (node (lf 84122371432583) (lf 9445881521099734106302) (lf 84122371432583) (lf 84122371432583)) (node (lf 96218878664843) (lf 1671244) (lf 96218878664843) (lf 96218878664843)) (lf 9371806279240076607646) (lf 141302345490653)) (node (node (lf 9731956875) (lf 3178773) (lf 9731956875) (lf 9731956875)) (lf 97318390276241) (lf 972888033719779464) (lf 1117024664420122824)) (node (node (lf 101715094462601) (lf 3506485) (lf 101715094462601) (lf 101715094462601)) (lf 9076653869361651826838) (lf 14832804037) (lf 9372026984762366017710)) (node (node (lf 55528894308389) (lf 3195235) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860077) (lf 16846119067) (lf 17249018073))))) (node (node (node (node (node (lf 1106053) (lf 69827377979483) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 3391845) (lf 99517413531813) (lf 99517413531813)) (lf 4362575917) (lf 6510321755)) (node (node (lf 110512261111943) (lf 141304359002361) (lf 110512261111943) (lf 110512261111943)) (node (lf 102816082649227) (lf 2080894) (lf 102816082649227) (lf 102816082649227)) (lf 1441187619047702584) (lf 140752589668572)) (node (node (lf 10671497359) (lf 3162391) (lf 10671497359) (lf 10671497359)) (lf 106114751733905) (lf 1486246156249423882) (lf 1117024664285675688)) (node (node (lf 828746454143238280) (lf 3178809) (lf 828746454143238280) (lf 828746454143238280)) (lf 31339772715033) (lf 16443416725) (lf 202317723713644))) (node (node (node (lf 13221798021) (lf 1144052860663316666) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 3539313) (lf 56628540153895) (lf 56628540153895)) (lf 1135012671898730676) (lf 139103322218709)) (node (node (lf 1138699) (lf 141303956250849) (lf 1138699) (lf 1138699)) (lf 846773498580123812) (lf 1613893) (lf 7852564517)) (node (node (lf 96766755192968) (lf 3391773) (lf 96766755192968) (lf 96766755192968)) (lf 3825639461) (lf 7315497035) (lf 1126030764498567338)) (node (node (lf 120409073901723) (lf 3547567) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 14967038103) (lf 13724918087123332661300))) (node (node (node (lf 13355786375) (lf 139105067049149) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 3539321) (lf 31338833158153) (lf 31338833158153)) (lf 69823216705567) (lf 12913288357932669026390)) (node (node (lf 5167521803) (lf 3285391) (lf 5167521803) (lf 5167521803)) (lf 11142328850567594852366) (lf 125907840311429) (lf 13208400242012120989734)) (node (node (lf 30238650343447) (lf 3326245) (lf 30238650343447) (lf 30238650343447)) (lf 16443220149) (lf 16040845455) (lf 110016824868412175078228012)) (node (node (lf 52231030431771) (lf 3391821) (lf 52231030431771) (lf 52231030431771)) (lf 9150449853405433495704) (lf 136903762026649) (lf 69826975162455))) (node (node (node (lf 40133315338245) (lf 69826438225983) (lf 40133315338245) (lf 40133315338245)) (node (lf 12416524425) (lf 3473791) (lf 12416524425) (lf 12416524425)) (lf 105015911243935) (lf 14967038111)) (node (node (lf 25839664226315) (lf 3244301) (lf 25839664226315) (lf 25839664226315)) (lf 8781505959233624260750) (lf 1646665) (lf 15503794345)) (node (node (lf 1253401) (lf 3440943) (lf 1253401) (lf 1253401)) (lf 93696104730989123407757334) (lf 6241820741) (lf 132507192058031)) (node (node (lf 122608365592727) (lf 3293535) (lf 122608365592727) (lf 122608365592727)) (lf 12819325083) (lf 8255135771) (lf 206716307161144)))) (node (node (node (node (lf 1089541) (lf 69827243499579) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 3244397) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810925) (lf 6510321749)) (node (node (lf 92919001325701) (lf 141304358969585) (lf 92919001325701) (lf 92919001325701)) (lf 1053944579064422538) (lf 106115691421873) (lf 876645)) (node (node (lf 11745222795) (lf 3326231) (lf 11745222795) (lf 11745222795)) (lf 8855301943827497320616) (lf 15772262603) (lf 7315742763)) (node (node (lf 972878684850667656) (lf 3391803) (lf 972878684850667656) (lf 972878684850667656)) (lf 35737953542169) (lf 7986733143) (lf 16175194289))) (node (node (node (lf 1543577607) (lf 68727732084845) (lf 1543577607) (lf 1543577607)) (node (lf 56628540137479) (lf 3342709) (lf 56628540137479) (lf 56628540137479)) (lf 1564735) (lf 1135030266232520916)) (node (node (lf 614411) (lf 9482770506747171700960) (lf 614411) (lf 614411)) (lf 103365905588388) (lf 55531042054213) (lf 1876165)) (node (node (lf 1677893637) (lf 3522845) (lf 1677893637) (lf 1677893637)) (lf 4094074901) (lf 120960038027460) (lf 68726792478797)) (node (node (lf 4093861909) (lf 3342661) (lf 4093861909) (lf 4093861909)) (lf 136901614297241) (lf 9076798002144061472918) (lf 139104933028021))) (node (node (node (lf 11208417415) (lf 9445872513900345000124) (lf 11208417415) (lf 11208417415)) (node (lf 1333096278779002888) (lf 3277179) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 69823216607263) (lf 140202833862875)) (node (node (lf 3020038149) (lf 3350935) (lf 3020038149) (lf 3020038149)) (lf 131404458762415) (lf 1630279) (lf 1892519)) (node (node (lf 10256777044238889312262) (lf 3326247) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 9002857885867424645268) (lf 130856783528078) (lf 69826572574823)) (node (node (lf 52231030431759) (lf 3277139) (lf 52231030431759) (lf 52231030431759)) (lf 4094124059) (lf 136903761928345) (lf 140204444672215))) (node (node (node (lf 22541666230281) (lf 14093884496544365527102) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841543503883) (lf 1245208) (lf 25841543503883) (lf 25841543503883)) (lf 140200551833775) (lf 1843297)) (node (node (lf 25840603750411) (lf 3326223) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849709) (lf 1477220814650114056) (lf 16711983305)) (node (node (lf 10330428896601853558792) (lf 3162419) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16577405111) (lf 5704818709) (lf 17114718443)) (node (node (lf 999903581552459918) (lf 3408225) (lf 999903581552459918) (lf 999903581552459918)) (lf 16845856923) (lf 16846135515) (lf 141303956299993)))) (node (node (node (node (lf 565253) (lf 13946306040904549089338) (lf 565253) (lf 565253)) (node (lf 1026919682631073957) (lf 3260783) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115557187757) (lf 68725718556749)) (node (node (lf 110511187435657) (lf 141304358904001) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 141300197728433) (lf 1925349)) (node (node (lf 11745353871) (lf 3473689) (lf 11745353871) (lf 11745353871)) (lf 483383) (lf 129206375243915) (lf 7181262891)) (node (node (lf 3959676955) (lf 3211583) (lf 3959676955) (lf 3959676955)) (lf 66524279119897) (lf 7986667543) (lf 2007157))) (node (node (node (lf 4764852231) (lf 14020088513050675347548) (lf 4764852231) (lf 4764852231)) (node (lf 96218610196615) (lf 3277175) (lf 96218610196615) (lf 96218610196615)) (lf 35738356211759) (lf 1826911)) (node (node (lf 11476787339) (lf 9482761497348356702400) (lf 11476787339) (lf 11476787339)) (lf 61027123585067) (lf 11953940565911115702276) (lf 15369543845)) (node (node (lf 99516071190661) (lf 3473695) (lf 99516071190661) (lf 99516071190661)) (lf 7852171285) (lf 14966939847) (lf 62129722662957)) (node (node (lf 761877) (lf 3342663) (lf 761877) (lf 761877)) (lf 101716973658265) (lf 136903762043081) (lf 134705544077493))) (node (node (node (lf 1122313) (lf 2089087) (lf 1122313) (lf 1122313)) (node (lf 101716705222823) (lf 3391869) (lf 101716705222823) (lf 101716705222823)) (lf 106115691405471) (lf 123710025162911)) (node (node (lf 5167751185) (lf 3514795) (lf 5167751185) (lf 5167751185)) (lf 105015105904783) (lf 1468229559387742214) (lf 16577781959)) (node (node (lf 118208171548823) (lf 3522857) (lf 118208171548823) (lf 118208171548823)) (lf 3825655831) (lf 745557) (lf 69826438291503)) (node (node (lf 10551960982613777399822) (lf 3424597) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8254906427) (lf 9150562459341049888920) (lf 140204310323383))) (node (node (node (lf 79790579942186610048679940) (lf 140204578824383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736874783114616842) (lf 1425454) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 9371810785588751548574) (lf 193520556818524)) (node (node (lf 9961448981879698046982) (lf 3457297) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 106114751783057) (lf 110514274869385) (lf 16712081577)) (node (node (lf 1261038683667202056) (lf 3309875) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 12282290327) (lf 14564368581) (lf 140203773452463)) (node (node (lf 24741763391493) (lf 3514795) (lf 24741763391493) (lf 24741763391493)) (lf 4362575931) (lf 14967070875) (lf 16712114393)))) (node (node (node (node (lf 11074084997) (lf 139105067163867) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 3441009) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472885) (lf 123709890977997)) (node (node (lf 7379454313395251101828) (lf 141304224751809) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315365933) (lf 1153027620231151800) (lf 7852630117)) (node (node (lf 149534722342920) (lf 3244315) (lf 149534722342920) (lf 149534722342920)) (lf 1532087) (lf 1053962173263995018) (lf 16040943787)) (node (node (lf 50031738707979) (lf 3440961) (lf 50031738707979) (lf 50031738707979)) (lf 66524279021593) (lf 16577667287) (lf 66528306045013))) (node (node (node (lf 79187223900077411688054791) (lf 14020088509751603462204) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1035927981128999046) (lf 3424633) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 69823350956079) (lf 53332690001951)) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (lf 61027123585039) (lf 117111478853765) (lf 7449927719)) (node (node (lf 116560313385109) (lf 3195173) (lf 116560313385109) (lf 116560313385109)) (lf 12416622741) (lf 14966939791) (lf 68726792429645)) (node (node (lf 17044242358287) (lf 3539273) (lf 17044242358287) (lf 17044242358287)) (lf 136902151184553) (lf 136904298930389) (lf 69827109511271))) (node (node (node (lf 22541666164743) (lf 69827243663423) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879653541) (lf 3539325) (lf 11879653541) (lf 11879653541)) (lf 140200686117047) (lf 17114587355)) (node (node (lf 630829) (lf 3490055) (lf 630829) (lf 630829)) (lf 8781505959783715651750) (lf 15503909063) (lf 16175128777)) (node (node (lf 118208171532423) (lf 3391789) (lf 118208171532423) (lf 118208171532423)) (lf 7986470967) (lf 1794261) (lf 16175194347)) (node (node (lf 105014032031887) (lf 3424599) (lf 105014032031887) (lf 105014032031887)) (lf 12685107371) (lf 8255152219) (lf 66528440393785))) (node (node (node (lf 92918464454791) (lf 9445881521099733975230) (lf 92918464454791) (lf 92918464454791)) (node (lf 129204361732267) (lf 1835104) (lf 129204361732267) (lf 129204361732267)) (lf 1581121) (lf 141302345490649)) (node (node (lf 87420906365063) (lf 3195157) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833321) (lf 1663051) (lf 1117024664420122792)) (node (node (lf 119307280507017) (lf 3522869) (lf 119307280507017) (lf 119307280507017)) (lf 1515577) (lf 16443482325) (lf 1974385)) (node (node (lf 55528088969221) (lf 3228003) (lf 55528088969221) (lf 55528088969221)) (lf 8389107771) (lf 9224371956933029609626) (lf 16711884985))))))
set_option maxRecDepth 524288 in
private def p700171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf2c4f8832111a6108c4dc834f09e613c435884ab09aa1a6c3848692973b04b41bf8a6f14da06d43008a7f14f2305c2f585f1173a2ffe0838bfe983b1e2460dcb470cf53066217888097ff07ac0bf8124885b2ffc03e812a885310b418e8428973b062c0c881530112003407c8b9d03dd305e53c8a73070204b41bf8a6f14da300419480130ac630142b285750afe00240538135031623f448081551176230c4b788e706320f2c1908013025a18c429080e1052210a41a786b1043130565408c138cf627c44f988d311aa26e45108b2f0a521e2a608c27f14ed303e0e88aad955a19ea606c641088219d455681d4967301f459c4c07980e2df2605cc0114dd03fe07f800c811701fc0454c098de21a6a59bc37f073a0e6c5378a73166e02540ab8191180f15d42b14c059802158c2ba818b0322054c59c4c0390fe22043688a9a980316ec0ab818a92c7258c5318a1a97ff04a409580f916712ff617b830d14ee2a043a987828fa716fc1d487d297f703a45d44bf98d8a08c2599c6dd16652fde1f183dd10f92fd608f82c7171623c23b3ca810f2a29dc3b38a7297e7291448cc9f712312d7e0a48b5e965b0cec1ee8b2c97e32cfc1a3880097df266c5f6ca6312612fae539823514ed2fa629484f297cf2004422887c918323040024be591aa23dc08f4be388b2117c1904be194e62f7e10382ae97bb1db43ca4bdb8e1a205a3b2c75f0eca1a6a56aca8114f61e543af876515a92e8e5d186789247233c4914b81970219ea5ecc27f17af1bb4370869a97ab158c5e9c50d0a652f2e5e58a7a97a32a045e7c39d07322b725c7c07502e91d8e3b18b8e979b29d45398209055d2f2e37a8a8297932dcc2454bc78cee2dae5b5848a965f1bec5974acb959629ca5e2c96f06312f0e33d8ab7107d240e4818bc1957a001249cc8d712711da633287690a912b463758ad0977f10e40a581d895c7156c47e8a4913911d9e3b3876115c52ef60c4836d03212eee3b387610d352ee604d8a72976f12345dacb630f152ece1ce8bae9763050c0ba4baf8cf62eb64fa88d7134612325d5c48917532d8408f4ba78ae220ea5d2c67b1747047c5d0c9f3173f288c47b4b6196c223da5cec42f17372de433d4b9991b226925cbc05f044205d4126891712a7288c4a94b95955a19d25c9cb850cf52e4645d89c90ab52b5e4fa8ad710792d2639e8b490f0d2cd63b18b34971f1d7434d4b8d8ae21fa25c5ca6312c52e2646b89f50ce9022e045800c923f247c5c3ca3512e52e165a3878a9707288c5104b8182ea2d644f84b7f8ed22a025bec18b0322010c0b2488f911e2a0a5bdc67516f327d446b89a309112dde1ce8b75890e2dce4d18b7191ae27d433d4b6f890e2db633a8b6b93462da64fb89f496cf2a345b2c48916c728845b0ca2313412d7e2448b5d82ea2d6e4cf8b59948224525abc99d09112d56513824d12af23644ab47d38fa62cfa5a9ca6314c12d4650e8b4f94b2295a5a6c08d14f52d2e3c58b498ce22d1e5108a2313e52d1643f8a86956f2adc52b4b438c6e2d0608381ee967f20042bf86ad0f752cf62f585751677166c2b14b398112003259bc37f07362cac0c34b358eba2cce374869a966321b443786bb0f912cbe2798a7a965b0da41904b2b812a29ca3d3c83b107a1a7c3d34b298e721e2a593c8010d921ab434d4b2588161222591c36f06d221fa590c4a1094a115c22e83b506412c7e58f86890d0e18842df4b1f8ca2195c2df8b150d152c7634486870be216fa58dc209055e09a4211823506412c6632c877b02121542153c2a714e92c5e3a4810905c505a60b484f2961b1f443e787cd0642158c586869a88df11a42374b158c4e18842b14b138f9e21fa588c659161f1dec4404b0d868a1abc2c44b0b880e2bc4102896f149224f2584c469103a21fa583c143025a05a4582c18714dd2c0e3b8881910f916fe2d985be8dc71b8c3728b0194f601cc5394aff90f6220c40e846f88de0c8257ec7ab10a92bee0978133157d2be625684a9157f001455f855a95ef1b342724af58f9e16ba579c6870d16166c32785bf8b7e158a578c40307ee0c62577c10101f60032576c27301de0b1a575ca7b15d31be45394ae78d9214cc29a871d0d5e1a6a56ecadd14e52b9618586e10f2a1d74571c6ed0d352b86203848c95bf1bbc371869a8eef1dc43bb869a95bb1bdc5414adb8f321fa256cc0290019118e2318a76938f29644e34ad793ee297256ac6eb0d352b4e3ca8a8095a31b7c34d4aa594061a4a2b4c615154a15a44e48acf949228a2566c7690f292b2e37d8a7a9593187c2b14ac7839619e2562c2c1058e252c35f82309587001446588c89583190433c4abf939e2af650c88c4957721ec5434ab9874a0ec41904ab383762acc33d4ab794b227ba55ac76114ed2ace4f78ab194b2249a557c7950dda1b843af869a955b24c453189ec95571dac5434aa987720eb41904aa78a2614ca2dec5b10b7a158a552c6070c1e156a551c6150cf515a62b487a8954309f41544a9f8a1e14ca54ec4330c7606740ea81d70066053a54dc37b02ae1f6a11cca73047229da54cc4bd0a922a5e288800c952b29cc53a820b055d2a4e25d853495230ab415782cd051d2a3e2a485510172147a546c73d0f152a2e3c4878b0d761c2c3494a898fd21f841ac87ca806313cc274803109ad) (ReplayFast.packedGroup 6 0x4b453788e70dee20b45458a8105aa2a0c1c280d301aa030c53e862b0c46158c2c58c2301362fa453d409b813616e40c84be98cf627c44f988d311aa26e451f88f714421e243c5870b1202001445c88bd118a22ec45f88c711fa28345198975026a1d1c18c85710d1a10d43e587e0974f2fa43c542d581a603540da8a7514fa18ac311856314de16ec300837f025a1b94378869b16e6122460f8a7102ae0634041808f04c6099416a800c9517180406980d5036a29d453e862b0c462a2c2b14aab886210d45558a76951719ec4fa88d71346122437686e10d3610bc59b8a77087a10fc5388a87103219a43ae88808e8b1f3c54346f794fe18040098a8501a603540da8a750dee1d141c28a7f150a1804194867b13e227cc4fa88d311aa235c51f8a2113461e243c58b250e662e9c18c896f12ea22ec46388fd140204d454585710fc12e9e2178749079610cc218843514e229dc54382e90cd6045c44082e30bde1c8c4144745870a0ca40098a8114ea1bb4370869b0e1219ec4f789f511a2235c52b89a3091210bc59b8a77086210fc18c896f12e622ec46188fd141a293409a87450aae205a59bc6e10dda1a6c17f876104fe0b7c12a82a88def29fc54282430c021bdc1a98a1396e62c9237bc3290746261c4c488bb117e25bc51586f706311d1641d883d0d3e1d12480c05d09e200dc08f48e7841e29fc53c801301a603540da80c3166e29cc1cd8a8314de29f431586230ac616ec41683810c020ca41bf812d11ce29c40ab818d00ae2e9c540867b13e227cc4fa88d311aa235c4dc88f71442268c08f87890f16122448081350ade13cc53d8adf010a024427d85310a2e0032480c70b057e23f448088bb118625bc5098a0f06321d1c21a8c058d1a1d6a5ffcb5313352e8608f8ba10ced2cde5398381073629fc3008329150a2ffc33d89ef13e627d446888d511ae295c51089a309122cdc09a85570ae220fc41d870d07ae0c644b988c3149a205c42f8788966f23f448288bb119625bc5168b3697ff29fc1cd8a830c020ca45408ba78dea29ec039867b13e227cc46988d5137223dc481c4f309e2047c2b78037120604d259bc63506312ab628785308f4f2fb447846f78cf618d61fc89ef13ea234446b8a57134612241eb8ba70f4d083e3008a7f14f2004c536820f073a0e640b68133150629cc55686f715021bc429086e5166e1a6c53a863505fa04aa589ca870cd22c4a59bc6e50df61bc434d8a7b0e1219ec4f889f311a623544dc8a21165e13c43c4878b0d7a1cdc34984b713f629244d44aad8c0229fc53e86f718292a7618c88cf12f118d617e808b04c60b5614282a8841f29e459b8a6d14de2ffc539809514e218041bf8635041e17ac2f7862314fa037c53a82fd153a10bc220843d150e29dc4408777041609a416a82a8953b06d45cd8a7e939307540eb8033000a22e445e88bb117e23f448481350aaa053a107c63514da29bc5ff8a73012a29c4300837f14fe04b44e4862b184e158c5408b7b184610bc220843d150e29dc60d820e939329cc53f8a7114de0254300832906fe06b4009812d14fa18b4065855d0aca15d409a818d11fa22ec45c890712de2724002802b02ca0d4418c8aad15392dee2cd85a70319083e107818d0b3e220c43fc7490f11083e2d6815d10fe220c584884710861ddc190820f069d2c3e300867a91cf18042dd8c17183e2dea31aca6d17fe29cc538860114fe2c3c31886350c5e17ac2f78a7f036a301231ac52114da29cc53a82fd14de0254538860106520dfc0d68013025a15742b28575026a063447e8901028622ec461896f11ce0384054863506a2059402481268c6b0c642198c0e8c6318d42af8630961f2a1453881b50c020ca453f81ad00260324612862f0bb617ac2f78c2715021cec6148c070ae220fc52b8a59133a2c3a614c32908720d5c244899b133a236c468893114ae075441f863f0ae22b8a613c30b155d3096537809514e20ca41bf81ad002604b42ae85650aea04d40c688fd117622e4002802b02ca0d446034b35966a1e525ffcbff14d92b8e5718134984706d45cd4acd860a2b32610ca491171307e2178441087a2a1c53b87cf16062004593884310f9305e31b8641150e1f3c400884310f61dbc5934c07826a23f445d88b9120e25bc4e48005063210cc54e893111b6305a54ec433180e2a742ad4c1793361222603c63f029a07525ffca71036a180453f81ad17fe17ac2f78c058cf627d446b89a3161f12242178441087a2a1c5878a76967f062c5be831b06f62cfa5ffc39b150629c4537860106fe29fc0968bff0ac618b431785bb031606440a1815b0b4e16b40448097100200343d58843099a3034543853110f6145c5934bff8aba15d42bf8c0703160dec4004b418f5e108c4264b3794de29b41bf8a79025a2d04541839b166e29cc2f585f1012a2ffc0c84b9d8cf62d1e5a38786968329bc53681b50c020ca41bf8a7f14f204b43ee8c011682090c04a81910aea158c2f585f1173610bc1a981ef074604144c38a77117610c45e24b4194da06d43008a7f14f229cc1c08b9d180a17ac2f8867b13ea235c4d18489085e2d02602c12d06fe29bc60086010652004c2b18c050aca15d42bf862b014e04d40c58191100229f447e815500ae025c36580df117629ec53a88b912de27ec00283190cf6)) (q (ReplayFast.packedGroup 6 0x29cc53a82e9085e0e14194837f079610d41eb8a8710762a1458d890311762384171800d00562fa403d42e385d209f408582a905c6082c3bb49039462280a47eca79073629cc1c2812d14fa0ca409a88fd1176045c61148bf887e10c418c896f12e222ec45f88fd146604d42aa8571140523fe537832906fe04b45418b9b085e0d4c33d89ef13e6234446a8a5711ee047c5ea8319079610d41eb8431150e29dc47f81350ae220ec5428aeb064205543e8818d06fa173c11a8b0091ff23f447f88bb117e22e44c4890297ab25bc4ba88bb118e261c46289038746016c00244eb812a083c31a80d314ea030c0da81b714fe30cc53e8013023a19ec4f888d3137227bc4688a5714f20ca453f8b7309120d4c61e8903150629e41cd8a7314ee0d4c071812d06fe29bc0de8329184622ec47e81350aca15c42b78bdf063225c445f88eb01ee00dc275809b94f6026c5ea4bdf85d210bc21a83d7150e20ec3bd8a8505aa108c5ef4c2385d210bc45c896f000a0c640158435150e19ac3bd888305aa0b8c172820704fa09fc36c800d0d36131c014490393e6235447b89f111a626e44818c0f14f5240e194890295d71ebc2118854951729e453f8a8b01292aae039811e9517034c53a80c3036a06dc1948013184619ec4f989f511aa235c47b89a3023e12241a98aeb000a2314463897506322aac2188a8b14ed2bae02d805d15d5308e19480130cf627d446b89a309120d4c61e8a770eda2a2e17787948c6b30cc53f8a79012a083c19481ad00ae30e40b5863514e21f3c08f8ba311e223dc31f863b11b6235449889f303a219ec545856b12f325e42ad88cf13a51f3e1948013015203a400288c5118e25d45458c228c6b29e453f820f012a30cc61c839914e60e0c1ce816700ae29f4194801301a606dc0da80c314ea19ec4f989f511aa235c47b89a3023e12240718c3d14ee18d418c8975118e231461f80048c6b0ba4217867b15060ca41bf812d079610d454387cf117628a431a8a85186a310419047cf91720014015866b174e1dec3e78882988725d418c4c41846a1bc43bb82e4987f00ac54b4c3d81d610c45e747a78f4e074261cc0c300ae29f41948013036e30e261dc7a7023d30e633d89f113e6234c46a89b911ee240c53d84fb0a692a5e29a853300422a5a61bc6f911e92cd659a8a869867035404a4c1791062a1a5e7cabd06311bd654086f514f502565e78a79012a0e645398a6d14fe30cc5388c1714ee10f4611c1b7184530d63d7820708460d3a619cbdb14d930c60d183f081ff03e407f4c2f8ee629da49dc8d91275233600288cf11992f3e5368a79012a0e64539808b041e2f3c53e8c138a2214ca5e7ca7914fe02545e78c1315011dd63ba8a86985b133c2754c13873229cc1ce8a8302da06dc60947cf8f9e0792615c46d064130a618c869312ea309e50c8a00937723544dd4c25815212040e84c218eb6285e4638a16974f11cc33581f0957b001455e89748a270b8c53b41e586f6058a04ac20f14f2079404a85129407280c3c4409594da29fc5d3809514e5280e3f086bb1511025653f8a6f140629c40db81b5173629bc04a843d183f29dc60bc2f30255280e04a8bda90fb21f454348c9919227a45014ba7870229b41948ba714e2305c5d38a7107362a0c537837f035a04b40c881870b76171c3fb81430ac6212c40d8a87036e303260bca6f14da015c04b8b3914f6029c0d68013036e06d433d8c0713e215bc600c8d3137213ca5d3c12d06fe29bc1cd8a8318022e9c53e8c170322171c3fb8563109617e42994c17825a0dfc1cd8a8314de3004121877f012e2ce429985350a2a1abc2b187010b8e1eb43658800974f04b41bf8a6f036e037c53a8ba70322061c3fb815510aa108c20d8320974f29bc02b809714f619ec4f889f311a623544dc8a21174d2cbe54f8a7c8a272a040f28a6d041e29e45978a7d0a2629cc1858ae70f29144e53c839b150614cc537837f0a252fde5fb8a868a2704b42898b330322145c59c4b2f950229b453f8b2f14e2305c5398a8101be29d40db8c23085e10f459bcb3714ed305e1cd8a83150206dc5998c23085e110421e8a8714ee206458187eb1095144e2dd8b330b8e1fdc2b1881f109507961078a7f14f22a1428981e4982b2a7c34d4c0f953e2b7a5edc1070249144e2898a6c824704140914513802606dc0da8a7f16e612244618a7117261ce439d87290e6629f453a8a6f06a60ca41bf812d085a14cc29a82ed05fa1abc53b8a7308620e6c18c8a8312de25d460088bb118e23f450081350d26159435c85630a261a6a0f2ca8514da29e454081b5036e004c5b984891186079453848c386522a2c220843312de25cc45d88c311fa293409a85570ae219ec4f788d114ae2f4641d8bdb107d0796537812d03ca29f4597c0df165e29d20f2c42f06fe10b418582f90f1e29cc53b8533073610fc5418a871666145c3908b391102061c0f28124965f29bc182842c962727c437cca4113711bd637c86f514e60e6c5414a8b86a610cc18c48e7885e10f421f8b1314e10b5617482e505c608d413d8320841f29fc53c820f05aa05b45e886010cf627cc46a88f7023e02a451089f111a626e41cc8a73073a2a0c00980d502661bee37d8b2f0f1629ec3508901096e1bde0028c2113510b5653f8a79041e1804194837f0026) (ReplayFast.packedGroup 6 0x20643b7888098ff1a243458653162917262e485cd14f601c45374be78832107c19087d117cd31f62fa882a98f70ed41d4832084bf0aac12f82ac846b055411a83ab06f931e63cd8799182931de4508b150d0d23e6071850d0a95235e47c824d11ae255263ac79b02662fca493c1bb02de249c52c891297e705dc5f987e898e70fcc209890498e30aa424b82ac98df088c11088c898db14442a5496d8f06234451388ff11b323644b646e78de61b9a631c50f0a95313626c854a831306245374c49944a31164fb88f8987f06ec06680c302622f3a609cbb90fc123463c18a1d11a2295c603c83d107e20244038bb98f361e7448a4ac98c4a2b224bcc6970d321bfa498c6870d12187c2de491592f20c620f4c1e903de169c0b148db84f6115416f48d393da27c446d88d3126224540e981ad02e11b9e373869a8f9f0e6c24543a7874e1f3a5afc42f087a2a7e0f48a708c63106c31849cf87ca0c8248dc10b0346119c0f74795980e29da250cc5f1572105c22c84a08793129463184a2878f0f2418d83c68a8f236448d42af875223da046c08d153e2ee46378a6c811b2ee45368a9f055e15d404686890a8e1e52463c197032a2f3a3cac08d0f2923160a488c48143273c2ad408d982629bc5dc8a6d153e023415786250aba2c5454286010aca22b44538895188a29e45418a87025229bc2058a7d00ae0104050801f020e29c42208b5f090e266c4ce899f11b62344469898d14ae245451f853502ea05dc3f3814702621efc61f8c6b0e5e0aa4349826b1402231c4ba8319032e0f6a61fc44116be121c4ce88d114ae14d4635883c98272ee45368a9f18da2ce20f5c1eb14e107b60f68a7097730abc3128c708f2b1e5454fc2af0c4a31ec53e48c388822c92046c2af0c4a29f40468c728cb7196c53847b7977229ba046c081011a00341828c6c8ec305240ba45358e7e230a216c4a709e509fe3b0827e85cb10b453842e1934a13cc46c89be855f31346248c1305c201040068021003e007429a8a7d18f60b943b285351142229c456855f0aba0aa415783df084e0d1c2c485bd0cfe1c0c57b8699151d0b9662688ad114231241708c1300820034010853514fa31ec00e801f0d2e0b9415482af07be0c8414787b7021230fc2c442e586360c7c2138a9085c331344568c491142225463b8a9f14ee1db463a8a97000e011402382e105ca154413d865b08ee0c6c2138535055e130c10d4c7598ee31d254fcc7718ea31344568a79114e2a0c6248a7307362284542840b112a2a1c21f8485133e234c4a882b118ee304c02b8a9f049e07cc15482af07be0a3a63bc7931899304e6098a7d18f231dc63dc30518e531e607e8c7298ef304c63aca7d025231ca638c0d514f931266388c4914f931c66388c7381aa29b2638c2ff18df022c636c0fd025131ae4028807151526f646b89bc923f0c6448f81a084ff09fc1704c4997ae14cc3928c48989b2abc6264c678df6319a634c43d0911319e47b88ca8df70e9437d4c6388ba23da60ccc19150d2f562ad827917aa2732626c55f189a318c0518687060a319c3ca48c58ab6273c50c8145118a0012633c0a3060a151e2a3812898cb06640ca8af898c717043454c6198be0e9c1d988f717c6128262fc4a5094610745f1484f909e2a1262ec40b18b70e6c2464c598a6a29f262bc2e514ed22e645c800498ab002400580a098a70024005809e985729dc2338c2a98a3128453c4c4f875e0eec1904c4d8b7a1a2a47dc8d911f511b62368a7681270bfc3ca40878126021c0064c4b85c229da624c2ff04c60aa2623c43f18812abe17f8aae988b22b44538a79073a2a0a620c17716b6122a173c2e714ed30fe2af85bd0b82028a61ec21d0f7a0df2461c799107d029646388c28147029400380a298730544619c55b1212292c4e548c98d2623240024bff890e2ffc611494f8696086a467c8cf129d309e18c815112e2292c4844c2390de21c44028807182b1f043df8a8a980f09ec16e4be9887a075a5efc9bb14852f5651a895885df0bbc5404b1b84660c644a58a4b12e12c06041808f0019062e0c58a6e959f196c3424a8b8ab61a4c61389ce9463197444049b991022a1a4c4c7f90d5a1c0a4b7c40b091924161578a7492071b1427848ff843e112c16448fd84da111416348f7882e107419048e18f522b3c48348d59196107c20c832115721bea465c4a50942115c55c48c394021a4a45fc45d0752128a45dc9ff0d251f3e1d983208df7117425146358832115c24f44eb8dc21bb460a43d7825204ac07c808a85c718ac3118562841f190422081d6812b0214048800c80f7232c482401394f201ec1cc8a73073a2a0c0b68c3314fe02540098a8b150206dc06181330cf627c44f988d311aa26e447b8a210df5061e39d878a8137135c00289b1149622f203dc63514fe29e404a832906fe06b4009812d14de01ec53881b7036a030c33d8b9b0322061c4f6842f06a6230c220843d0286168446d8c07150a2a1c53b87cf126215940e985630ef618dc40d888080f7025454586351866083c00980d3036e06d406184eb14ea04b41bf8a6f14f22a0453f8a7d065223fc1cd838514e619ec4f789f113e627d446888d311aa235c52b8a3f11ee28844d1811f091222fc53b88fd0aaa15942b8807b063225d446388c5000a017404d407b8736))) (q (q (ReplayFast.packedGroup 6 0x17423fac7f515051fbe3f78a828c432a143108a7e90e721cc543467f8cfe29fa3fec7fd150512462488a789083210454246818d0229fa24ac49514f11e363c68a80911f2a044478a8691232a0c53f8891150d22765418a85113a29fa445ca8714fe222c54248a995062a044548a78914f2a0454188a714fd226e5408a8311362a12443ca871506221c542489f95062a1444f8a78911b29e4543888d150922265408a8711122a12451ca81150a228c53c489795022a1c44b8a78912b2a04543889514fd22865408a7f11422a12452ca79150a229453f48ad94f229fc4568a80913329e453f8899150d1e4e3c98a808baf1f7427381670bad22de3ee882d0efe11fc33788b68dfb139c3ee877f0df91f6653b8aef14d91c06273877f04861c02272c4e709c91df63ee88570fb10ac6158877f10ae1df23bbca870eee29da3ddc82d0f75085e1218291042d1ee63ee87b885bf0b7c53b4adf95062b7c53d4a8f8a422a3a586ca83161a2a1a414c82d105120ae42b882a910b22145434b11950e29dc5888a7e884f20b423f8426835306f40d44aff950a2a1c57f8a76960729dc5428b03150d0a36148828c85170ac4148828a85070a0c53a4c11982229d2151c2a314e90b6616c8a7685970b2c53b42cd859a29da142c28514e909f653a827d14ed0a1e1438a7685030a0453a428985620a44144428f85620a3a429c853150921364268a849097212c54242db85b629da12cc25914e50b4e1698a7685a30b4453b425b84b629ca128c25114e5094e1298a72846f29dc11b8a72847f090c11f423d847a29da120c2b1048108ee11d8a7684af095c539447d856206f442b847c8fb71f743ed4165837a05920b1c16702c504fe0b3813e885720b4148842a88df2a1c2378a76885320b423f829108510f163ee824302ce0f1220dca85083629d220bca75082e29e213dca7704f629d220cca85083229e2584ca87150a2c2453b4825904a2a1a410c8211509069e0d38a7088bf29e422f8a86891f123c53c4469950e11a453b447788fe215c0de847685af0b5c53b445994f21164543445594ee115453c445b94f2116c53b4479856206f442b847f08f1079e0f38a7083c7078c53841df83be29c2249c49314f111ee15881bd10ae11fc23d4475856211fc0de847488e72a1c538847314ed11b62368a7088d72a1c2358a7088cf29c42338a7688cb29e45388465150d118e53c8463150d118653c8a7108c229da22eca7908ba29c222bca7908ae29c258cca7f150e29b458c8a76898f131c53e44bb94fa12ec53d4a9994fa2a6453d44c3898629f225cca7d097229ea262c4c514f9132e2738521099512fe25f8a7a897b29f425e8a7a8983130453d44f589ea29ea457c82d0fba19bc42b877f115d22d63ee877f0cde215c23f88b4962f29b458b8a76900320045414191832229ba0c6c18d14dd063e0c78a6e8937126c53c44a3894629e2548ca9114e90ab61568a7490ab2154542485190a22a12155c2ab14e92bf65418afd150912962528a78893f127c53c449d893a29e2382c4e70fba1dfc12187048e0f090c3ee84e70efe1c1a154c2a914e913de27b8a7a813329ec536809914e5024653d809114dd05fe0bf8a6e812f29ec536809714dd2d365a68a6c811329b40448a6e811f29cc0478a6e84bb097453947b78f6e29ea03fca6d00fe29ca04ec24302ce046c04e40a38486059c08d84e701450c46158877f0236090c1488310861f090c23f82b105221dfc187421b8486086a10cc24305220862381c7dd09ce090c38143c7848611fc3ee8167078d1bfe12187dd0efe1bfa296c52d14f9145e28b8a7c8a3f148428f45158a2a29f2288c51114f9027e08d84e70486027a08cc2b1037a046c08c41ef83de29c20f8c1f114e104960928a6c827b059c09e44cd89ce13322ecc66f0fba059c27385d88b6f29ec2db8a828b6729fc2d98a8282bf057c538416182c229c20abca7102ae29ba210ca8514f2108453a42fd94ea29cc17e8a6c85d329dc53a82e914e50c0e53a8a7906062a02180ca7914da0c0453a42eb94ea29e41758a7685db29d453682ed14ed0c4e158824302361dfc23f8312825304a45364127824e29b2095c12b14d92c865418a71164229e22dfca830b7e29fa313ca7f0c4e2a1258aca85162a29fa311ca7d0c462a1230fca7d0c3e29fa315ca7d0c562a12312ca7d0c4a29fa33ec67d14fd18a653e8a7f0c522a12316c5210cde18b2317c66f105a18ba332c665150d194e3298a7e8cab2a1c32a8a7e8cd32a1c3348a708c9f2a1c3278a7e8cdb19bc42b81bd0cd919863308a708ccf199c538466b950e19ac5384663950e198c538465d94fe2a1c32e8a708cb7196c53f465794e2195c53f465194e2194453f468b8d1629fa342c68514fd1a0e3418a7e8d131a2453f4aa194ee2a8453a4633905a148431948b1905a1f7423f88570efe22c2459c82d10ae11fc33787dd11652c7e5388a83150a2c7c53f42f185e229e217bca7914da0bdc53b489395062a1c4498a78915729e454188ab14fd0c2653c8a81061229ca186ca8114da0c3453c47738ee61de434d4c8b907e20f43ce8809063132261ce867b190f1f9c642c9f11103290451f487b91020dd443d42f194e60bc453b4c838b8216d42b14c0980e601bc53d85cb8b9629ba441c881110620643e68c089903) (ReplayFast.packedGroup 6 0x21e53d808714e5235653c8a73150a23545384bd7989a29ea3b2c76515011d8e5408bd714e507a654387631501059e0b381e914e1302e6158a70980730c453848db94ee29e446d8a748f2b1e5453a48f794f223dc53a44a194f22a1c53984a114e92c0653a8a7914e2319c5394aaf950229d45578a72959f29d453c8c5f150d28c65388a7f14622a1a049ca8114ea024c539427f950229d413f8a76923729dc48d8a70879329d453c83c914e11bee53c8a710df629ca465ca7914e2232c539409594f60254537463594f22a1431a8a70874f29bc1d38a78959329bc5808a7292f329d453c8a8718c229ba3eeca7f159e29c2337cc6314f918c653e8ac914fd148633785210c6229d23bfc77f0fba090c4bc4be18486139c0b38c548237090c273811b18a524c653e8a7f126229ea416cbe114e91f4e5418a7f14f220b43e942d594ea29dc16a8a72974f29cc5418a85186a29d2575ca83150a2bac53a4b3395022ccc5414b37950229cc59b8a74952f2a1c53b8ba714e129b654b8a7c811729b40458a72967329b459c8a6e96f72dec5374bd397a629f2275ca7d14f6303c541447f950229cc2758a7c87af29b453983d714e1004e337847f0025239e4738a8297fb2a1c3ee8a6f180629c257bc4e715ed2ab65568a7c97bb2a045ee8a7685cb29bc1728a6c83cb059c0f24bdb94e6307c536412394da29dc0918a70967f29b45ed8a70837b2a0c0de882d167e29ba5f8ca83181629c25a0ca83150a2d0453a4be394f22ff453642e394fa0b8c54240ff94da03fc5384b3595022cd45414acd950e2a045368acd14e92df653781bd16f91da65408769150d2f665408a7514ee2f645394bcb94f22f8c5434bbd977a29ba5bfc82d17e22a0a593cb2715052c8e5918a86968729b45a18a708ef31de453b476f8ede2a1a3b8ca770ee22a1a55acab515011d7e3af8a808ebb2a1c3ae8a809047208c543481f903e2a1243bc877150d20665428819150d1f563ea8a8690eb21d454347d78fae2a1a3e6ca870f9a2a0a3d9c7b315091fae3f58a828fdb1fb454147ab95061eac5424845908a2a12421c8431509076e0ed8a7083bb077453842dd85ba29da3e8ca830fa22a1a3d7ca830f5e2a123dac7b515091ec63d88a82904f20b442b8826827304e4537413b827629ba09bc13714dd05760ae8a6e953729bc53887dd1535054e537815314e10556537815514e10eae53983ab14dd136e26d8a7a8e8b1d14541481b950e206c542477b94ee1dec543487990f22a1a40eca87103a2a12238ca8708e229c23fdc7fb15051fce3f98a82877b29bc53c83bd14e50eb654183ad14e50ebe54183af14dd0ee654183b914e50ece53783b314f10ede53783b714e50eee54183bb14dd0f0e5418a73078629ba0bec17d14dd0ed654183b514f10ea654183a914f105e60bc8a6e8303060453743c1950629bc1e08a7895cf2b9c53e47f18fe22a0a3fbc7f715051bbe54186ef14f5099e1338a728de729ec3798a728dc71b8c54146e595061b9453947ff8ffe2a0a3fcc7f915051ba654086e915051bae54086eb14f51b7654086dd15051b7e54086df14f5108e542842314e9107653a841d14f1107e542841f14f1211e4238a849093212454244fb89f629ea27cc4f914f5173e53d8a830b9e29ba595cbcb1501085610a8a74841729d41058a7284c30984539426384c629ca109c21314e9095612a8a72854b0a9453a4211842229d227ec4fd14f51bc653986f115052b2e5658a8284d309a4539420794e6081c53a420994ea0824539420d841a29ca1d8ca73076229e21d2ca79074a29ca55cca73157229e2554ca83155229ca574ca6f165629b21dfca8314e60efc53c46ed95021bb45394add95ba2a02572ca7b15d22a02370ca730dc22a023d6ca81150e29b45728a728a6314c453e415982b229ba0adc15b14dd020653d808114d9021653d808514dd020e537808314e501f6537807d14d9068e0d18a70834b069453841e183c229c207dca7701f629b2080ca77020229b2081c10314d903f607e8a6c822b045453b410f821e29da07cca6d01f229c2085ca77021629c2088ca77022229c2089c11314e104360868a70820b29c453b810514d9171e54187ad1509171653d85c514dd170654185c714dd109653785c114fd0a4623f82910849196653f8659150d136626c8a7a8a1f143c53e44dd89ba29ea084ca77021229b258ecb7f150d1db6540876d14ed045e53b811714e1041e536810714e11dae5438a770ed62a02167c2cf14ed09961328a728243048453642f394ee29cc1798a6c860b29d4536830515010bee53a8a7905f629ca177ca7505de29da3c7c78f15010bd653b8a8105ea29ca185ca8114e60c2c53647918f222a0217cca7715020be4536430794f229b41838a7285ff29d454082ff14e5126624c8a78892f125c53c4aa7954e29f2286c50d14f9197e32f8a868c9b193453f45338a6629f2297c52f14f92a4e53d8a9314f92bce5438a8315e629fa57aca8315ea2a1a577ca7f163a2a0a343c68714fd060e0c18a6e8b9729ec2e58a7e82f705ec5374185830a29ba2dcca6f0b7229ea2ddca6f0b762a0a2daca7f0b6a29ba2d8ca7f0b6229ea2deca7b0b7a29fa2e6ca8314fe173453745c39506170c53d45d38cde059c27385d28bab059c33787dd0ba9174633784e70fba)) (q (ReplayFast.packedGroup 6 0x107c5e543b18762107c20c8bcb1572128a6a1cc51094610641d34d41883e10641904d3f8a9234f632f85629a77129462883b3179534e660a87e69a6f1a2c343864d14dd34d6345868714af193c2de4975889e19d44ba89ed0f7e1d5c5318a568763129462883b1179534ce2ce84e49a6305d40bb8147028a04c40978bce9a471db46914c8b8cea1efc6434a618f861f9a52bca6110e1280659c812693eb04ac09480fb167125d632086150cea27bc4fa8a5913ee295c522883f107a1e643cd8807100a30543498a01143225d4645838b0fcd34be22d8455074e0c8420f84a49a5b1a1c3458d2b8c9e29ba694c10f0019349e2af85d09a4b088c10f8c289a471534625851309ba116c11f4d218c2219ea68fc46305bd26ae50c89aa99df19446774d1d969a03fc0944d1b9a2e346659c812a9a2f03f409449d193a2156a68ac6590aa1344e0a28afa9a23051c0ba4d0f87920e9c20b845718a134365c3849a9a1709ec1554cff99fa0e9c20b8cfe9917322c1ff84110631342632d81130aa1341e55c823911b534161e482af1641340e354824e9a0333f453882af19ff11546284cfd894a128c22d88f699f7062c5be8cf98b5a20024b0c9a712c133de32281d8876b0ed45e54cf580121332679c223049931fe63f82c699e319443434cef8cae158a676c64d0d0d25de4bb831899d719046724ce98ac2166c673cabb182e0fa44144ce581da2e8a671c3870499338608184e4978b29245e24b0780ae2c1a45cca49117131fe164827118fd337e0c58141003b063c00e818a99bb17343454cdb8c9a158a5c3c45719b5265618c8b871329336e22e832099b3190422780ed03ad335e3fd85bf0c4220844274cd590fa1ebc5e5428b8e460fb41454cd3849e267c4a8ca4112a132e63098cb899a31a643814cb98c02316430a8cb90c0233441ef85330e4a02fc1474cd18a66241439280bf004e1d8c65f824310a5333e1ef828e8d6f1adc2664ccd965e253a4b4ca2312d132e63098cb90c0211fa65cc6151972332e4448cc7963a2b4a65cc2ab0c2632e43008cc719932cbc5994cc787e610fc244899f1482254466386eb1082253a663c39b00e6093c0f982a8998b143c393484195aa1d9428788410e4d330e358821a9973185421082ab0c02185421088a310a2215465c8cbf0012090c4824cb98c02330c30a88a3084232e44284cc38c2a228c2108261854e09842524cc188aa116c1904cbf8e460fb41474cbd98220aaa657cab9195e0c8265dc7c1122932e63918762996f2ae422d849c996b063c582857b028132ce2af87b8996309f415542438d6a090a619cc33029d2f665ec82aa995f116c5f586c905aa0124365837c995b1ce43c34cab8daa08fa654cc490f11329e2f7884c994b213440c8ade962f1d4c58b4ca387322eba4d2c40b0c2a19ec4fc89a7134a316a59ac88f1669328642d883a8ad301d40ba8177049e1f9c3f483650b2e04cc0fc8569187218e433a4c9f851e0a9a64ec7530f11326e58e85509933201c41e4c978cd6154264ac61318362a32649c2e310953246335854e991f10fc2444c8d80ea093c3c489511482287a641c9f31443288c51087889903143c271c4e30d35257e52c895e98ff09bc6374c7d91362b4a63dc65114dd31de2d38b1497532ea43e74c71894e14ba12dc25b01a6318a633c50f0a91318e211882c98a710bc21e866b182d2f9e2f58c52947f2b4c3ae87628e4318a45738ad28dc3081c631425b84b6099e56982638dda1d9212dc78d0dc22ba444d839d1142096c4448be70916268c4fb89f5133e290451f8057188204b4045876304c6099c3f48797069e0fcc2e1851718cd1b8612d8c5506821d8c37088a111121e34390860117ce2dcc6384be7885e10fc220810518ad1c861a08c5510a61c8c3908be7087e319c4fc89a7134a31c6245848906fe09a4203820698cf19e462fc6370c82041c2a746e1909a1c6c569425b8636317c370825b18ce1d9a62fc25b18bd31b6320810718c12a3e2b0859b151d317e18d8c5f0dc2319e120804b024d318631b855098bf317c450876304aa1e3463089f9134e269424483f3080e318e60882a698c319ec33c86130c6e0424287854e98bf2224220812286830d041a5826898ab0cec1a1826896d72dac33c45c3913622841ce85c298a719942b14c4f8c6e305a5ddcad30dd62eea626cc11129d30d626e855093ff1a4c5078a3513fd2bc626784f0957b2af45784c318e32287452c8a0a985725d45784c1f83e230262fb81aa97cf0c6c18e82df189611dc0824ad18f7e21a2543c84d10aa17bc4154a85886a10ec2208c2692e3292c4b883189507268c53fcb690cf11c1e2a6854f0b462bda2e1c61316e916de2db85c30ac51c1638386950e0929de62884a508aa2ae23b9c77314ed21ee43d8a8694df29bc6418a7e94e7302453f4883950e29cc542888315052a065428c81150d29e65428c7f14fd172654185c914fd29d65428a8715062f9c53c485790ae31f2538ca8318f629e212fca7504be29ca11aca6f14e629dc11a8a7094fb2a0453f8c77150923e647c8a7c94f729d46388a78931331b453e494f95022b4453d46e794f61b9c53942438486253a157ca7914ea0abc54144e78486139c4c4408d950229d40468a7e97772a045dd8a76981f29bc6278a82917f2a0c53888bf14f1) (ReplayFast.packedGroup 6 0x36fe44b8cc695a3108442a445588aa1e52284cac30a122a944038ad08a1323344e2850894ef2c0453b83a511ed36f669686870d1619542bb85d69b7701c42794db98d161a1c2f985be9b6f012c024837c94eb35043e8888d164e29d26bcc0411af136d602b84f3010136ce314850d0a1e215a6d8cab90935277e3a8874d154915ae03789df01da15ac31f8ba29b5f183c303855a99771fa43f0838b197536b635882689b57320c33c4da9822a08dc62b4da792a6093a6d2c961144d368e20f841906421f44538889f1a7a1dbc3ba8b270f5616ec2e0884b1036158a69ec41914e2107c5e58a750b7634f23bac7750ede1a6a3e4c9d114721f226d0c2a101920fec5e74d9f8cea27e449d8d9d83ae07640ca81971b37051c5e74d9980ae04aa6cbc95112cd365608180fd0019279e641867693c314cc2868a350b7a1a0a42bc5bf0d06194c32c85630b8e212c42a83e310ad277e4f3839f13c21a8c4ef8a2512aa1e24126870b0d7e1d6e3ad88bb142934f620c841f06421f441e0889f14ea170469e8c168ad703b403789e7073e27845d1811f1ade1c2c5d286a30c7623d43a88b59154a05dc2b589d09b27190433b49e180de27826c8c56d096d0136299851115ce28d4043804d1491363e4f185489b1b28ac1718bd30ac528ae3158a2a9b171d143328aba9b131d343c34d87823e031406780e91781361644984a09b0722ac2df8d7e9b031934286854a9aff1a2c53186889afb04a409585411af7040c07e85311af300840064d77825204ac08180fd1aeb2d340064d738afa13326b8c129025603f40454d6f81da35b63c48c49023d35ae329853d0c9a158c2bb852e9ad313f436486af0dfd359e5dc8c1313a2291c4bb8397082204c419c471d8e3a2b7a6b2c1330f36264452287e09ac704cc3cd8573122605c26b0c1f30046093c1bf81909a7f3584026854909b218c4299404d809a143429d85bd153213f2026c04d009234fa6b0c6530a7e19343188563097214ba69fc5490a1a143c2de84fd0d5e12e4508c69b1422158a4c0c447032e0ffc4048980996f1bc4372869a988f1f043f341ff93a2028455281ff17812b1e299854f14c7194c3184a598c62292e2b184c518b1292651a85510a9e137426c8511001a18c4520c4bd18b128d6329864d0c62158c515c4b918b1288e2ba84fc8d6f009c35b46e38de21b8c34d45c58b8a16e42b14a19943214c429984bd097612e431785eb0bde152402684db001a1a6c05b8cc494331434287853b0a7e08f4317856318b216e425d8a990d360124508c6cb0b5d278e28786e6847b12e42e284fc8477315c289823b047a23dc4f18904941714c4299854f097228262f5862e940f143c56f4a05824e13de5a68081001a144429884f70a9927f625182af18a1014e08a8c5700a615424fdcc45144a1e2a4fbc41d105927a6289827b05aa2ae420e849a93cf0e7c3c58a27144a27762a388fb13b9278e13d8cb118221a6c10a8213001a0c8408a823b18ad27861cf824f12aa277e48c8c4513bb2da40ba8ac7023d170e2e188a28fa70c6c3e949db873a311a4ecc6991a7d26661788cb691df266447749479332251a487c999121d27464f489d093af27a44f349c393d2270a4dac9e9136926b64f489ac91d327a447448e593d22392486c9e91219275650c8a10936728644d949439432250a4adca1912b522ee51a88ba930b28d44c24319946a0c62460ca351181250651a894093a7292c4e949839496260a002ca4b000927365258a2a927f292c49f491d949624724d3ca49139925265248948920f29244834339934e0ce2497c9a7125d26464fb8990807f27dc01f492d93ee24b245eca2311791b1e52086c68b3329042cc498d948226324b9ca4112e51c6652c87188d57296435545e994b217a22b9ca590ae50f6e52c83da91bf296446f49cb94c6272a4c9ca63132525f6531897c8e33282c38c46c794121b1a355ca070d551a4e502869293a727f434949cd93f61a4a2f4c9e30bd1272e4f085e88b33277c2cc499393ba16622b9c9d50ae526464ec8572931f276c2b9498d93ae15ca2adc9d30ab526164e6855a9307272c2ad43db931e0f6a4c0c99307b525fe4c883da92fb26341ed4367930a0d9a4bdc98306cd25ce4c08366867325fc19c48df92f60ce246ec97d06710c664b98318807f237c01f48bd91ba00fa002c8bd0009220e443888298830e746204a75910e29d26afc88710951f4e2b087d2988f01c46234d3f8ac234fa6a2c88710a134be6978d429a3b34740954d0785d2341a674c59f19d1335e44e8cd698a710fc6294b438c822d0a370c2e90dc132de18f8cb697d303b45f44aed88862bb2585c32d161534064528d4c99ff22346a243b1911a0ec253bc2f114ed0f5e17e83d699fb0bf40944ba785d633fa58fc2eb1a012c061758cfc947f222451f44a185f61282236c89d163d08d6236823495e70bec5804a97822e2a5a46dc2eb11b52a9e4488af28ecf188c553427f85de09fa17ac2f50ecd1eb644487ac87730ee45d34d5d85da2a820f2c5ad03c9356e23085129ab317d44144d5798a2129422b83a69aab118408b8c569aa704340064d518a2215326a7c5eb0ac5353669b8a790c4229ba6a5c21f0499352669b86310b6a194c3444d3f8caa1f5467347698ed234fa6a3c1490c7e07626a2cd3b1a86)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc71a8e310ed6038c71f8cb90cd619ec64d89f3099e39064dd84f08ed738d4049839b0a2e01cc4a68e3101c638fc239876b18ae0874367824d0e0625543578b69161e316271fc0a9073601cc71d848d07e624140f9824f12aa254c4de8c4516d2290c27884f3120219e42c68e3d802e376271dc073133e26844d189510df222045cf8b69049e13c427989010cf2006c2c68dd89c6b024c28b894d1c6938e625b8e379356028271ace37073601cc7188e3501c626fc58e866b09e2133c2a84e37873601cc71880c5019e38d44df89f9148e13c427986790b1a00dc6ec4e3592ae2e6412782990919389e11b811118ad38760f883e703d5096e39880a48127098c4a68e2b012638747138b371166096c6054e1d9c561bb43b18e3507e6145c65c867b13f227cc5cc89bb09122b1421f8e1d147d38d65e682ab0e4a35ce2988d730a65387628b8e2b197219ec4fc8763081623ec4f989bb1202019c0618e1c9c672da45874e31823e2e9447a86010df237ca70ecac31c5e268c5b48e1c9c5f1224246835308620e444bb4e2d8d7a135a6ecc005117226c44d484d70d1a1efc6c887e09b0f00144a54ceb954a33964d68d9097f309ec1f84ac58ec613cc2538aac929b145c5628dbf158227cc4dd8641129a01cc6728ba309e613c43b68bdd01c6129c26788a318b214c42a8850d1bb218ba4a6ce2b158a253412fc2f50ec6304459b849104bd25367158517158a36fc56089f1110227cc4dd89f91276236432080ed19d6113c66c81d900e2017403380ab17822b0c557894d12ba228c0cb87630e122ab46c38279094e0d5c1608bf909d138ae06985169c53038c2878b2f0a9e15342d18ddf8bd619b26c3c90b0fce1fa43e187c10f3a31e4621814f033a0752665c6010a5d2b1628b8ac519962b044fc8b9908822de424587cf064a0e141f98517158227cc4dd89f911f61d8c4808cbd158227e449d8ceb19b2019c1e7c0ab079e2f3a665cac113f22e642208b79091610041fa83851996310a562c517158a1dac56988891b0e389455189f313e226ec4408e2700e60e6c62d87cf09e21f9c20285930d82377a713c763166e30442378207055138964d18b691545388e35c80309b0f10246c38489091a10cc21c8391188625dc665867b0cf21814306863f13a1332e4fc89f311f626ec4808cca9c3b19ec3008b2e9b0f267c4d089a30df22e7c5b489010cf619e4302860d0c7e0284665cd8700ce03145e04ac581da10f46658e1d197219ec5d289f900e6017446c8b990912122c1f9840507f20e14155897104d62b1270ec0ed081231a44d089a3173e2da408f8e1d0cf52de6560844116f13886288854e9c3f164c3e54e1d8cf2181430680c5019e017431f8abe9c372db42464e198a9a143c4a74e178c02316270ac59509e1384e4548d049c230c6c2134e0f87d60a3228bc517142d3836404886c9c17202443745d9825604a45a687d887670ecc0c745178bb2145a704c4bd1b2935f60ca81d68bb31764390c109025117662ec8721114e284251dc90f1475281632685be8e43176439088ad1afa2b4a390ca05089e17647048d1b0e422ffe1ce840b090e267c5ac86f91102380c3f487e7188e1e6c3cc87bf17fe1d5455289ad136a12dc0184c998c163262704c5d9140a346c1ce872104eb190c322844f0816121c4cd899f11021fa43f387c310b631e45dc819704ea25f2703c511199d1c8645087209c0b1fa463c87e69c0704bc03581769c031e6c30d883e9bff1ea425b89ad145937f61f1882a9bf7101c5bc86789bf3268c5b48ac09bef04b40c64df5872e37c6098817698fb21c44378c230f8620240998df118852ad663e8ab5166537ce2168c588bb317640944df1872e05da6ecc55d0cd917662ec8dd89bd70e6424549758d5e13322ecc5d912ea228c56985410eca1abc29849758bb237bc07e8d191b2a003c084810301c628146f589749bdf22a4508ca1115a525d622786410cea27e449d81d9028e05146a381d7082625d40cb81991b3e2ee41cb8131053a0ce26f5c60114da04aa2eccdeb0bb237b663e8a118dd21d922ecc109140a113c6ca80fd0c823464071839d0916266c4d18bed16d2076433a81430c0231642998b2f098a131c286853f0a7617645084deb821228146ca800f01fa038c2048c691336268c5f68b69041e34642278641015607646a381450cea2f043068605014137a66ca812684370aac1548343043537366e687e69bcf19743434a05940a35e62998c59025202e46bc812a9bcb135c6f1c9b51471378610482a88a2f253c0958081169a13ec00685170a61377e21984391bbb2a7451d87ca9bb710f43e74a05940a04a46ecc0fd1b2a04246ebc12b1af2007c5568ccf8552333c4824dd5820e3242502ca05142d374e5cc848c942f041c0944a05942e2c74502894f1b2a12f45564a179b7e2c745698895166a2224300812901c636540818109001e10f46e2899d1336267c4d18b4f171622045b486750c6e18ec31f87590ec6143c55685490afa2bdc2b0862e8eb310241cd8adb0fce1fa463f879b0eb2285c05047598d761d643988dd18e2220f26e7cb3900fa03f428887069b9b01d40ba824d06c2088c3e540fb825604a407d808a9b972b4c3ae894e9b9327e46e3cb991b8b101c63443b383120ecc0a04dc38c6219546e0c5b50d11) (ReplayFast.packedGroup 6 0x3a664cf895113362e2c3a48765058e09ac15481f31d46082a666ceab199919fe318867d09c2154213fc67f1d31057e13f815f1d36024c45088a7115a145c2058c59094e3a74170c07105c13a7671584bd0976253c5728c11043531364cf8951049909fe04988ad0a2e229c74d839d112a10fc245899f12a2057c13f80710dbf38ac2998b2f0a22333c0f9824f08fd09fe666815f812622844568e2b0c3e19f474e8ea91d36024c453815f0a2e01c445688a108160e740a1817516b2267c246415f9c56024c33e8e9d114222b40af8c4d1d3d057e74e80930c6238ac0af81610f1a253c36f8ae5182208fc13f81e305bd3a7628b80931d3622b431886810cfa22842058895087e12244cf88810df22d64453839d1d5601c4701817502861f9c3f487bd0f7e1e642d784cf09de129c6c88aad13521d8c4d387551d393aae049867d0c621e346334ea18d9e08fa74dc0931d4238ac45688a11d3618c430f867d02ae3aa674f827d04f606ac0f582d703d93a5e74b87dc9d43024c7508ea78fba3a965e98a6e9d43024c4568895087e2284592899f12a21e3471580930c62055c33e86810c4a228445388ad0a2e3a7c6338ea1120a07cc35b8aad0ec63a8e1cd8073049d3a861ef842706760d140c54c6789b2319c4a74e9f85520aac1a1842707c20f740f64e9d812619f44568895087e145c4508b25133e25444cd8b8b114e38ac1cd8073049e07cc154890504d60f7c163828f01c602ec0f54e9b822e1db432d87dd1d33153c74bc50d14dd33c66788a6e9d2b196c3434e9392be2592170c39d05c21232748c2710e62201438c4dcb83d607c41f38dca9d1f14bc2a484c517753a364d684b69d0b201441e4d6b9ad61a1a6e5c1eb131206aa6c3c6010826301a69fccef0d09336e6c38230999734fc5244bbb8ca6336a56ac50d0b79279649886570ca218c42de868a91af235c08f48b3822e325a375c1171921024e37580931b961e343b4c94f155a253c28784b909ea1da2420c0e301da3242325c64b0deb26144f246eb81262b545dd88b311461e3437a894f18221bac42082aa971318042038e1a8deb253c37a850f080e39fc5c4848d0a9a268c08a810f16d2003425e8ccb0ce922ce0498b2b1c5622ca025c51300960b7a691c00900160272459c09315aa2eec4598ae5129e1b7c608850f155a348c731c4bd1a5304546944dd38732374a65ccac31cc52e2631b8641022e153a56ac0931656253c28b8ae50dd63a147158cb915aa1d9428788a31cfe10fc3e78549134618dc5c44e8b83d607c41f381aa9d1320241ed4e87849e255c4fc4e858126253c56a878d155a12e428784f50a9228245974e838a8e263a740c44f10e139fe26c84f505c614ba42cc7e110b220da73ec0a518d6310c3e1886c9cf7093c12681f918dd39e63ce883a9cef24e45344e75907621743f04e6783ee07d45e74cbd8f321d0441f4ab581c603b471a855094272334454cdaf0cf503163338bd6812703140498b34904f10c424443e3877e1272062c09314262ad45098bdd1152145c50980c501262b74599878d00e6304465e83f31cce143c662811707c6153c3308826997b03145098093197a2cca739cc0b05a939c61ee8b369cdf10ec2454e6d819a2b0a454c093142603144548b1e9cd70aac24e827b14e1284e0498a131bd939a613582aa9cc3201c64c869f1075284e28b80931bde031465c843f1425031604980c51cc22ad2581c7af0fd611bc5814e63891a12241c68381086a25da730ce630812145c0628e6100e6024c3b68b351666143c73381170a9e38d4299857d0a61399e220848913422e7c714811e9ccb1224246843b086a0e3454e4df1872637c2062c5171cc201cc0628e63812637ba730c09315b9397e605810b0a25033e21a838f12ed031628b8093166a284444d8409191e26844d180c5019e2e7c5b4811f01d62334306c6790c1a19ea72ec27d1591396e1f989049cb32f34658800c9caf0e1421b848a88e311ac2388320995f27dc5e68cb1055624140068c1104f6082c657869a9c3f1f9c70f84f09cab254447a4e53901220ea728c6a109e5393e1c2843909153936246848907220e142198c428acb15942b14c3789e230dc08f4d5583222c142d081649a8739044f9494d8f3a2532687ca9d1b5d25361ca87e884bf09c405240939c56024c12f894d1a1e118408b876d1aaa144c11d86cf04fa09ec383823f0a1a0ddc7254d0f8a2e097c7158cb90126343c6a18ad30eca1d7c35786b10a6224141548511082e0a3a6a1c39f00e6228c718867b01d6039c4fc89f1019a255c2a388811172093c6fa8adb127a0812687c51704be38ac65c809300e625346878d43112e38c433d80eb01ce27cc4f880cd1376220445c84f109e626a46ec85550f8212dc3cc87e09c9706ac54f4cd18d2e3342724c1570cce07c2723c4c7001939160a9800c9c6b198433385629aaf0e9c24d4d4391462b166a18d5708ba350212fc0930a2e38ac71a825f197219ec4f989bb00e22b1271ac0931c56253428b83bd1c6a015c12f89f719722e1c33d849b13de0fcc47b8ab102aa2c140c7812d0af606ec2e881930b3607b271ac0931c56145c12f8cb91c6a19ea721c79d101220146144e3f8856126a46ac8a311a9183630686050c7a156a71ac9f313762b123b5c6a51b21024e4a685170126)) (q (ReplayFast.packedGroup 6 0x181423a8c170c6e199433a85630aee06340a181b303a907de1cd8407091a267c44087e70f7a1fa44a88b590c020b8c5c4858b0cca305c55d881d03ee01d46fa81771b9a093c0998a3303f227343d441f78736101c246899f11021f9c3f48951133a2ac4302863b08ea0d440fb806d00c63b0c0dd80c9118e2f043d080a09d8715c419b8ae283ef09341278221044607dc0fa87cb118e28cc0dd85711305036604688410f1e0362420c08d0f1e034c4204e8981a60bfa718c3f310a9326e3e6869a9833200c60c4759885e221206cc08d061a0c2c1cd8769060a102417c809318b6267c5ac895111021f9c06c807502ea093412783650b2e088411181f70f9628cc064800481b30234186830b07360c142048c5b133e220466682f901260364302c6051ba903661cd840918b6267c44087e713462da430a86750b1e266c5c5899d169e10f431d80a1193603643ac4c9b81de03c406c8bc090831da4049808d05fe0bbc0398e3101c603b4420866b0a1a143c2888c9b099e138c2788c590df21804738c9f10cf5391e37c842c9c57054c0f64b278b761d145934dfd8f362a222f9c5f31bf9382604b8124975b0e745d686789bfb17e455d4d7580de2e923b4c093163a1da267ac0d305dd32e65cc8cb88127024c0468c8f85de034c17c4c5f82622bec5e0880f188530b60fc8248977b0fd44bb4b2b98060c82302cb3f056b144459c4093856a2cbc59982b50a6613fc66286b3012602341868305081210fc185839b090a26744cf89a30ebe22045b48e050c72181433a46b398b214cc597850d0ad21acc2c187310f722cca398c569063a0d1c41588508ad3212c6fe885481270ad466482b5011a2cbc4a78763012638421edc05d01d6047a049c43f01250ad6046860116560c341828407056a323c4d18b690f1e2ccc2878c5f0ce90ad65958c2d011a0c341828407087e0c2c1cd8485133a266c4cf89a317162d644a8888116d21f9c3e1873105c62e2431b864110b6218c0838e3b049e09340fc81f703ea088463f8569056a2cfc0ab8b3903d6029c0c983db1ccd1cc6046830b061a0e6c1828407090a267c44087e70f86311c4ce8b4f0c0233346038731177a18e45c44c2d9ce230b471582e3129e168c5568e0919e930b6738894f155a143c25e8d95141502060408d749657391c59586011ce22b7459986e900e62ab428784a70afa133400380090e0e046471a867b174a27cc07189bb185a152a38ec71d0a61391e70c843f1d11138e7238563098a130c271800c9cc714c47318a0a9d8304540064ebf900e06642f44a098afa2822703c4e51c0d2cde2888531097615f42b18a09141617bc2a480b709b62cda630c641022e31826a8c10f1aa13af671a81070aa138ee02b8b3e81270e6c04987cf01ce38ea723c4df09c2391c34d4e89811a180433d89f9173212243e7840705fd0ff6222826d07fa3a2248ac809100e2452705c4451c15399e127824d0442399a75dc5c70ac53ae60cb844303ad3ade3a28c1693b3276432a87030d121a5c6744a5794ae24c432a86309d6b1efc3e182329a671b346994eb3954e18c432a85b30d113ac60338ac29d5f01d46984a579262295c3454d6b8c5235ac53c4ead83ea0e541274eab81d6039c5e04bf79032143c6c582e317ed3aa6311881b10953a8e41d87e30f7e31aa2e0c5c10ac51ec63a287d10ac61ec41904bf790961eac3d7885105222fdc1ef87cd0e4e1a6a6cec1d9028a367267accf501193a7e3348c169a970e246a54e9d87de06aa74dc42f093d3a463d788549ce31e3c0464e2b929e143c73f85489c330234708c0d306051d065ac81708d571e643a086aa9c0f28242a44cf58f1e3862668c8810fcd33363cd87e8998b1e4c046415f82be25da5ecc43f17fd2ef656d8d388d5707e43554ba996d22f0433c863d01412cde662869a927f205c41d475f8eaa3a42376c69d0d351b7e3cd857282bf09bc561408d811a2b4c0af876c8cff18a442a45178cba370c343415f9c560234569875f0eca1abc3588e070a61024e0398ba8811b023467a80070dbd0236046815f012622b4453839d0a2e33340388895088222842058487133e2d640ba8147028a37d4701888112a238ac3f487e70f321efc33f87630dda30445568027055119fe126824f0466081449f894a811b2f640038ccd02be024c44a88a7115a38ac36f876d022a2cdc33f827f19a2316435784cd0d3602342c286cf177a312c62b827b08ed1b7e66685170dbe1bb604987630dda2cbc556862509992f6667a8ccd0a2e2cdc0398e9a966f057c04988a1112a22b47158bd9166e39c470884769d37024c45688a1081638ac67a876d0a2e057c44a8441114e0e6c3e7899d1336267c5a78bed12a20934127821d03e60aa4482827d04f60034213800f06360c8c09b833b08ee315c07180c31d3a14cc536850d14de06340a181d103663a6a74ec6010d02062c0a181d11d37065c74c893d040a1e64351883e9d332f1411288b899eb145c0af80ed012622b46668895088222844538e2b164a3a6467a86df80e61b7a67ac093199a057c28b87630dda143c5978aad158e189467a81188dbf145c04988ad02be03b444a844111422c9406680c31c56229c4cf895113362e2c4ce8b4f08160e6c126821f0dbe093c300863103e6162c1548c0704d61a8c163875518dd) (ReplayFast.packedGroup 6 0x27e44f9893b170626ec3c4878b019202a4385874703a61a842ca84e8957f181c30786150c26231c55f840707ee25dc62189d113aa18fc33c89f913e624ec5c189bb03aa1e243c585950e161d1c35084e8957f181c30784891336268c5f68b69157e30cc664c63f0cf12afe0ea81d10c7e02a455f490f9212243c4b88daf07ee10cc5abc1bb15622d5a662c641163932161fb8433173531f6190800d0796029c5e74bf78d7a092c01e84d6962f17742b3855a8c07180c2ad47798c6e0762072c0e517811b5615485f7982232da24bc753022d013e2308779009e10646a08bf718fa223424b80d3020a1b541bb8a9f03e218dc2fb81ab01762c5c6d546d598ae0b743a4871f0daa2d0c6d54c7d8ef231f406982f698fb013c6a0877901a611840828c6706d60db462b82dd153e1c7c36a4c6788c20bdc2514bf78cb6013c6a088a517ee0584629cb150d0d2fde2308bf6984f196c0f84c1f8cb62fda5ffc10b00192fde08b81f097b31cdc3c54b2b8c1e19ea58dc65b03dd013e022804f05ed28161b08039184d276e0ba890306c200e458d497b8782127a476c7ab10990a1e18f831d0016042c1438e5f19560b722bfc8c111d90e9640e8c0284b3137400641678afe1ee2022c045009f034c3bc404588c2041424d80451572013c0b38a9e809f0e941de8ab9020a1184027816787d6096416e404f820a059c0218126808b1184628889f093604143bc8045009e315c38f86d5153e0db44bd828d1aae002c0b3497b86da041418e8287078a2802027c04508c2126c082836b009e3a8236ac0bb1c1d013e005804f153e07c41f58c08808b118424d810505ba356c1b586d5047e01140934779822e0bac3bc8d5b0e9211844bd82dd0f12289c4ab821d0842126c1bf824913b307cc1534779822e11844ec82eb0ef21b3c62b49d9982209f413d811705d611844ed83210842126c1b689d893b71a6c21082131209276660f8a9e92f7045c175842108c225ec13d8db092f725ec175842108c20b746ad8beb047208dc00689d90d361c6c3708b2a93b3082c153497b84120bac210890492e701c43734863914a314242dc147028a2c6a3c9c07309e51e4631c863d13a11d7e1ce8bc88dbb254c52146b380b62b0a33ec671190a2b6a2cbcd4b1ccd11fe42d883685f315d42ea42918712087c3e1897284eb25ec4a98d4a81470e64127409383e60ab2046c0a3012602344538db90a65096e3438a050d15028e04680930c6216cc4538d7e811b096c14880930b2e096c14886b30126028c69b86dd011a0c3417c8bd90c6e1a1a12dc0930c6218a414886dd011a028c185825b163a276212dc093011a028c18682910c3e18c4329867d0dba0c2c03a858b0c520c14203860107360be421f8485133a266c4cf8b4f16a62d644a88881197a2f641268d4b0fce09d443182210446361c12d847e8cfb29bc3444291811a028c17c809311422254186830508120c2c1cd843f090a0a4462c84a7133e1be436e867d00ea13ca33ec0930a6614342888b3914de1a1429f81248523024c450808d01460c34182840906160e6c17c8895087e121433e86810c3e18c436e899f12a21e4414885310a9e15240908d9501fa16ac007802509c60624384807517ed0a46049808d01460c2c36e830d0736225418288a108120be421f8485133e2204623895116b2267427f875f13b601d45ff824d1a9605d4148827504421e4a4edc08d01460be404988a1112a0c34182840906160e6c21f8485133a13fc3af8511169e180465e899f1102266c5c58b39167e04943d080e31b2a0294007875718fd1b7666286dd13b52fde0648e7a8f2724340a8447f92162b6c0ba8c7d0b220542051c0a30f2611fa51dcea50d051e4e3c98cf50119276e04989e09083138c62c47938126028c62c8cc513c21e4c3598dbc8f27028c70c8093198a278403987930a66143427f8b2f18b20e6c205848d133a267c4a88881049a088406180cd17821e8458e865919ce1abc36587028f433334623857d01411e4e04980a30cb6331434340a3811a3a2404680a319e91b7604986310ca61b72051ce19012618a42058c5b133e22044a88b5913362fb41cd86310ca6028c2c580ed087a1b74039824d1a96333411080c3019a2b0c5e08a39121602840cc81d703a2190c6e6814e8ed3195c6e040a3811a3a2404986310cae3314051876d022e15442ce8d7e8147386404986290816316c4cf888112a22d641cd86310cae33142c586dd00e609346a582210146145c0ba8dcd14760542051c08d1c32024c314840b18b6267c4a88631198a195c36e80730736093c0f9878f1afe18c432b861f0b4216742da8dcb0a9234244ed80a3021a14b40968ad88dd3044c6a946dd811a1e3c6334605849e030c06686a318dd165e32c86868afb182c0fbc6431d7d03662328e9e812702343c7879301262104186830501b22ccc0fb8bf685230934127822303f22a920fbc0d90dba1ba4599808d0f1e1da46648aad0a1e15f431784cd0ac2001c70340d9811a2104186830506160be43c787930ed2024c06c839b080e12344cf88810fd21e5c75487e70df225445ac81f718b2212c42a84a70d5e207438182910d720c6c19d83450c0a01d40ba8d4b049a13bc2cb822109ae378c3e546058736101c246899f11021f9c3de8c5313462da44cd8bed1b9e))) (q (q (ReplayFast.packedGroup 6 0xd2c35a8cb282cf2134428834b0d6a059a07acbe30e0e1d5c15c808d0c260adc07a8b1d13de27e44f88ab11276220442e838b072e1b7c39f8a9d032e111c1ff8831837605ac0ea46df811a2d3c1c58397073e32141ff8a9d15ca1b7c41b87990d261c243b146df87fe201c40288310d2612ac65d81330dbd21761868d1a8fcb1d0c2098c8485732d4c64540f597c61c1c15b8757011a184c58e89ef13f227c45b4893b11022b6c5a7885d0fca1fa4477808d0f3a1e6c61187e70f862a740cb898103aa075c15c80cb006603d242ecb4f011a1cfc3498805106e1e6c42e8cc5988e156a42ec50103ed1f962268447153a10443ce883b10ba1f92642c535107a390c41f416d872e0e2c0b68c848eaf0c346df4707861a1904662889715a50ade3838be3011a1d5c3df82b68eaf1c1c0468757056f037c15b4c8b991602323abc08d0eae322e4f68b1d8c2619d23abc70716a62c744518d2f0eae3a0258ec08d0c2219c45a98707061a27cc4dd8b1d10e21d5c35e8109024e015c2788096963b0c3422789f48e0f2f8c186808d163a228c44b86110c8219d44f689f111022d4c3df87070e923a043b6470796a61efc3f087e70f3a1e6c1cf838b0ec62b94645891510d221b43ab842f021236a428987250e0d322e0a484d11325321e6438678963b2f8c186808d0c26099c569839f163a33146454d55895613ca39fc73f0e5e1a4a67cc3c1094a062c0c8804312560dcc0b2834719f134f61e084a297c70c346f74b7f81da047a3bcc44712ed15562e68b7f19b90ade181889712f1053e039814f048a2f8a080c7d902023552122c073029e015c12282f7048f0424093424580ea01cc0a78d53056e053c123806300da091444688930e760e241ca8db10f1509162aa82b70ea61e2451388d9029e0914039806300da015c3bc8ba98f12185460d47798ea6227c1c4839502be373a15bc55500e6053c122806300da015c6bf8d9905ee0c0415b860f0c0e34f43a987890ef228941378ba89a7b155415b86151b7201cc0a7837f1b320c0417b8d7f00ea0914123806300da015c69e8da3093d34f61bf8d4106a22c9c1ca815f1b0e37043bccde30f110ade039814f06fe366418082f71afe01d4123806300da015c6e68e190e921d4c6d1849f07e634f439d878b143a289c4af8b4f12760a8441e8da505720adc0af8803167e0d5c3bc89b89b472f2c22f8da3024938666bf8e190f11368e0838d950206355609b8d54964f34f46d1876f164e0b8a70ccc1b0aa9383e3ba8541098e14c2703c2e310a9378e51388d91b9f33d41624dcd80e6053c6cc830105ee35fc2aa824700c601b41c4839502be361c6e08c1c9b0f1cdc6c38bd89b83277c6dec0c9158536e6039814f1b32037c1804cb586360dcc65a4da586560c9441f40f3800a23ac0794b5196a21e2a4b1c2c912c61e226bfc073029e2f8e1868d988aab01d40a7824700ae0dfc2aa818f0b9a0e241ca8da500ea35fc039806300da22b445288991b4a1cec6cc82f717c636c60af8d869b3301cc6cc4da580ea01cc6a9c3011a35155603a8073029e0914123837f0aaa16d42e68389072a354c45688a5113236941808d989b4b01cc031806d0e7636946d882f717c6057c3a9844f144e23641614db180e6015c093804902ca0c7c18d83731c7d369603980571b4a041417b81269b4b018c036815f0ea61e0c6c3cda51b41354e0398d871aa534be17b8d2e9b0f01d46bfc0df1a91354e18084a5083a24aa2aac07500ae0dfc0c88d53027215546a7c68b1a9e1a22495c4a509460f741b983208aab01d4039814f00ae0dfc0c88d53027204dc122824700c601b445688a5113222ac1c483951256055c0aa8b8719de158c19081a70aa9356e47b849a9a9f169c6a7492b9b320bdc180815f0ea6113c39d892b1b41355e252849f08fa0bda6a9c07300ae34fe6ca812492573a4c161414f80e6018c036807500ae0dfc1c0839b071a053c2e6818f0322050c49581390b0204ec63e8c77118e2a9c2208b0719eb038c0924c7d82aa054c63e4ccd801a06a40a9492b80ea015c2e6818f125630962e6808d114e2afc63b86890bd618ca495c07500ae17340c8812d00e6063c031806d184a31dc30e873908161e2c5c1892b167e321646381ba98ef173444e8cdd18ee1a22612c1430b9a04940718bef181a309461988c7160d30ce69f81570c613096220843f020930364488dc3154d2fbe44e862919b92c1e0e88bef16492afe453868a8f77200435687ba9567198c23881ee927f0bb4091414f829e01cc71d47f5820e049a2bdc8510fea214a2aac10703dd1206582818f0af616ec2b1415f84da057a0a7c07500da018c1c0839b071a053a1e7c4410c8219dc4fc8b99079e12220a7c555011a184c0a7808d0c26231c1bf8b0700263034447414f829e184c46384808aab231c55f893f029e12062aa84811565243e4f7867a8aab231c5ab83f712ee2b0c2aa89f90cf5155649d80a903ae074431d863f1865053e4638555121e053c642867b12ee27bc4fc8ac3156224ec61281ba927f2afc33d89ef13f227cc5a78b99170626ec3c4878b0e1633342198441090225dc54e807b14a6004c09a88870aae15c449f4ccd89120fdc4bb807b136a04d42aa856f1c5a13a255fc6070c1e185430988c7157e10cc4bb8c43158627444ea863f0cf2) (ReplayFast.packedGroup 6 0x310c1958da510761c2c40b411981aa02340e786150cee27e45cc80cd01861d2c3a78693119a230c07480d50e92073c30a867713f223ec08a80d30232047a11dc20904d20b4c154411981d20ba430a867713f224ec02b805d005e01640ec842f13ee286416a4115839e035404680cd01a6030c66c81150c2a36e433b89f913e623ec4ab8b83023215ac2dc8dc11172233449e823b0e961d3c349423b85d602342b584630d66015c039806f0f161c2c34986b91432398c2898c5704761434288850f04f608fc00688290b8a0de425e88850a6e13f2359c46305d6047c0718c57043a0c9e126824b064e08122dcc9df0d662dfa2b5c7330f15046630a867713f22e642058b25091a10e4219838d12ee310c56180e51b7d045606a80d319b202340e780cd01862e846d581190ea615ac6c68a2b0ac2045445a84410f9e268c5b48d930c02385c3bf87310ad212ec3dc41159b1a108417589cd120a32c40f981150cf20e7c0378e86822b0e9c08a456b9b561d3c3a58073174603a471441158aba16e404a84d909fa045425e870716f504665d080d501a63364046856b142a36342dc84d90cca15242888119012a0452602c38d09192e865d080d519b228546c684d90cca281c2a44a1581aa073c06680d3018601cc50a80e91745285604680731b5622e44608a0d142a19e44fc89f311f62e0c5bf878b0e1630143a34ba181aa336404681cf019a030c6f1874b0ea61d3c6f78ba101d2373c714c8cd1c331a4c6fcc67913e62e0c4dd8e510f1537be0398a071b1a14c426c84bd0a9a35447604de381aa02340e78daa9b9f38a456f4dcd985e2b7a66cc0d5039e284a5d0c0d3039e047c5d088f103662fb466c820f03ae0bac210889f085e39aa6e0c0e91b7f016c5d04db98c2a279a6d8c41b064136a62448c37944226825e7c0ed0ef5024e135809294271d24501cdab0119073e06a80cd01a6030c31f8641039e1d2428e877501da1a745018a1300e636a408f86c511e223d45c589510592092c126835308860c9c10289431885284e25d85311c2e143428885391aea171404a84fc940719043ba86f3011a14743a4863f0f12289c51288fb16d20f6c50944d5823e23d46228951144a092c126878b064e1a8c10241cf81aa034c51f86410c7e18ec04680cd01861354039805d117200144668a0d1362156c6d7867b13e62e0c5018db1011a19ec4f989bb170613a43c58789095e1c2c3a38c370816073a26ac0d501a628fc04680cd01862f3c26a8dbf1b711b16362803d013536fe320863f0c7618dc06680d3018618043078615036636bc0508887119a0394575803b023e23c45f681d1085e305c4dc87d1103a0c826dcc63f0cf62e944f980e9170600144d88a0389ae1af43c444d58c8218fc31d808d09aa183c6dc867b174a13cc4f989f101ca15b45c18881146e280a26ac0a101ca047c47a86f9110213542794a3987e6396226ac0a113a226ac5e08a39096e13543528a88986f19046c24bcf81aa034c0668a3f0c7e18ec61b860f179d36e637c8e70986f02840728c36979f350c33d41cf8cf627bc4fc8ab111f62e64244848d087210cc0e781c7023e06ec02e8329179d36c6046867b13e627c45c189bb110213a4278805d0f1622e400286a1135228cc6c88a029b5301cc5bf88f515331be42784a3f8c8218dc59b850d0a22143c6d485c5012a1b9c08c811509ba136426d800d0ac628fc34d41158aa213f408a8a989b5318dc59b850f0c8202346d48d8f0ad6281a6d4c641011a136c34d86f30ad62b7a59bc54909ba13642988d8d0a6612f459b800c8233023428685110a1e025456f811909ba136426d800d0ac61bfc51fc1390981046628880950a1a17142878551047a13f408c85630976056c34d87d50b5d0bfe17f8a3e9b470e6c1cc85cc9b331b3c3804811802e231c408860f0c0e38e2408c1bb026612dc4d48bc511722e444d380af1022272a545c58f0d762a2a6c3c05709e2020228ec6410ef511fe5218a5b08fe1f8212cc54f0aa2147412c4d7f9c6a079c09d818a9a43025c3fa4d118cb61a22260c4c1042a00a2685c39909192ef62008bbc99770e74245416383d607bc1b9816286130c2446a4cb396e61f3a01fc14500be0884078803e8fb703d418687f48be717e42f9887b0fb5322e203848896db0e342018486963b016c5e049cd8836342a1e7c9cd1465031e36f80c7079e2224220888f9bf21f3a1e7c6df0816023436f80c70736322c24640c7811a226c44786110c822db444786df0882226c063848b09120e6420480d1860a346a063c6df011a031c44d888f0c221104320867713f224ec5cc80d1091612241c0838d07f2310c072820f1742016c1e740c78dbe0e6c0638889088237e424540c78dbe0e6c0468b1d018e073c2458c8b93462da469040c7811a031c4fc8d20818f023436f88fb1732034408f87cf18b6031c02d8439086610145e74b1d811a184436f867713f22e643e78c5b087210cc2028977188603440728ba100b6031c56148ef80de2dfa415cc51094a0da4415485d870e34423bcc44d0ef1039607480e4906f08641a7482b87ca11f23abc2b9129d1cfe25684f28e0f0d240a0416782ce0a9a36fc0f50d6b035404642b99822144a15bc33d120903d6046830d17c61d5c07a88a301be108448282ab02ce0fb43918a871056)) (q (ReplayFast.packedGroup 6 0x1640748715028a016407488ef11e223d45f68b5902de0dfc0e883f31d350b6605f80d501a6033408a81b903620b5c0a2805901d200ac0da83f305f60b64359811e8e2b051444c844f03a21d0449a46b391e223d45f68b5903a205bc217844f06fe25ca16cc2fb1cb10b5e01583f305ae0bec72c82fb077a129444c849b011a1e9c16c83b380ba35ba16cc5cb0f6e063c1b9847d07ca0aaa16bcd4900b603a401583f3011a2294455889907fe10441b28bc5153a310c49e83b304d61acc49b82d70f4e088416288d912ce289c4a882290f050b5e175827d04f600341d3849b085e330416c82d703a204dc0a1827f03151ace02d802b011a2e7c5c189531556172c11487830e961d3c3a9869304fa304434e800d012a1a6c25e86cd09f908a63998729064e08a405243b3811a22ac44c88a500b60ecc49b86b312a61ccc155832704420baa1d9c0e900b60ecc04681d1007213521d9c899089e0eca359c08d126624dc49a8b4f170622043c1874b0e9e02943cc885886cb052c1128389089a1f0c1b3833d9272074205fc1b107e6045406a80cd01a6030c4608ac312b202fc08c83ff041e234c19e83b286c30bac1de82071982126a19ec3f3023203b422487a706c225ac5c58969188a24e450d8a6703a21acc1b2863713322aac19e8931106621ac44c436188921c4c163821f06c20d8c13c82fb077a074438a84a512722264534886a91a7030c0668ac301aa034c08a83f3017e046410783ff118225640d8814711a603b422481d1126e25a4389821f13330bec155471385820b24389827891a7034c1f980bf07670bac15540bf81aa034c08a80c3019a2b0c46988cd036a06c41f98243017e083a19ec783011902fe121808d017e0cf41d9899905d6304413d8ba7120a0c8445581f3040e084c1c480730d36093c35c8951143e15ac3c4878b0e161a4a4ccc26b01da11243d38bf500e60bec4fb89cf09351e9e04687530e4b22646a443b380e2051c1d980ed08921e9c5bf43b380e20bac13d8905064207cc4f48206867b0dfc1d98071028e05bc48b8b9f16fe0bac13d8905067a0c821d9c3bd074e0f04039827b16fe39546a540bf817e09ac1d9832104f60f9407684490e4a241417d821f058225ac49c81d10d66050c0a386370b9602544988499031d1c96224826b03e60a8c24d837f0e4a0ef410f82c11b2e0922392c449028e074449b893512d22d64163816f0e92015c66543b3863a0d2c1d982eb120a07cc1088349067a0034392899900de27a61c3816f1b4e245a4ccc0850b960642392c1470b961c924b9c89909391c960a18147010a06321d9c26b01da0a3c224821f0e4a0b04299853112d618c431284bd127216c400681d10286051c04283b2817f09ac05b827d017e0a04076844906420d2c10f82c112d6311449c81d70c6e2aac2998bd70c610d2e17d89f6848718a44528ad110a20fb4190834b120a090c17548d387e60d441078629114a073c408c8510232090e65f80bf0a650466452862915a20aac156811905f5083e1ff841112ed073e1758629114a241456889990233090c0138c58822b033406980c3022a046410783f3039e0ba44e68e5918c60c8401583511586234c371c3f7080625da0e7c20f036206e40e786e3172a2fa2107c1cf041e03b4371843d0912266c4d18bed16d2075c0d986768dc703b406a808d01a6046408a81cf05f61084155826b07621d4c22782c712d624e45b489e903ad083e0698119022a0ba440886e30e9204640e780d5011a033406980c3041e03a45e787731172110434e8a0d0912266c4d08b53170621bc3c3870d0e8d083e4b984410912268c49c8b69041e27a60d98d9292e71b8c08a80d302320ba44e68c6306422fac0e787770ee2082c4f48a0b04d225cc1d546e381a6045408c82e918c6234c3718b7908dd1b8e06a808d01a6045408c88d305d227340e782d50642038c5f582df04fa30444f48a0b0dc60eb45d683aa8dc709a437386e30412082c37e800d0d9636da505c1cf174527a602b8ba291a70ba4408c421195d04660e780d502320234399877f8c2a2d2a08cc0d5011a073c30a867713e62e0c4fc893b11f627bc5a780cd018604640768eb9023e1dfc3c3875313be1d343a88ac3014a00bc52781d3033206c440b883c8eff035406180cd011a073c08c80ed0c2a19dc4fc88fb023e1dfc02b893b1d7227bc5a7872910221d4c4ef8751158602941ed8059005e293c0e981d9143206640d884491416205c6218e79140d20466dc808c8eff023430a874913cd046606a808d039e185408c89e688a31ca474242d38e521e0208cc11501a60ba406a81cf0c2a19dc4fc893b13de2d3c06680c30e92046416984630e62038c4fb87b911b61dfc55c83210d7211443eb89971b6e274c72c83f30b711ee6174823717d623dc72c477f85d227dc3a484630e62038c30a867713e626ec4fc854713de2ac44f68d1f11b609f46088ab906421a6c1a8820b04d231cc02b808715921bc427984f11bea234c35e859500762042228c4631a0e08e446d832106a21f5c1be814303a607641ea84508e630ba44f446b383ae0d740e942d38c2a19dc4fc8b9913de2d3c558840b164a123421c84330d66310c1698329033206ea359c6150cee1d244fc88fb01ca2f0408f805d0a6d16e63858dd08a6f278c73142d3949e) (q (ReplayFast.packedGroup 6 0xfc06180cd017e06fc02686310b1618040e78d49011a12843a9844f01da1e0c50e823f169e016470084510dd91256322814910e239dc0ec43b38c1606cc30d88c503a10e260268a350c6213646c7871f0dcd0c5e36485310a1e1a6a0e7c1cf01aa023408a8c9d1131073e06a808d022a22643a9844f01da034c08c803f05f6289c46c82c704d60aac24a80d501a6045408c803f0186033405f81ce847f289c49d8547143a2d3c7008c99118a074411f81ad071605ba11fca27127628745a781d103b206cc3228c06839f06fc44c844f144e24ec076808d0ea62364164821d039e0b1c1358a1f1102287445582fb02321b9c15588f709220d443848b4f165e143c30086310a62162c25381ff028605141be86ed0f7a35920ffc1d103b206640cb8c13177232820e7c2fb0f6e0ef42e58269032208243838625009906fe076808d05f604640df88ab1132113c3a983b312c61e2446080051782087450e8a27143e25644a588fb11b222045bf82c700ae01c41de826904161bf435c8231062e0d5413c87170f4106fe04680ed1a9201c408f8c45144a1e2404687530941046631488a50842204408c403f81aa023405f8115019a034c06181bf039e0e24392803f047e07fa302c13102dd08fe037878911de15ac3a888f512a20b5a0ffc725047e23d45ac8951110201bc1cf824d043a118c17588990cb207fa11fc46305d6226432c877b182e014c30283790db208fa302c65905d6118c3bd805311322c4468f8c5711b609f460880e310520034555868e807f0e7c0378899144e287c2a389571102093432c821d007e0bac23181ff8ef62c4468f8c1711b630443de88290fc6176c3cc879d0fa500fe1cf806f144e151c3b08957049a1b141278a1d169e289463a803f044631bc30281ff0f32182c41f4389822a073c44c80d5037e0e241cf8d4887130354046872916a20e22347c4bd0c3e194e286852e871303540468729017e0e24305880b10790e2605f81bf01aa023439483890f3a20e43888783143e22044a6438981aa0234394868f022a073c44c81bf019a034c1c486530f06289c2a389570fa63522329c899011a1d243a686591a92118c0378c170ec21ef448c8a450fcd0e2605f81bf01aa02343948e010d1e04540e78899019a034c06189d1014225145e0820500b6093c4aa89511232287c3c18d490b72051432941cf81aa02340df80bf019a034c06181cf143a289c50d8b4f1276255c5a983890d1e1ca4402874b1c02326441c879d0d661f043ef80a1163a20ca359c86910d619143594833849a093c102893d1d3222e45c8844701d200e467b47d380de0e7c3e9824f128608121c4c1cf143e220451388fb143a286c06a81bf017e033406980c310660e22376c8c1119a2704376855a8713047c5bf80e901ca23045618959138209dc28387a107120e5446389770ef220244be47d3873e31d43e948d39b0216f242cc4d90c622b9c665483381aa06fc08a805700e629cc193c1f709b218c419341f7811a35a466541cf81aa02343d381f700b601bc0e747a78e521d2c3c141f781aa02340df80cd018607dc46088cd15862f044e08507039e0e7c63a87a70d261d3c3df87831066311c3f180a1105e1e74321857d0ef229944374833947a291c2be85470fa71d8405047a781aa15ac04641cf81aa030c06980cd011a073c08a87a70e661e0c3a4875309aa025466547a781aa030c066808d119a1d0634987158e9e1e220fbc0d50186034c06681bf022a07da048c4bd012213f2376c5070af91ace4e887788d2308144a386928ca706dc0b745b38b96025427e84db0dfd13560878a48864f28d434241f781d200ac04681cf0ad61e2408f87490e9e1d4c47988f50d262a945248ccb16b225444a389c3135a043c53683270a0e12d404a8601007215f46b1839f0ec227420e7c08d00e615ac3c4874f0e961a4c4a388cd01d22aac26a88f5007a2a620dfc0d5011a02fc08a80cd01a6030c45581cf0d6635240df863103ee1d3c3a585b30ad61a4c4668533005614442868a59001916ce04681f70e961d4c0398a27170623ec2a38aab01d203942d941f78c6202340398789144e286c50f8b8311f6151c4ab8b530df22aac5bf80e901ca22e4002893d129607dc31b85b30d221a3c402832710de113411945b391822564561827710ba37c462188c70ef220244bf41f78d0616fc27884cf11f106fe2d9858b0d6601cc04688ab1a92194c34186010fa623dc38a8aab01c603a44608ac313821bb43c48a1d144e2ac45a7854708a2141c0fb8afb037606fc0b846ed811a1d243a7874b0a9e1544552850f09be1bb238ac08d11e631145a78a2508a215ac3c4874f0ea62a941758cb115862414735802b1982084400646b391560d9651a893085b30bac13d82a685af269c637893d064d090e39488c8845322ac58f41cf81aa04544558eb2817f045406a80cd01a60fcc0dc81b1036a02fc07482d700b2051416c86b305d6073c2318899093a0dfc0b78be5122d073e1f986b302320ffc208808d028a016407481cf11560e7c1b2816f178a310c48b8911127a2e0c4a98bed045207440e988670f05073e1f986b302320bac0a2805901d2090c0e881d3085e111c226864510ca190c24e837f02de24645228e6b17721f8a08cc1cf0231090e02c80e91875046612181188d67) (ReplayFast.packedGroup 6 0x1c2c45c8a0d1ca21d1a072c8fb1732047c07480e5158606320acc04b00ba2b0c5e08159144e2e640c6ce4d1c9e1b8a0acc07300ae18a4046878903920ba405c8c63139a082419083ab18b214cc35b8511084a1614006815903190726314808d0ea619644458a3a81730ba463189cd06422fac1d582688097023420581c9017e012c05c82e9039e015c02e88cd178239344d08b830f161ccc394890505521a4c1ef827d18221ae4213869b18aa0d1411b86af15b1073e04681c9081602e417480bf0096073c4d08e4d01ca2f0408f802b188a28943c587330e52241415480a507be09f460886b9084e2b24006869b068a131c01441cf811a02fc5cf89bb023e038c5e78af11a2902e61cd8c5b00e6267c4d08951173e2e0c1268aab0ad61e243c586bf01d2090a025c40b03e6012c1cd8c5b00e6334a025c20b040e082405c804b0b6a1094537800d0c621adc28a852e817f102c22088c313422e0c3c4878b0f4e1d3c3998aa5158603a402e8baa81730ba41048207041611bc3bb804b001a09f405c82df0d6e2fac12882530aba16140b2818c809711bc3bb82d505d2012c608827b0d360c843eb83ab1b6d02e6103846f04161ddc16a8209017e02e40a086250a5d072620580ed087a2c945d589a100ba07065c181bf958605b63c4878b0e66277a05fc207041611bc174877704fa0b7c1288253032100fe08a80d5011a034c08c803f05f606fc3dc81cf0db202fc0b681c10922072410581d3854a0b7c36486fc83930ef43dc82fb04d22b2413e8a7a83830ef417d8361054e3974134416d877a1ee417d87b70b9609a4657818f0322082447b815d0e0e16143188c58823b182c30d89d0817f045436c8899039e03540698119007e0334061816d0b161f0432281490c6202fc56180e900b2070449a81d903a611340d68509122204744c941c18b1618c42cc811d89a6013205fc16d039e045436c88990c8a1f0406a80d3023202fc49a8939110229a43f3839707661de470640bf82da05240e781150db2226432280d501a6046405f81b3036e074c0ea811d088e1de41d9879d17e502fe0b68149039e045436c88990c8a156406a808d01a6046405f823f035a065c1d98173122624645a78a4508a238120b6c1150db2226406a808d01a604640e781bf007e02fc06680c3062e07042ab861b0f3604cc0e4894502da05140a381ff08a220ec41f88090e660ecc4bb820111be28f470241ff8266297c52e892f0a8e26440dd8197118e14241d983390d5212d20b6c1330c3607fc02c822f14be24bc2a3816d02e508be3cd808d107620fc4048733076612d4741817283ff04cc30d817112262ac40dd8197076631d20e4c1330f36186c17d8ac3005603a402c814502e2244c48c8b4f148a396447b83511cea07fa0e0c317022a1b6444c80cd018608bc321819903822b0c074814503a5070606a80d3022a046436c8899045e201c0cc864307120c5c0e780bf019a030c11f8145028e23044e081c903ae111c3bc81c10f3a24b452e883a8393201c0cc8643011a1c440e48a6510de1d2c3a78507154a272c52a8e60847f045436c8899039e02fc0ea81d3088e1de408e83b30262249a117c389062e045436c8899039e06fc06a80d3023200fc05f808d019a030c46289d1014203945e080590d6608bc52f892f0a8e06ec0b78197076508be0508bc113a225744a288c508a209dc11f83b302de2464117844d0ef2301c5dc873304022372359c1ad02621de40e843b387160e5c4bb422f8a8e246422883b3180e20fc41e87c307160d9c3cc822f18d50ece3998aa50e9e1aca1c4c317022a1b6444c80d5011a034c08c81cf007e02fc06680c30c1606cc0db88c513a202844a280e517820ecc0e98059089a2184223877917720e5c0b78913169e237c41c873304010c5e08a86d91132035404680d30232073c0df80bf019a030c4998935169e2d6437b8711062e190c1c44711969e023407480e50dda02843058450862f035406180cd017e034c08a8119039e1bdc49a8b5912662d3c36c8899011a06fc01f83170713231405083891782114402c81b702e11bde49a8b5912662d3c558893b011a186c3cd81331c02263c0dd8733096a05c40a38508896b01c402c86f7096914260b88df5028a231a1c4c93516b223144e880a112ba2f0413b8059047e0e244bb83970c090e2649a8b59071634c218bc93914d224dc5cf8933169e226404681190f720bec2ab88070c1615f42288e6113ee33041c48c23089a0c5a1c4c74905be047c0388388862f308c4348509088e1efc02c8145062d1b6606a80d3022a046401f81bf14ed1a3e0a281d889431ccc468433d94b62e0c3c343178d262a9454e89d1072e04c40cc8926847f111c0cb833d1301073e0df80d3022a08a20e0c1c1028a23143058c3e837f03540698115023200fc06680c3037e2b2c06980d5022a046401f808d0186033405f81cf09421d4c22781bf01da35240268a350c0218c42c584d91b1e1bcc11f87330e521a3c3cd8133062e129c2b9899112ca2974729822d858e0b2413c8959117608b4460468f811a1ca43998753089e1acc46c868f059200e446286ed0c86299461146b3948e29ac611864313a230544a2886b040220bc4048d6707161f8a347c44f127623640ec81d1058e190c0cb8bd4847f045406a80d30232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c038818d0306196c0c781530c6a158c34285ed04c72bdc2a4418380e2015c0c1818d04c629bc2b181910c6b16043ee426380ae01c40c1855f04c60b9e0d385f10bf60c840aa8b0502820b6e01280d50a5d098e02b807103060b6c0c6865b04c6063c0f685cd08e22e1c38882e70d0d098e2af807104c6151606a8c3284c7015c0388183031a054c2e4807304ae196c2e685450bda17bc340854b03c62ff4364826305621a5c37e45c98da613922a2c0710b9a055419082db0cb615142ff85410d0e2acc0f7871108ad1516038865b0b9a095c38d88250d0e1c4445684cb8d920ac216dc05700e2060c0c6865b162a1bdc0aa832109960b6c45286348997172444e868285b701c432d80570306063453e86f704ae2c543a4805d00ce1e245138b991cae132c537856303221a0c09c82db072231f2265c0710dee0554190865b00ae060c0c68a7d162a095c2af81a7104215142ff850d0a3215042658ab30d2a0ac237bc07100ae060c0c68b15160a063c53786f70da21ba237bc07100ae060c0c78a6f160a196c0c68b151c3a07c41908cb50da300942a2c0d50ca506360ab85b5031d060e3a4865b00e601c402b837f07560ef41e183210dee15042a284c90e2e060c3ee8d11031a102c58a888b0b5e1b443be418d891a26845c180d503191c5e0c485b514de069c0f683e905ce17fa264c1570302132237bc65b00e238740c0817900e2015c37b81888e2322c43c646f782ae13263ee82e781aa18c216dc88b114210fc167c78916c6122a12bc65b00e201cc02b8117059e302c72481f103de05540a9832112360fac0d3800d14de158c09c819106fe0ef412b87490eda1dcc2648789144e2e644b78b150f66162212bc51304ae0b9a167c1170cb601c40398057076e0b6c58281eb03e2063c1a482cf14de17ec2a742db8cb6045c038815702a60b6c57b854a85b701c40ab8073076e015c16d81910db204ec28d856285b701c40a9815700e60edc08b865b00ae29bc28d85fb001a07bc1068af70aa20b3e16d82cf04d11b660c8818f026e391235bc3851cdd1ace103820b19821dcc16a45158c1e181c28a46a98d261f0c54e45c18c2a19da2ddc5bb0b8116c66a0884c8aa72f2c24787af1099014602880490aa506f62e68b150b0206f22ccc6590d1116166648b2b0a2a18ec30386768a2b27443c5873706c3277c3c442d18d9e0902026cacb077a2c04178804d09360d841688268809b0bc447b842117d622bc134820b0eee0132168c2d1054d074e17883bd04d2081c10583611982074a284c6df1159141e45585cd094a128c67c8345198113b66178cb689ab190425ac78b14fe2892250cbd70ac512565da87ce88672e6464541fd872607f4127442791422aba1efc61d0e8620f21cac61d0fc90e26181842115a61c7c38d816686ab1f04322887086731cd434943178f860d543f342a5944e1e2213bc221043e31bc5618bc1188625741ca82791cf61cdc4a88a1f0f0509564d08b831939094e31488a515a1094648184f113a626c426b423f863604ec5be422f895614aa116c1990c86075a115c7c10929086e3a980e98c8236aa05fcd930ea6320a025c39d00e22fca01fc04b01aa00fc08a80cd018602fc07441ff8552241413d8426817f023407280bf03932244759416f88162c942b5848d086610e4052838d1885056e34b86990e0103a602580d5007e04540698acb15be1bbc046850f0a6212f427d8ccb0ee61c7c189821a81cb18a444e8db30a6502e6592805996c61e1a026c6e705d23044154820704aa11bc16f404b81aa030c06980cd022a00fc02c80b913362e2c4ce8ab10096172c0728a5f01d20724561816f06fe0e6c1c28391010a013437188c70c0218c40dd815b1bed072606a808d007e030c06980cd022a016405c804b01ca297c5238a2713362e2c4ce85cb01d22b0c0b7808509ba07dc66586e7009a1d243c187090ede18a431887330b162a9437687bf0f361f8a0b7c8c112b228d42e5808d02de180431486310816162c26c8091001a14444c485310a92038c08784bb0e9210f43ba82c708a21bb413c879b1ca503a606a808d007e030c06980cd022a016405c804b146a039452f899b17162fb42e5802b01d205bc30086290c62102c2c584d90122003428889890a62152408784bb0e9210f4164822b0eea00e422884a103a2065c116416f95ce29b466540b9809602e2072cb99017302e41cd87b719961b9c3b78b2f118618a205cc48d0916102c22086291116278202cc03f019a030c1ce80b9144e151c5cc81cf091a2f040da8059028a05ba05cc03f01aa045406180d3019a012c05c805701c906363c4808c81cb023443f8cca817300fc1ce80d50186034c0668115009602e45cc848d0816039205cc03f01aa030c06980cd022a02e20acc4330872310a072ca350c5236342d886848173291c1ce804b011a1e2c3c4870b0172039434f87e881cb2a940528ac317f6073a05cc749011a1d3c3a88a571996292426a888b01c6021c205811f16c2316a025c08d00960e7403880e5137e289c5238dbb09e21e243c587e90d421af43858cea80970234025862902b203944df8a270f121e2c3a481c90e16063401580e9023e23d45cf89511342073c4d989d50e8e1a8435184ed099e134c6a88a6d17ee003410480b8839f393c6158e4c831b) (ReplayFast.packedGroup 6 0x126c20e873b09690406449837501d20c6c18e83c108fa0404093437581ea03a4257831b063a0f0459c83750a0e22ac44986410efd141e07a83c101d20c7418d84af16720dd469e84a5068a132667c85cd07bb18545c940f581d20c6c18e83c101ea22b42838d3d08fa2cd21bac375011a03d4456874311ee12921bac73b11ee126c2528cb108fa224a074c9f501d222ac4498641113e14243a98db881d30f0469e84a519822f2c1ee847d06ea13243a9855501d217322aacd3d19820f0425283dd179611f41ba892b19f220042c38cde89930f0407a85cd0d1615544248800895f0c6c18e83c119fe350444f8d56870f087c1118ddc865b1ea44e88a2c852b21345a08db08527017c1c388c684331f4444385b1110e03643e8842f109a0fcc1ee832108462d9c59941158c262e6a06cc887022a03643a28875192503661498115085e0364046829510360cb42db85bb043232dc1f3c0750916267c3688b590df238540ba432d822a0a5440e881b0526221c400837f06d22cb46078aa915be0c8403a833f0cfe045421780d9065a122c1718563133e391c2c44295822a221c14a8801165a213214ac29315be03644438ea9109616fc2dd832d05c50a4e08a80d9110e2064264884d1d520b8c3148745165a20042db832d0b750456443811504220a4c20c8ade8527221c08a821110020a5460780d907ce0dfc046832d05c638c4149441990321dbc43e43e7910e3aa431484c9110e18a442b4295910e0454108880106fe20745a28637103a0364443884d1096106c5c486288423221c3a282e309923aa442a884b103a2c3208ac7f101b2221c1088115103616fc2db85bb065a381a108c887042213241f980d9011a357c40d85bf0b760864149c48d1342268c5c18b690f1219e43a48c4e84330e6465b40d9910e18d406c88190992213420c8d4114e2117c108880081b318d4443821901b2350422f82111096206c2dd88870c6a036410c8d4108be0844425881b110e10646a08a7108be2b7c65b82110b7e0a5404682931b310a7650f8788852b0df42d085d30aee3162149c6af18b1084617188470b362d1206cc2190c6a0234443821101b229c43788ea910aa213456f86b10b7e16ec2ba82e3100601d42c5859d0b36127c217846508c62f2c43b8323069e04f42a8800901c62a4414a82930ea2088c16489671716254450d824b053a1e1210cc3e715bd036634d80d90dc9084640e8459022b213c3698b4481b31a6c31a888715be1ffc36486cd0e22200c40d85bf0b761df42ae858b0b36036460b842f08c62f2c10c8551022a0c0407e8d950422333a10cc55106461a6c35c8219052604f441b42938266038c0468075001e152427f84af03f21c6c110814502e2245c4b4829305811c6e064829d119a2b0c34989df04e230c43c244af826601d4257872d0e6e2a946de8221028a1c9412544af826601d438d89bf144e13c42798785095e277c4da84d717ee00ec392c955123205c210cc32304320a560718075027a003c3bc89bb09e21e344b4895304960b040fc82950e490866071832300ea0d3c0f98219001e1de44a989bb049613c43c6c0c90d891df64438e068ef3245c49b885d1b3a351c31d89d112ee09b41fd819712fd1c960468b8313761e142798e8d13bd1c6e2a3896112ae217412582210e2f057c6d047119576213c369c59b05c5194e40e845910f90f9e31a808d110e0f9c4008a7102b6207420c845911da21f4364869a8c6b221c3e887451a82381a1f3c887077e20043a28cb705c61322196c745011a221c31a832d10020f9c5548cb7103a194c2648637109a2e2420d43e78b1601d4368848b091a10bc1e683f307ce305c31b86690cf210f44fc89f30a8e255c4dd8177049e093419989da87cf1d243c48a2516d22c3c42a432d8c6a02343a2858b110e166c1f380750da2122c246842f079a305c3a48c8d0f1236ac1968a270a8e255c0ba824d039a2812368c075133e26845ac89510df22e0c0ba824f049a1e243c580390d461c2c12846538e8a221c40e8b09168a239c1ee848b109e38cc4d143e7910e0f9c65b842f10321324426860107e62dd231ac745110e0dfc1cc880107ce32dc21788190992213430083f31735132640c884a87cf221c2cd8745182e2d1438d8cb685cf2d1c33c42638d9e09a212bc20706360c7420e82fb04d21b3c37e82410d2e002c64f418380e201cc02b826303060ef40ef855f05cd060e131865b00e2015c12b818d03062c540ef81a7064205543298b0483bf063453785630322063c09c8155199a068c190418380ae01c40c1826304ae1ad40c6865b01aa18c474b86870fba153c2a485cd14de044c0ef84e5116217f436b888484af1ad4038826300e60eac19081a714de0fbc1f383c306fe095c0c981830cb6017403380570da2132451888850312222c3de812d081612344ce899f13422ac44408b8303761f8c41a878a84c7095c32d807100e6017403386b504c60f0c26486d284ab095424544c980e21322131c26300e2015c31a819084c7095c35a81830cb601c402e80670b6a173453786d302a61bdc13146d1887e1b4237bc0d50a191b4e0f6842f08e22e1c368c7530f12289c5cc84891cae030c55e42d185a209a2329c68514de109436881408c6b015c038818d0c6a29bc2128141004a035431886528c6b)) (q (ReplayFast.packedGroup 6 0x376c4d18b690cea19040e8813f063a108c54841b181261ac43578419036214c428685110102071c00680290b02158c26c8ebd01261abc20c81b10a62143435885110102071c00680290b02158c26c84fd0b361544084869d011a032400783750de61bbc1cf84c91586277c52880e30b3e13fc30086ad038a04fc31784af06460d1419f8d9f0532113c2218812838f024c35785310a2202042868419020613742a984fd167615420e2c63701261abc20c85310a2207146ca8c350019071604986af0a62143427f80c906ea18ec31f86f3011a096457d86410c6e06c430086ef073e1ac434e8419001e00a4561858114a2158c317813f09b20c8c2a8810913be0a5c0e281c710260fec0dd425986ea024c37786f3073e132408482f8842f1d343a88c2883632a4c049c259042e10641ba82f9020e3654084800f169a12f45208ccb0a62143c29f853b0dce1a6c2a984fd0baa35dc2c5839f0c02038c1f981b1060210f46ed899b133e268c5c5895111022da43f487e70cea0cc463683f7070e092404982c083a322dc67441b1873e13243658601080e06c433a89f111021fa4198841309f6367a0d8c58b011a0e7c26486cb0c7610341fd829f036206d40648d9b03a10be627b812484b3106412c42178832085c12cca070a6212f427a8d950a99085e20c8d7705f2332c2838375042e1b9c183839d0a1e2cbc2988b89097a18dc6ca8258842f10646bb82f91996023437f84db0aa6085a17cc12109ed085e1ba808d08321bfc26d86cb0d72141c69f8125097a29040718107021214c427e860109fe14fc17c858b073e132400784af0192085c1918448899305145cb4449873e2b0c4668afb0ab613540dd88c7028e112410f81731b3e245c2648953185a277a10bc217027e00a226ac39f12522ac45ac888113de05cc3f487e70cea051c26a879f038d154e25c8a2318b1141e6bb841906ea0bf418083990aa6141c246899f134622045b485550ad2281c2a684f50a6115a627b8419011a1bfc3f484db0d9e15342a885110c6e19d430088351482363400685a700a915561ba8d95097a290429886011766281a2a9cccb02422922283c30106ea0bf41cc8bb7011913de20c84f6835f07540d7817289f710bc227888d182d13563a9874d0f9628cc4c1879f13a507461cf8173122e24445ac891917062fb44cf8a450f0607446ed87e90ea610bc2218449182e2ee444644af8c76181c0cc8675095e27e4227893b045912be303867513de27e42f4893b10061d640eb4419883236542a084a1897a14c220cc4a10d5e14c4288808102490a66191834f025a04f400782970cea27bc4fc89f31562151c5c181730f06051c0a288c708310a5e0e281c7083206ec3c183fb143a289c4ab829705321c646928248838f24944948b8b16b213540b941c5838a071c0e184af18fd13560e581cd18fd13260e281c703860b24257c173123225aa250c6c90d36143c29884bd09f634fa20fc12f18bd106614f81ba87b326143e388ba86eb0dd470443a3897214b425043759b2a12f41d1809106ea17121d1cd95097a14ec298437b9d862d5c0cb8817149a26143d188ba826b2a9405289d1146e37f203dc41315622d3c41f8e01107a32f43ce8aa5014a01ec5278135102e0f640dd43758a1a14c2123c2ed048d0dce30883478e722e4a173c6370eea2aea15ac4d50c8202fc22082b50e721cac39a86130432364c5e3874f13f227b4052869312762e645a98a4f13161224080832507ee0e8c1ac835710da07540cc8814856b086c08480bf068e091456f8c2f05cd09163208441056a279c6c98bc70e961d3c4fc82451732040470c42b5821218046fd82ed0a660ad4093434795d22f6a173cadf140e15342a784d91bbe2cba11fcc371b89086632089e6820339942458b6d07ee0e0454e40f581e208844b140bf81d20bdc18680bf11261d4c44f88ab0c8236e205fc0e9061a0c0405f873b01ea04020b2c07d14d903d6074830d01ea086c17b415b8ea636aa07ac0e9061a0c0405f873b0e7a0f0406c87af17962c9c24f40bf81d20f0407a80bf0b76056c40d8553093e35043e8865f1689056e074830d02ca0b9c17b40bf81ea03a41868307078202fc0c7801d0316025c10c841f1a8205042af85c70b0220040ad85690fa108660748307061a0f0405f818f012e059407a82f7093e086432087530f0e286c5a98e810f7a20043d785c719bd08665e587af02b6200443a8218817f059407a80e905ee0c341e0823f017e35041a3849f063a1ebc6ab880110ea213a05fc3c101d20c3417b80f502ca08fc1bd815d06e6200424f85c70ac62f4c30980bf083229d21a3cd410642127c22c82e78c821d4c173423f8c0208fc6a0849f068e2f2c3a98b471b250d1e6a0849f063a1ebc6ab880110ea213211fc37b06e62004424849e82cb03d4080c5cd078231dc34586890c4e2c542d28cdf0f5e200207ac0e9061a0f742e680f5078208fc1a387bb19be0dec66f81010282001c0b24347878203d42e6823f037a1a2a11fc55d0f7616b466f410183162df42ae8d4e81eb03a418683c1063603d424f8347068a0f742e68cfa81eb0c6c18e80e905ee0c3423e83dd0782173434586890caa17ac11f856281d30f0407484af01ea040469e84a5083a0d1439d84c8820303d407484af078222ac44986410202) (ReplayFast.packedGroup 6 0x143430f853281fb042407e8d950602375a12fc08d04be0862224c07b011a024c38280e485431ea41028947145d05960b2812484ff16440eb422b8cb208aa136c08d04bf024c382807b80f60a7a101c6970d321bf20a5cd430cf101ee046814b00f6097c045840d1ae20bcc187820284bf01ec0a5808d17b60c3c59f42038c6e040e0ad866a80f7040c32c840d01162f6c0a5807b167d052e17e8d7080f7040c32c840d011608ac046827f164a267c4408b5913362e2c4ce8b4f04be1cec20381c9012603243a68751024a038c6ca800f0892052c1c28391040601ec1368c43153a02945298799197a20e42ef881680f72c944cd8b8b17da267439d82c10072076458385e5036601ea101c15f19b60b020a5c7510e9a2c94064899f11022b6c46487510e9a101c39d8b25133a2d3c700899f1102266c5f6895f0fd21f9c56d879d0d2602944a38203054209b46218bbf02962a2c0cc8b0688930e7456d89df158601840a2817484ff040c32c840d01160494132c107087a042212fc08d0cb208ac39d8407039200843c18293143a289c2178b4f173212341bf839d04be34b4342827f020e3714084425f845618043188dc30d0220f40c788030b5a2212115c88b0c521a1a081c22b024a040c083422b84ca35c2081cd710042049469f800f0456040c224422b81c60bcc21f808d0ea60bf4049850d0a7e12bc3428a6f0b7e0e741158cbb1336267c5c5888105920b1c3f3826f0d861b1412f44af85e610fc0468753095e0bf2224ce8f14c61522081c125020635c4179843f011a1d4c17e80930a861124257c2930c511126699868484bf023417e82f30ea6097a221c50d0c9a153a20cc021081a153c2a88c810019103601080fd1c410fee046878b0f121a7c3a889df135a26d46c88030870f1cec1ee435d8b8e0362187cdc51342268c5c18b690b0900863648020853f0c1c6b842938e7610245b2878284bf023421f8407091226845c187830e5a1cdc34988cf134e26a44cf88810df22d644cd8b8b073a380c3f387e90f863644277807500c208c4466826f058508666c188ab0c9a187c343403d807a00dc164402b887e2c92010c02b020e0084092407f85920b1c111825e805700ac04680210e9204942a08789053e14ca015c02100560864046807f0e9204ac69f812506020bdc07185410a66180431886290b16104c39d896d1c1d0866183812a80ff00ac12c8d83011a1d243c48dab144a19045b487750cf6185414c402b805602343a48293005602343a4807f05622cbc300821880ff01fc04687490eea0a640e5c789144e2e640e8407f811a00ac010874900fe091c21e8dab0f12190451387751732376c24482fd0416396a03fc08d00561d246d587890a3a371c513402b804200ac314807e805700ac22080210e9202340e5830f1186266c4d08b8b17061e0c3d38733048e024c04680210e920ac434b850f165e14c431284cd001e33d416482c7067f02b4637430f804202345ed82fd0562049c38f8de11b29072e0158749011a1cec19f402b804200aa03fc1250a8214ca015cd3f1c1e0492010c02106ba196c20640218396008403f804106ba096403e83fb011a011c01580570e921064337869b0d3a0e1c22182b1087a122c4cf89a116b225445c1878300ae05dc046830f06661ca44458d6a861f0c3c09444438e921dec220848b1336267c4d08b5316b225445c1887110de217412687830d861c34119c233119e1a4a20cc35d0a7a2eec3128532839718dc0e5840d8042011c020804304b2372a0e5c021008e010431b866f0d3601fc1ae825900fa015c1c3869d07f602343a48129081a0bb421e848b1336267c4d08b8b16b22e0c0ba81770f06072c163870f12a20cce126824f04460ccc00c8690881b02343a4830f0ef6190c220848b133e26845ac8881170605dc3c1873b0e5a03945c68d38870f008403f835d04b2024c1c3808c87f70e641cf8d8287471bd4323435d811a008403f802b0016015c3a4835d142618fc320863b0a3a1dd43c4869d144e287c51289570df22da46da8d870cf6159c05089ab136612dc26b801b0446092a1aec08d01261d24010835d008e010c02083a30c6e280a1d1c08d0cde07c423282b108c10d7603e807f0056002c02b83991b561e241f38a27143e28942a386f916d205d40bb8db51b0e19ec2ca81cd06ba15bc2ee8c388043008453643758c2a2e72010c0210c0202343a48c1c80430084288808d011609640498375070f1c146c1437594da00842888b3901160e64046800d001e143c2a080570e9218a4205848d133e26845ac89511706093c12687830e761ca434d869d02520bb411189a7127a37c4102433f8f062d8c46140219af614cc02b87490042024c04686010f12287c51286f916d213c433884cf0c6e152a010c0930a66189401089750a610086010853085f318dc6d5429f8c02306a14cc7ab01b10a5e3c484e9137a2892149c51d1b55096628685610e9202342998601183a18c20e8c43d1649071e1d185f1097a12ec006869b0e3e03020e2c3991a16070e5ad817683630e7c5aa8782827f24bc2a381bb038605cc1498170812710640498ccb169a365427b409381261bcc37786b10d5e1a5c20c8375011a06c45498531038e18042868511001a020401485810ac6136427e8ebd0b3615440848ccf0602))) (q (q (ReplayFast.packedGroup 6 0x151c4ab89bb020201d41cc80e109e605d412686a10b2a0514128410180c602b4023807b0cf227e45cc8089004e0e6c6ed848d01fb101c1234027811a024c03d8063015a03f40238009000e008444380d906ba061c08e85630cca1d146c58aff103220744218845051e0c3c62c8027055903f6220864116d60e6c1cc82b4815b023403180fd015a04040a7821b0212073e17b8128829f024c0108047000e223408e814f0cca0b8c525414f81260084003888d023a01ec04680630ce627c444089f31376003c25a89e7039e1ef40ec89b9103a053c3d880d8829f02343f387e1073e053c34f84f31a5e33944ef41d98f7a223422f8bcb10ea35040c3884d0f2e1f820e7c88d011a305c5e58705030f1ebc06c413f8cca3ada080c0630126011c07e80ad011a19ec4f8888113e626ec5c189f912ae18ec31f800f00f62e4c3c4870b020201d427984f10d421af455288bb136a27445078bf70e8e0a6c2b781f5027d0406049808d00c61e24320888d0c7e354c05f8d2f17b20fec3a880a5146e2a22056c0fd0126018c0238009000e02340108601015a34646a982f70c1e181c10d888d023a040431f80a10a2a26cc50f86f902df316459784a7098e388c34d4101811a180433c8c5913e613145c185630b161452056c0fd0126011c0038021015a2234080811d8cbe1584286881b0a922aec36b84e48203024c031860100f601d4023808d020235e418082f71be6162c37c8a1f0a2902b6049808d00c601ec10d80ad0e4104062b184c51c2d03f6031861501fa28945b4867b00c503f60468187060203f4094404780c6047430a808d0202365469f8129008e0c0431b873b169504760808d9501260234031807b023a10640e7826d03b205bc05f41d982020234031809300f604746ca8419039e18dc0ad804e839f0234332865f0ac61c141ae411d9b2a049408e84a71b2a018c01080470c6e073c005851114da15342d182e2839f00346da8b130cf1047608e8d9501260234031807b004214c462c851105c6003427085511d7a1994092807d02df02b4094411d898618ac62c41019b2a008408e800b020210642a785510d2e143427084e302de073c1718c58839f2a8c031416f98b218040b282e28203018c31b81010cf10536332865f1d760362080c11d00160234031807b1b2a024c01089f913e62e645c189bb0f161e24385814d0a1a143c0ec8c59094e04042b1858309861a6c35c816f1c7613ca0b7c08d0cda05bc06c8ddb1842073a080c55d0cce199426684410e9e1a74080869283b3024c046807b00c627cc5c187890c6e18040b282e30cce19942208753178e0e64122416580f6023403189f317061e2c4fc8b990e76102c6518b39167e0744123414d8a9a14c429985a314120b8a08ecd95012600840068511081a15342d184e50d2a35ca070c075029502b610d82f7073211041f340479b2a0084206800d008e1542031c02100c602b40928b390a222b1a056c0ad0042018c221844904be102c046809300f60e6403a8d0b133e2d640d980e10c4a18c45dd840d0a9e154427f850f09c216a426f85ab001a1a6c007869d1d1604746738705112104761cc840b1a16267c4a8824f03e609344d08b83133a2d3c3d384410afa156c4e8894702ca2a941498223040a0bb419181fe81c3024c12f807b073201d404684490816342c4cf8b5903662544126824f13422e0c4cd8bed133a02b4070814d08821e9c08e822d002a02a401a86ec823b1124046825f081601ec68589a11706024c0a687a701c20e6403a899f16b206cc440895113362d4c4ce8b4f015a008403184431c0a04720d9c13302ed0476046809300f61e9c22080750732093401089d1023a18dc0b2887106c61b0c3e441658732093410e824f0ea61d3c552873303fa07e435382ed1072315c625891504f60d4423b411d804210342a7811d0aa1053601080630886196468a840d0a9e0476287884081c3112412f840b00f6342c4cf8b59012601d41cc802100c6110c32d840d17623a2a056c02100c6110c224825f081601ec2c58631015a196c71d8125081a1a1459c8e8b1b46342c0a18b5c815b097c2c5863100c61124205807b012605941cc80751a1605245ae40638892097c205808d012601ec07181071b2a042413281d1001e26744cd89a1169e2fb45c58b8305a60cfc3a98751015a156403180e1032e06540d988cd14a61a4c40b87331079038613f8b0680c7018c110814d09a622f2056c08d021201ec224825f0816038c0838d9504ca07444ce899b171626845c1833f0ea21d4c1698bed169e003c056860b0c3604741d18a51154a076475c81d7102e1ccc0ca8839118a1e6460640ad811a042403d80930892097c07181071b2a09940e8899d13362e2c4d08b83067e1d443a982d3133e25445ac8b4f001e02b40ca80e10e761ccc4ef82d700c62b0a070c1950332065c205883f107a0dec1cc8eae815b0424046807b0892097c20580e3020e365413281d1133a266c5c589a117060cfc3a98bed169e075c5ab80ad107e20f42b885e3074502b612f8107011a112408481d1133a102c1328b5713362fb407181d700f636545c589a117060cfc3a982d3169e003c39d873313be23a44eb80e10c8e02b42f182c112fa20ec19b8d24867f0234169800f0f060b1c1648733067d0b4e3a682d2895f) (ReplayFast.packedGroup 6 0x1be45c187890f161d343a880090e6a1cfc16b41fb887a0e345b6899f134225445c18009049a093c0de822103f62332132c381043e08be626848a830b03a40498b39042210f404b8007014e015c54e8c43001206140dec7890f160cfc3a88338830b256c51388d9030a03c41108712830b287c37c873f178103a618080e905c905be08e831d063e05bc18080e911ee34320b7c09316720a041e58211000e06141c0838d153a25dc0de816f08360aac090822f13e62e0c3c4878b0e9a1d4419c8008845f19e4117863f115108be31b831d0346387406081ef02ae11c43c8851b0ac906f6003818507020f2c1c68c43063a024c59c8211012e047404481bd0536289c5cc81d101fe0a6c5138b9903a2068c14080c109fe018c235829480c70a6c50e89c700c61ce430e822f04c90b4e2e6875305a10a6e169856b0f121d4405241bd8b9a31dc44e846d19be33742ae81bc830b024c59c8211000e015c0c242958cba07ba0c2c281014e0614187848d09160fcc205842f087e0e920c2c3cb133e26844a88b83049e0d8c0f9841b055904760498b3900fa0224003837f181e0f040c283af02fa0b9c08e830502420a6c0048371052a184c0d18e1d16be18dc5e34371913a29e208ec0931672303c14082ab07e60f04003809301122ce403e8c0f075e0b9c0be8b2d07c20d7421e837f090626845c1899f12a2106c1e580a700ae04741b1c56b0f120b4c127824d0ea234940fd82d686bb03fc54f42e785020bb43ec82e7165a0aaa173c7951956144a049c093023907e63fc884c823b0c14003827f05ca031c4534093812604742e681f900121ce410882e713422e0c3c1875311221662173c3c1081617341bf848503a210fc168c8911a21084617689f483f304742e6889d0d1204742e6821103f2047409c8bba83f3024c08e81f9023a1734108cc77031107e644e83bb0282160466e411d8126303c168841b07820ebc1bf8295127e07e41738255103a11ac10886690cc6158c2e3835d023a213a108cd45168a1fb408e821085cf0f041bf888704ab10fc12a42b590060fbc1f48b4310dd0a561e08c0f08360ebc1bf82b5110e20741b1848b13462da417387ab05290b9e4438851109a18043f682e70ced0d8e21e82ed13990cfe3958d88861f10f424542d181260a6e1e0837f081612344d08b8303b109b639485b90f0d024e59f826d05360ad4049816f110d07660ec878a812709b414d8b3f017e0ad4049840b0c2a002439c878b143a289c5128b4f17322da441e8b2503a21704401842f0ef618dc4dc415d96a220fa049c007167e09b414d82b501b21ebc3d585c70fd61fdc0ae82e701260c3c34d87670c26279c3a482d0861f1b24168c65f1575024e0038b3f04da0a6c15a80d90b8e158c3d587eb0f5e1fdc0ae82e705a21c04049861313ce1d246c542d18d92362a0aec8191036207456f869b0ac60c846cc86cd02ba2bd443c837c81b3036430982d11032206c40e8adf0b76200436587450fa21c042b183210d6204ec211834e85a30b4440085bb0cf627cc5c1884b0f1217ac3a48aba85a303643e8811d10950a6e1368b3f000e031c13fc305142109b62e6818f032209b455f8581184909b62e68191031e2cfc05f8c7704da224455381c90d121604327863284db230c4d08b8302560bb43a981d90f0509962058753087e187439c878b143a289c5a788d91732114441e848510120e041c68c431a4a256c4b182c3016209e212fcc371649096e08e8887109d094609d8190848b06942b14241887e1d4c6d4423b88e20c841f081ee845b04dc58241fd837602ac0d041f98b7605bc0fe89f3170607e42f885fd0af507f633d8613001107e63c48753020e221c40d8b41156507d65c981d98e7200220b7c3730011059666182a8800f2b740038ae905fa37a2003c16507862ba417e80070412098c134821d04820de41b8837702de1d4c00e81270ffa038c251843f12c505be57483c305fa082465b801d09021ff441182a90e3e21f20b2c3c315d20bf4093823b0fb1053e0a9815511ee126c5c3820705a1052e4288855103e3aea08ec84d16821484190410184b629e431085be81fb1dd44438c171502326a056c581069d01ee64a8008808f1cf425a4027910e194c5388800804301d41cf876104a20932004c093011a018c03d8021008e001c00481071c7602b40138129024a0bdc04680fd0c6e154426784f10df227c433d860114d903f60a58dab099e1d4c64b40ad81122cfa013c39907ce009c056814b0cf2133c4fc88b30a8e255c5cc817702ea0934685832f0b2a00e454240ad873218dc2a884cf09e226fc2a38957173205dc0ba824d1a160cbc2c883cd1409009e1cc843f086219ac2a884cf01c213c44df854712ae2e640bb8175049a342c1978591140900260138063015a011c004861502ca19ea013c07b015a03f41cd802681fb011c056809300c60234080811d011218fc0a780fd133e26844d1888117062da43c587890cf61c2c300802702de1f9c3f489b10d761a7c4e940fd8916123421e80fc829f040431b802100c6011c0568009137e1be45cc89f1091619ec13286010a9e154462c8b2f0a1a138a08ec0630c7e18dc046807b0126008403a83990da2122c13281cd0aa205d42678e41122d04060498063015a023403d84b51b5619e438589f913e6)) (q (ReplayFast.packedGroup 6 0xa9a0c1c1e1081a007c1534179803a10340c74139877a0e92091c02d004a069c5378d10805b041c18f802d01a623da016c0250cb6041c012845703da00b409180250d0a00944568899092e0c742e58789143e1be406a818309e6129c74b852e8247127c0c08682805b115c0f68157004a18c406a8106804b115c09c8025005a0c3424d87db02f2068c10a402d804a00b4064c091000d02c622b8753111a20743358454805b00940be80c90246115c09c8025079633fc24d875306fe0ef43c48a271436287c512895711b22d4c37c888116d207643f487e70f8609d41268249002207ec19a896312ee02c40168ac284eb09ac22b81390246009467f875305660ad4601821596721fd20ecc1d90586092422581fb8fd21f9c19a87c110ca2a746d7867083b3088c10f81d912ee2a744da87e70f8236bc338879100123484254803083b3041c3f4833503f6093a064c025020e0324012817d81220c02064c12308ae04e401283cb09360dfc1de81d9144e255c0be82ab0192165c0fdc057024d05f61f58179024d048e22b8139004a0bdc24d83bd03f62ce40914179811205f41ae4139863e23dc012809181be0022022c89312f5009606980248053087c3e1844b04e9009622b8417004a126c628837f077a0f04014808d1146184420b82ab0506110c4a7402988ae105c012849b0782314401488af042a185409c81ef08ae105c012849b042a31441de83c1005222bc30a813903da05f407180d5083202443c48c49008904e6439811d17f102463a48a18808b038c06a811f00ae2aac30a89e70c6e07b40c081790dd2130404886cd0dfd00a622b8417004a126c1de821519fe01143a982f903de07b407181570501009610a845706060bec1758025005207bc0f68157027220743a980e3050305ec13cc0d51b1905ee6548aaa827308540128457005207b40ab81ef01c6105c18183ed05d60bec0bd87490ea62094374856304f204e44fd8aaa8273055c2b186e9027204341ef84990782305c3658a9a84f304e430a8739098a0ab462c801f0aea06441bf83c1088628620bdc21508ae00a40f780e306060bac17d83cb06ea1ccc39482a511f6236408f805b00ca030c63788c1058a256413c41038c263632014c63705d6040c181402585d60bec1818417042a115c1f882a305020dec24c83bb042a115c20d811d03de07b471580e302ae003420c8095004a05ec01440258322160401285630bda0354298441b842a115c08e81ef1c56003406a80e318b212f420cc07317490eee10a84570c2a184c44687530f12289c47d83bb03de07b40718157155636321ddc88d0ea60be21bdc4170836105c22b821507e20a041518303093e0bac08e81ed1c5605f40bc800d06f600a601480d50979085622b831d07de068c0d383e1042a10641dd849901a60c0c175841b023a307422ac7490ea626e21ddc5c5012a0f7c1dd818f0ac604e466644518e861cec046441987d60f8420c44498ea6307210ac3e107d6085420c444380e619ec4f989bb09e227c444087e70b2627e44ab824d01860334362441981a60aaa10ac45707de0f841bd83eb034e068c70880d3083208521bdc49f06fe0ef420d837b01a62e9a1bdc0730cf62e944fc89f301a6255c5c1837b0605106e300861510a1085617d82eb07c2069c0d183ef08ae12640ad82150c2a22343a987891b56289c06180cd0c7a23ec6d783db119908560398ba501c607c47248ccd0ac6035410a44199c22034c175815b078610365648095199a027c02081f082b718dc08e861502b622321fdc311009d08560468073098a04e40078191005215d42bc82150a5e214c28786150cf61a6c5c989f90d72030c399872912ae0b5a1efc0950b8a06421e1c01f14f50eee2ae815719bd0ebe374811b1d150e2642a8389093d0e9617d8d5a84a3158c537825087470c840d181a71592077a0a7c155077a0bec47b814f08c2126a1c4c7b5170d0df633d89f3170627e44ab806f073e35d41bdc789057a09321bcc1ed03e202d40d5437782e605dc017815086e30c1468e436388f20c7c23d41c7838e153a173c10d05cd0d0e00f8d60867f228c1c443398ac217ca187c2e914710b662e1808c8553104c1ef42958b3a2a3a148c0d702490a1e2258290850b0ba472c4265910e2c0a122c88d0ca5084620b82d883f7119c14341bd9132379a0c2c89912f105be3bd86ea82cb1dec45940fb85d61152049c2f301f5018e0118706800f024c031830516720224003818502de05920c2c0e902df0a1459940e981d20aaa0a0c27d0a25048647b849102aa2a7a08ec63713ce1d4c33540e986860aa206cc1f10a260b740aa8caa80c703a40498097000e047459c807d0112015c108816f1a3604840c2829500c60c3c06c81fb04ca100c0048a9d0c26306c0de40d9887e221c06c85c70f5e0c840a0815517e209145af430f881607ec217843f05cf392433581ef017a32442e4854a80c7001c0498097167201f407482111a3604840c28295014e173423682d305a2102c3c4843f144e286c5cc8b53090a0e041c68a9d188627144f5806305ce201c402850a85cf21bc43585e10b1e192214ac3f7086207ee24489a117061e243a48753192219ac05e855103d616ac57b418581d2024c59c8211012e001c0538057087a09940fd818507ee12244cf89a112a2) (ReplayFast.packedGroup 6 0x18c05d803d0b961edc069804c80c703fc022803d004a018c2e585c50f6e2a8c4f78ab101a6009430a80bb00460e9c57982fb029e22bc24d8b050cc60fcc09681ed032606ea031c0ff017600940228023074e018c30a8089023a0e1c1bc813782aa0e92031c4250b6a29bc63d80ff008a02ec01183a7026e032417d8185029e07b40f88b050bf6044c0318af70406098c15885488037019c00d84f281ff00f406980fe826f29bc63d8ac9021a00b207fc45d08c22e1c23280450176009401183a711ee2bcc17d8207115e31ec53785cb04ae2b2401680b7054d011605d80250b9a185433d89f3170601142328c9d08c1011605d80250b9a185401e867b13e626ec5c189f911f6173c02280730ad613c43c587891202030c066872901f31af446440458192011405d80250b9a185433d89f31706361457987ef193a08d2079c0c31cd90326069803c808b00942e68615007a19ec4f98b8301a6008c1d380bb11ee126c0228c9d05d502ee04680a781aa00f204fc155064102262b08d26807b032401e809f00120dcc012403d82fa1fd404f802500121ce402b809715d200f40bf82e506020bdc3c58a2712ae352c68880250e721e2c50e8b4f143e22643a980ba807b022407f8c2705ca03cc01183a7170e029c230809f08ca0c04004803d052103ce01183a7170e029c230809f08ca1d4c01280f3031a0944093865109260c1c18086870d12114431885f10b961e0c0f58a1d143e050c5a78287017503ce230809f08ca1d4c0128057012e2ba43c48a1d144e287c5a789571a960b9424983010ed2030405d8630818333c434540bb8826114430e8395180e1efc11184d10d8d029e07c8b390305027e18682e4804b027c06f8024807b1d4c39e8787144a2da450f86f9144e23644ab8057012e2ce45748ead1a96029c27984f11aaa12b4254803d088a25dc54e8ac30f22134c3018670807b00f40798c7e804b009418082e4813f0024012c0bb02ae008c0aa8321004a04ec2b18153026e00341a68349018206042498d411146027c0698138813f0fec06a81a505c60ab442980b70bea07ba012c0bb030205546a080230642054c0ab83a703b2158c3da834f004a064400f825d013e035425c82e30b11009601180bb02aa0c841d38d4102ae07642b187b5069e009406081810926228c027888d0ea6076c2e2815b03de038c374817b0419076601280bb0182055c451804f111a1d4c44f8023074e157c0ec81910ba209e20ecc0570f12287c06a86f905c614346c6842d0a5d069e0668eaa83030304451804f004a22343a980bb02aa350401183a7093610bc0c081dd034e28945b480e701d636ac33d863d03b1069e06088a3009e327444641818182228c027888d0ea60a9205dc0c11146013c4468753034e10bc2498491030202ec07182a503bb236416380d31cd102ee06081a70922124c5c38023074e07ac0ee818b06920d340f080bb01a60a9a0f0c1eb1d1617f42f8885283bb009406081a709222e1c451804f111a227c01183a703b615842af85fd0be206942e88095160a0d3442941db8ea606ac2e280a70f1236ac5138a250c7a23ec5b483db0cf607666d780cd1199069e0c081f103da02d4060889f004a008c1d381ab0ac2157c2fd85f10dd200742e8809505b62c120c0c6370182228c027888d0ea636ac01240c180460e9c56281810182127c0698420824717f42fa81ec81832b145c3848f01820d3442a8b8701820d34562848f194e069a081c7531739030656281a70302030406a86228183069c2af8561158a009401183a7018207740d2818b160a02542e881da8183008c1d380c103b20642060c025158a2e1c24781a70abe158401183a703b2048c58281e30182174474840c1804a2b140d3856108c2119401180c10ea61e245128b69020619ea0efc6130e7a2e72060c30301820a244a7878f103e146439341d9804a2b140c081a70ac2015c0ed81d904f1076e2478e91170d069e5628181004a069c2dd85c503b201cc0698af283b31ad423284610ea636ac3c4863d144e287c06980d50186033447d86f911022bcc1ed87931bb213c20d3cac50302123c01183a7034e158c1c480d50c55069e5628181034e123c5c38023074e055c0c5801d06921ba474581eb0176034c15641a7958a123c5c38023074e35fc2cd8b3d0712158a0d1c6131691062634b8a868307078c11680fe8247079c2fa8122830300940bcc30d00f60c02012c65b114a0092091cb05069a213a060c51b01820a2c2ff402d959205fc0d281ea804b1da46294023804a048c0bc802d0932008c22b831d0cb62c6c0f881a3034e0fac0ef83c3199900b6069802c8247008c01284570246009432d8457093e008c01281f103021a220bcc023004a115c18f831d030605e432e8899047634ea0c1c3c11156128a0bcc023004a115c0bc812318a105e6011802508ae0c7c18e8179077a0e8c58d417982f2054c0ab8025115a00b401184570cb62c6c0d181a707d60f846668a6f0ac6036406987530f12289c4ab818300e612fc2d986b1054d060e1a182a682f300940118457184d048e1f08b1a805b009432d8457004607bc01281a714de1a2422b802303de00940d3831d03462ce40ef84991401008e08380d30246115c01681a3034e07840ed802514de05e424c83e107d6060c0c486e90046)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c046867913de2d3c15480d507ad01160028045073a1b7c18440458c7219e44f989bb011a001457280690ec61c2430389f1110227e42a387e70fd21efc3e1804500c205d401d84f080d301ac39f4045811a27e42a389ef0c72156402280b313a60cdc1988909175a1b7c1bb404593e626ec4f789c70ab212ac34f84e90a56140c04d40058c0e18e433c89f1110227cc5c189f912ae27bc4e3895f073e1f9c3f487bf0f8604e4034805f00ea02bc022833701661a7c35286a70f160924046894f0a56140c0028ac312963ad40908717067d011631c86790c0e27c4440839f0fce1fa409c8075026e02bc02f80690f8627cc5c189f91732255c2a389ef138e1564022869f0d4a1a9c3c58249011a14ac2818bc1000a242c4a583771d6a376c36f40458c7204e402f80690f861efc1cf89f912ae151c4f7855901660cc419a8bad0492274c484894b06ee011475a41378e12253c3a58daa8167155c3d48a29134e22e45e2880d0a0a067c2f440af8c7219e430389f111020e7c3f387e9027201d402f80690f861efc4f98b830cfa201c4a680af01661c243d3894e816727e449d854713de15644e98aa50d2624245618a9d06ee067c22381d7016617a2057c80713de04dc552869315862a740cd80af0bd104e63e187bf073e27e44ab893b0a8e27bc2ab855902ee05d4126824f066e00e4353801902721ea409b89d30d2624244a58947153a054475a8205033a0ff209cc0390f8615645148907129222e40a88eb5089e03bc6ce4137901a27cc5c189ef0f4e023428081ad0bd104b6004867913e222044f989bb13f223ec03884f1174624046dd80a91c79048630386e31c35032604f8bbd019104761c78383153903fe6e98a2681f311bc16a40dd8e662e1206cc3f9080a2a72067c20917fd032604f8489019e1232062c2e9152a1dca00fc01f013902fe12686bf0f1102ee3a88788816f1cd43c540a78f5e1eac23880fc813f0e0c7374091807e0022047ce350a9502265568ade804f0abc44f8a710752207401387ed04b501fe3a9864a804f227c66a802680f30174758406d81220102023c3071aed01061808d76807b0b241e982c4804b0efc45584a48047008c046802501be0342011c023004a0242011c0250012008c0128301030a0dcc0204023804a0a7c0128d530046009405f804100121ce43c58a1d144e286c50f88d916a61be403c844f0ea60d5407a8047007a185c30480a1011201fc0778af9178201b4279408989561aaa01ec44f0ea603d439c878b14362d4c1aa8a2711b22e0c01e864308fe1e643cd80a100fe03bc06e8bc0807b113c3a980f50e721e2c50d8b5306aa287c37c8a1d169e3a04705886f0f7e1f0c603840f007a310c48a80ef13662f04258803080f3009417b89f4808f002439c8097089e1d4c3c18a2711b2011c148403d8e721d4c3c18a2711b2287416382c911fe00f41108d2502be12cc35540478ea6038c6ca82c7059200f447e800f04de088413b800511c601e2022c21b0dbd01060128d530046010436f8d008083010401180251a021904022404199fe0224020888d008e1a22044c02502f1011e0128cff061a0c0431b8659008b011c0044041804a33fc1868301008201ec6954041804a33fc18683010082206c03d8a6e8083009467f830d06022234020848f008a29bc3108850808b009403d4041804a33fc1868023017e0bdc180888d08aa26e402085cb0b8a077c12c4041808229bc0ef8008808302243108d36807b09c43a682c6805b315c05b82de804b00fc011c023004a226432e802d0d11008e012803d005a008c1d3804100ae063c0c88155064204ec2a24041804a0114016803d00460e9c047856102ae063432b801d075e029c0118025011e0e9c0c68041017600f404a809f01c61444062409f8ea635b2047c025007a00b404f80d50c621a12020c025008a00b401183a708c201040478095010a032413e810b05d6196c06c408f831e063402d815502160c8412881a50ca207ba020c461007a008c1d3804101a6023a04fc0250cb5023e1758d5a80830114016803d00460e9c0aa80410236063a020c023074e00b402d831b08ba055400e8cdf001a157c0208e4a80b7063c36c809e809b02d43c44025804a02ec01e80450c2a19ec4f98b830ad6030c066808f009a277c561805b01d62e92026c03d01a6023c026846500460e9c175849b11ee055454b404d8e9202ec01183a70ea6125c23082eb0936144c47b827d02aa0132047c025175202ea032c6150891011601e80450f6e015c05d802500c6011404780c90dd2196c032834b170d01960648023074e04dc0f84045819200b401183a7029e063a016c0bb004a00f401680450b96171430a8aa3172627cc39c87330e522e0c3c480f900ca016c0618749119a2b0c34989df0e2a198c08b850d0a9d03e63a48ba501c61434330854e816b001456188eb13be03da031c61515462e4c4fc89f30e661ca406180cd11f62e0c4dd89010f1203e42784045805a02ec3828044809b118401183a705d6126c5d381f118120482016c0450176008c1d380ff00c60bc4026802d074a2fac0e98ac9021609f416e402d8176013407f8023074e018c178849b004a00f4228842b0f1628945b48aa318f629bc2da811d02fe2b2401680b503d9047662a823715ee045c37b854a809b) (ReplayFast.packedGroup 6 0x1d40a7891702ea050c60f417182462d120a7c39f00ea2e7c5c1895313762aac48087890ad6093c00d814e82c308640aac02302aa00220adc21f19c50556046807500c5053e06180b482371d2424b854e8143102c1ce896f133a26845a78b83107e326470087990142038c3c1405980b2342a00ec6250c620244677801d022e021c23081f102c2034c0aa4087820a073a00ec00901a6007202dcc0f0236063200ec0090c4a0244677861f0c5218c40438a6f02ae016c00e8c0b03fe07b40f88379059a0f84156401d82ae0c741bc801d06760ab41658904803b055c537818d003a062c1d78345012a04fe13e82ac80b70ba40ff8aa1063a0edc564805a810f002431480910c3e18c40a7899f1342254437c8b9f1706033409f82e91542021c038808d0186047c2b58170810f16f4043815a82e302343c48901016904fe04680090c5202440378399027e2aac2b580c30f1209340afc035016904fe03781170c4a33bc318858b0c3e18a4300808d17ae13642888a070aa205943a487730d3a04fa0a7c14f091a342c1ce82e90da905761ce8bb682b7136466584fd09761dca0aac2eb11ee24120a7c41308160bac639413f873e04fc3c187a708a205541268951133e25bc2308211029d05561cf845102b629ac52f8a4718ea08740aa896f0816267c7518951105e1e74066824f040a24f44d387bf044e21ac21a8bc482b7255c5cc824d12de08740aac46101f6053e0d58b1a827f289c4ab8b99049a25bc10e8461163606ac06980fa8277002456f850f0a6212f427a854d007e1ba2071c74b0e9e029206ec03f1c6902ae11b85f7189501fe39a8b92807b0d4c30a840b156200f41ea81ba807b18542058ab1169e06ec055803c80570744015840b091a303430a80dd06560ca40718b4f00fe20fc228800681c7185448740dd811a035c0158b25086e303430a8c4318360a6a03fc40b15622d3c03f40338c2a00cc5d2407f80fe0d4c06e407f8c2a035404681bb0186038c18a8da5065601fc3948733107602942f381fd1246294c40b874f027621844f3413b811a1d3c12f40e38c2a00f41ea80dd9c4a2c9201ec13b00fe247c4cb85e50bce19dc41e80dd13f227cc39480a517322e0c3c4871509121d4422940338c2a00f40198023081619ec4f789f913e62ac45a78b99170606ec066803f01aa030c046848904da12341ea83530276265c03f8eab01c6114c38a809b01ba1a4a03fc92100fe310a071c023081606ec01f80c307aa0d4c09d899701aa0234136845301c62a742b5874081c7034c01f80e306460e342768e72827724744b8807f83420cac2f3883a807b2d644f88aa2806700fc0b88033019a0354061808d154627cc5c180dd009900e601180390cf62e944fc89f30a8e26ec0bb817106ae053401980ed1d56242c06a81510b16165409d40398046181c307813f1746047c47888f517162d640bb817106ae16446d788cf153a05340a78c39007201fc01e414f8046051446281cd04e62bb41608751000608c209fc13f029b00fc027413f8c26183c30380231d5602842c5813f02e2245c5ac89bb13e219e42c6813a827f162c30985910b2a19e44f989bb027713c46c640fd829a0a6407e407b887a2f2202fc22100be0932013c39907cd000e3a98749027602c4001803f0043196400486890d0e008458a82950b3e206455d40218aea0024011806d0c6615842f785ed0bae2aec2a785490f9a3382001c13f0012184c1a3813f004210bc03d813f0012184c01180b1008219ec03a87510e9a27e44f9893b12ae26ec0348d5509e20b5c4ef800301de26d46a384d6804304fc004861302761d4c3a4867b004201ec0a784210602091424e87f3004d00864f989bb170627e44ab8547027e002401180b10e9a0e7c05b8c9509920084020414f80f629c42108301093904fe01f80b18276008c3a9846500a102b63a9866b08ca115440d80b10e92305c05380fd027e29c43e885631a820c8424e831115fa084c056413b80461d4c44c888d112618541be81f480a31d4c335874908aa305c09181e50016014408985f91d3a07ba091c1ed02460fbc1bc41398b1a13c2096c8ab13c902ee2b580bb0d261d343c4412193e626ec4fc8b9912ae151c1cc83e700ea05dc685824d065e0f3415d89da80330e6468580190ab21b4200cc07507320714685899f16b2254437c8175014613cc27880190ade12dc2ca8e3681b322843b48b150181035e1fc8826815f02bc1c6839115ba0cac19287390c3a0572057c32b064a0c8c1bf8023072e0e4c05780d715ba184439c8bc281af2e1c45584a315e6035c18340af80460e4c1cb832306fe02bc45580d919820bc425140d980460e4c1cb8add06fe008c1cb80af11560e4c01f830709460c8c5e5861d0e721d4c19e8da4815f187436f87390cf62adc6d2409b8d6e0364244848d086a0e4454e4045964222fc6a040058c7219e44f989bb170615640028045096a36ac38a874b013602bc096873513a626c42948030815f1d4c3a489f917321b9c057873d182204840278497197610bc174851282432e6406a8047088232ea057c0090a1e39fc2a6803f022d026e02286391b561d4c3a484b5000a156439c812d0a6d011600286070c7219e44f8888113f22e643b18709008a026c04f839d175a322456d80d90f7e1a4a04dc8070c72)) (q (ReplayFast.packedGroup 6 0x22d408b803d0e9239cc18e820708461b845508285150e2b2411b8340807b1e246d58a27144a18f45cc8b690912123435b867b086a0e44687401b81a602b2009c08d00321854009801b007a2c9406b848d005610dc1c780711886069c5d2403d9342009e5cf8b8307b6009c08f80e7019a06fa013c16d018601e2009caa3116e27bc4fc8b99164a12341c880130079006e00d808d002a0e1c17484730de21ddc71382e9009a0ba473980cf03fd006e046801900360904013401b8c2a2a8c5c989f913e61ccc5cc8b8301361c5400d4027804e10a4056c01501571bc408b87731ce60ba4026ccb7182203a2013c01501a6045c3788773004e39ca025c6f9173e2e0c480804d023d006e00d8692806b0e740e1848c802f1e2450f80171801009e174882c8033002400c804b004e18a401a40278032008c055808d009601c41f9801508260ffc5798899004e1d4c3c481b50186033451388fb0a8e0f6c0bb8ac30765009e01387b9157203ec088810b001a082410840ab8032012c1f98015077e22ac579849f08262e1c3148e9080970064046804b009e04640698055911a0054579404b811a0064011807100c5011644f802305f60f8c5e68b8707722bac315813c806b229474a402788c20bc424d4019811a009c20580190c520fcc02280ad073a095444588550f2e06d402540278816039400cc05500e2009c04680ab008a02d4371801900690116205840707e60054022405588060fdc013808d0156015405a86e3153a26d40a680830f1236ac50f8a2511022da43f3867b0b1e36ba05ac2551cae10dc4cf8b6b17922204303860f0fce163c3254055880e005408b830f00aa0ba411b83b7016a302c3ca40b587560edc1904045822e031402240ab804e0e141ce808d064a0dfc1fb86e300aa2a744da814d016a020e3a880a90d421a7c041867b0cf236bc2c7858d0fc22f7c274408393e627c44dd888109d200c42c987e080ab101c00a808d022e0c3c174808302a608dc6d680550d9a1bf2054c74d0ea21a4a039c67916561e42022c2e918c639ca013c40b01fa023400a8119004d00d60dc867a804f045c20386f105d20c3c3b980aa80371ca4306874b168d00664fc89f311f626ec08f890109e602a400b8ac2802b002401f8009008a009c1cd808d0032005403980350919005600c8015008a009c1cd808d003609541154035933e26844a88b9f1706093455582bd0f11006e0228027073606e42214019808a0234013803500360b840ae86a10031006e01a8073002a0114013839b015a006c2464035822e00d432d80bf002a18a404684af0a6631645978511094e138c6dd85510df21d2414e40bf802a00d4056c6291d4d00d60138073008a0e6c01a801b933e26844d189510df22e7c5b4824f049a13c455586790036163405486c4806b009c022808d073601cc3e780ad079a100c4b8899708a600d45138a1f144a255c4408b6903f6093a056c35b06be093436e87e6806b1e243e7807310ce1adc0ab401580120114013808d015a01cc1cd8c5b133e26844a88b9f1706093c1268aab0f1615ac05f8015006a02a412140ad8816011202dc9ff0e8d009e004803f00120234022805b0242009c05680e4824301d41cc840b1a16030c066899f134225445cf8b83049a2aac3c4856b02bd009e02d80450732023401382550391009e03a8399004e053c15f82bb11ad02c64f981211441016e004805b01622fbc022808d01fa1d4c21f8da9023306e422440fd830e11c407e40b180b62fbc02d80ad8232023402280ad01621e2c5138a1f018623ec37c890102c102c60468045023202c40618160816302340588789144e287c47d86f9120102c6046804502f601cc0b480b1086a05e20bdc073071a30144cf89a112a22e7c1268035155502c662180b101c505e603980451756122401b8a99133d05a621d8381044a3134244416180e605540b08789144e033465c4161886a10ec039886702ae2a0c6024157988637e40714155975603de07b80cd0afd02b604680ad029b06e45c940ad808a023408c80c30159046623980fc815b01cc056811908760e04112822e8233100c1fb8c430162038c05ac789144a06e45b840b180e61a8435184f3137e23ec4ab8aab006a092a056c0ad08760e0424582cf019a267c3a5874f1586254455286a3049d02b673686e280b700240468045015a016c01589a117060b4c3c4405b815a173432d87dd022e18c430f81571d16387402d40ad80e6023430a8aa3174a2e4c4fc89f30e6623ec5c189bb12021e2406180cd016901160228008810f291c4ee8a44808b00fc0048087011a013c05688a5008a119432e81190622128c6288d4106da048c5914045811a008c022839f010e01d43a98c8d0f12289c50f89570df222046dd801b0fd2340c19a856d1bfd02b6043808d009e008c058814e808b0024046814d010e227c0568311007e0112056c087113e1084056862904a62bac2e3803f170e33bc34187fb093d02b601f8023029a021c44f808d015a053e03a8dab0f1205ec50f8a2501d6039c37c8b6909e613c433d80170b1a233458b414d801202340a68087801200fc0118161073e023404380750006053c0bd8789191a245c52180c3002a03ac50f817702ea1fa446686f902d226bc3b54087801200fc043802302c20e7c046846102aa) (ReplayFast.packedGroup 6 0x355400240b596520012056ccad0009027608a80048137321400240958a3e0012048c6330009023e6328004811b14d400240898a460012043c5290009021630c8004810712a4002407981960012038c4ab000901be06d800480cf12b4002406381be001202ec6110009016e309800480ab1cd4002404d8e5e0012022c72b0009010e39e8004807f187400240358e720012014c62d0009007e0548a20803b00142928527180d006e2008034802f2a34002401581aa0012009c00509562b6c5ef84f2801f0e6c12a40098f7e1aa2002c013000a013400488a506c900260268009000a004c00b800f113200fc4f2400f801e011400e808d0a1e132a007c005009a0074004803f0cb6004c4f28023003601bc00a839f011a000c0218d2300aa180431886250b16136455a8d090a92027400f850f001e01e453d849304d60a3c1f581ed028600a402d822100ba023400a801b009a002400e800312da03cc107405d803600540468009009a008c1cf806f003a000c02d87330e52030c637405b849a365c1624055800a196c02d401d81220072021c01b0026001442c805515aa152200ec01b009a008c004800508c2045c60f805d0086007c00e8a6c80bb006c002801310b2234c02a404d8122004c002805d0b7a187c026405d800a196c0468009002a004c00d839b00ba18c430f86250c52136420581f718b6015c4cf8951049e07cc00e831300c6019c691807101a601e60028ccf003901c6287876f0a91019e002865b002630cc04a810d1b95018e00a808d000a017431488b11a21017600287dc80b71a14026c013000a013202ac005002a004c193404d97a616f2002c0170009003642e800c809710f4167403587221232006c7610f95001600d8005011a005400487490f1228945b48a270a8e004c022850d0a2214e401a8d690b8a19ec037839f001900d604680150f1228945b48a270a8e004c02b8095073e19ec006c1b702ed001600d8013006a1434026800d0b8a015400d8015002600d4286800d0b8a0e7c004806f000a023451f8087174636ac25a8c870fd203b438586bb0d3e1d6a006c035009a1444286850f000a012c00984b9097a12ec2b1800d0d3619943ea8551009216ba025c035009a14440028015011a006c004801318b213f4300809506fa00fc0b24035800a004c0254005803600d42868511009a002400980050b8a00fc02ac009002a023402a8c590c022cf41be81170aa10016004803f002a0234004801300aa316427e8601012a0e7c1be80050cf6045c63089f10aa204dc4408e351c0a28aa02ac013097212f471a86e90aa10136288850d0a1e004c26c84db09ba138c2b1869b001a31642c084f90981012e59b865f0cca158c25c85308037006c022c013001214cc29884b9097a00fc71a86e90a96136c26e81c6806b004c0048b370a6212e406e402b873a095200dc01313c5006609888dc802b006400a81c88033006400a801315be02243b7850f09722f9c59b40158012006c00c8601002a02343a9803f183a00d200dc009007e0064009801b0c62196c5038bd709421ba200dc03f002a10fc00c86010056006c1cc8bc88037004c00c80450276006c25c84bd0a5a38d4374800d1312136c0e340458026044c04284dd140e08f4047403d96a62fb451b8c43032e20240ea8149166100e62268c42806b004c096403395ae19ea015c0131595009e0da81768037004c38e4019802613aa00bc0d3001100560098dcd0276004e0488009011a00640098017002a009c3c4801b0ea608aa013c0170046009c00c8071002600545138a1f11f61be444083db1b7613c406180cd01a6233457989af11321dac3f087c11bb1006e3c4878b0ea6006a013c0170026086200cc017002a0064046401b91321144579401988c2013c0118071022e00645138a1f11f61be4480811f018603da00cc7890f161d242288730802f004c00c808d003600ac12080271116005c4df8a270f121e2c3a687510a2e36ec06986a100b5005e47d8b99002e38ba013c0271342035c72b848d1c5e0e4400b8a9d006500ae00d8019002a00ac01c8071073a00d4069848d02620ba44cf89a101862d6437c8b9f18c605d4278890102aa01342ca8a848073004c0158629011a196c08b822b1d2e152c08d84cf18e20a5a015c08d00360064015807102ba0e7401a8733091a04bc4cf89a10186012a015c013005611cc08b816f1c9218c474b402b811a006c00988b10ed218c4060401b8036006404d808d004e268406b8489091a00ac21b838f023a25dc00b8033988a289405d401787b603ca009c0d3011a004c01e8033002e008c038806300a9005e011807100c61d4c2248789002e06dc51380390a8e37d2019c08d007a004c011804501fa01c430a8aa300662e944f9812f01d6039c0e04045807a02340098015089218540698421008900f6009802300e20234031804e80270064046803d0026090402e806701d6039c0668ac3119a38bc4db899f1342268c37c8b8316d213c43c486790d7a163426b4067823e2e945d188f50c0e183c32586f902710176061805d00ce01e44668e2f136e26845c1878901061e2a009c03d0026006404dc0fd0482023201ec019003600f4038839d006a12340db8b72807b034c009801b007a00541748c63009b1dec08b80f8807b0054174808d0032))) (q (q (ReplayFast.packedGroup 6 0x9541c783830f12090450e8a1f07ee1b8c37c811d136a274451780850266020c2b980310d1a1e92061c093003203c40618acb07060e3c3a9844f0f1209045138a1f07ee24ec37c8c43005203bc0348bc081df03bc6be40f180320e74061c09304aa006600981290032228c13340879376245a00cc0930ea605f432080c30082004c043889f0842024c227802302fa190433c89f9127600a43a989ed16a621bc74089f3170627bc558805b02fe00640788197106103c61ac805b01fa0ca40dd8199032a01bc5618a510f02011440a402981e21a3a00cc093089e19043a9867913da2d4c43789f3170627e449d854713de2ac45b4805b0026051c00c81971d7207540dd80ef01e2052420f40199c06200c3c08055008a214442687970b8e00a42ed8815149a250418c82010031051e320844f028e05e20bfc013010e227c2108093089e05f43208753004619e44f68b5310de3a041e8817f064a0d6407e417f8126113c32087530cf227b45a9886f07a2200c74089f3170627e449d854713e2016c00981af028e1e0402a804510a221343cb85c70052176c40a8a4d06320f6419780831319021e0be864101261d4c33c89ed16a63a043df844f06aa27cc4dd808682fb018c00988a5012604a4210882b04c101ce5138a2517322da4039417b953a33120bcc173035a075206ec9f1110227cc4dd839d0272322462380088173065c40781d51a2606ea043c05b008e021c5ce40098f7e25dc00489b500e200c2043c0dd136a021c0184021885e0a4a00ec0fb0229004e0318013003a001c010839901722a8c4fc8b9912dd008600e802115b902e600e8021114e05a2010c0650ea6004c01a843f0171005600a8020808300540204047802a011a0b7c01513e905b600a8d7682d3005413f4007802a001a0b0c015048d020600a808082bf005463340d1802a03420adc01517c5024e00a809282af00546ea4155802a345a0a9c0151a3504ae00a812a829f0054172414d802a0f5a0a5c015167d041e00a810680fb005403e4141802a2ce209ec01505f904ee00a82ec825300541834097802a025a04cc0150131049e00a8b18824b00545ed408b802a022a08fc01505e5046e00a830a823300540924115802a04a2084c0150601041600a8acc8207005418240fb802a0c3207ac0150f5902be00a82f6814300540844077802a01da04dc015024d01ae00a8d5c80cb0054176812080c301ac0308ac2809b005404b8b3e803b00540098065087e102c01f801d04820c1409583d705ca015c1cd84871882027c4ce899f169e25440468cf30666013404d4065803a00f600a810505da04a201cc39d16dd00960ba824d0fce050c61e401d802a00941828d1b0026102c220839d090e26744cf8881169e00fc6238139180e0134702801d0af900ce00a82ed023d009600a8035002611040128d1b092a0bf2012c03f081600d41ce8487133e220462380a0802700540098301142d004e012805d0dbe00d4081806d0072008c012805d00261b7c01a80331b2627e42a3837510be019401e80751be1019600a8115021223dc22d80fa8073009436f8035002601740118d9313de2d3c41f80331012201c40289f1110227b45a989f317062da43208e01011a1e7463c80ad0e9e00e442f809b02920e2c18b8366804f15840484025802a0094456827f002a009418088ad15a61b24036812d0e061a5c3588bdd1a2e333a012c0150602285c01a803f0026008c012822900da1d4c227812d00ea1e2407a8a1d144e2d3c4ab883f107a056c404807900de2b0c4bb80af066a3232012c1190259004e00a802300260c0401286df06e201947098075154627e42a3839f004d019600a8013004a1b7c1eb40258026019408d4013802a046c1f9830100460094071813b002622b409583d718a22b4c364870317c2115c34b86b1193d004e00a802502760c0407183ff0822046c0118753006a04b403a87890362287c10f86f9178a24f4009413b802a0c044558d04802701d41cf801300d2081464641398716298209bc0791585009600a811b07e60c04012850910560aaa012c01502360ffc1f9830100461d4c09b802511561294415837f00da27646464137802a00d43a98023025a0e7c3c18a270082151c03a812f80f234c2096c015053d01b600a806c82430054390411f802a1762071c0151a3900f601f8d9313e626ec4fc854713da190403a80e310ba00f208dc01506021c8208cc0150e0a010208ac01506020424359890481c700d403a80bb01c60dd2089c015021233f2088c4370199043e04184f2821b32dc40c88910ede196443d8d8b018a2c540a5410b8cb21dec44140db808a015406d40fd978a261c1d040fb883a13b416a40f78c7202ca04fc09f0f8633444cf404983de01240f640c9818a2132039c073019103ce02d867a814b02dc05280e3008a1e1a01cc74f01c600e473e40ed821e0502075c03507b9012602481e481d30bbc3b681170ead039602183f517b20392073c78b00aa0d82072c2170f0d037e4d08b83002d037602a80451549036e199817681af10fc65940d5867e253a069c05b175d033e1c884030919033654e80cb8f121e2c02a80a8818b108c6d8407f8d1218842de400580fe0012057c0af000902de05b80048187068c002406980d20012060c1df000902fe64a80048177) (ReplayFast.packedGroup 6 0x5ca025c07f00d901261cd8b8e806700cc03180488067004c032839b009600ca036c0011a6900e6009843d007100ce0a9801300ca0e6c0198075191a1e241678a27143e10e42a38b990df2380c68580bb161501a619c80948067004c0328033002e101c07f4065800200ec07a8093002610f43c48a27173232ec0a9403b800200ec32e86890d0e038c2ba80910ac2175c0a7403b80c600ec024c0010209011e00082df10fa305c13d8d588077004c01d80350f02289c5cc8c5c807703c400981cb05ea00d40098781144e2e6450e8b4f000200d40b7840b007e0e7441e8487006f200c2178b108063026409240138026018c08440138002004c44c8063000227f41da8ace80570004232865d113206f43448b150b42167c0b840298002118c0578c50804f000409483b0804b000423280af02be045c62881f106760db411d40198002119432e8899004606f43448575012200042f885ef00922d12009c0011132004c00a806300021dbc44c86590d121a1c58a859d024e0424210815510c6116443b828f02cd004e00088990cb21a1c34480130aea008c03685d70b161674093801901f6331a00cc00100ea0e7c01a87890362287c1108223043e1be44408e1f1bca13c2009c0010aea008c02381290bae009c1d8400f82123412004c109113e27f421084a514e20fa40fc4001801e04b4000801900120e64009843f0916268c5b480f28027003c009802900560092014c00f002600a4061402b8002010c00c80730f1500a6000800900320e6402d867b19462f244f983f7080610ec5c18c430e2a0292000c063000100966478dec8003009400c8013001e11b4220889d001205a400383991bd601d41678255133e26843a4874b0e9e028409d8b5912a22e0c127824d016e08743498c571896251c1f2847706a208cc00081450c0a0812012c013001e22740184019801e004c0ad8019017e227c0804019804a003c00980290012008c0098421001e227c0848b210c82038403a8ac113de27e44f9805b1562151c49d89bb10ba37c403484f3010600ac1bf849d085e367401b88c703aa05ac0dd801900f202241e885e9118900ae004802300ea004c210800f113e04245908ac113e626ec279808300d227e42a3893b13de2ac402d864102ea05dc0a48145011e00ac0da8079011234c446280b90bd100ae0118447025d00a62108109113e129453c8cd714e10096009800f113e056c02080bf0061003e014802500b6002406b802b001e002401280290736016c33d89f91732123420380d0805700ac0128029001201d41cd801300b619ec64489ef13f227cc4f887c30f7e1f042a389bb1102380c0ba81b31bea02ec27887e9065a00ec07b402b80ca045c0158c8f013e025c04d409f804a016c0148009013e101c651409f804a00a4015806500b61d7c21780e880570194015804c80cb00940148441111e0022012c00900520e6c009800f00ca009406c807501ba10fc3e78c41013e267c099813116b22544440817500be028c62387e902a21a9c47040dd822e323c08a402580c600a400480dd1bb6267c440895116b20d8c0328013001e22840818ad30eca1ac448280c501a20e6c1e38075004903760078c8f002622845ee4065801e004c4508030801f003c0318064805700a401580d580ca02ce203804302b9003e004800f0051013e0d98df50f5100e61cd82ce8053018c014403194f216f43108cec8053004c08484210052228c01886df0792314415b8b868063004c01488a308420424011800910c6129406a8ad306d21b241e2870309ce0c740c44029802600a402d867b13e62e0c0188c9d009d00c60048023073e00a402d867b13e222043f387bf02721fa462389f3137627e42a389ef0026190402080751c0602ec6f8817503660cb40a280b28053002400984210212008c1cf88a510c612941b483c5064600a402780e30ea601d46468789143e1be444084f300d202ec3f48083054100a608480130842229425280230012218c1b483c5063a11f40904019932a1052004c02915ba00a407e805b0026046c00c88d5012610fc0048b731915002601480d101fa004c014811b003223541ce805b012610fc07880090c7a18e433d82d913f227c41fb84030a8e220464487c30dc605ec4868030801300a407e80130236006446a805b012610fc01c867507ee100c004875501ba2b92004c0fd002600a408d801911aa016c33a89f1110227b45a989f3137627e45cc8547012610fc01c840307ee0e7443788710f861f043718a9d121a0ddc0998cc5101a002457240fd8052004c07e403182660dda014c029006204b603180068063004c00c802908da024c3a980c100520064009803100260064014846d012610fc02d809d0cf62f241fb89f3023a2e0c0654031913e2bca014c01901261d4c0148023087e00c402187870866289a018c13d029d00a6049802b02590066014803102360064049801304ce22846e48ac081fb2284078c11b04cd00a6018802901a100263f38487188e1f0c1fb8403001100a600980310052030e44d8168805300640788641018619e44fc8b991276151c049844f073a121c0148e0301de06bc1fb84031b3503c60098031084d030e0188ae4810b1b043f0403181261d4c00c823f006204f40a9403181e2006404987530026030c32286431596)) (q (ReplayFast.packedGroup 6 0xc01380210ab62a740cb81bb00de00d2003c03b000e00fc020800f003600e2002c0630009002600580088097033c004401b81ca0022003c01b00110006000875a800b0014003404980022f42023c0010269010e00280d08083395c004403f98d2002201dcddb001100e600080f4806f00144e44035800a2b8a019c3f70011000e31f8002806310c4004402d800a01da015c391001100a61c28008804f18ec001402587360022011c05b000500862058008803f1224004401d890e002200cc48b0011004e21e8008801f1024004400d8cf6000a004c023000b00140068107003a000c05f800d0012010403a80010006003c004839f000a19ac0068465020e07c40a1805b1701003e0018001001a056c0028893001e19ac012846500a20302006c00d0816101c00980158002222408240138006000402d80130cf627cc5c189f91732003420183f7080e0014335801508e61dec02181648027000c00080050cd6016c004800d07e6102c2038887014e00dc33d80b119490036001805b19460026000800500121194094866b020e003444b88cb0df6128c19d823a801b000c00480eb004d00260048013001a000c000805b080e102c1fb84030cf627e44f98b9917060bfc00ace570199004e00984070019004e000811f000a045c239803b001a0fcc3bd8c5704722a5434d400d800600241ce80d28013000c0048add00b6004c1fb8403000619ec4f98b83001a04445e440138006002456e805b013a19ec21889f913e62e645c1848d001b04740654009800a018c055400580c6000400180050012031c0824009802a0104001800500ea00241cf801300b600fc33d89f913e627c42a389bb110237c427880bb0fce1fa43608073001900260008013110e05a40098009002b000c002839900b601ec33d813b016205b2006c001073e0032009c0030032001400989a50005004e00080130041001600a80270002044c00a80f5000610f402d809d0cf601ec1fb89f3000a047400f401580060054089801900060174205843d16ed006600986de802b2b74009c0eb0007018c0008003112a004c3a4810315a5000e031800300520064011804d0816006400a8003004605341cd8029006a01e43c54019800600a40318018805300040144019806a000c00380130032054c09e8023073610f43c58a27143e255c5cc8881090a0fe42028adb0e9a02a469289470023093412480110409006603180188053222c6a64019800604ec0a9400b819e056424540038006002c00c802a801700040018013001600541ce874902ae041c68a865d0166133c083814d0052136426e8119010202f40b1402980ea13c44df86f90a8e255c50f80db0f15005600080130e92055c1688aa70bda16fa005c00301aa000432e8473022e07c40f780130e9222445188c170bfa0fbc0f2800b0355000e000803300261d2400a80311132000c0148463015e128c19d83c5063e0dac1b78d1f005a21f4391828d008e1082018c01500660e7c01c8ddb133e254402f89a1170600c407340398002004c01980150cb20e7c3a48127007210bc02180df15c1010e050854f027603b4029803b18ae025436d81610ac213940404039802600cc00a80a1073e37ac4cf8b5912a2037c09d804b00720fcc1fb8403049e09340f986bf027e216c02480428097000400987490142049c267839f027600e4126821d189609f402580438102058201cc057013500c60378136802b000400987490062226400a403180c6000432c8031007204f40b64039800200cc21e8cbb13422e0c4cf888116b2266c5f680130e9a1d441ce874901ce02d43c587e90fce222c02a87bd13a6269c60b8abb146628a440e804f08ea01841a880ef0b1e1f2a018c0330166000432c80130e9202842a78127099e00e40188043085e012c1f9840b027e222c10186cd00d1012e000839d090e267c37c888109d21f9c03886bb0eb601140ae4043823e03b40458124806700cc021403f8366021c0874033800222440098749002a196401a878b0002102c01f8035143a289c5a78b99107a306459240138066004c0318037800200860818b34802700040198891002617342cc40138042004c01b8033008700044488100806f00d42058058804300cc56e8001006e19740198891002611b4083814d15de00840f7403b80021dc415c403780662b74009803b047e00da01dc033006e004c21e803b0002043201dc25f002500de0008033006e00ec00980430f0e289c5cc8c8b085e042a01dc001112200e401d83ad15520314234827b103a0fc46a2813f0be206a201dc0010072047c035808b04d232dc5f5881904ca032201bc0010066004c01a8891081600fc3c38a1d144e2d3c5cc883d006e122201cc0010412082c1038d290eee03e2019c0330096000400980390cba01b44458064807300cc025803b007200cc01d80130f12289c5cc839b15c204ea03cca271732121421780010296050403e82e680db004c01d80330816316c4d08b83015a012e0318102807700cc031813c80670004019888b112a00d4009840b02ba054a019c001007600cc32e804b00da036406e8063000203d40958ad317c207a43ae86b1199d01ce1e787a880db000401d801300661974032cd4d00021e2450f8881144e2e642a3839d0fce0b3c24687bd085e2d140918143036a) (q (ReplayFast.packedGroup 3 0x2e645c1804b008203340188033003d00060028003000e00344f98b83002e27cc5c189f9022602dc3c58789008a000435f80251732255c025800912860042003c0630085000e0028013001a27e44f98b991706000c020801f003200ac01980cc8007001400689f9173200ec4f98b83000e26ec49d89ef169e2ac44f6801315ca0054010808d003a00a401587630e12000c077800f12ee2a744728a530d26006c0058bb90091002e01081990015006e26887c509d213c44c98067005e00b2007c021032e002e0dd806f006d000e002802113de2d3c04689f1110227cc4dd8ab1004e000c023800b01061e6c04284e88017) (ReplayFast.packedGroup 0 0x1180010006018c01e4003800e001400689f913e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700171 : (runProg 6 (evenMask 217) (s700171,get4 s700171 0) p700171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  intro h6 h14 h16 h24 h39 h40 h44 h64 h80 h104 h116 h118
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u78 := (R u14 Z671 14)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3101,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z906 u17 17),Z3771,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1511,Z2329⟩,⟨⟨Z174,Z3261,Z174,Z174⟩,⟨Z1076,Z3911,Z1076,Z1076⟩,Z1607,Z2473⟩,⟨⟨Z332,Z3415,Z332,Z332⟩,Z1241,Z1879,(R u116 Z2677 116)⟩,⟨⟨Z601,Z3575,Z601,Z601⟩,Z1399,(R u105 Z2150 105),(R (R (R Z2861 u40 40) u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3141,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z942,Z3829,Z942,Z942⟩,Z1541,Z2358⟩,⟨⟨Z191,Z3304,Z191,Z191⟩,(R Z1117 u24 24),(R Z1656 u80 80),(R u49 Z2528 49)⟩,⟨⟨Z385,Z3446,Z385,Z385⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1924,(R u113 Z2724 113)⟩,⟨⟨(R Z644 u9 9),Z3617,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1416,(R u105 Z2200 105),Z2962⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3188,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z988 u81 81),Z3861,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1563,Z2392⟩,⟨⟨(R Z244 u70 70),Z3321,(R Z244 u70 70),(R Z244 u70 70)⟩,(R Z1169 u24 24),Z1754,(R u49 Z2589 49)⟩,⟨⟨(R (R Z510 u73 73) u78 78),Z3491,(R (R Z510 u73 73) u78 78),(R (R Z510 u73 73) u78 78)⟩,(R u89 Z1318 89),(R u103 Z2019 103),Z2752⟩,⟨⟨Z736,Z3665,Z736,Z736⟩,Z1439,Z2262,Z3005⟩⟩,⟨⟨⟨Z150,Z3227,Z150,Z150⟩,⟨(R u116 Z1030 116),Z3880,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1587,(R u103 Z2423 103)⟩,⟨⟨(R u6 Z270 6),Z3351,(R u6 Z270 6),(R u6 Z270 6)⟩,Z1197,(R u103 Z1809 103),(R u116 Z2661 116)⟩,⟨⟨Z557,Z3534,Z557,Z557⟩,(R u25 Z1355 25),(R u105 Z2106 105),Z2817⟩,⟨⟨Z765,Z3733,Z765,Z765⟩,(R u89 Z1479 89),(R u41 Z2287 41),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3109,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,Z3787,Z921,Z921⟩,Z1515,Z2337⟩,⟨⟨Z178,Z3292,Z178,Z178⟩,(R Z1089 u81 81),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z2486 u80 80) u104 104)⟩,⟨⟨(R u103 Z336 103),Z3424,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1245,(R Z1896 u33 33),Z2681⟩,⟨⟨(R Z613 u80 80),Z3582,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1403,Z2169,(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z3156 u121 121),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z946,Z3842,Z946,Z946⟩,(R Z1550 u78 78),Z2369⟩,⟨⟨(R u6 (R u1 Z195 1) 6),Z3308,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,(R (R Z1144 u70 70) u118 118),Z1723,(R u49 Z2532 49)⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),Z3454,(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,(R u25 Z1291 25),(R u6 Z1943 6),Z2736⟩,⟨⟨(R (R Z666 u73 73) u78 78),Z3632,(R (R Z666 u73 73) u78 78),(R (R Z666 u73 73) u78 78)⟩,Z1427,(R u105 Z2210 105),(R Z2971 u57 57)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3203,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z3866,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1570,(R Z2404 u39 39)⟩,⟨⟨(R u14 (R u6 Z255 6) 14),Z3325,(R u14 (R u6 Z255 6) 14),(R u14 (R u6 Z255 6) 14)⟩,(R Z1173 u24 24),Z1758,(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨Z519,Z3498,Z519,Z519⟩,(R u89 Z1322 89),(R (R u103 Z2024 103) u104 104),Z2787⟩,⟨⟨Z741,Z3697,Z741,Z741⟩,Z1446,Z2266,(R Z3023 u57 57)⟩⟩,⟨⟨⟨Z155,(R Z3232 u64 64),Z155,Z155⟩,⟨Z1036,Z3885,Z1036,Z1036⟩,Z1594,Z2427⟩,⟨⟨Z305,Z3378,Z305,Z305⟩,Z1228,(R (R (R Z1839 u40 40) u44 44) u52 52),(R u116 Z2665 116)⟩,⟨⟨Z567,Z3540,Z567,Z567⟩,(R u89 Z1368 89),(R u41 Z2123 41),(R u103 Z2821 103)⟩,⟨⟨(R Z771 u80 80),Z3756,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u89 Z1486 89),Z2300,(R (R (R Z3078 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3125,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z3814,Z926,Z926⟩,(R u14 Z1519 14),Z2343⟩,⟨⟨Z182,Z3296,Z182,Z182⟩,Z1095,Z1636,(R u49 Z2495 49)⟩,⟨⟨Z343,Z3432,Z343,Z343⟩,Z1250,(R u103 Z1901 103),(R u49 Z2692 49)⟩,⟨⟨(R Z617 u80 80),Z3594,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1407,(R u41 Z2183 41),Z2875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3165,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z960 u17 17),Z3850,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1555,(R Z2379 u78 78)⟩,⟨⟨(R u1 Z206 1),Z3312,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1148,Z1727,(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨(R u14 Z471 14),Z3460,(R u14 Z471 14),(R u14 Z471 14)⟩,(R u25 Z1295 25),(R (R (R Z1973 u70 70) u104 104) u118 118),Z2743⟩,⟨⟨(R u14 (R u6 Z679 6) 14),Z3644,(R u14 (R u6 Z679 6) 14),(R u14 (R u6 Z679 6) 14)⟩,Z1431,Z2254,Z2988⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3208 u118 118),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1017,Z3871,Z1017,Z1017⟩,Z1575,Z2412⟩,⟨⟨(R u6 Z260 6),Z3331,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1185,Z1773,(R u113 Z2612 113)⟩,⟨⟨(R Z538 u9 9),Z3510,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1341,(R (R u103 Z2028 103) u104 104),Z2794⟩,⟨⟨(R Z745 u16 16),Z3704,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u25 Z1454 25),Z2270,Z3032⟩⟩,⟨⟨⟨Z159,(R Z3236 u64 64),Z159,Z159⟩,⟨Z1046,Z3898,Z1046,Z1046⟩,Z1598,(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨Z317,Z3392,Z317,Z317⟩,Z1232,(R (R (R Z1843 u40 40) u44 44) u52 52),(R u116 Z2669 116)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3555,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u89 Z1378 89),(R u41 Z2127 41),Z2828⟩,⟨⟨(R Z775 u80 80),Z3760,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1497,(R u105 Z2309 105),(R u116 Z3086 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3133,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z932 u81 81),Z3823,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1530,(R u14 Z2347 14)⟩,⟨⟨Z186,Z3300,Z186,Z186⟩,(R u6 Z1112 6),Z1650,(R u113 Z2511 113)⟩,⟨⟨Z347,Z3437,Z347,Z347⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u103 Z1911 103),Z2705⟩,⟨⟨(R u14 Z622 14),Z3613,(R u14 Z622 14),(R u14 Z622 14)⟩,Z1411,(R Z2195 u44 44),Z2957⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3180 u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z969,Z3856,Z969,Z969⟩,Z1559,Z2385⟩,⟨⟨(R u65 Z233 65),Z3317,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1164,Z1749,Z2575⟩,⟨⟨Z500,Z3465,Z500,Z500⟩,Z1314,(R u103 Z2015 103),Z2748⟩,⟨⟨(R u14 (R u6 Z691 6) 14),Z3654,(R u14 (R u6 Z691 6) 14),(R u14 (R u6 Z691 6) 14)⟩,Z1435,Z2258,(R Z2996 u121 121)⟩⟩,⟨⟨⟨Z146,Z3222,Z146,Z146⟩,⟨(R u116 Z1024 116),Z3875,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1583,(R u103 Z2416 103)⟩,⟨⟨(R u14 (R u6 Z264 6) 14),Z3339,(R u14 (R u6 Z264 6) 14),(R u14 (R u6 Z264 6) 14)⟩,Z1189,(R u103 Z1796 103),(R u113 Z2616 113)⟩,⟨⟨Z546,Z3521,Z546,Z546⟩,(R u25 Z1345 25),(R u41 Z2090 41),(R Z2808 u39 39)⟩,⟨⟨(R Z749 u16 16),Z3713,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u25 Z1466 25),Z2275,(R Z3047 u121 121)⟩⟩,⟨⟨⟨Z163,Z3253,Z163,Z163⟩,⟨(R Z1067 u17 17),Z3904,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1603,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z328,Z3397,Z328,Z328⟩,Z1237,(R u116 Z1854 116),(R u116 Z2673 116)⟩,⟨⟨Z594,Z3561,Z594,Z594⟩,(R u89 Z1382 89),(R u105 Z2146 105),(R u103 Z2832 103)⟩,⟨⟨Z896,Z3764,Z896,Z896⟩,Z1504,(R u105 Z2319 105),(R u116 Z3093 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3105,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z907 u17 17),Z3773,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u14 Z1512 14),Z2331⟩,⟨⟨Z175,Z3262,Z175,Z175⟩,⟨Z1077,Z3914,Z1077,Z1077⟩,(R (R Z1627 u16 16) u24 24),(R Z2482 u104 104)⟩,⟨⟨(R u103 Z333 103),Z3417,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1242,Z1880,(R u116 Z2678 116)⟩,⟨⟨Z607,Z3577,Z607,Z607⟩,Z1400,(R u105 Z2151 105),(R (R (R Z2862 u24 24) u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3145,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z3830,Z943,Z943⟩,Z1544,Z2363⟩,⟨⟨Z192,Z3305,Z192,Z192⟩,Z1122,(R Z1657 u80 80),(R u49 Z2529 49)⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3449,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,Z1288,(R u6 Z1931 6),(R u113 Z2725 113)⟩,⟨⟨Z658,Z3618,Z658,Z658⟩,Z1418,(R u105 Z2207 105),Z2963⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3190,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z3862,Z989,Z989⟩,Z1567,Z2398⟩,⟨⟨(R u14 (R u6 Z249 6) 14),Z3322,(R u14 (R u6 Z249 6) 14),(R u14 (R u6 Z249 6) 14)⟩,(R Z1170 u24 24),Z1755,(R u49 Z2590 49)⟩,⟨⟨Z512,Z3493,Z512,Z512⟩,(R u89 Z1319 89),(R u103 Z2021 103),Z2754⟩,⟨⟨Z737,Z3668,Z737,Z737⟩,Z1440,Z2263,Z3006⟩⟩,⟨⟨⟨Z151,Z3228,Z151,Z151⟩,⟨(R u116 Z1031 116),Z3881,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1588,Z2424⟩,⟨⟨Z300,Z3352,Z300,Z300⟩,Z1198,(R u103 Z1810 103),(R u116 Z2662 116)⟩,⟨⟨(R Z562 u73 73),Z3536,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u25 Z1356 25),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),Z2818⟩,⟨⟨Z767,Z3735,Z767,Z767⟩,(R u89 Z1480 89),(R u41 Z2288 41),(R (R Z3074 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3113,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,Z3803,Z922,Z922⟩,(R u14 Z1516 14),(R u14 Z2339 14)⟩,⟨⟨Z179,Z3293,Z179,Z179⟩,(R Z1090 u81 81),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z2487 u80 80) u104 104)⟩,⟨⟨Z340,Z3427,Z340,Z340⟩,Z1246,(R (R Z1897 u33 33) u39 39),(R u49 Z2682 49)⟩,⟨⟨(R Z614 u80 80),Z3585,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1404,Z2170,(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64)⟩⟩,⟨⟨⟨Z88,(R Z3157 u121 121),Z88,Z88⟩,⟨Z953,Z3843,Z953,Z953⟩,(R Z1551 u78 78),Z2372⟩,⟨⟨(R u6 (R u1 Z199 1) 6),Z3309,(R u6 (R u1 Z199 1) 6),(R u6 (R u1 Z199 1) 6)⟩,(R (R Z1145 u70 70) u118 118),Z1724,(R Z2548 u52 52)⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),Z3455,(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,(R u25 Z1292 25),(R Z1945 u40 40),Z2737⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z3637,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,Z1428,(R u105 Z2211 105),Z2983⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3205 u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1012 u24 24) u52 52),Z3868,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1571,(R Z2408 u39 39)⟩,⟨⟨(R u14 (R u6 Z256 6) 14),Z3326,(R u14 (R u6 Z256 6) 14),(R u14 (R u6 Z256 6) 14)⟩,Z1176,(R Z1759 u97 97),(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨Z529,Z3500,Z529,Z529⟩,(R u89 Z1323 89),(R (R u103 Z2025 103) u104 104),Z2789⟩,⟨⟨Z742,Z3699,Z742,Z742⟩,Z1447,Z2267,(R Z3025 u57 57)⟩⟩,⟨⟨⟨Z156,(R Z3233 u64 64),Z156,Z156⟩,⟨Z1042,Z3886,Z1042,Z1042⟩,Z1595,(R u103 Z2428 103)⟩,⟨⟨Z306,Z3384,Z306,Z306⟩,Z1229,(R (R Z1840 u40 40) u44 44),(R u116 Z2666 116)⟩,⟨⟨Z568,Z3542,Z568,Z568⟩,(R u89 Z1369 89),(R u41 Z2124 41),Z2822⟩,⟨⟨(R Z772 u80 80),Z3757,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u89 Z1490 89),(R u105 Z2303 105),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3128 u57 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z927,Z3818,Z927,Z927⟩,(R u14 Z1520 14),(R u14 Z2344 14)⟩,⟨⟨Z183,Z3297,Z183,Z183⟩,(R u6 Z1101 6),Z1641,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R u103 Z344 103),Z3433,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1252,Z1905,(R u49 Z2694 49)⟩,⟨⟨Z618,Z3595,Z618,Z618⟩,Z1408,(R u41 Z2184 41),(R u116 Z2884 116)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3167,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z962 u17 17),Z3852,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1556,(R Z2380 u78 78)⟩,⟨⟨(R u1 Z207 1),Z3313,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1159,Z1731,(R u113 Z2556 113)⟩,⟨⟨(R u14 Z472 14),Z3462,(R u14 Z472 14),(R u14 Z472 14)⟩,(R u25 Z1296 25),(R (R (R Z1974 u70 70) u104 104) u118 118),Z2745⟩,⟨⟨(R u14 (R u6 Z680 6) 14),Z3647,(R u14 (R u6 Z680 6) 14),(R u14 (R u6 Z680 6) 14)⟩,Z1432,Z2255,Z2989⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3209 u118 118),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z3872,Z1018,Z1018⟩,Z1579,(R u103 Z2413 103)⟩,⟨⟨(R u14 (R u6 Z261 6) 14),Z3333,(R u14 (R u6 Z261 6) 14),(R u14 (R u6 Z261 6) 14)⟩,Z1186,Z1774,(R u113 Z2613 113)⟩,⟨⟨Z543,Z3512,Z543,Z543⟩,(R u25 Z1342 25),(R u103 Z2029 103),Z2796⟩,⟨⟨(R Z746 u16 16),Z3706,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u25 Z1458 25),Z2271,Z3035⟩⟩,⟨⟨⟨Z160,Z3240,Z160,Z160⟩,⟨Z1056,Z3901,Z1056,Z1056⟩,Z1599,(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨(R Z322 u39 39),Z3393,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1233,(R (R (R Z1844 u40 40) u44 44) u52 52),(R u116 Z2670 116)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3557,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u89 Z1379 89),(R Z2143 u44 44),(R u103 Z2829 103)⟩,⟨⟨Z883,Z3761,Z883,Z883⟩,Z1500,(R u105 Z2313 105),Z3088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3134,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z933 u81 81),Z3826,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1535,(R u14 Z2348 14)⟩,⟨⟨Z187,Z3301,Z187,Z187⟩,Z1113,(R Z1653 u80 80),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z353,Z3439,Z353,Z353⟩,(R u89 Z1272 89),(R u103 Z1912 103),(R u113 Z2718 113)⟩,⟨⟨(R u14 Z626 14),Z3614,(R u14 Z626 14),(R u14 Z626 14)⟩,Z1412,(R u105 Z2197 105),Z2958⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3181 u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z979,Z3857,Z979,Z979⟩,Z1560,Z2386⟩,⟨⟨(R u65 Z237 65),Z3318,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1166,Z1750,(R u49 Z2586 49)⟩,⟨⟨Z501,Z3467,Z501,Z501⟩,(R u89 Z1315 89),(R u103 Z2016 103),Z2749⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z3656,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,Z1436,Z2259,(R Z2997 u121 121)⟩⟩,⟨⟨⟨Z147,Z3223,Z147,Z147⟩,⟨(R u116 Z1025 116),Z3877,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1584,(R u103 Z2417 103)⟩,⟨⟨(R u14 (R u6 Z265 6) 14),Z3341,(R u14 (R u6 Z265 6) 14),(R u14 (R u6 Z265 6) 14)⟩,Z1192,(R u103 Z1797 103),(R u113 Z2617 113)⟩,⟨⟨Z547,Z3522,Z547,Z547⟩,(R u25 Z1352 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R Z2813 u39 39)⟩,⟨⟨Z761,Z3715,Z761,Z761⟩,Z1471,Z2276,(R Z3049 u121 121)⟩⟩,⟨⟨⟨Z165,Z3258,Z165,Z165⟩,⟨Z1070,Z3907,Z1070,Z1070⟩,Z1604,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z329,Z3399,Z329,Z329⟩,Z1238,(R u116 Z1860 116),(R u116 Z2674 116)⟩,⟨⟨Z595,Z3564,Z595,Z595⟩,(R u89 Z1383 89),(R u105 Z2147 105),(R u103 Z2833 103)⟩,⟨⟨Z897,Z3765,Z897,Z897⟩,(R u14 Z1508 14),(R u105 Z2320 105),Z3094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3107,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z908 u17 17),Z3774,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1513,Z2332⟩,⟨⟨Z176,Z3263,Z176,Z176⟩,⟨Z1078,Z3915,Z1078,Z1078⟩,(R (R Z1628 u24 24) u64 64),(R (R Z2483 u80 80) u104 104)⟩,⟨⟨Z334,Z3418,Z334,Z334⟩,Z1243,Z1891,(R u116 Z2679 116)⟩,⟨⟨Z611,Z3578,Z611,Z611⟩,Z1401,(R u105 Z2152 105),(R (R (R Z2863 u24 24) u40 40) u52 52)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3147,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z944,Z3831,Z944,Z944⟩,(R Z1547 u78 78),Z2366⟩,⟨⟨Z193,Z3306,Z193,Z193⟩,Z1126,(R Z1658 u80 80),(R u49 Z2530 49)⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),Z3451,(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,(R u25 Z1289 25),(R u6 Z1933 6),(R u113 Z2726 113)⟩,⟨⟨Z659,Z3619,Z659,Z659⟩,Z1425,(R u105 Z2208 105),(R Z2968 u57 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3191,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z997,Z3863,Z997,Z997⟩,Z1568,Z2401⟩,⟨⟨(R u6 Z250 6),Z3323,(R u6 Z250 6),(R u6 Z250 6)⟩,(R Z1171 u24 24),Z1756,(R u49 Z2591 49)⟩,⟨⟨Z517,Z3495,Z517,Z517⟩,(R u89 Z1320 89),(R u103 Z2022 103),Z2757⟩,⟨⟨Z739,Z3670,Z739,Z739⟩,Z1444,Z2264,Z3007⟩⟩,⟨⟨⟨Z153,Z3230,Z153,Z153⟩,⟨(R u116 Z1034 116),Z3882,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1589,(R u103 Z2425 103)⟩,⟨⟨Z302,Z3357,Z302,Z302⟩,Z1199,(R Z1815 u97 97),(R u116 Z2663 116)⟩,⟨⟨(R Z564 u73 73),Z3538,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1357 25),Z2117,(R u103 Z2819 103)⟩,⟨⟨Z768,Z3753,Z768,Z768⟩,(R u89 Z1484 89),(R u41 Z2289 41),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3119,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z923,Z3810,Z923,Z923⟩,(R u14 Z1517 14),Z2341⟩,⟨⟨Z180,Z3294,Z180,Z180⟩,(R Z1093 u81 81),(R (R (R Z1632 u16 16) u24 24) u64 64),(R u49 Z2490 49)⟩,⟨⟨(R u103 Z341 103),Z3428,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1247,(R u103 Z1899 103),(R u49 Z2686 49)⟩,⟨⟨Z615,Z3589,Z615,Z615⟩,Z1405,(R u41 Z2181 41),(R u116 Z2871 116)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3158,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z955,Z3848,Z955,Z955⟩,(R Z1552 u78 78),(R Z2377 u78 78)⟩,⟨⟨(R u6 (R u1 Z200 1) 6),Z3310,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,(R (R Z1146 u70 70) u118 118),Z1725,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z459,Z3456,Z459,Z459⟩,(R u25 Z1293 25),Z1955,Z2738⟩,⟨⟨(R u14 (R u6 Z676 6) 14),Z3639,(R u14 (R u6 Z676 6) 14),(R u14 (R u6 Z676 6) 14)⟩,Z1429,(R u105 Z2212 105),Z2984⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3206 u118 118),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z3869,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1572,(R u103 Z2410 103)⟩,⟨⟨(R u14 (R u6 Z258 6) 14),Z3327,(R u14 (R u6 Z258 6) 14),(R u14 (R u6 Z258 6) 14)⟩,Z1177,(R Z1762 u97 97),(R u116 (R u113 Z2604 113) 116)⟩,⟨⟨Z530,Z3505,Z530,Z530⟩,(R u89 Z1324 89),(R (R u103 Z2026 103) u104 104),Z2791⟩,⟨⟨Z743,Z3701,Z743,Z743⟩,(R u25 Z1448 25),Z2268,Z3030⟩⟩,⟨⟨⟨Z157,(R Z3234 u64 64),Z157,Z157⟩,⟨Z1044,Z3893,Z1044,Z1044⟩,Z1596,Z2431⟩,⟨⟨Z308,Z3385,Z308,Z308⟩,Z1230,(R (R Z1841 u40 40) u52 52),(R u116 Z2667 116)⟩,⟨⟨Z579,Z3543,Z579,Z579⟩,(R u89 Z1370 89),(R u41 Z2125 41),(R u103 Z2823 103)⟩,⟨⟨(R Z773 u80 80),Z3758,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u89 Z1491 89),(R u105 Z2307 105),Z3082⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3130 u57 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3821,Z928,Z928⟩,Z1522,(R u14 Z2345 14)⟩,⟨⟨Z184,Z3298,Z184,Z184⟩,Z1102,Z1645,(R u113 Z2506 113)⟩,⟨⟨(R u103 Z345 103),Z3434,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u25 Z1257 25),Z1906,(R u49 Z2699 49)⟩,⟨⟨(R u14 Z620 14),Z3601,(R u14 Z620 14),(R u14 Z620 14)⟩,Z1409,(R u41 Z2185 41),(R (R Z2890 u104 104) u118 118)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3175,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z967,Z3854,Z967,Z967⟩,Z1557,(R Z2381 u78 78)⟩,⟨⟨(R u65 Z231 65),Z3315,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1160,(R Z1735 u33 33),(R u113 Z2557 113)⟩,⟨⟨(R Z483 u9 9),Z3463,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u25 Z1297 25),(R (R (R Z1976 u70 70) u104 104) u118 118),Z2746⟩,⟨⟨(R u14 (R u6 Z688 6) 14),Z3649,(R u14 (R u6 Z688 6) 14),(R u14 (R u6 Z688 6) 14)⟩,Z1433,Z2256,Z2991⟩⟩,⟨⟨⟨Z139,(R Z3210 u118 118),Z139,Z139⟩,⟨(R u116 Z1019 116),Z3873,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1581,Z2414⟩,⟨⟨(R u14 (R u6 Z262 6) 14),Z3335,(R u14 (R u6 Z262 6) 14),(R u14 (R u6 Z262 6) 14)⟩,Z1187,Z1775,(R u113 Z2614 113)⟩,⟨⟨Z544,Z3514,Z544,Z544⟩,(R u25 Z1343 25),(R u41 Z2085 41),Z2802⟩,⟨⟨(R Z747 u16 16),Z3708,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u25 Z1459 25),Z2272,Z3042⟩⟩,⟨⟨⟨Z161,Z3250,Z161,Z161⟩,⟨Z1057,Z3902,Z1057,Z1057⟩,Z1600,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨(R Z323 u39 39),Z3394,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1234,(R u116 Z1847 116),(R u116 Z2671 116)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3559,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u89 Z1380 89),(R u105 Z2144 105),(R u103 Z2830 103)⟩,⟨⟨Z894,Z3762,Z894,Z894⟩,Z1502,(R u105 Z2314 105),Z3090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3135,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,Z3827,Z936,Z936⟩,Z1537,(R u14 Z2349 14)⟩,⟨⟨Z188,Z3302,Z188,Z188⟩,(R u6 Z1114 6),Z1654,Z2522⟩,⟨⟨(R u6 Z354 6),Z3443,(R u6 Z354 6),(R u6 Z354 6)⟩,(R u89 Z1273 89),(R u103 Z1913 103),(R u113 Z2719 113)⟩,⟨⟨Z634,Z3615,Z634,Z634⟩,Z1413,(R u105 Z2198 105),Z2959⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3182 u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z981,Z3859,Z981,Z981⟩,Z1561,Z2388⟩,⟨⟨(R u65 Z238 65),Z3319,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1167,Z1751,(R u49 Z2587 49)⟩,⟨⟨(R (R Z507 u73 73) u78 78),Z3488,(R (R Z507 u73 73) u78 78),(R (R Z507 u73 73) u78 78)⟩,(R u89 Z1316 89),(R u103 Z2017 103),Z2750⟩,⟨⟨Z724,Z3658,Z724,Z724⟩,Z1437,Z2260,Z2999⟩⟩,⟨⟨⟨Z148,Z3224,Z148,Z148⟩,⟨Z1027,Z3878,Z1027,Z1027⟩,Z1585,Z2418⟩,⟨⟨(R u6 Z266 6),Z3345,(R u6 Z266 6),(R u6 Z266 6)⟩,Z1195,(R u103 Z1798 103),(R u116 Z2659 116)⟩,⟨⟨Z548,Z3524,Z548,Z548⟩,(R u25 Z1353 25),(R u105 Z2101 105),Z2815⟩,⟨⟨Z762,Z3716,Z762,Z762⟩,(R u89 Z1474 89),(R u41 Z2277 41),Z3052⟩⟩,⟨⟨⟨Z172,Z3259,Z172,Z172⟩,⟨Z1071,Z3908,Z1071,Z1071⟩,Z1605,Z2464⟩,⟨⟨(R u103 Z330 103),Z3412,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1239,(R Z1866 u104 104),(R u116 Z2675 116)⟩,⟨⟨Z599,Z3569,Z599,Z599⟩,Z1392,(R u105 Z2148 105),Z2835⟩,⟨⟨Z898,Z3767,Z898,Z898⟩,Z1509,(R u105 Z2321 105),(R u116 Z3095 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3108,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,Z3776,Z920,Z920⟩,(R u14 Z1514 14),(R u14 Z2333 14)⟩,⟨⟨Z177,Z3291,Z177,Z177⟩,⟨Z1082,Z3916,Z1082,Z1082⟩,(R (R Z1629 u16 16) u64 64),(R (R Z2485 u80 80) u104 104)⟩,⟨⟨(R u103 Z335 103),Z3422,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1244,(R (R Z1894 u33 33) u39 39),(R u116 Z2680 116)⟩,⟨⟨(R Z612 u80 80),Z3581,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1402,(R u105 Z2153 105),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3154 u121 121),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z945,Z3832,Z945,Z945⟩,(R Z1549 u78 78),Z2367⟩,⟨⟨Z194,Z3307,Z194,Z194⟩,(R Z1142 u70 70),Z1712,(R u49 Z2531 49)⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3452,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,(R u25 Z1290 25),(R u6 Z1934 6),(R Z2731 u118 118)⟩,⟨⟨Z660,Z3620,Z660,Z660⟩,Z1426,(R u105 Z2209 105),(R Z2970 u57 57)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3194,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,Z3864,Z1003,Z1003⟩,Z1569,(R Z2403 u39 39)⟩,⟨⟨(R u6 Z251 6),Z3324,(R u6 Z251 6),(R u6 Z251 6)⟩,(R Z1172 u24 24),Z1757,(R Z2600 u52 52)⟩,⟨⟨Z518,Z3496,Z518,Z518⟩,(R u89 Z1321 89),(R u103 Z2023 103),Z2759⟩,⟨⟨Z740,Z3672,Z740,Z740⟩,Z1445,Z2265,Z3016⟩⟩,⟨⟨⟨Z154,Z3231,Z154,Z154⟩,⟨(R u116 Z1035 116),Z3884,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1593,(R u103 Z2426 103)⟩,⟨⟨Z303,Z3375,Z303,Z303⟩,Z1200,Z1818,(R u116 Z2664 116)⟩,⟨⟨Z565,Z3539,Z565,Z565⟩,Z1366,(R u41 Z2122 41),Z2820⟩,⟨⟨Z769,Z3755,Z769,Z769⟩,(R u89 Z1485 89),(R u41 Z2295 41),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3121,Z35,Z35⟩,⟨Z924,Z3813,Z924,Z924⟩,Z1518,(R u14 Z2342 14)⟩,⟨⟨Z181,Z3295,Z181,Z181⟩,(R Z1094 u81 81),Z1634,(R u49 Z2491 49)⟩,⟨⟨(R u103 Z342 103),Z3430,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1249,(R u103 Z1900 103),(R u49 Z2688 49)⟩,⟨⟨(R Z616 u80 80),Z3591,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1406,(R u41 Z2182 41),(R u116 Z2873 116)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3163,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z956,Z3849,Z956,Z956⟩,Z1553,(R Z2378 u78 78)⟩,⟨⟨(R u6 (R u1 Z201 1) 6),Z3311,(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,(R (R Z1147 u70 70) u118 118),Z1726,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨(R u14 Z470 14),Z3458,(R u14 Z470 14),(R u14 Z470 14)⟩,(R u25 Z1294 25),(R (R Z1972 u70 70) u104 104),Z2742⟩,⟨⟨(R u14 Z677 14),Z3641,(R u14 Z677 14),(R u14 Z677 14)⟩,Z1430,Z2221,Z2985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3207,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z3870,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1573,Z2411⟩,⟨⟨(R u6 Z259 6),Z3328,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1183,Z1765,(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨(R Z536 u9 9),Z3506,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1340,(R (R u103 Z2027 103) u104 104),Z2792⟩,⟨⟨Z744,Z3703,Z744,Z744⟩,(R u25 Z1453 25),Z2269,Z3031⟩⟩,⟨⟨⟨Z158,(R Z3235 u64 64),Z158,Z158⟩,⟨Z1045,Z3896,Z1045,Z1045⟩,Z1597,Z2435⟩,⟨⟨Z314,Z3390,Z314,Z314⟩,Z1231,(R (R Z1842 u44 44) u52 52),(R u116 Z2668 116)⟩,⟨⟨(R Z586 u16 16),Z3553,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u89 Z1371 89),(R u41 Z2126 41),(R u103 Z2827 103)⟩,⟨⟨(R Z774 u80 80),Z3759,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u89 Z1492 89),(R u105 Z2308 105),Z3084⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3131 u57 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z931 u81 81),Z3822,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1528,Z2346⟩,⟨⟨Z185,Z3299,Z185,Z185⟩,(R u6 Z1103 6),Z1647,(R u113 Z2507 113)⟩,⟨⟨(R u103 Z346 103),Z3436,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u25 Z1261 25),Z1907,(R u49 Z2700 49)⟩,⟨⟨(R u14 Z621 14),Z3608,(R u14 Z621 14),(R u14 Z621 14)⟩,Z1410,(R u41 Z2186 41),Z2946⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3179 u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z968,Z3855,Z968,Z968⟩,Z1558,Z2382⟩,⟨⟨(R u65 Z232 65),Z3316,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1163,(R Z1737 u33 33),(R u113 Z2558 113)⟩,⟨⟨Z499,Z3464,Z499,Z499⟩,(R u25 Z1298 25),(R u103 Z2014 103),Z2747⟩,⟨⟨(R u14 (R u6 Z689 6) 14),Z3651,(R u14 (R u6 Z689 6) 14),(R u14 (R u6 Z689 6) 14)⟩,Z1434,Z2257,Z2992⟩⟩,⟨⟨⟨Z141,Z3211,Z141,Z141⟩,⟨Z1020,Z3874,Z1020,Z1020⟩,Z1582,Z2415⟩,⟨⟨(R u6 Z263 6),Z3337,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1188,(R (R Z1791 u33 33) u39 39),(R u113 Z2615 113)⟩,⟨⟨Z545,Z3515,Z545,Z545⟩,(R u25 Z1344 25),(R u41 Z2086 41),Z2805⟩,⟨⟨(R Z748 u16 16),Z3710,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u25 Z1460 25),Z2273,Z3043⟩⟩,⟨⟨⟨Z162,Z3252,Z162,Z162⟩,⟨(R Z1065 u17 17),Z3903,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1602,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨(R Z326 u39 39),Z3395,(R Z326 u39 39),(R Z326 u39 39)⟩,Z1235,Z1848,(R u116 Z2672 116)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3560,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u89 Z1381 89),(R u105 Z2145 105),Z2831⟩,⟨⟨Z895,Z3763,Z895,Z895⟩,(R u14 Z1503 14),(R u105 Z2315 105),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3139,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,Z3828,Z941,Z941⟩,Z1539,Z2357⟩,⟨⟨Z190,Z3303,Z190,Z190⟩,(R u6 Z1115 6),(R Z1655 u80 80),(R u49 Z2527 49)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3445,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R u89 Z1277 89),(R Z1922 u97 97),(R u113 Z2720 113)⟩,⟨⟨Z638,Z3616,Z638,Z638⟩,Z1414,(R u105 Z2199 105),Z2960⟩⟩,⟨⟨⟨Z113,(R Z3184 u64 64),Z113,Z113⟩,⟨(R Z986 u81 81),Z3860,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1562,Z2389⟩,⟨⟨(R u65 Z239 65),Z3320,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1168,Z1753,(R u49 Z2588 49)⟩,⟨⟨(R (R Z508 u73 73) u78 78),Z3489,(R (R Z508 u73 73) u78 78),(R (R Z508 u73 73) u78 78)⟩,(R u89 Z1317 89),(R u103 Z2018 103),Z2751⟩,⟨⟨Z735,Z3660,Z735,Z735⟩,Z1438,Z2261,Z3004⟩⟩,⟨⟨⟨Z149,Z3226,Z149,Z149⟩,⟨(R u116 Z1028 116),Z3879,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1586,(R u103 Z2422 103)⟩,⟨⟨(R u14 (R u6 Z267 6) 14),Z3347,(R u14 (R u6 Z267 6) 14),(R u14 (R u6 Z267 6) 14)⟩,Z1196,(R u103 Z1808 103),(R u116 Z2660 116)⟩,⟨⟨Z556,Z3528,Z556,Z556⟩,(R u25 Z1354 25),(R u105 Z2102 105),(R u103 Z2816 103)⟩,⟨⟨Z764,Z3719,Z764,Z764⟩,(R u89 Z1478 89),(R u41 Z2282 41),Z3056⟩⟩,⟨⟨⟨Z173,Z3260,Z173,Z173⟩,⟨Z1072,Z3910,Z1072,Z1072⟩,Z1606,Z2467⟩,⟨⟨Z331,Z3413,Z331,Z331⟩,Z1240,Z1871,(R u116 Z2676 116)⟩,⟨⟨Z600,Z3570,Z600,Z600⟩,Z1394,(R u105 Z2149 105),Z2840⟩,⟨⟨Z899,Z3769,Z899,Z899⟩,(R u14 Z1510 14),Z2326,(R u116 Z3098 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700171 ok700171)
