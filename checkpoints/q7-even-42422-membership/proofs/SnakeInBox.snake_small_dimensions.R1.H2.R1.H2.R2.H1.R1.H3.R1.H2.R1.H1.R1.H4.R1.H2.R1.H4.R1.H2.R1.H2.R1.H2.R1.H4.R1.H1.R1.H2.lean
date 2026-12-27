import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s700251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 53332555702301) (lf 57349) (lf 57349)) (node (lf 48930482233365) (lf 2056315) (lf 48930482233365) (lf 48930482233365)) (node (lf 12684992653) (lf 3293511) (lf 12684992653) (lf 12684992653)) (lf 9445602264933595545760)) (node (node (lf 79791760605869319544422404) (lf 9371950412022486253726) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 86322065875085) (lf 2105473) (lf 86322065875085) (lf 86322065875085)) (node (lf 93091568025198314593222676) (lf 3391851) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 50033081278475)) (node (node (lf 95118293049483) (lf 7449960491) (lf 95118293049483) (lf 95118293049483)) (node (lf 18143888220177) (lf 3383707) (lf 18143888220177) (lf 18143888220177)) (node (lf 136902151184553) (lf 1687630) (lf 136902151184553) (lf 136902151184553)) (lf 6510190609)) (node (node (lf 88520417976457) (lf 202318730371182) (lf 88520417976457) (lf 88520417976457)) (node (lf 127005338443943) (lf 3162407) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401697948) (lf 66526963769429))) (node (node (node (lf 78582687194285503361908741) (lf 123709890928797) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 101715094446217) (lf 1135045110511911098) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015240155303) (lf 3162451) (lf 105015240155303) (lf 105015240155303)) (lf 11953940565911115702276)) (node (node (lf 110512261243017) (lf 1153045214564942040) (lf 110512261243017) (lf 110512261243017)) (node (lf 8117414155484147122316) (lf 70926889394241) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309031) (lf 3228021) (lf 4228309031) (lf 4228309031)) (lf 6241755211)) (node (node (lf 7527046286980775231620) (lf 16175161517) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 123705863954585) (lf 3293455) (lf 123705863954585) (lf 123705863954585)) (lf 8254873643) (lf 6241853525)) (node (node (lf 46732801122309) (lf 13724918087123332661300) (lf 46732801122309) (lf 46732801122309)) (node (lf 11342766245) (lf 3375405) (lf 11342766245) (lf 11342766245)) (lf 34638307647519) (lf 119311441666201))) (node (node (node (lf 2617368583) (lf 69825498701911) (lf 2617368583) (lf 2617368583)) (node (lf 10404368998033204142090) (lf 17249050813) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 106114751783081) (lf 3391835) (lf 106114751783081) (lf 106114751783081)) (lf 12027736550504451858438)) (node (node (lf 10403029131) (lf 1892455) (lf 10403029131) (lf 10403029131)) (node (lf 86441664369572614550765582) (lf 141304224686305) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16577388695) (lf 3539321) (lf 16577388695) (lf 16577388695)) (lf 7449862223)) (node (node (lf 81605370723237347941498886) (lf 62129856929839) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1351717) (lf 3293463) (lf 1351717) (lf 1351717)) (lf 35738222026781) (lf 14295802005)) (node (node (lf 954862087519248516) (lf 69826975162423) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 58826892337163) (lf 3326259) (lf 58826892337163) (lf 58826892337163)) (lf 140200551866527) (lf 6376104027))) (node (node (node (lf 13745036271623) (lf 123710025162959) (lf 13745036271623) (lf 13745036271623)) (node (lf 15944730714125) (lf 69826438225983) (lf 15944730714125) (lf 15944730714125)) (node (lf 450613) (lf 3514795) (lf 450613) (lf 450613)) (lf 12101460469257547055112)) (node (node (lf 15944059559941) (lf 16175128777) (lf 15944059559941) (lf 15944059559941)) (node (lf 8191075032088930599054) (lf 3227907) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 66524816023593) (lf 3359103) (lf 66524816023593) (lf 66524816023593)) (lf 1071978770998050958)) (node (node (lf 113811198828687) (lf 132507192090831) (lf 113811198828687) (lf 113811198828687)) (node (lf 98967322140804) (lf 3490077) (lf 98967322140804) (lf 98967322140804)) (lf 106115557187741) (lf 14564384919)) (node (node (lf 118207768879239) (lf 66528440164409) (lf 118207768879239) (lf 118207768879239)) (node (lf 33538124898317) (lf 3350935) (lf 33538124898317) (lf 33538124898317)) (lf 11806492703664705568800) (lf 14967070875)))) (node (node (node (node (lf 1106053) (lf 68725718556701) (lf 1106053) (lf 1106053)) (node (lf 84626873552489231146975240) (lf 68727732002907) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 61026049810471) (lf 3539273) (lf 61026049810471) (lf 61026049810471)) (lf 1613893)) (node (node (lf 92919001325703) (lf 6510321753) (lf 92919001325703) (lf 92919001325703)) (node (lf 121506572230797) (lf 70927023841345) (lf 121506572230797) (lf 121506572230797)) (node (lf 16443187381) (lf 3260783) (lf 16443187381) (lf 16443187381)) (lf 12175328519691929477130)) (node (node (lf 95117487743109) (lf 1958123) (lf 95117487743109) (lf 95117487743109)) (node (lf 53330676293661) (lf 3178761) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405433594008) (lf 2064508) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 7583899665)) (node (node (lf 6493974569610265067656) (lf 1974449) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1035923583082487942) (lf 3326247) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1564735) (lf 66526426865689))) (node (node (node (lf 13221568645) (lf 139103053717709) (lf 13221568645) (lf 13221568645)) (node (lf 7969822190145161576596) (lf 68727732084797) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 131404458746027) (lf 3293523) (lf 131404458746027) (lf 131404458746027)) (lf 117111747289221)) (node (node (lf 7379454317793297612932) (lf 1153045214564909216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 52229017165851) (lf 70926084087873) (lf 52229017165851) (lf 52229017165851)) (node (lf 7986405415) (lf 3162487) (lf 7986405415) (lf 7986405415)) (lf 13758980293)) (node (node (lf 25839664226315) (lf 16980517069) (lf 25839664226315) (lf 25839664226315)) (node (lf 88521223381137) (lf 3457297) (lf 88521223381137) (lf 88521223381137)) (lf 12685107371) (lf 7852499029)) (node (node (lf 10182981059645553156100) (lf 136905641074869) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 97318121808009) (lf 3506477) (lf 97318121808009) (lf 97318121808009)) (lf 96114251522628260181950494) (lf 123709622493337))) (node (node (node (lf 9597689991) (lf 69825498701855) (lf 9597689991) (lf 9597689991)) (node (lf 102815008792731) (lf 16980353213) (lf 102815008792731) (lf 102815008792731)) (node (lf 132503030849681) (lf 3244381) (lf 132503030849681) (lf 132503030849681)) (lf 113812943986823)) (node (node (lf 11476787339) (lf 6912794663) (lf 11476787339) (lf 11476787339)) (node (lf 105014166282383) (lf 141303956250817) (lf 105014166282383) (lf 105014166282383)) (node (lf 35737953558553) (lf 3219847) (lf 35737953558553) (lf 35737953558553)) (lf 100949364644899552838074382)) (node (node (lf 87420906365063) (lf 69826572574799) (lf 87420906365063) (lf 87420906365063)) (node (lf 55528894308389) (lf 3473689) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 6376071255)) (node (node (lf 47830836387863) (lf 13798732086115580952630) (lf 47830836387863) (lf 47830836387863)) (node (lf 10994736881380318601226) (lf 3522869) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 140200551768223) (lf 6376087627))) (node (node (node (lf 40134925950983) (lf 123710025097375) (lf 40134925950983) (lf 40134925950983)) (node (lf 51129237069837) (lf 115457138711704186097745982) (lf 51129237069837) (lf 51129237069837)) (node (lf 1499317) (lf 3228003) (lf 1499317) (lf 1499317)) (lf 14564270279)) (node (node (lf 42334217707533) (lf 15503794345) (lf 42334217707533) (lf 42334217707533)) (node (lf 8191210140077751713934) (lf 3293443) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288719513) (lf 3506559) (lf 106115288719513) (lf 106115288719513)) (lf 7583948877)) (node (node (lf 7600842271574514024582) (lf 132507192058031) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 25841275035655) (lf 3440927) (lf 25841275035655) (lf 25841275035655)) (lf 139100906021021) (lf 16577650887)) (node (node (lf 819742003801809030) (lf 13872496543863466033208) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1351104630041640972) (lf 3473729) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 106115691323553) (lf 9224371956933029609626)))) (node (node (node (node (lf 1089541) (lf 123709890977997) (lf 1089541) (lf 1089541)) (node (lf 84628054252200188107210760) (lf 13946297033705294348346) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 61027123585063) (lf 3342667) (lf 61027123585063) (lf 61027123585063)) (lf 55531042054213)) (node (node (lf 92918464454789) (lf 123710025212065) (lf 92918464454789) (lf 92918464454789)) (node (lf 103914386137229) (lf 70927023743073) (lf 103914386137229) (lf 103914386137229)) (node (lf 12148056213) (lf 3408241) (lf 12148056213) (lf 12148056213)) (lf 113813212455051)) (node (node (lf 112711552868493) (lf 16846282987) (lf 112711552868493) (lf 112711552868493)) (node (lf 53330676293649) (lf 3391755) (lf 53330676293649) (lf 53330676293649)) (lf 1531963) (lf 745557)) (node (node (lf 792721505079378056) (lf 68727597867093) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 31338833174565) (lf 3457321) (lf 31338833174565) (lf 31338833174565)) (lf 35738356211743) (lf 66526426767385))) (node (node (node (lf 11074183301) (lf 9298167940976811344076) (lf 11074183301) (lf 11074183301)) (node (lf 1269787) (lf 114852675792889672658288700) (lf 1269787) (lf 1269787)) (node (lf 8781505959783715651750) (lf 3424599) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1630279)) (node (node (lf 1006739467) (lf 876647) (lf 1006739467) (lf 1006739467)) (node (lf 34636696870927) (lf 141304359002305) (lf 34636696870927) (lf 34636696870927)) (node (lf 12416639143) (lf 3309943) (lf 12416639143) (lf 12416639143)) (lf 13758980237)) (node (node (lf 43432789811215) (lf 138554573144268) (lf 43432789811215) (lf 43432789811215)) (node (lf 123705863938193) (lf 3195157) (lf 123705863938193) (lf 123705863938193)) (lf 12819325083) (lf 102762974726248130400518164)) (node (node (lf 99516071190661) (lf 2023543) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416524425) (lf 3457327) (lf 12416524425) (lf 12416524425)) (lf 106115691372719) (lf 136904298930377))) (node (node (node (lf 10134610055) (lf 52232641437727) (lf 10134610055) (lf 10134610055)) (node (lf 102815008776331) (lf 70927023595583) (lf 102815008776331) (lf 102815008776331)) (node (lf 132504104607917) (lf 3244383) (lf 132504104607917) (lf 132504104607917)) (lf 127008023109831)) (node (node (lf 13624500363) (lf 1892551) (lf 13624500363) (lf 13624500363)) (node (lf 122606218076311) (lf 9482770506747171700928) (lf 122606218076311) (lf 122606218076311)) (node (lf 66524279136281) (lf 3342715) (lf 66524279136281) (lf 66524279136281)) (lf 122609439694991)) (node (node (lf 113810124972175) (lf 61030076637231) (lf 113810124972175) (lf 113810124972175)) (node (lf 55528894275589) (lf 3195163) (lf 55528894275589) (lf 55528894275589)) (lf 35738221912093) (lf 6376054855)) (node (node (lf 47830836371463) (lf 136905775308983) (lf 47830836371463) (lf 47830836371463)) (node (lf 129205167038635) (lf 3506487) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751483038) (lf 8255135771))) (node (node (node (lf 40133852209157) (lf 140202699612319) (lf 40133852209157) (lf 40133852209157)) (node (lf 51131384569869) (lf 140204578693311) (lf 51131384569869) (lf 51131384569869)) (node (lf 1482805) (lf 3375461) (lf 1482805) (lf 1482805)) (lf 13490495625)) (node (node (lf 42334217805837) (lf 16711753897) (lf 42334217805837) (lf 42334217805837)) (node (lf 35736342749213) (lf 3375365) (lf 35736342749213) (lf 35736342749213)) (node (lf 136901614297241) (lf 1277980) (lf 136901614297241) (lf 136901614297241)) (lf 5302198289)) (node (node (lf 1140973577) (lf 140203773485263) (lf 1140973577) (lf 1140973577)) (node (lf 56627600613383) (lf 3178785) (lf 56627600613383) (lf 56627600613383)) (lf 106115557073053) (lf 1777753)) (node (node (lf 1253401) (lf 16712130777) (lf 1253401) (lf 1253401)) (node (lf 103915460059301) (lf 3178821) (lf 103915460059301) (lf 103915460059301)) (lf 141300197728441) (lf 53332555816989)))) (node (node (node (node (lf 4630585349) (lf 121510733389981) (lf 4630585349) (lf 4630585349)) (node (lf 119307280507029) (lf 140204713140411) (lf 119307280507029) (lf 119307280507029)) (node (lf 11142328850567594852390) (lf 3178833) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 11953940565911115726917)) (node (node (lf 110512261111941) (lf 141302345474265) (lf 110512261111941) (lf 110512261111941)) (node (lf 6936696433977169445004) (lf 70926889590881) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1499191) (lf 3506545) (lf 1499191) (lf 1499191)) (lf 129206509461643)) (node (node (lf 112711552966797) (lf 16846250155) (lf 112711552966797) (lf 112711552966797)) (node (lf 106113677910173) (lf 3244301) (lf 106113677910173) (lf 106113677910173)) (lf 4228341803) (lf 1794261)) (node (node (lf 29139004497941) (lf 66528305913909) (lf 29139004497941) (lf 29139004497941)) (node (lf 1333096278779019300) (lf 3244331) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 69823350956063) (lf 123709622509769))) (node (node (node (lf 1105927) (lf 9298167940976408625308) (lf 1105927) (lf 1105927)) (node (lf 32437673615371) (lf 139105067245789) (lf 32437673615371) (lf 32437673615371)) (node (lf 8781505959233624260750) (lf 3211609) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 56630151012359)) (node (node (lf 2885902347) (lf 7852564549) (lf 2885902347) (lf 2885902347)) (node (lf 86440483642843358226989070) (lf 141304358904001) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819292311) (lf 3424633) (lf 12819292311) (lf 12819292311)) (lf 14832738445)) (node (node (lf 43432789794823) (lf 138554572898476) (lf 43432789794823) (lf 43432789794823)) (node (lf 123708011454617) (lf 3326229) (lf 123708011454617) (lf 123708011454617)) (lf 16845856923) (lf 14564368533)) (node (node (lf 117108525670533) (lf 66528440279127) (lf 117108525670533) (lf 117108525670533)) (node (lf 25841543503883) (lf 3195187) (lf 25841543503883) (lf 25841543503883)) (lf 140200686117039) (lf 9150593986187843240088))) (node (node (node (lf 13355901063) (lf 105785658223678075989245982) (lf 13355901063) (lf 13355901063)) (node (lf 981886983952629915) (lf 69827243663423) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 132504104607889) (lf 3408225) (lf 132504104607889) (lf 132504104607889)) (lf 1646665)) (node (node (lf 24740152582155) (lf 16040911015) (lf 24740152582155) (lf 24740152582155)) (node (lf 122606218043535) (lf 3162371) (lf 122606218043535) (lf 122606218043535)) (node (lf 31339638497305) (lf 3441021) (lf 31339638497305) (lf 31339638497305)) (lf 131405532684431)) (node (node (lf 113811198697611) (lf 69826438094895) (lf 113811198697611) (lf 113811198697611)) (node (lf 99517413531813) (lf 3375389) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 103367511432038939215052822)) (node (node (lf 87421443301511) (lf 1117028512710705334) (lf 87421443301511) (lf 87421443301511)) (node (lf 1053944578930204810) (lf 3440955) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 11806208975238779568160) (lf 16846135515))) (node (node (node (lf 40134926016521) (lf 140202699514015) (lf 40134926016521) (lf 40134926016521)) (node (lf 85837127663781805736280076) (lf 9445881521099733975230) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074901) (lf 3539301) (lf 4094074901) (lf 4094074901)) (lf 58829174317131)) (node (node (lf 81000834017453136196747268) (lf 136354878521512) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 53328528793625) (lf 3449251) (lf 53328528793625) (lf 53328528793625)) (node (lf 101716973658265) (lf 1425454) (lf 101716973658265) (lf 101716973658265)) (lf 6510190665)) (node (node (lf 88520417992845) (lf 140203773452463) (lf 88520417992845) (lf 88520417992845)) (node (lf 10847144912192706764806) (lf 3227941) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 139100905971885) (lf 66526426882121)) (node (node (lf 31337759301641) (lf 17249018073) (lf 31337759301641) (lf 31337759301641)) (node (lf 11879686309) (lf 3293509) (lf 11879686309) (lf 11879686309)) (lf 141300197695665) (lf 53332555767885))))) (node (node (node (node (node (lf 90117) (lf 68725987057693) (lf 90117) (lf 90117)) (node (lf 31337759285257) (lf 69827377979499) (lf 31337759285257) (lf 31337759285257)) (node (lf 6936768500368374268044) (lf 3342663) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 9445602264933595480224)) (node (node (lf 84122371432583) (lf 1843297) (lf 84122371432583) (lf 84122371432583)) (node (lf 103914386186389) (lf 70927023841401) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685090997) (lf 3457387) (lf 12685090997) (lf 12685090997)) (lf 12175328519692063703115)) (node (node (lf 112710479093899) (lf 8255266859) (lf 112710479093899) (lf 112710479093899)) (node (lf 35736342732825) (lf 3424519) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184537) (lf 1835104) (lf 136902151184537) (lf 136902151184537)) (lf 7583932433)) (node (node (lf 97316510998665) (lf 1974511) (lf 97316510998665) (lf 97316510998665)) (node (lf 127004935774343) (lf 3211559) (lf 127004935774343) (lf 127004935774343)) (lf 9298023808194401632412) (lf 53332287332377))) (node (node (node (lf 9463472261) (lf 139103322218701) (lf 9463472261) (lf 9463472261)) (node (lf 119309428007061) (lf 1144052309766652090) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015240155279) (lf 3195219) (lf 105015240155279) (lf 105015240155279)) (lf 117111747322053)) (node (node (lf 6198790635083801870468) (lf 1013431976714764448) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8117414157133615890572) (lf 70926621089889) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228309015) (lf 3277173) (lf 4228309015) (lf 4228309015)) (lf 6241755205)) (node (node (lf 7527046286980976582788) (lf 16980467917) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 106113677910161) (lf 3375377) (lf 106113677910161) (lf 106113677910161)) (lf 8254873627) (lf 5973385285)) (node (node (lf 10182836931263069331460) (lf 13724936101521842143284) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11879653543) (lf 3391789) (lf 11879653543) (lf 11879653543)) (lf 69823216672815) (lf 136903762043033))) (node (node (node (lf 2617434119) (lf 53332690001951) (lf 2617434119) (lf 2617434119)) (node (lf 10404369013426366930954) (lf 141304224522429) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 97318524493969) (lf 3473755) (lf 97318524493969) (lf 97318524493969)) (lf 12027736550504854511622)) (node (node (lf 11476770955) (lf 7986864231) (lf 11476770955) (lf 11476770955)) (node (lf 86441664369572064459407374) (lf 141304224686273) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9076653869361651826838) (lf 3162491) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6375989263)) (node (node (lf 87420906365067) (lf 69826572574823) (lf 87420906365067) (lf 87420906365067)) (node (lf 29140078370853) (lf 3375385) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311931) (lf 16443416725)) (node (node (lf 1237015) (lf 65427854778423) (lf 1237015) (lf 1237015)) (node (lf 32438747488267) (lf 3391797) (lf 32438747488267) (lf 32438747488267)) (lf 105015642808479) (lf 6241869899))) (node (node (node (lf 22541129293831) (lf 140202833862871) (lf 22541129293831) (lf 22541129293831)) (node (lf 33537051025429) (lf 115457138711704186634747998) (lf 33537051025429) (lf 33537051025429)) (node (lf 483381) (lf 3539297) (lf 483381) (lf 483381)) (lf 119310502125765)) (node (node (lf 24740152582149) (lf 16175128745) (lf 24740152582149) (lf 24740152582149)) (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524816023577) (lf 3383707) (lf 66524816023577) (lf 66524816023577)) (lf 1071978770998018190)) (node (node (lf 6420178585566483398790) (lf 132507192090799) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 98967590576260) (lf 3522845) (lf 98967590576260) (lf 98967590576260)) (lf 139101174472891) (lf 14967038151)) (node (node (lf 118209782161559) (lf 13872528070710259515480) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538124849165) (lf 3375425) (lf 33538124849165) (lf 33538124849165)) (lf 11806492703664571351072) (lf 16846119115)))) (node (node (node (node (lf 1138821) (lf 68725718491165) (lf 1138821) (lf 1138821)) (node (lf 84628054144109948558278664) (lf 68727732002875) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 61027123585067) (lf 3162443) (lf 61027123585067) (lf 61027123585067)) (lf 46734412161093)) (node (node (lf 110511187370119) (lf 106390194929471084095537184) (lf 110511187370119) (lf 110511187370119)) (node (lf 121508719730843) (lf 70927023808625) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685058213) (lf 3285391) (lf 12685058213) (lf 12685058213)) (lf 12175328519692063694858)) (node (node (lf 112709673787525) (lf 2056427) (lf 112709673787525) (lf 112709673787525)) (node (lf 35736342700049) (lf 3211529) (lf 35736342700049) (lf 35736342700049)) (node (lf 9150418326558640242840) (lf 2080894) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 7584096273)) (node (node (lf 720655664502898824) (lf 17248952497) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1035927981128999046) (lf 3375401) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 35738356244527) (lf 66526963769417))) (node (node (node (lf 10000375941) (lf 121510330736797) (lf 10000375941) (lf 10000375941)) (node (lf 7969822186296669536392) (lf 68727731888189) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015105872015) (lf 3342675) (lf 105015105872015) (lf 105015105872015)) (lf 112163609419908)) (node (node (lf 7379454317793767399558) (lf 1153045214430691488) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 17044242358287) (lf 141304359002361) (lf 17044242358287) (lf 17044242358287)) (node (lf 7986405399) (lf 3211639) (lf 7986405399) (lf 7986405399)) (lf 112713566560397)) (node (node (lf 17043571204103) (lf 16980517037) (lf 17043571204103) (lf 17043571204103)) (node (lf 106113677893785) (lf 3490065) (lf 106113677893785) (lf 106113677893785)) (lf 12685107355) (lf 6241820693)) (node (node (lf 86321931657349) (lf 138555110105268) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879653541) (lf 3522861) (lf 11879653541) (lf 11879653541)) (lf 106115691405487) (lf 136903762026697))) (node (node (node (lf 10134560903) (lf 52232909873183) (lf 10134560903) (lf 10134560903)) (node (lf 120407194837147) (lf 9445872513900345000124) (lf 120407194837147) (lf 120407194837147)) (node (lf 106114751766697) (lf 3277149) (lf 106114751766697) (lf 106114751766697)) (lf 127008023060679)) (node (node (lf 13624270987) (lf 13208400242012120989734) (lf 13624270987) (lf 13624270987)) (node (lf 122608365609119) (lf 141303956119745) (lf 122608365609119) (lf 122608365609119)) (node (lf 66524816023607) (lf 3244411) (lf 66524816023607) (lf 66524816023607)) (lf 122609439695047)) (node (node (lf 96216999387271) (lf 69826572574767) (lf 96216999387271) (lf 96216999387271)) (node (lf 55528088969221) (lf 3490073) (lf 55528088969221) (lf 55528088969221)) (lf 35738221977645) (lf 5973401671)) (node (node (lf 30238247673863) (lf 140204444672231) (lf 30238247673863) (lf 30238247673863)) (node (lf 102816082665643) (lf 3359031) (lf 102816082665643) (lf 102816082665643)) (lf 7084410014100092207262) (lf 8255168603))) (node (node (node (lf 13745036271621) (lf 140202833862815) (lf 13745036271621) (lf 13745036271621)) (node (lf 51131384569883) (lf 115457138711701987074490430) (lf 51131384569883) (lf 51131384569883)) (node (lf 1532085) (lf 3260771) (lf 1532085) (lf 1532085)) (lf 119310502125705)) (node (node (lf 24740957888517) (lf 16712081609) (lf 24740957888517) (lf 24740957888517)) (node (lf 1318945) (lf 3318163) (lf 1318945) (lf 1318945)) (node (lf 136902151184567) (lf 3539327) (lf 136902151184567) (lf 136902151184567)) (lf 5302231057)) (node (node (lf 1187857) (lf 140203907735759) (lf 1187857) (lf 1187857)) (node (lf 56628003282983) (lf 3473695) (lf 56628003282983) (lf 56628003282983)) (lf 106115557138605) (lf 14430036119)) (node (node (lf 963870386419859607) (lf 13872528070710259286072) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1351112876580225036) (lf 3506497) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 141300197744817) (lf 1810525)))) (node (node (node (node (lf 872488965) (lf 139103322218715) (lf 872488965) (lf 872488965)) (node (lf 84628054252200188107194376) (lf 13946306040904549089338) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 61026049777679) (lf 3391821) (lf 61026049777679) (lf 61026049777679)) (lf 46734143692805)) (node (node (lf 110510650499205) (lf 141302345490649) (lf 110510650499205) (lf 110510650499205)) (node (lf 121506572181645) (lf 70927023743041) (lf 121506572181645) (lf 121506572181645)) (node (lf 16443154597) (lf 3441009) (lf 16443154597) (lf 16443154597)) (lf 120410282221707)) (node (node (lf 95118293049477) (lf 16040943819) (lf 95118293049477) (lf 95118293049477)) (node (lf 87046200935750735069642768) (lf 3457291) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4094124075) (lf 745559)) (node (node (lf 792721505079361672) (lf 68727597867061) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 22542605918217) (lf 3506473) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956087) (lf 103972048137830297584173128))) (node (node (node (lf 13221666949) (lf 9298167940976811344028) (lf 13221666949) (lf 13221666949)) (node (lf 17044376608779) (lf 14020102025499227422780) (lf 17044376608779) (lf 17044376608779)) (node (lf 8781442908838841073806) (lf 3473751) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 47834058006599)) (node (node (lf 1812045835) (lf 194620672491620) (lf 1812045835) (lf 1812045835)) (node (lf 52228882915343) (lf 141304358969569) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416639127) (lf 3342711) (lf 12416639127) (lf 12416639127)) (lf 14832738501)) (node (node (lf 25840603750411) (lf 138554573144236) (lf 25840603750411) (lf 25840603750411)) (node (lf 123708011454621) (lf 3227925) (lf 123708011454621) (lf 123708011454621)) (lf 16845889723) (lf 14832836821)) (node (node (lf 117108257235077) (lf 69827109511271) (lf 117108257235077) (lf 117108257235077)) (node (lf 6789194545579406164104) (lf 3506479) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372703) (lf 123709622395033))) (node (node (node (lf 11208351879) (lf 69825364418591) (lf 11208351879) (lf 11208351879)) (node (lf 120409073901723) (lf 69827243729007) (lf 120409073901723) (lf 120409073901723)) (node (lf 132503030833297) (lf 3293535) (lf 132503030833297) (lf 132503030833297)) (lf 127007486173319)) (node (node (lf 7453250302387237781643) (lf 1892519) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105014032031887) (lf 9482770506747171569856) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953542185) (lf 3375485) (lf 35737953542185) (lf 35737953542185)) (lf 131405532717199)) (node (node (lf 113811198713999) (lf 69826438291535) (lf 113811198713999) (lf 113811198713999)) (node (lf 10773348923201055662084) (lf 3244315) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 68723839311917) (lf 7986733143)) (node (node (lf 47832447049751) (lf 140204310323415) (lf 47832447049751) (lf 47832447049751)) (node (lf 102816082649227) (lf 3522871) (lf 102816082649227) (lf 102816082649227)) (lf 9371810785588483047582) (lf 104576584825608357357895706))) (node (node (node (lf 40134925950981) (lf 140202699579599) (lf 40134925950981) (lf 40134925950981)) (node (lf 85835946946058649289785356) (lf 140204310388927) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094107701) (lf 3391845) (lf 4094107701) (lf 4094107701)) (lf 14564270217)) (node (node (lf 80999653353768227677749252) (lf 136355549855944) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 53328528793629) (lf 3391749) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115288703145) (lf 1294366) (lf 106115288703145) (lf 106115288703145)) (lf 7584096335)) (node (node (lf 1140957193) (lf 140203773485231) (lf 1140957193) (lf 1140957193)) (node (lf 30239724199943) (lf 3211553) (lf 30239724199943) (lf 30239724199943)) (lf 139101174472877) (lf 53332287348809)) (node (node (lf 13745439023113) (lf 16712130745) (lf 13745439023113) (lf 13745439023113)) (node (lf 11611234469) (lf 3195205) (lf 11611234469) (lf 11611234469)) (lf 106115557105825) (lf 68725718605901)))) (node (node (node (node (lf 1409392645) (lf 139103053766813) (lf 1409392645) (lf 1409392645)) (node (lf 101715094462601) (lf 140204578791643) (lf 101715094462601) (lf 101715094462601)) (node (lf 11142328842320922066958) (lf 3244369) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 11953868503918762827780)) (node (node (lf 92919001391241) (lf 123709890961569) (lf 92919001391241) (lf 92919001391241)) (node (lf 8117288054694580748428) (lf 70926889590849) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228325431) (lf 3539313) (lf 4228325431) (lf 4228325431)) (lf 1053962173263995018)) (node (node (lf 6346382602072256233604) (lf 15772246187) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 123705863954589) (lf 3260685) (lf 123705863954589) (lf 123705863954589)) (lf 4228341787) (lf 1794263)) (node (node (lf 46731190542357) (lf 68727329300565) (lf 46731190542357) (lf 46731190542357)) (node (lf 1333088032240467976) (lf 3260715) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 34638576082975) (lf 136904298930391))) (node (node (node (lf 1543577607) (lf 1826911) (lf 1543577607) (lf 1543577607)) (node (lf 50029859659787) (lf 16980599005) (lf 50029859659787) (lf 50029859659787)) (node (lf 97318524526761) (lf 3293529) (lf 97318524526761) (lf 97318524526761)) (lf 56630687883271)) (node (node (lf 5033517067) (lf 7852564517) (lf 5033517067) (lf 5033517067)) (node (lf 86441664234464075638292494) (lf 141304358772929) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16577454263) (lf 3449251) (lf 16577454263) (lf 16577454263)) (lf 990904631520952460)) (node (node (lf 43433863536647) (lf 1957999) (lf 43433863536647) (lf 43433863536647)) (node (lf 123708011454609) (lf 3162391) (lf 123708011454609) (lf 123708011454609)) (lf 9224227824150619963546) (lf 14832804037)) (node (node (lf 117110136348821) (lf 66528440279095) (lf 117110136348821) (lf 117110136348821)) (node (lf 58827026571307) (lf 3227955) (lf 58827026571307) (lf 58827026571307)) (lf 140200686117023) (lf 9150562459341049888920))) (node (node (node (lf 13356032135) (lf 123710025195727) (lf 13356032135) (lf 13356032135)) (node (lf 981886983818403978) (lf 69826975227999) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8855301943827497320616) (lf 3440993) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 48933166964745)) (node (node (lf 24740957888523) (lf 16577781927) (lf 24740957888523) (lf 24740957888523)) (node (lf 122608365592727) (lf 3187075) (lf 122608365592727) (lf 122608365592727)) (node (lf 66524279119913) (lf 3473789) (lf 66524279119913) (lf 66524279119913)) (lf 1071978770998051014)) (node (node (lf 96217938911367) (lf 110621361578709332567834702) (lf 96217938911367) (lf 96217938911367)) (node (lf 95119098552453) (lf 3391773) (lf 95119098552453) (lf 95119098552453)) (lf 68723570810909) (lf 14967054551)) (node (node (lf 100615985504407) (lf 1144050110474928310) (lf 100615985504407) (lf 100615985504407)) (node (lf 1053944579064422538) (lf 3473723) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 11806492703664705601592) (lf 14832853147))) (node (node (node (lf 40134926082057) (lf 9371954918371161194654) (lf 40134926082057) (lf 40134926082057)) (node (lf 85837127663780156267462668) (lf 9445881521099197104318) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3557072917) (lf 3359079) (lf 3557072917) (lf 3557072917)) (lf 58829979623499)) (node (node (lf 86321394720907) (lf 136355549610152) (lf 86321394720907) (lf 86321394720907)) (node (lf 35736342749201) (lf 3514795) (lf 35736342749201) (lf 35736342749201)) (node (lf 136901614280873) (lf 1572928) (lf 136901614280873) (lf 136901614280873)) (lf 7583932489)) (node (node (lf 88520417992841) (lf 131407143362735) (lf 88520417992841) (lf 88520417992841)) (node (lf 10847144912193109417990) (lf 3260709) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 139100905971869) (lf 48934106505241)) (node (node (lf 48929945346057) (lf 17249018041) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685025453) (lf 3342661) (lf 12685025453) (lf 12685025453)) (lf 141300197630113) (lf 68725987057749))))) (node (node (node (node (node (lf 90119) (lf 68725718556749) (lf 90119) (lf 90119)) (node (lf 48929945329673) (lf 69827377979483) (lf 48929945329673) (lf 48929945329673)) (node (lf 1433647) (lf 3408201) (lf 1433647) (lf 1433647)) (lf 9445602264933327044768)) (node (node (lf 92918464454791) (lf 6510338141) (lf 92918464454791) (lf 92918464454791)) (node (lf 121506572230805) (lf 70927023841393) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416622757) (lf 3211631) (lf 12416622757) (lf 12416622757)) (lf 12175256455500821782538)) (node (node (lf 112711552835723) (lf 7181262891) (lf 112711552835723) (lf 112711552835723)) (node (lf 53328528777241) (lf 3457287) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614182553) (lf 1966192) (lf 136901614182553) (lf 136901614182553)) (lf 7584096329)) (node (node (lf 97317584773261) (lf 17248952559) (lf 97317584773261) (lf 97317584773261)) (node (lf 127005875364007) (lf 3260711) (lf 127005875364007) (lf 127005875364007)) (lf 9298010295745849426076) (lf 66526426865737))) (node (node (node (lf 10000343173) (lf 123709890863261) (lf 10000343173) (lf 10000343173)) (node (lf 6789122479188201341064) (lf 2072701) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 131404458762415) (lf 3227987) (lf 131404458762415) (lf 131404458762415)) (lf 112713432342661)) (node (node (lf 7379382255801213173892) (lf 9445746397716005191840) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1302559) (lf 70926621089857) (lf 1302559) (lf 1302559)) (node (lf 7986470967) (lf 3309941) (lf 7986470967) (lf 7986470967)) (lf 6241755149)) (node (node (lf 1171471) (lf 16980467885) (lf 1171471) (lf 1171471)) (node (lf 123705863954577) (lf 3408145) (lf 123705863954577) (lf 123705863954577)) (lf 94905178124558541550600218) (lf 7852466261)) (node (node (lf 10182981046451145187332) (lf 139104933028053) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12416524455) (lf 3440941) (lf 12416524455) (lf 12416524455)) (lf 69823216672799) (lf 123709622493385))) (node (node (node (lf 4765048839) (lf 69825498701903) (lf 4765048839) (lf 4765048839)) (node (lf 10404369013426501148682) (lf 16980549821) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106114751783057) (lf 3539291) (lf 106114751783057) (lf 106114751783057)) (lf 118211393167559)) (node (node (lf 13624254603) (lf 7449927719) (lf 13624254603) (lf 13624254603)) (node (lf 122606352326811) (lf 141304224555201) (lf 122606352326811) (lf 122606352326811)) (node (lf 1515577) (lf 3187075) (lf 1515577) (lf 1515577)) (lf 7449731087)) (node (node (lf 96216999387275) (lf 62129856897103) (lf 96216999387275) (lf 96216999387275)) (node (lf 24741763391493) (lf 3408153) (lf 24741763391493) (lf 24741763391493)) (lf 33539064438813) (lf 9003002018649834291348)) (node (node (lf 17044108140551) (lf 13798732086666477748310) (lf 17044108140551) (lf 17044108140551)) (node (lf 58827026554891) (lf 3424565) (lf 58827026554891) (lf 58827026554891)) (lf 140200551833775) (lf 8255152219))) (node (node (node (lf 22541666164743) (lf 123710025162911) (lf 22541666164743) (lf 22541666164743)) (node (lf 51129237069845) (lf 115457138711704186634747966) (lf 51129237069845) (lf 51129237069845)) (node (lf 483383) (lf 3162467) (lf 483383) (lf 483383)) (lf 13490512069)) (node (node (lf 24740957921293) (lf 16711999689) (lf 24740957921293) (lf 24740957921293)) (node (lf 8191210140627843104910) (lf 3260675) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 66524279021593) (lf 3441023) (lf 66524279021593) (lf 66524279021593)) (lf 5302231113)) (node (node (lf 7600770206283894702214) (lf 140203907735783) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1368103) (lf 3359007) (lf 1368103) (lf 1368103)) (lf 103916399599773) (lf 16577716439)) (node (node (lf 118208171532423) (lf 13872528070710259515448) (lf 118208171532423) (lf 118208171532423)) (node (lf 11068316684945203691532) (lf 3408193) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 106115691421881) (lf 14698504347)))) (node (node (node (node (lf 1138823) (lf 105180088500219139439820828) (lf 1138823) (lf 1138823)) (node (lf 84628054252200188107210772) (lf 68727731871803) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 61026049810447) (lf 3244363) (lf 61026049810447) (lf 61026049810447)) (lf 55530505183301)) (node (node (lf 110512261111943) (lf 123710025212121) (lf 110512261111943) (lf 110512261111943)) (node (lf 103914654638221) (lf 70927023808609) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685058197) (lf 3342703) (lf 12685058197) (lf 12685058197)) (lf 120410416455883)) (node (node (lf 95118293082253) (lf 1925323) (lf 95118293082253) (lf 95118293082253)) (node (lf 53328528744465) (lf 3260681) (lf 53328528744465) (lf 53328528744465)) (lf 9150449853405433495704) (lf 12396716473472877395984)) (node (node (lf 792713258540826760) (lf 2007157) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1035927981531652230) (lf 3408169) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 35738356244511) (lf 53332287234073))) (node (node (node (lf 11074117765) (lf 139103053717661) (lf 11074117765) (lf 11074117765)) (node (lf 7969822190145161576584) (lf 14020102025499227619420) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 131404458746023) (lf 3391829) (lf 131404458746023) (lf 131404458746023)) (lf 116561655931012)) (node (node (lf 7379454317793767399556) (lf 843877) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34636696870935) (lf 141304359002353) (lf 34636696870935) (lf 34636696870935)) (node (lf 93696104730989123407757334) (lf 3252619) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14832738507)) (node (node (lf 25839664226311) (lf 16174915757) (lf 25839664226311) (lf 25839664226311)) (node (lf 123705863938201) (lf 3522833) (lf 123705863938201) (lf 123705863938201)) (lf 16845873339) (lf 7852433477)) (node (node (lf 99516339658901) (lf 136355885252788) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416589993) (lf 3359023) (lf 12416589993) (lf 12416589993)) (lf 106115691405471) (lf 119311307448473))) (node (node (node (lf 11208302727) (lf 69825364451359) (lf 11208302727) (lf 11208302727)) (node (lf 120407060603019) (lf 2089087) (lf 120407060603019) (lf 120407060603019)) (node (lf 97318390276241) (lf 3342685) (lf 97318390276241) (lf 97318390276241)) (lf 118210990497927)) (node (node (lf 11476885643) (lf 1958119) (lf 11476885643) (lf 11476885643)) (node (lf 87421577519247) (lf 141303419248833) (lf 87421577519247) (lf 87421577519247)) (node (lf 31339772715033) (lf 3277179) (lf 31339772715033) (lf 31339772715033)) (lf 113813078204559)) (node (node (lf 113809185431687) (lf 62129856700463) (lf 113809185431687) (lf 113809185431687)) (node (lf 55528894341157) (lf 3522841) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977629) (lf 7986683991)) (node (node (lf 47832447000599) (lf 140204444672215) (lf 47832447000599) (lf 47832447000599)) (node (lf 96218878664843) (lf 3424567) (lf 96218878664843) (lf 96218878664843)) (lf 9371810785588751548590) (lf 6376087579))) (node (node (node (lf 22541129293829) (lf 140202699612367) (lf 22541129293829) (lf 22541129293829)) (node (lf 33537050976269) (lf 141304358887615) (lf 33537050976269) (lf 33537050976269)) (node (lf 1532087) (lf 3309923) (lf 1532087) (lf 1532087)) (lf 13490512009)) (node (node (lf 42333143932933) (lf 16712081577) (lf 42333143932933) (lf 42333143932933)) (node (lf 18144022470681) (lf 3326211) (lf 18144022470681) (lf 18144022470681)) (node (lf 101717107875993) (lf 1179664) (lf 101717107875993) (lf 101717107875993)) (lf 6510207049)) (node (node (lf 9346855575561) (lf 140203907735727) (lf 9346855575561) (lf 9346855575561)) (node (lf 30239321546759) (lf 3490079) (lf 30239321546759) (lf 30239321546759)) (lf 106115557138589) (lf 16577650839)) (node (node (lf 963870386017198214) (lf 13872528070710125068344) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1351112876580175884) (lf 3522881) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 141300197744801) (lf 53332555817037)))) (node (node (node (node (lf 1409359877) (lf 123709890977949) (lf 1409359877) (lf 1409359877)) (node (lf 84122774184073) (lf 140204713140459) (lf 84122774184073) (lf 84122774184073)) (node (lf 61027123585039) (lf 3539277) (lf 61027123585039) (lf 61027123585039)) (lf 55530505150469)) (node (node (lf 92919001325701) (lf 123710025179297) (lf 92919001325701) (lf 92919001325701)) (node (lf 121508719730837) (lf 70927023611969) (lf 121508719730837) (lf 121508719730837)) (node (lf 16443154581) (lf 3457393) (lf 16443154581) (lf 16443154581)) (lf 129207314800843)) (node (node (lf 112710479093893) (lf 16040943787) (lf 112710479093893) (lf 112710479093893)) (node (lf 88521357631641) (lf 3490059) (lf 88521357631641) (lf 88521357631641)) (lf 4094124059) (lf 185823505596500)) (node (node (lf 1220629) (lf 66528306045013) (lf 1220629) (lf 1220629)) (node (lf 31338833174537) (lf 3522857) (lf 31338833174537) (lf 31338833174537)) (lf 35738356146207) (lf 103971162662587912732344344))) (node (node (node (lf 13221798021) (lf 9298167940976811278492) (lf 13221798021) (lf 13221798021)) (node (lf 32437673631771) (lf 14020102025498824769596) (lf 32437673631771) (lf 32437673631771)) (node (lf 8781505959783715651726) (lf 3539287) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 56630687899719)) (node (node (lf 2885787659) (lf 1925351) (lf 2885787659) (lf 2885787659)) (node (lf 52231030431771) (lf 141304358969537) (lf 52231030431771) (lf 52231030431771)) (node (lf 16577405111) (lf 3375481) (lf 16577405111) (lf 16577405111)) (lf 121509793800333)) (node (node (lf 43432789794827) (lf 131957100478636) (lf 43432789794827) (lf 43432789794827)) (node (lf 106113677861009) (lf 3277077) (lf 106113677861009) (lf 106113677861009)) (lf 12550758555) (lf 14564368581)) (node (node (lf 117110136316053) (lf 69827109511255) (lf 117110136316053) (lf 117110136316053)) (node (lf 1400875) (lf 3522863) (lf 1400875) (lf 1400875)) (lf 140200686117047) (lf 136904298930329))) (node (node (node (lf 13355835527) (lf 69825364353055) (lf 13355835527) (lf 13355835527)) (node (lf 837756402579759242) (lf 69827243728991) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106114751733905) (lf 3318163) (lf 106114751733905) (lf 106114751733905)) (lf 1035945575462789254)) (node (node (lf 1155085) (lf 16577847527) (lf 1155085) (lf 1155085)) (node (lf 122606218076303) (lf 9482770504547611443392) (lf 122606218076303) (lf 122606218076303)) (node (lf 35737953542169) (lf 3391869) (lf 35737953542169) (lf 35737953542169)) (lf 131406606491847)) (node (node (lf 96217938911371) (lf 69826438291503) (lf 96217938911371) (lf 96217938911371)) (node (lf 10773348927599102173188) (lf 3277083) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 68723839311901) (lf 6376054807)) (node (node (lf 10256777044238889312262) (lf 140204310323383) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 129205167055019) (lf 3359035) (lf 129205167055019) (lf 129205167055019)) (lf 9371806279240076607646) (lf 14967087323))) (node (node (node (lf 22541666230281) (lf 122609976598687) (lf 22541666230281) (lf 22541666230281)) (node (lf 85837127537679366701088780) (lf 9445881521099734106334) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 3825639461) (lf 3424613) (lf 3825639461) (lf 3825639461)) (lf 972888033719779464)) (node (node (lf 81000833945388945089052676) (lf 136355549855912) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 18144022437905) (lf 3416479) (lf 18144022437905) (lf 18144022437905)) (node (lf 106115288703129) (lf 1376296) (lf 106115288703129) (lf 106115288703129)) (lf 6510206993)) (node (node (lf 10035172900632860393480) (lf 131407411798191) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 56628540203047) (lf 3178789) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472861) (lf 66526963769431)) (node (node (lf 31337759301653) (lf 136905775325369) (lf 31337759301653) (lf 31337759301653)) (node (lf 12684992683) (lf 3227973) (lf 12684992683) (lf 12684992683)) (lf 141300197728433) (lf 51133398229021)))) (node (node (node (node (lf 2483134469) (lf 123709890928845) (lf 2483134469) (lf 2483134469)) (node (lf 119307280507017) (lf 140204578660539) (lf 119307280507017) (lf 119307280507017)) (node (lf 11142328850567594852366) (lf 3260753) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 11953940561512800755716)) (node (node (lf 110511187435657) (lf 141302345474209) (lf 110511187435657) (lf 110511187435657)) (node (lf 8117414157133615939732) (lf 70926889525345) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3825655847) (lf 3178869) (lf 3825655847) (lf 3825655847)) (lf 1053962173398212746)) (node (node (lf 7527046280383705464964) (lf 16980517099) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 88521357598865) (lf 3293453) (lf 88521357598865) (lf 88521357598865)) (lf 8254906427) (lf 14631485652)) (node (node (lf 46732801155093) (lf 68727329300533) (lf 46732801155093) (lf 46732801155093)) (node (lf 1333096278779019272) (lf 3309867) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 69823216705583) (lf 123709622509721))) (node (node (node (lf 2617319431) (lf 69825498701915) (lf 2617319431) (lf 2617319431)) (node (lf 50031738740763) (lf 16980598973) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751783085) (lf 3342681) (lf 106114751783085) (lf 106114751783085)) (lf 12027736550504854519879)) (node (node (lf 80396297311661228071944203) (lf 6778560549) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 86441664369572614550798358) (lf 141304224751841) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12282290327) (lf 3473785) (lf 12282290327) (lf 12282290327)) (lf 1695823)) (node (node (lf 43433863667727) (lf 69826572574827) (lf 43433863667727) (lf 43433863667727)) (node (lf 7084274890716363292816) (lf 3211543) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1548349) (lf 16443482325)) (node (node (lf 810733705035423876) (lf 66528440148023) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 32438613270539) (lf 3277107) (lf 32438613270539) (lf 32438613270539)) (lf 105015911243935) (lf 9150593986187843141784))) (node (node (node (lf 7305658333200028598407) (lf 140202833862875) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 981886983952621706) (lf 69826975227967) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8855234388183685070992) (lf 3473761) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 4899512329)) (node (node (lf 42333143932939) (lf 15503777959) (lf 42333143932939) (lf 42333143932939)) (node (lf 122608365592719) (lf 3195139) (lf 122608365592719) (lf 122608365592719)) (node (lf 66524279119897) (lf 3506557) (lf 66524279119897) (lf 66524279119897)) (lf 999912930287337614)) (node (node (lf 113810124955783) (lf 110621361574202983892762670) (lf 113810124955783) (lf 113810124955783)) (node (lf 98967590600869) (lf 3440925) (lf 98967590600869) (lf 98967590600869)) (lf 68723570745373) (lf 14564384967)) (node (node (lf 118208171548823) (lf 2039929) (lf 118208171548823) (lf 118208171548823)) (node (lf 1417261) (lf 3506491) (lf 1417261) (lf 1417261)) (lf 96718788228421268288241696) (lf 14967070923))) (node (node (node (lf 79791760533807327459983364) (lf 9371954918371161129118) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 85837127663781805736230924) (lf 9445881518900173848766) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7852171301) (lf 3424615) (lf 7852171301) (lf 7852171301)) (lf 50032947060747)) (node (node (lf 95117487743115) (lf 1925227) (lf 95117487743115) (lf 95117487743115)) (node (lf 53328528793617) (lf 3547567) (lf 53328528793617) (lf 53328528793617)) (node (lf 136901614280857) (lf 1638472) (lf 136901614280857) (lf 136901614280857)) (lf 5167980561)) (node (node (lf 97316511015049) (lf 140203773255855) (lf 97316511015049) (lf 97316511015049)) (node (lf 100617059377319) (lf 3309861) (lf 100617059377319) (lf 100617059377319)) (lf 139100905906333) (lf 66526426882073)) (node (node (lf 18143619751945) (lf 16711884985) (lf 18143619751945) (lf 18143619751945)) (node (lf 12684992677) (lf 3211591) (lf 12684992677) (lf 12684992677)) (lf 7121298999747529801888) (lf 53332555767837))))) (node (node (node (node (node (lf 141837671120900) (lf 51132995575837) (lf 141837671120900) (lf 141837671120900)) (node (lf 48932092846101) (lf 69827377979451) (lf 48932092846101) (lf 48932092846101)) (node (lf 25841409253391) (lf 3424585) (lf 25841409253391) (lf 25841409253391)) (lf 9445602263833815416992)) (node (node (lf 110510650499207) (lf 6510338137) (lf 110510650499207) (lf 110510650499207)) (node (lf 103914386186381) (lf 70927023841377) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622741) (lf 3244399) (lf 12416622741) (lf 12416622741)) (lf 12175328513094859710474)) (node (node (lf 86321394720901) (lf 13355992209000575352874) (lf 86321394720901) (lf 86321394720901)) (node (lf 35736342732817) (lf 3490055) (lf 35736342732817) (lf 35736342732817)) (node (lf 9150449853405433594024) (lf 2031736) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 6510157841)) (node (node (lf 97317584773257) (lf 2105585) (lf 97317584773257) (lf 97317584773257)) (node (lf 1035927981531660455) (lf 3309863) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9298023808193998979228) (lf 48933972287513))) (node (node (node (lf 11074084997) (lf 139103322218653) (lf 11074084997) (lf 11074084997)) (node (lf 7969714099905612644488) (lf 68727732084829) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015105904783) (lf 3277139) (lf 105015105904783) (lf 105015105904783)) (lf 117111478853765)) (node (node (lf 7379454313395251101828) (lf 1153045214564941984) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34636831121435) (lf 70926620958785) (lf 34636831121435) (lf 34636831121435)) (node (lf 3691307031) (lf 3342709) (lf 3691307031) (lf 3691307031)) (lf 12249052438445024641036)) (node (node (lf 17043571204107) (lf 15772262573) (lf 17043571204107) (lf 17043571204107)) (node (lf 123708011454623) (lf 3440913) (lf 123708011454623) (lf 123708011454623)) (lf 12819341499) (lf 5973385237)) (node (node (lf 10182981059645284720644) (lf 139104933028021) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11342766217) (lf 3457325) (lf 11342766217) (lf 11342766217)) (lf 69823216607263) (lf 136904298930389))) (node (node (node (lf 79187223900077411688054791) (lf 53332689936415) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 87421711769739) (lf 139104664395965) (lf 87421711769739) (lf 87421711769739)) (node (lf 132504104607919) (lf 3178845) (lf 132504104607919) (lf 132504104607919)) (lf 127007486189767)) (node (node (lf 10403045515) (lf 7986798631) (lf 10403045515) (lf 10403045515)) (node (lf 122606352326807) (lf 141303956250849) (lf 122606352326807) (lf 122606352326807)) (node (lf 35737953558569) (lf 3195259) (lf 35737953558569) (lf 35737953558569)) (lf 61029271330887)) (node (node (lf 113809185431691) (lf 62129856897071) (lf 113809185431691) (lf 113809185431691)) (node (lf 55528357437477) (lf 3424537) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 1761367)) (node (node (lf 30238650343447) (lf 13798705064517816729654) (lf 30238650343447) (lf 30238650343447)) (node (lf 10994736881380184383498) (lf 3473717) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 140200551833759) (lf 6241869851))) (node (node (node (lf 40133852209159) (lf 140202833862863) (lf 40133852209159) (lf 40133852209159)) (node (lf 33537051025421) (lf 115457138711704186634616894) (lf 33537051025421) (lf 33537051025421)) (node (lf 168229171806260) (lf 3195235) (lf 168229171806260) (lf 168229171806260)) (lf 110514274869385)) (node (node (lf 42333143965709) (lf 16711999657) (lf 42333143965709) (lf 42333143965709)) (node (lf 8191210140627843072142) (lf 3285391) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115288719529) (lf 3473791) (lf 106115288719529) (lf 106115288719529)) (lf 6510207053)) (node (node (lf 7600842263877932630150) (lf 132507192058063) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 30239724216359) (lf 3408159) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021037) (lf 14967038103)) (node (node (lf 118209782210711) (lf 113643749955258445950812216) (lf 118209782210711) (lf 118209782210711)) (node (lf 1351112876580225060) (lf 3440961) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 141300197744829) (lf 16846119067)))) (node (node (node (node (lf 9262121092) (lf 105181121517887267174711324) (lf 9262121092) (lf 9262121092)) (node (lf 84628054252196339615170568) (lf 69827243630651) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34637770711055) (lf 3293515) (lf 34637770711055) (lf 34637770711055)) (lf 42336097181701)) (node (node (lf 84122371432581) (lf 141302345490653) (lf 84122371432581) (lf 84122371432581)) (node (lf 121508719763613) (lf 70927023808577) (lf 121508719763613) (lf 121508719763613)) (node (lf 16443220149) (lf 3375473) (lf 16443220149) (lf 16443220149)) (lf 129206509478091)) (node (node (lf 112710479126669) (lf 1925291) (lf 112710479126669) (lf 112710479126669)) (node (lf 53330676293657) (lf 3358987) (lf 53330676293657) (lf 53330676293657)) (lf 9150449853405299277976) (lf 712789)) (node (node (lf 792721505079378060) (lf 68727597867109) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1384489) (lf 3424553) (lf 1384489) (lf 1384489)) (lf 69823350956091) (lf 66526963769369))) (node (node (node (lf 13221601413) (lf 139103053652125) (lf 13221601413) (lf 13221601413)) (node (lf 7969822190145161560200) (lf 14020102025499227619388) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7010555477762724118670) (lf 3359063) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 116561924366468)) (node (node (lf 1138699) (lf 876645) (lf 1138699) (lf 1138699)) (node (lf 52228882915351) (lf 141304359002337) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819308727) (lf 3277175) (lf 12819308727) (lf 12819308727)) (lf 121509793849485)) (node (node (lf 25840603766799) (lf 16980222125) (lf 25840603766799) (lf 25840603766799)) (node (lf 106113677893777) (lf 3178773) (lf 106113677893777) (lf 106113677893777)) (lf 12819325099) (lf 7852433429)) (node (node (lf 117108525703317) (lf 138554908508340) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879653513) (lf 3408175) (lf 11879653513) (lf 11879653513)) (lf 140200686117051) (lf 136903762026649))) (node (node (node (lf 13355786375) (lf 69825364418639) (lf 13355786375) (lf 13355786375)) (node (lf 120409073885339) (lf 70927023726687) (lf 120409073885339) (lf 120409073885339)) (node (lf 106114751766673) (lf 3211615) (lf 106114751766673) (lf 106114751766673)) (lf 127007083520135)) (node (node (lf 13624369291) (lf 2023655) (lf 13624369291) (lf 13624369291)) (node (lf 105014032031895) (lf 9482770506747171700960) (lf 105014032031895) (lf 105014032031895)) (node (lf 66524279136297) (lf 3309947) (lf 66524279136297) (lf 66524279136297)) (lf 131406606491851)) (node (node (lf 96217938927759) (lf 69826438324271) (lf 96217938927759) (lf 96217938927759)) (node (lf 55528357404677) (lf 3162395) (lf 55528357404677) (lf 55528357404677)) (lf 68723839311925) (lf 5973401623)) (node (node (lf 30238650327047) (lf 140204444672183) (lf 30238650327047) (lf 30238650327047)) (node (lf 129204361732267) (lf 3473719) (lf 129204361732267) (lf 129204361732267)) (lf 9371810785588751548574) (lf 6107521051))) (node (node (node (lf 22541666164741) (lf 122610245034143) (lf 22541666164741) (lf 22541666164741)) (node (lf 51129237020685) (lf 140204578824415) (lf 51129237020685) (lf 51129237020685)) (node (lf 12483739828) (lf 3342691) (lf 12483739828) (lf 12483739828)) (lf 119310502109321)) (node (node (lf 42334217674757) (lf 16174882985) (lf 42334217674757) (lf 42334217674757)) (node (lf 18144022470673) (lf 3350935) (lf 18144022470673) (lf 18144022470673)) (node (lf 136901614297257) (lf 1245208) (lf 136901614297257) (lf 136901614297257)) (lf 7583948873)) (node (node (lf 1140973581) (lf 132507191861423) (lf 1140973581) (lf 1140973581)) (node (lf 56628540153895) (lf 3522847) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472885) (lf 9076798002144061472918)) (node (node (lf 963870386419851398) (lf 136905775554777) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11879686315) (lf 3547567) (lf 11879686315) (lf 11879686315)) (lf 106115557171377) (lf 68725987057755)))) (node (node (node (node (lf 2483101701) (lf 139103053766861) (lf 2483101701) (lf 2483101701)) (node (lf 101715094462613) (lf 140204713140443) (lf 101715094462613) (lf 101715094462613)) (node (lf 11142112669538808283150) (lf 3359055) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 55531042021381)) (node (node (lf 110511187370117) (lf 141302345490593) (lf 110511187370117) (lf 110511187370117)) (node (lf 121508719730829) (lf 70926889590897) (lf 121508719730829) (lf 121508719730829)) (node (lf 9002857885867424645268) (lf 3482023) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 120410416439435)) (node (node (lf 112711552835717) (lf 16846250187) (lf 112711552835717) (lf 112711552835717)) (node (lf 88521357631633) (lf 3178765) (lf 88521357631633) (lf 88521357631633)) (lf 8254890043) (lf 1761493)) (node (node (lf 15944596496389) (lf 66528306044981) (lf 15944596496389) (lf 15944596496389)) (node (lf 10920724715757726105608) (lf 3195179) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823350956079) (lf 103972048106303450790821912))) (node (node (node (lf 7231862348606289805445) (lf 9298154428528259072156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 50029859676187) (lf 17249050875) (lf 50029859676187) (lf 50029859676187)) (node (lf 8781505959783715618958) (lf 3178841) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 47833655336967)) (node (node (lf 2885804043) (lf 1917158) (lf 2885804043) (lf 2885804043)) (node (lf 52228882882575) (lf 141304358904033) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292327) (lf 3408249) (lf 12819292327) (lf 12819292327)) (lf 13758931085)) (node (node (lf 25840603750407) (lf 138554170245292) (lf 25840603750407) (lf 25840603750407)) (node (lf 123705863905425) (lf 3293461) (lf 123705863905425) (lf 123705863905425)) (lf 16845856939) (lf 16443449557)) (node (node (lf 99516339626117) (lf 69827109511223) (lf 99516339626117) (lf 99516339626117)) (node (lf 32438747504683) (lf 3162419) (lf 32438747504683) (lf 32438747504683)) (lf 106115691307167) (lf 136903761928345))) (node (node (node (lf 11208417415) (lf 105785658228184424664186958) (lf 11208417415) (lf 11208417415)) (node (lf 981871590655615114) (lf 69827243663455) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 132503030800529) (lf 3375457) (lf 132503030800529) (lf 132503030800529)) (lf 1035945575865442438)) (node (node (lf 15944059559947) (lf 16040911047) (lf 15944059559947) (lf 15944059559947)) (node (lf 105014031999119) (lf 9482761497348356702400) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524816023605) (lf 3416479) (lf 66524816023605) (lf 66524816023605)) (lf 122609439662223)) (node (node (lf 113810124955787) (lf 61029808201775) (lf 113810124955787) (lf 113810124955787)) (node (lf 10773348927599370608644) (lf 3293467) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 33538661785629) (lf 7986667543)) (node (node (lf 10256777044239291965446) (lf 140204310192311) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 129204361715851) (lf 3391803) (lf 129204361715851) (lf 129204361715851)) (lf 1581121) (lf 14832853195))) (node (node (node (lf 40133852274697) (lf 140202699579551) (lf 40133852274697) (lf 40133852274697)) (node (lf 85837127663781805736280084) (lf 9445881521099734106302) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3825639445) (lf 3457381) (lf 3825639445) (lf 3825639445)) (lf 1663051)) (node (node (lf 81000834017446539126980612) (lf 131956832010408) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35736342749209) (lf 3424517) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184565) (lf 1409068) (lf 136902151184565) (lf 136902151184565)) (lf 7583948817)) (node (node (lf 79724190736521) (lf 140203773452495) (lf 79724190736521) (lf 79724190736521)) (node (lf 56628003266567) (lf 3195173) (lf 56628003266567) (lf 56628003266567)) (lf 103915996946589) (lf 53332287348761)) (node (node (lf 48929945346069) (lf 141303956283577) (lf 48929945346069) (lf 48929945346069)) (node (lf 11611234445) (lf 3260741) (lf 11611234445) (lf 11611234445)) (lf 106115288670369) (lf 68725718605853)))) (node (node (node (node (lf 2483200005) (lf 139103322218709) (lf 2483200005) (lf 2483200005)) (node (lf 119309428007063) (lf 1144052860663316666) (lf 119309428007063) (lf 119309428007063)) (node (lf 11142328850567594819598) (lf 3293521) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 11953940565910847266820)) (node (node (lf 110512261177481) (lf 141302345441441) (lf 110512261177481) (lf 110512261177481)) (node (lf 8117414157133615939724) (lf 70926889525313) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7986421815) (lf 3195253) (lf 7986421815) (lf 7986421815)) (lf 1679437)) (node (node (lf 7527046286980976582794) (lf 16175161549) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106113677910169) (lf 3244303) (lf 106113677910169) (lf 106113677910169)) (lf 3959775259) (lf 1744981)) (node (node (lf 46732801187861) (lf 64328208916533) (lf 46732801187861) (lf 46732801187861)) (node (lf 1333096278779002888) (lf 3326251) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 69823216705567) (lf 136903762043081))) (node (node (node (lf 1543626759) (lf 53332690034719) (lf 1543626759) (lf 1543626759)) (node (lf 10404224882845128286218) (lf 139105067049149) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 97318524526737) (lf 3359067) (lf 97318524526737) (lf 97318524526737)) (lf 12027736546106405347334)) (node (node (lf 9597722763) (lf 1603345245796859940) (lf 9597722763) (lf 9597722763)) (node (lf 86441664369572614550798350) (lf 141304224751809) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16577388711) (lf 3506553) (lf 16577388711) (lf 16577388711)) (lf 7449731143)) (node (node (lf 81605370651179753903570950) (lf 62129856929871) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8265006124671624773784) (lf 3277079) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 35738222026797) (lf 14832803989)) (node (node (lf 954862087250813060) (lf 69826975162455) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 58827831877675) (lf 3309875) (lf 58827831877675) (lf 58827831877675)) (lf 140200551866543) (lf 1794139))) (node (node (node (lf 1122313) (lf 123710025195679) (lf 1122313) (lf 1122313)) (node (lf 1286173) (lf 69826975096895) (lf 1286173) (lf 1286173)) (node (lf 8855301943827363070096) (lf 3490145) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5973286921)) (node (node (lf 42334217674763) (lf 16712081639) (lf 42334217674763) (lf 42334217674763)) (node (lf 7010483411371519295630) (lf 3219847) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35737953443865) (lf 3539325) (lf 35737953443865) (lf 35737953443865)) (lf 1071970524325265550)) (node (node (lf 113811198697607) (lf 140203907735787) (lf 113811198697607) (lf 113811198697607)) (node (lf 94569275629700) (lf 3473693) (lf 94569275629700) (lf 94569275629700)) (lf 106115557187757) (lf 16577667287)) (node (node (lf 100615582834823) (lf 66528440393785) (lf 100615582834823) (lf 100615582834823)) (node (lf 24741897609229) (lf 3211583) (lf 24741897609229) (lf 24741897609229)) (lf 11806492703664705601568) (lf 16846151899))) (node (node (node (lf 79791760605864921497911300) (lf 9371954918370892693662) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88521223397525) (lf 9408965512754617893054) (lf 88521223397525) (lf 88521223397525)) (node (lf 7852171285) (lf 3359083) (lf 7852171285) (lf 7852171285)) (lf 58829040082955)) (node (node (lf 112709673787531) (lf 8255299691) (lf 112709673787531) (lf 112709673787531)) (node (lf 53330676293663) (lf 3358983) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288604825) (lf 1671244) (lf 106115288604825) (lf 106115288604825)) (lf 7584096333)) (node (node (lf 97317584773263) (lf 1974385) (lf 97317584773263) (lf 97317584773263)) (node (lf 96218610196615) (lf 3326245) (lf 96218610196615) (lf 96218610196615)) (lf 9298023808194401697964) (lf 53332287332425)) (node (node (lf 31338296188949) (lf 9445854497302812229816) (lf 31338296188949) (lf 31338296188949)) (node (lf 11611185293) (lf 3260743) (lf 11611185293) (lf 11611185293)) (lf 9445602264933595545776) (lf 68725987057741))))))
set_option maxRecDepth 524288 in
private def p700251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bd466a8a32966302cc1308b2f15b62d3c11f851b16622b7c5b98cf319e2065406a823105d60a6c41088150e3a0a6429e8e01061633bc2ed879d03ba13141144e0191060c4c27185da9bff127c683826119e2065406a823105d60a6c41088150e3a28942eb82990a7a1fac059801b05ee0a9c17d8cef034603cc3ce8b2f07ba2b6c5a78bb71bf2090c288857f090608a43b388a89bf32a6c3e8823d1466119c66a84cb15ea37ce5f285da893f0984678819501aa08c4175829b1042205438e87a7093e37cc5448d0b10c622a26fac4af08dd37ce6f982610166006c6fc8adb169e37d458c8ae31bf72ccc0d481a30e220bdc1204df59bf22b6c5db8b4f1be6127c1308cf1032a035411882eb053620543d388210e3a289414c853d0fd637ec3e88a3319aa2bd45f28df505ee0a9c17d823d19de33b423385db098a131c1178dfd813633d26fac2eb093e0984678819501aa08c414d88150f4e20846fa871c9bf7175c0ca80d504c233c411882eb053202cc00d824104860bdc17d851119de03cc1ee857f0906123c114876d13fd37e66f9849f04c233c40ca80d504620bac14d88150f4e208438e801b165e068c17b8df599e621944544df3893e0984678819501aa08c4175829b102a1e9c410871d144a175c14c80b30036118c2388df71bea37cc1ee8a890afe342c29685271b8137de58b8b1915b62b8c5a78b33048608fc38882f7034937ce23f8477093e0984678819501aa08c4175829b102a1e9c410871d053214f43f58a3519aa22a457a886517ca37cc6794df5832a03541308cf104620bac14c80b3003633dc079856505f60c2c2378cf319de079c27882289be70a9c2ed4df195ce2c6a24fc9dd04c233c40ca80d504620bac14d8821102a1c743a382990a7a1fac059801b15022b1c559888f1a0a342c6f68cd319aa2c0457a8ce117ca127c230846308ee37c46f98adb169e32a4121823f0f9a28146f7c5991bdd37ce0ca80d504c233c411882eb053214f400d8b2f034a176c18582f70b12165c6768cf319f2053c1724df188ee065406a826119e208c414c853d033a33bc2ed85890b3233cc0ee82e2893f065406a826119e208c417582990a7a02cc00d849f08ca163c5038df10e2237cc56d8b2f034607fc2ed4df3969e32a412082a91bdd37c60d48b2f15b6308465487150f9a37be5348a671286271a24fc19501aa0984678823105d60a6429e80b30036127c0d481a30e2207fc1218b5315c62eec23385930bb5127e0598b2f15b62d3c5db8243047e119c3e68a050b32299c24f85da9bdb28cc51a8a07140a11fc6f5c72f1bd3090c6f3c1a91bcb2d3c6628b2e9bc716242cc8cf3029e0b9a6f0c7a711361fa26efca9f0aaa177a6eec4b5095e29e26edca93153e342c68488631b85376638e8dc3104234242aa8cf09baf180c30385ad0b6613dc2374dd59baa22a445388130f4d375642f88650f4e370c4554dd39152229c3ed87a69ba3219c4be81530dc5373e2018cf69b9b22ac45481910dae1d8c3ea88809b9724ec4a48d9f0869372619b822c9b07154c6c14dc7939622da2e2c9a5134e1c74237897910c627342e28a7c9b5716fc6d54dc590c6368a6dbca171b6d370e40f88130e39370643189cd14f136e66dc8979139a29da6dfc8270662346a6dec86712fa29ea6ddccc516e936e64d2871d12f236de42e8a7a9b6b15ec2b4846e9b6708946774db19b5e239c45b4daf92e6285453b47a78f361e9a6d6ca7514fa28646d5c5c508dd29be5388a6f086d36a60ca87bf015e36946788da7832e066c6a44da5849a0a6a305c60f0c1635260038d490e29368e4e6876e9b431c0c3748ced1b3f054c6804d9d914e22ac3ad885d0f4f1e9c38e4d6f8df61ba467e8d0110ce25f46b74d9b8a9a15042334d99829605140074d97824a054c15f88551a0136562338bb917762b7c5718b831732365420c841d06f20adc4638a6a9b2b0f1c458890306f229a415b841e9b270f0c099841c9b2301d403b8cf511de33f26c7c8ef19e936366c28cf49b17247445b4d8991ca22da4bcc97312f222da6c3c8670f6222826c2c8ed1a0d359e47588ed1acd360e54f85e29b03263c4f64d7f87d635f65af8d7b992e2e9a6bcca351aef27b46baccd519ae32da2dcc5b919f135ce66b8c129ae3054c0c64d6f8c921b8a6b6cb611ad7318466e4d6991c623846b3ccf500f633f26b2c88b150e1b9c6b1cd091ac324a467f4d5f923e357647088b69ab70ed41f54d5998da22ca6abc3b70839349e4018d271a3a30846aaccc51939354e43388a09aa3204438e4d4f9092342a6a6c8bb07d9352e0038aeb15d135266138d4799162b926a2c9b11a8729d4685492399fe248c6844d419212233445b4d3f89ce13cc2374d3d99ae316269dcd091a73247469bc8e3116d34d64b18cf89a67335c5ad4d3196ca338c62b44ef89f613bc2374d2f91c223946828d071a5b2a944f64d2b8cea234449188b69a531e643d2871c9a4f1fc43fe87149a4b2aa42f14d23864a33b2690c8c309561d5c38a8c23184e2b7c5738cab18d6272449e88b29a3f1ec43da8cfd19de01ec1094d1d8e52268a68dc7b1157a22aa68cc4c103ba276268bc743092a26b21c0ccf5070233e268ac6250db61a440074d1381961a72688c6db0dc6032c34d4d0f8de634040a886e29a1b27b44f1849f1391) (q (ReplayFast.packedGroup 6 0x7f4059801b0e3e1ccc41581a919fe2cbc56d8ad9169e001c01c81ef045233bc0e28e451a0e138c2ee8be515ea33545198e5f8a4639763e882429c8b391471a4e5b992e2fa2722cd6711da23ac67a8cfd09be1e342ef8e39842238765f38df999762d1a2f7c19501aa098467882310532149c237857719ee11c42c48d031b6a34245508ced0a7a0a6c3f581fd0166006c153871d0f7e09045a78adb165e06a43978a350627335457a8be50bbd0a9e6818aa10a7a1fac67881950e3e20ac0d48cff165e2b6c5a78df9047e090429187cd1466335457a8be518b21774103888a83fb09846788231032a0354175829b05320c4c67d857119ee38740fe82fd01d2340c4128cfe83fb387415482a704c233c40ca80d504620bac14c831319f615b42b0846f093215c42ba8d090a7a0a6c3f580b319da38e440a882510421c743a38e471c9233bc0fe84eb0be217bc25a84b11a0e395c6858e3f1c8a396649d8e4119f210dc2188145121e0f6272bc8631cab29e453e8911144107f6059826105d6065406a8cf104620a6c14c831319f6387415382a919da38e4723881510421c742b6856108de15d468481fd1502181422c8d05152e39466838e4d8f4e393a0fec19505d60c4c67d826119e2035411882991c720a6c40a80b31c3a0a9c1548ced1c8e209467f801b1c96181422c8d0503fa34a437d8cfc8403326c1ce81ff95fa2e520fec2eb032a03541308cf104620a6c1898cfb053215d42b6856108de38741538ced1c722054410871d01660aa47238e4919de07f40ff801b1c963934302845519ea0804684853d0fd6393c6838e51098622a41b28863073a342c5ca8ded1ca72bf466f4e519362275c4f58d0b197237b457c8cd89c9f274470b4e4d8ece1d844544e4b832a33c411882990ada1584237829b102a208438e8e4919de1d1c2ba8d09093214f43f58abb159a17d46858d05031e38fc6f68cd316023384534894b1292367c67c4e4989d2078c71d4e4799e22054410871d0e8e15d46848571104a15b42b0846f093214f43f58195097212bc2d885b50bce12ec67c8d0b1c7633bc71e8d071c7e3904722ca83146629a46698e4399c63382720c93b12b2340443088a90eba24dc48686da9c7f281c3e8824316a62b8c5dd8c2508ce067438a4e3d8f4e385a71dc79d045138e66768e1d04c20354175831319f602cc00d8d0305f233bc71680f516e3340c71b8b71032538de22c8e358dfe3412719c7710f1608bc718c09d19f938be66b8cd49c5b2c5c58c8adb15c62d3c59981a3034a118c715c711048538761308cf1032a035411882eb05320c4c67d856d0ac211bc14d8cf30b6638546778e291a060c3470e4e29902a208438e81e710ca0b8a70ecced04c233c40ca80d504620bac14c831319f615b42b0846f19e616cc6818e2903ce0b8c16f887502860524680800f0de638747114e299a0633b40ca823105d603541308cf105360c4c67d82990ada15842378cf30b6638ac70d84b30bde0b7c0a18151029238a2715cced032a08c417580d504c233c41898cfb053233cc2fa818f02920c4c67d819501aa0984678823105d60a642fa8ced19e6050c0a88e29801e389e7118d009bcf379c11f4e2595ea33546f64e238dda064c710c09319f9386e2d98cf10c0a11646828e210faa1c744158e1a9c4308c417281510de6340270fca791a15387622c8d049c371bfc67f4d3d9a7a335270cc1511a01385e4ff873d135d38562d981db09d20b8c1148e138faa1ccc3ad871c8627065406a826119e208c4175829905360c4c6848827105a36d440d8d030e3a0c3c17f831119de33cc6768e0f83b6383c0418149044e1d6c1704e0f83b6383c3ad82e305c212bc0a182251c23023c0074e0f83b608a411384af011e0b7c0a1800e9c1b13142708dfd044937de4e884f10f4627fa189c2eb04c202cc00d83131a060c3c17f83111c162c646fb8ae308c62ccc0d14e0b99da33cc6818a250bae065406a826119e208c414c829b0166006c07a80f30d3e0f746fc8adb165e068c0d284710e3e15fc41885271c131f541728e0782a238163738d009c0327b46834dff92be22da6fcc3dd0d3e33bc6818a250bae2d3c11f82410a221efc2bf883109061ccc1178b71813a129637c8cfc893f299c53488c3138d0c4e0ca80d504c233c411882eb053214f414d87eb0166127c6838a9b094a118c26b89931bf208fc5a78adb16e20c4c57a8cd514690c4e1308cf1032a035411882eb0536208440a871d19e6219414c853d17ca0c4c1858cef0bb607742c482e2862732dc1308883062608044f64dfb8b2e33e26fcc2a7146a176c598ccd519ae2f92252c2610166006c2528b1716322b6c5718b4f1bf5129624f8d0715360984678819501aa08c4175829b1042205438e8747144a175c14c853d0fd602cc00d84a505ee0a9c17d8dff19de068c67680f311322cbc1ee8adb169e2edc6108df904861c5428885230e5e15fc518848319aa08bc57a809b17ca33d427085da894b127c6838a9b04c233c40ca80d504620bac14d82990a7a1fac059801b166206a40d187110e4e1cbc271830b04822d3c5a98adb15c628d45b88bbb19aa2bd45f28cb71c02279c28d84a508cd2cc61308cf1032a035411882eb0536127c6838a9b053214f43f580b3165e2b6c5a7823f0a462cc4701cbe516e7) (ReplayFast.packedGroup 6 0x1294704883090ef316457a8cd5146628d4291899308cd12960ca8cf104620a642ba8d09053615842b6846f19e63854677853d0fd6340c38f8877094a17d4703818e947f2b2471a48778b6608c425984eb05c6341c41d878f1d26222c2918c5f1ad628ca252ce1b1a050a9e676819501aa09846788231053214f414d87eb1a0607f4059801b19f60a9c234846d0932389c684882d105e290c40d8a3f148e33fc38e88771b3e12942c485991a16275c53c88731c09367e5548aa7152a34146838d0b13a2367c2578a771bf725946ff4d9f93fe1d6c46f8dff14e912960ca8cf104620a6c3f582990a7a33ec43b84a51cd2367c2ef8beb15f6317c6fb878f1cd537de445883b1d1638d26cfc2a508da33ec25d8e451a0e138c3c78d9f0bba17445f58afb18be222c41d88470dfe39e453a44a58e8e065467781e31bee341c5538e0d0bba2f9c5f58af915f632e462f84a5095e37ec0d28b2f15b6308438a883f11161dc43c58e31044d37ee55387270e5e222c696883b1d163412252c2290f42129243bc23119e6079c73f8e190b120b8c16f8877029e37ec6854e7f954e2a546838d0b13a221dc2e38a789c3306541188cf31c1e33bc0f3874709323a645a78b5116a62b6c56f8ae3165e32ac5dd8c251c32119c0ce87150f9a1f4474b4e19832a08c47078cef03ce1d1c231852303521e0c70c82e305be20ec43a8877029e222c6808d0b19f2315c4ac8b0119c229a270cc5c71cfe342c41d88451c320b8274cc195046233cc7078cef03ce1d1c11f824108c6148c38887cd03522cbc56d8ca91d2f39fc17188751c093a166718bac9cff12642e385c31a1633e42ef8be317d62c0457d8ce118be299c534888b12aa1e3c4e34e2799f633b40ca80d504c233c4118829903fa02cc00d8a250afe0f740798b1716323a2456d8ae3169e2edc5998e7f0b2a33e421f818f02a6389c6cc4e7f832a33c4118829b0fd60a6429e8aa11cfe090c23387d108ee11fc6c1cd830bb939fe550819519e208c414c853d05361fac231852303521cbc7304d3d828e17be048800e8a13051c049c093001d0a9e67d819501aa09846788231053214f414d87eb1a0607f4059801b1b6a342473d8cf70bde1314241857f0a22149c1538d3d0e2e1c6c418869f01ea14247164d8397da394c5184d3d832a03541308cf104620a646da8e7b090615fc28884c519ee342467d853d05361fac0fe80b3003634f4284c1f10a122a8470582ad0b220ad46c18af519aa28cc51a87d108fe090c739c4671cdb2d4c6568bba9b072a845f28d831d1a3412705c5dd1ce62f9457a8cd5146639b451a4d3d84c233c40ca80d504620a646da8d09154214f414d87eb03fa02cc00d8e0b056a39fc38e87bf04862d3c56d8b2f0346069423f8727146a34f44454e7f8fd61c7c0d28b2f15b62d3c12187d11cbb39fc5194e0b8bba39cc5f281a315ea2cbc66a8adb14662d3c72e42a7832a03541308cf104620a646da8d0919da0a6c0fe80b300363a2407a8e0b0d3e07c41538e638e2e1c6c41845ef9a0633ec0ca80d504c233c411882991b6a3424550853d05361fac0fe80b3003617bc73187170e3620c434f80f5162e2b6c5a78bb71d123a1428d85910486119c3e8847708fe39fc5184e9199fa024c6cc4e8584c233c40ca80d504620a6414d87eb03fa02cc00d8e8519e13a2658c8ae316662c5c56d8b4f047e090423187110351398e1308cf1032a035411882991a0636d46848aa119da14f414d87eb03fa02cc00d8e6303e20a9c744851b055a164415a8e910e3a1efc1218b5315c62eec612846708fe067451a871519aa1ddc74acaf518b2222a748caa10fd633c438f882b19fe3a4c7488d069d271e3c4458c5915ea33545198a351bd31f444c98de89d233a3471a4e8f992e3252746cd6711d623b467e8cf50f1a137c44582111bf2316a744ce891a053a2e42488471a1634044b58a7a9d130654678823105361fac14c8e858a7a36d46848aa11ce63a12743c52314653a165508e6e9cf334044b58d04854f33c473d8cf71a0636d46848aa10a7a1fac1188cf31cf21f5438e871f054e146c11f8b4f15b62cbc0d48e8388ee11fc740ca351cff335457a8e7d97ca178a73dc5770aca11ba73cc2e305ca05240f642a79a062a8429e87eb1ce60a9a731cd03032a03541308cf104620a646da8d09154214f414d87eb03fa02cc00d8cef1c5a382c1528e710ee21ccc38e87bf1cc6146c15a824311162d3c62c8adb15ea2cbc66a8e77834639d623f8a349cc7398c739c47708fe17745988a349ce308a4117804b03dd39be2ef8be515ea33545198a350a4639b63e88dea8bdf065406a826119e208c414c852708de11c42c48d0319f636d46848aa10a7a0a6c3f581fd0166006c2f787170e3620c434f80f5162e2c6456d8ae3169e2ccc0d487110e5e090c2918e61862628c22f7c19501aa098467882310532149c23784710b12340c67d8db51a122a84676853d05361fac0fe80b3003617bc15285cb1cc21c743df881919fe398c7348d9f1cd739146834d9f89c61e3c2ee8be717d62be457d8b4718be0844445805f108e367c0c54e69855e07d40fb85dd1116399e5f58e6598c2317a731c1a3165e2b6c5a782430a460c4c5194e61854a065406a826119e208c414c852708de11c42c48db51a122a8429e829b0fd6))) (q (ReplayFast.packedGroup 6 0xa6c14c857119ee03a467f882b10321c742b0856d08de16cc0f38dea9c672cd4120cd47000d06961308cf1032a0354118829b05320a9c7068d090a7a340c67d8aa1048206943f581fd0e1605cc3838d0519fa23ac68384e30f1e178c5f38beb15f22bec5a38c5f04220abc4454e2797d60b046fbcafb16d9313e439896b0db506961208d0319f60984678819501aa08c414d8299054e38346848aa10a7a1fac0fe80b30036389c6838df719fe20ac40c871d03461d1c5f18be517d62c0457a8afb16ca335462f870b02de1c1c37a8d0519fa340432281a5111620ec4248d0b12d61b6c3478d5c834b2a843938887034a2cbc56d8ad9176e308400387150fa208f4518899308ce2b4e2c881cf0581258e38a8b2f198a3082488c227096608ba0d1c1a30bc6177c388823d08ee126c0d2883188ce2cbc6628bb68a1325a44b188b68347178c2ef84770a36068a1c4ccc5169d02860508cf48483340c67d826119e2065406a823105360a641538e0d1a122a8429e87eb03fa02cc1c488311c4e341c569878f149a24442848cff10321c7411f874717d62bec62f888b0f9a1bd4120885916a233246274e279a060a9c38587071a0a386e4758cfc847f178c2ef84c909aa146c739823e9c331ddc3c187149c1b15f44178cf701d233fa1c4c01b016609847448cf319f60a9c0ca80d519e208c414c853d05361fac68181fd0712341c41884e30f1e24442848cff01f220641ee871d0bc61d1c5f38beb15f22bec5a38c5f111620ec3e681730dea09041088d0116a2070c56f82e305c2313c293816110b215fc52684690b99287e0e182109223340c4888cf09063006c05982611d1233cc153819501aa33c411882990536340c6778a1f1c1a120c4188cff01f220641ee871d0afe07742938deb85c621d437a8d0090631a7c074883119ee1f5473d81db1bd5383668182a7143e33bc1308cf3032a03546788231053637dc67f88190e3a07746ffc2290f421c1c67e4a1f832a03541308cf10462244414d43899a12006c05982611d1233ec153819501aa33c411882990a7a0a6c3f58d0303fa0e2450f8df719fe03e440c83dd0e3a1d1c6ff84c50906178c2bf8be517ce144457a8af9047e33545a38b4f16a62b6c5718b2f15c22eec612800700c238243c1819d0422072c2334e098e2a06a4703c7d108fe28c26ffc3dd1a1233cc67d87eb046237fc2bf85271c0a385c3b0875b05c538163b6876505c537fe29e84711cde146c11f8b4f16a62b6c5718b2f15c22eec0d4800708ce1e0c03084a3099238e42f14df78a120a9a6f5c4af05c537a60d485230e5e28c251fcc971651287e681891190561c0467f48779cb62ca21c4c9dd003602cc1308e8919e633ec153819501aa33c411882990a7a0a6c3f58d0303fa33bc1c4850919fe03e440c83dd0e3a1d1c0ee87a30452131424185e30afe2fac288852715f608fc1718c5f169e20ec43a8adb1116340461b87270dda1e5a284c7011a05129657e8bec87131ccc4158cff01d233dc73d84f103b608a2153c19501aa098467882310532340c67682a70aea15842b68d0908de0e245408a9d15322a1c6828d071a16116427585b50c090e261308cf1032a03541188299054e15842b6846f093215d46848ced0a7a0a6c3f58d0303fa02cc00d84a51222287c38d88310d3e03d458b8e2d15b62b645db800700720e242fa85091a0e1e3c43b8a3e9bbb146c2334a3f911621244238d0b1a02064c0c78ab9028e341400787051c4114260ca8cf104620a642fa85751a1214f414d87eb15922ad46828d0b109237b466a8af518b2222c3c686f319fa064c0c785091a010e260e2871b08de1fac1c48d070f1e28fc6f48605098a139c25a8cf500ca08445a38af918b6222c41d8849108e342c6808ddd14fa25c45104de9888a115467c8cf509ca367e0328369042235ae1ce8d319692290e64b8b90871300e43f589d109d6385c3b88761147e1814261844508aa234c1c44a3f8b1216c42da8cf91a1604dc42482c11a62222a50fc91119e2065411882990aea342429e829b0fd6340c38e87bf103233fc52185f1147e341c6b5878f143e316457a8cd5146628d429189931bd535ae51f8d07032a33bc7198a1f18b22bd466a8a33146a148c4c981a3848637940d14a43832a33c411882990aea342414d89110e3a206467f87d90faa15842b6846f0a7a1fac6818a4319de2dc46b58d070f1e367c6fb8ddd18b238946854d6b96e213ac6cf4b719a121fac25785b50976342c4248ded19aa2bd462c888b0ee21e3c70b8d06948733c40ca823105361c7440c8b7119fd2446678819504620a642ba8d090ada158429e829b0fd6340c38c871f105633fc5218d6b122228fc683878f143e316457a8cd5146628d42918de8943f222c42486ff1a162ae4682491188de34243f58d9f09d612d4683878f1222316457a8cd5146637b450085231a163a4c41d8ddc922337dc4458a1f144220ec4888a7c9b3f38dc3024d6b99e20654118829b105633fc5b88cee948f2b6c6108714948733c42ba8d090e6615842b6846f0a7a1fac0ca84b9095e16d42f384bb0452342c70b8cef109237b46838cd50f1e3a52252c19501aa0984678823105320a9c2ba8ced053607f4059801b1d1203d434f8e63032a33c411882990aea1a7c14d85610ada11bc67985b31a06) (q (ReplayFast.packedGroup 6 0x98467881a5032a03541188ced06620a6c4138d091042205438e82990a7a1fac0fe80b3003633cc43288a90ec20b8c2c485dd1c162f942918b729d1733c40ca823106620a6c41088150e3a1d1c4138d09053214f43f587a7115220ec432886310c21d946798d0b1a02166458d8e17098a17745f18e7f160207cc1534e179c2e123c4ff4e7f8b32389c5f18be716022be45b28b470582126c0fa8e451b05389e10381f71c4e177273bcbe31c5b338c5b24b1b824a04f40c7844919f103ce1308cf1034a065406a823119da0cc414d88271042205438e82990fd607f4059801b19de38b43ce80f307ba39dc45441a383462f9457a8cd5146a11fc58d8e6e9cef342429e8cfb032a2194431876719e6342c71d8a890b3213142418e0b0a2215fa739c9251b1139ae65589c69cd3090c739871486fb33d41be8cf89ccf248467b4e3595c2001a715c887000d38062d785b508dd36be4758e00906311944184a6f893629bc56d8b2f1b5a36bc23b847f042228c40e287d11c37001c1218e199cd62b820d2c1a51a06381e3808de89bdf1c1c6afcd5f19fd37a667f870b0e0e357e6828d5f19f925864b08967116d37762b0856d08dd126e0e382c1093608426d7c46703522eec3888ae316a6090a6d6c4631bd129be56c8a6f000e146c0e2812b0581353e4948d049a73138c2ee4b1b8a3616445378adb165e39da537cb4f176e090c70384669063148c7228a30854f2d9416041a5834a340c0fe826119e202cc118801b032a03546768329065e0c5c6778cfb19e60a9c150883115022aa45508aa7152a34146848d071a1636d44e78e5b1c3603d458b8adb15b2001c0e2853d1a7233d426f806504222d1c57c8be70bb216242ca8cf912da28f453b48878f8e1cac56c8e7f15c120c61308cf1032a035411882a705420694676831719e60cbc67d832919de340c059801b1c5620c4352872b0f8e03d44078b1b1916312a418c26119e2065406a8231054e0a8468181a519da0ca4677832f19f60c5c6798e2b1a1236d424c857b0a7a07f4059801b1c6a341437f86f30e0a03d46808cfd162e2c6456d8ae315b22d3c5db8c2119522ccc00381c51062221c5f18be717d62c0457c8afb175a2d1c65c8c5f111620ec41f82b3056a210c1218e450a3e353c537821113da00f46838417139e2aac67c897d1b5929be27184df1cce341a443c5e30bbe13546ee4831838a1c1467e86f31a0233c46da84990af614f43bb87830f1e081c10288871c3220c40d48d070fa22f8c5f3847b16022be45b28ce1171e29bc6f78d0a94df273c5558a6f058216242ca8daf19f129be0928137008233e41cb8dab12fa33d453b8dad08860df45374e3584c233c40ca80d504620a9c1508d03034a33b41948cef065e33ec18b8cf30a7a07f47458d0b1092166473485df17d62bec62f8e3511153a2e1308cf11c5634246da84990afa33dc2bd853d03fa02cc00d8aad1a7233d426f85e317c62f945f38beb16022bd457c8afb175a2e8c5a38cb918be396c445883b108e0abc41f82b3056a210c68082111c8a25ac032800715c22b8c5a982430a3e0f9c1c989ed082e341c67c89cf1b5920c62f185df09aa146c41881a89d131f1c3958c21184a39fe56d8ae3165e2d4c71b4e5b8f1a1e3c72ace5519f938ae29e8e5b1c55398e68284e309be363271ac78f1c69360e2cc8e3f1b05396e13080b300361fec3ff87c701ea2c5c58c8adb15c62d3c5998e378486118c0d442a7834a09846788ced065e33ec68182a715522a845538d051a12341c4178cff1c371be470d4e0d925633da37ac07b04210a9e1308cf1034a1fac676831719e60cbc67d832919de340c0fe80b30036396c28a84790dea0a9c6848467105a20bc40d8591099233fc38e86ff0dce1be471b8d051a0233f43228e631c1a222a739cc251cd732b45a94e6791e233d272dcd03034a09846788ced065233bc1978cfb062e33cc3f581fd1c563424416882f103633fc38e86ff0dce1be46828d0119fa191471b8e5b0bc62fac57d8c5f1116398e41d88491a1625ac627890d1a21396e2718e5591d6341a71bccff0dfe34143c781f7110e38d67468d069c5707f413080b3003638d42f18be515ea33547158e751c6d330e6628cc29c5707f42f18beb15f6317c13080b30036222c15a8e0b08ca38aa71bc78303522cbc56d8c211c321f445194e358992135410389d11c57148c28d85df17ca2fac57a8afb19aa317c518888b10863912153c4790a2a0a9a706ce670bc137fe67a88f119f936be6d78d889bd72edc2334b718a36274623382a7976e2eec56d8ae3165e2d4c15346f584c202cc00d854f0aa6150c0798b1716322b6c5718b4f16660a9e71581a8834b340c0fe826119e202cc118801b032a035414d82990fd614f41538e0d1a1206942b885610ada33dc23780e9093233fc41588190e3a1d1c6f58cf31bfe274438587070dea341467e8d011c6a341c3c78e371116316457a8cd516e239145188a011c7e342c55c89d710e629e2722c47f0e5e06a45978adb176e3084233823d0e292dc61308cf10ac215b4237853d03fa02cc00d85e716e138de41d88491a1616d455c89d712d629f271ac4eb15921e7c72749d188de34245408a99150e341c68584eb13a216d4727875b1ca937fe0ca8cef09d2078c6ff4deb84c233c40ca80d50462) (ReplayFast.packedGroup 6 0x2f8c5808ce11cc2389c10881c5055e001c56e8ae115be2b8c6558b531cbe127a702c0f3034608fc6798d4f1a1633ec2cc89dd188e07f429e85dd17c62c046708be715f22d1c6f0826119e2360c14781a50166006c7028dad97ca2bd466a8be316022d9413080b3003601847158dac9c0b3984728872b8e561f1c7074de183fa0984059801b02560aac0b682b3000e084456c8add15c21c9c56d8adf15c62cbc6558b530352118423182430e261f4424f4c4793ba33ec11f8cf31a9e342c2cc826119e2360c147853d034603cc0d281fd016608c400d84c909aa07d4702857d19ee03a42ef8cff17c62c045b28ce11ca60b0441d88a1188e28f46f04e5393a2148c09582b3000e299c5348ad915ba230c56d8adf165e32ac0d4870f138d381667d81a3047e33cc6a78d0b0b3214f40fe82610166006c6848db10bbe08f626484d513a208f40fa859917c62f945808af516ca33541608e0510a61cac707ce890e2936c60798cfb03fa0984059801b0256001c2ef888717da394c7024d4f84c233c46c1828f0a7a08fc67981a301e633ec0d281fd0166006c5998d090afa36d467b849901d233fc70785890a360ab42ca89d119f211dc23f847b0bc62f9c57c8b47171e32e46d88d071a9e08144f64d4f84221dc445088671a021bdc6a74db1939e36c467a8075073d383e079826119e22ccc6848cfb1b6a12646c1828f0a7a08fc67981a3034a07f4059801b0bbe2f8c5f38b0115f22d945a38cb91d16341c2718e0f1d0601840f98205000e0b0456c8ae10f9a2b6c5718b2f16a6090c23181a90e5e27b2741c5df17ce2be465c8b471d053a2e13081a501e633c46c1828f166634242be8cf701d233fc4948d051d0f1c2437b8d8799fa361c6804e0f82da383a741c4e31c1e382e7308e451c4e27b2623c7a70f621a3467e86f11a012cce0d2888304c202cc705872b0f8e2ccc28d8243169e2b6c6238e82989332fc5a5cc6116952cce11f8cf301e602cc00d82611c16221c003812b0346018439587c71d121c5429e8cfb034a220c0fe8e6109aa06a45998ae318923a0e352880c9cc307242ee8be317ce2c0457c8b65168e0b043a482109c1f0aac0988e0f042139462ee8be715f22d1c5f28af519aa2f8c5808b6514de389e3b88e271c4b20ec4504a6f84220abc5374dad83fa0984059801b00c205b40f9800705822b6457087cd15b62b8c5978b531b5a090a707cd010ee2354a705c53d047e33cc67d81fd04c202cc00d8e0b0a36164474189d096af31545ab4e0b84c214f40d18cfb03fa02cc00d85df17ca2bd466a8e051466148c7054e058992135474389d09b0708fc67981a301e633ec0d281fd04c233c405982310036065406a829b05321fac40a8827104a208429e871d1a1233fc3a380e919ee15dc73d84991c8a38146858d83098a3942702c26119e2065406a8231053203cc0d2829b104a33fc0748cf71cf6208440a871d0e8e209c684853d0fd608fc67981a319f607f4059801b1c2e275c7468d070b12138c749423f81e633ec0d281fd04c233c405982310036065406a831b05360a643f58827104a14f46848cff01d233dc73d8e290b12171c6858e250bbd068e0798cfb034a07f41308cf1016608c400d819501aa33bc196829b05321fac40a8827104a208429e871d1a1233fc3a380e919ee39ec0f18e3b098a13c425a84af1a0e38a47468a9b19e6342c2cc8e9281e733ec0d281fd04c233c405982310036065406a8ced06620a6c14c87eb102a209c410853d0e3a34243a380f31502068c11f8e051a16166470784c91c8a38fc7304e0f84c233c40d2819501aa08c467683310536208440a871d0e8e209c68482990a7a1fac0fe80b300363a4a702c19519e208c4198829b1502208440a871d0e8e209c68482990a7a1fac5598d0709c63a4c2c88de79c8a3a0211fc26119e206940ca80d5046233b4198829b104e342414c853d0fd607f4059801b16e6335457a8be5047d2dce51a8a3308fe1cbc2918de68347065406a826119e208c40d28ced06620a6c4478821102a1c744138d09053214f43f58cef16e633cc00d80b304c22a040fe81a296e7383c0ee8e3b05c6120c293846e81e7098467881a5032a03541188ced06620a6c4138d09053214f43f58cfb03fa02cc00d80f316e6341454f8e051a1637b466a8af517ca3a2c2cc85de9ca3138c7284e8b83fa0984059823e9c0b098467881a5032a03541188ced06620a6c4138d0916e6341454f8821102a1c743a382990a7a1fac0fe80b30036218c7028e171a0e138c7378e930b1216447468e45136228d46ba89e69cdf1dc44544e178f4e273470b8e8d1beb120c2938df49c0b098467881a5032a03541188ced06620a6c41088150e3a218c4138d0916e6341454f82990a7a1fac0fe80b3003633cc11f8be515ea335451a8a3308fe280473785891c0a29e25b9c1a504c233c40ca80d5046233b4198829b104e342441088150e3a2dcc5448a9b1a16341c43187a711512dce0d28ced04c233c40ca80d504620cc414d88271a120a6429e87eb03fa02cc00d8e8b1a0e138c5b98e951a1616642ee8e259c4a2f9274ac1a504c233c40ca80d504620cc414d8821102a1c743a388271a120a6429e87eb03fa02cc00d886311521d7c74685891d2717745f28af519aa20c47054e8d90c629e42968e5696e7)))) (q (q (ReplayFast.packedGroup 6 0xa3c5408acb157617d451a8d071a16063c0c98cd500be2bd45a28093055a392a049c05f00920abc42a82111a021e440a3809319f90a3e678819504620ccc14d88271a12208440a871d053237742b6828f1a1611dc6838a83032a33c411883330536205441382990ada3774410871d08ee341c1478d0b034633cc7248cef1a1214f43f58a3519a633545808af519c22d146488831031e064c02f8479055b0ab42d3821119f21e447484831888a116467c8d050e57252c4c04479832a33c411883330536205441382990ada3774410871d1a121d1c7248cef09320a3c6858e3f034633cc2b08571104a063c23c8d0110aa391c53486050962396223cc15310c233e47378e4104220abc53444778f4e13ac727428f9c02275c746423d846233c40ca833305360a646ee81a319e6208440a871d1c9233bc24c847713a2146c11e8acb157617d46838d0b0326063c272804919ea02440078a811c9621540a38d00847b13141188cf1032a0ccc14d82991bba068c6798821102a1c747248cef0ada209c7268d0709ca33d422a86051c8e16d468588551a02064c0c780851a79068e19985b31c5103ce0d2826119e208c40ca80d5034620c444e82a101e605b65208d0881e70984678819501aa08c40d181a510622274150853d063633cc23c8cfb01e608f4683828f150207f4059801b0bc62f945f38af515f233545a3816d0a360ab42c889d108fe28d4443872b000e1df4623416d83462a0467d81950462098467881a501e608f4683828f01aa20c444e82a10a7a07f42f18be715f22d1c0b6831b19e611e4059801b1b5a39843958e9282db098467881a510620c6c6798479032a08c467d80f3034608f4683828f150207f4059801b02560aac0b682b1000e0844443877d166520c60ca823104c233c40d28cfb01e6068c11e8d07051e2a040fe801b01aa0a6c14c87eb102a209c41288210a7a342467f871d01d21d1c67b8e7b0932379c1308cf1032a0354118829901e6069414d882519fe03a467b8e7b104e342429e81a30fd633ec11e8d07051e2a040fe80b3003633cc71485890bba2f9457a8cd516e511e60ca823104c233c40d28cfb01e6068c11e8d07051e2a040fe801b01aa33bc196829b05321fac40a8827104a208429e8d0919fe1c74074874719ee39ec24c81e31c7612bc7148de719e50a3e06a84c509c633bc196829b053220544128821113233fc38e822901d2078c11fce7b19ed08f60d18a8101e633ec0d2888303fa098467880b30462006c0ca80d513ba2af45638ab31a123414685823f065a0c6c44e8cef19e60a842cc853d0bbe2f8c5f28be71b5a2c0457a8af916ca338466a8b47047a378473087090e5639fc4188a6f0f9a090c3938793169e331461b423d83462a0467d81fd04c233c40ca80d50462069411f889d054214f45598d0b063633cc2cc85df065a33bc55e8d090166006c6d8823c847f03cc67d81a503462acc6858abd1a122a040fe826119e202cc118801b032a035414d82990fd6209429e8cff01d233dc6f68e7b19aa126457a8be50bc6177c23b8b70834703cc67d81a504c233c4118819501aa068c11f828f0542224440a8827104a20846848cff0e3a2a2454f80e91a16341467b8cff0dfa1bac67e8d01124219144b58d10851f09846788cfb034603cc1478d0715362a946848d050afa33dc0748d60851f098467880d5032a08c40d28cfb034608fc14780f3148a34242be8cf701d233fc49484791a092b8e46f88b6948b069467d80f304c233c406a81950462068c11f828f1512342c54f8d05148a2b8c67f452d8a5a149c53b4ae391be0c4a522c6eb0dfa361a23cca931d0e342a189c91f116d08fe14d8299102a209c4108d090e3a2a2454d8d0b1c2e341a0d1c1a319f606940fe826119e202cc118801b032a035411f8cf3148a0a843f58815104e2084684871d0e8e0c4c23c851b0b2239144e8854f1d0111e667d80f3034a0984678819501aa08c452282a1003602cc0fe81a3047e33cc3f588271a122054410871d06261d1c5998ae308f217826c1c8e31a9f248445b4ae3834608fc679826119e2065406a8231148a0a843f581a5104e342440a88210e3a1d1c00d80b303fa33ec1898e9288f3145423c89d1038e2f8c5f38b0115f22d945a382c10f9a090c5a78b5315b62b8c5978ae10352001c3938c4780c20842599c0f319f607f413080b3003604ac155816d000e178456c8ae517ca2f9c56d8ae715ea2be45978c2719aa2d1c10887270352153c70443138e8e132426a89d10a86146c1898830948b360c11f8cf3034603cc67d81a503fa09846788231003614f41478d4f1a1616646238d0709c617745f18be517ce2c0457a8af916ca33545a38a45166634242be8db519ee12640748cff1c0a01dc0f98cfd058220ec42a88a11a0234a43468a3d0fd138162cc84e30bba2f9c57c8cb91c15291629e81a503fa098467880b30036065409582ab026205b400382111a022b6457288870ee21df43c4879115b62b9c67e8b2f184e382438a88a11a121efc430857d0e3a33dc0748cff0c4629143a24c4799f608fc6798d4f1a1616641308cf11b060a3c29e81a301e606940fe80b30036277462385dd17c62f9c5808af916ca33845a38de11c0a34246da84991c1e01dc0f98cfd05821ec47124e0f8b3217745f38af9168e) (q (ReplayFast.packedGroup 6 0x3b2e5df8c5518513b262aa8ec795363b1627085e29d871b9467f4ec1886e33e275fcad9000d275e4eb841c8acb15946808921116e24b467f88e11d7b1b9467e45658e32159419b817b12c23aee4968921116e238446886df0d363ae6005800d015115966a785649d6f21dc0ba4eb18aaa2a242ef4e7b8016003405345098a1233e22e1ccf90b7a170a5c4c60319f513c627884fd08dd2cb657e8b2c81330264046800e886710cc67c40a59b060292489cacd158e33ec2718d068c571b7437189130d350b4e3c88a8f015b084c70e85e0814b029413f80ad035e353c05540ad814a09fc16980ad0e8a19c43154439887233e2315c0ad014a09fc1698745005224b431542d38e3234a43d480aa84ff04345c440a5814a02b438c81250092003c0148023004a1d143b887a71a521ea46838cef04fe0c6c14d82a305a60b3416a853d1cf615dc2be85711a1233ec54d84e30aca02440a78151114e143c67c8d01156e342c2cb89590bb62f8c5f38b0115f22eb465c841f13d623be1b289b10985159667e8ced125a1bf467f427f815a0294024800f005200943a287191a52008c13f8331112a05940b1896f0e321c5c49689271242344213fc29b0546159412e40a58e321c5c005810104fe02941988b8905360a3c0a387391156228c55b8880814b040413f88ef01493a9e16082bf038a386a70cce19000d3a966568ae09cbf071c0e28d46930b263c51a48ef865a06bc14d40a5801a002c47780a484ff24b408080c71712003400587191cbe34a413f898511df23bc05149858e3234a406780c7015a0cb40d788ab0e8a199c4c286de9cbf003400580ad014a1ea40d7862b0e892e262298ea484ff091c006800b015a1c6438b8e5f156e220413f87451712228a13fc27f1145397e0568e5f0e8a09fc4554e5f801a002c4558b8986620cb433880a491db21ac55b8a78815b3a9c3a180ad065a0a8c39b88ab158e2e22475cae71cbd124e75885da815b1cdc0568ac711560cc447688eb015502b64c48492815702b400480aa89273a9c3a187191712124a75ac1d71d671c5459e8ead9992308a574c8b315d2001a752c331031d124e1508ead019a100c2498ea49d6334647554eaf90762154451831b19e53ab615082a3063609742358ea49d4f3a9c011810d1b0602b46a7c8e11a9d2e26247857d13552bbe5778b889d5729a45358a03140a3aa64da89b31c093a9e0118101001e0434676811919fe022c7284ea5925626aa751c37b08ce2e0c6648bb89d4308a4117804b012b008c0074089811202540074e9f845233ba74ec3f708653a6e19088691145381638a88b31c0a309a74cc3270c093a5e4358a7a9d2b29ec6854e89951215542f14d55864a22a2446ccff19da35544468e889d2715641f64e9186ce168c20f4e8d876e167420e4e8999e63a2467d4e8b87721072744c3271d1234a47284e8990be229a446c88d1aa93a0e0e58369099a12b2740c55f0ad611ba446c733111a33cc67d832719fe34147408d071d0634245418d0b0b763a2438e87d90fb629ec53c82e312ca13044ec4e898b761ccc44683270e361d843af88371c96395a741cdc30f323942740c7b11ca31bf467e4d5599e633ec1938e5119fd2cee4d18d55167539fe30386030b5a34fa72fcc6b116539662d984eb0c09394e63488b29ca31bac4548e4f90d23402726c4f508dd392e2d6824905c539262d986049c8f08a401281af036a029c00680491c7539062b185ad0c0138ee12d846f0b660b7a719c18f0326050c13048299052205c38e4e2b8116025c0074e2983522cde5758b369c4f190c0038bfd19922b7247bc38f11ed2f065e08e258e2a2bbc6154e1795ce38465de846694fb29f46854d479a8e119a636c31518d934f66828d3d19f935c62218d709b0f110c6c3428f82860a3a707c97519f1382e57e8b6e95db001c5778aec92ef25dc6854adf95be2ff22e1c5c308dd382623388b3177a38166458c6a9b630c5c6d849d793ae2eb22f7c5ef1a0d32265738c889bdb0c5c6364d47800e351c5de4435886a33e26f3c4c103d931b6123829a94ef29dc6854ae995d23154636452d8a5a342a6f0c31d1b6305440c54dad863a361e0a781889b0b0c740794c079976301a6b0c7cb146508962958329048e092c23c822f044a07640ee81db001e1c742378735091600da69ec8ef11d633d42708d06966733d42718b32939b2734685492f925e33da68cce4317c525ae67f896b19ed311e71981a696e738b45914b7188ce2bbc5e04b339b0a341256dc2bd057e00fc0038ad915ba2b6c56f8b2f167a069c38781d493a31c9c3ba89629073274415c483590721c6441a496392c6069a58bcce3182d29be07b8a45800e2c5c520ccc515b1275e6718be293a32d945808be30bbd25ae4968d04925334146848d0711be362a079c0f30106064a2c3c58708d6160a493c8d10ca90f3e1e78cf891e3249c67b45ef91e217bc67e48878dba34022f7c8ed0e0a341223cc0831c2108f611e8e708347068c67742ad86ca107a147c149001d098604285ee847b1ccc38e41fd94f229ec46a8d1883471e8c0ee822881e7063c0c981431c21024e00d819501aa08c4059826119e207f40d280f306660a6c14c87eb102a209c41288210a7a15c46ee871d1a1233fc67b84991c921d1c0748cef19da068c6798e45047a) (ReplayFast.packedGroup 6 0x20be684882f19fd29e653c8a7b13963c3e48488b685c70b8c11682e7018e38aa220ccf5088233e2786c7a90f3a1c72785c07900ea33f43d9c7b319dd3c2650a897114f53c1e3d888a89e0b0ce43d98f03915222ac4308dc29e0311ec0d34eff90461ecc19c88aa9dfb13dc275846e9d5b26d44d986410e2a3ab45fe4efb89f206b41174ef99322263c7544b2b9582370c4534b0f824e2c3a57dc6ad116e233436d4ae7860201d4072855d02ea2b9c595839d15f62e4a57ac99103361e2457a4c2796b6335c5a24af5842631244f64aeb8e2a39fc613837104812b9e180807502ea2c9457a8b5b04f209f411b82350336066438a8c2718522b9c5758ae5177e001c1b68466961f035c1198175017a2c8c6718b0e9def0dac1b48ae88dbb1a4436e4ef593023aec64d8e9115fb2bf45da464d8d6a042c07f800f010e193433a4ef1833609f2777c68f0db93b8632286dc9da305d413e8075032a089e1138cee9d9731845954ebd9ca227944f184dd0f122c0275dc98119222bd466a8e9d946628d4730ca07140a39464c88993160139367658466812b02fc04a4d51903a354271dc8cd119e29fa718c8b511e9361645388a9102234a26aac2eb06020c0c1768ced19f633cc22a809f1783064c085828f03212c065e0846685bf0b7c172876703d92be61e585ab0861069662b8c5b16022be45b28b4705760694105492d80920324007407780ee33f443fc8e9116d21f643e871b10fd10de45a8385086210dc06483d892570fac1f683b707760d0c1a38e08924313842f0486989d23932301c7010df238c467645bd8b1216542b5c2df19e5143e0aa82510b7a0b92052ce471a7e157c2d78602813702944108cf11dc2026c175850f1d9e33ec566892b125a15ac677450f81360bac7708d4f014a208467887330a1e15ac4348ced060e33ec5668e3b1dc921a623c80fd1b0915ae04d82eb1dc202944108cf10e661c6438b8cf305de0bc46768cfb08f22b3407e88a91d9a063c0a388808acb181c2b286048a1f33bc6a780a5103a33fc0558733104233c404d830319f62b341768cf31aaa21a474e450d8a1e11a4286409b8e32029440e856b1242026c45b88d11dde353c768456b9bf6026a153cafd1699026e6858d4f013615ac7288ced19fa029440e8cff0e32260c15381771d763af2153c56b054e02943998e5119da3b846a7898312422b8c6838e6119f60cec454883b103a33fc74e818f10d2054c6798cf90b4e3bc2761c4eb1d0115ae1d88d831ca233b477080a50e2e370c3998719054e3b0c19d8e470c0e18144548d0b1d0215ac2c4883b0b6212ec2d98cf91c7a33cc4408d0712c23bc2779c2350466351a778c09b19de353c67e879119ea1394052882119e21c5c6e18d090fd61c7c38c805f1d7624840928049116e02a4460801116d93b9e0e48e169d87353c67e80a5103a1c647738dfb124222dc4688eef1d8634026bbc98f1aee2612777c8671a213b0e40e8ec29dcf33ec6858ee91cc31c5c0528dc31a1233d404d8cef09be20846788555054e39446768d4f19fa207467f87330fd61c7c02f87911cc233cc6aa88691d79398654485990bba2f945f38af515f233545a38cb9130a3b6c4f589b30451244e6138714854f026c6778e5119da3b846a78cfd014a208440e8cff0e2e370c68487eb0e3e1c645408acd158e2adc447889d122633ec6838d0b054e063c01180fd0152013c3158ebc854f33bc67e879119e2155467f805f024a398467985990bba2f9c57c8cb913d626cc1534e6182a23af2153c5991cc217745f28af519aa2614114ce7f1465026e7288ced1dc202944108cf10e2e370c684873f0e66026c23c808f066e33d407e8325031e33cc0928d990192051c67c8d011dce2b345638ab719f6341c7778d0b0aaa1664763822910aa0a9a773ccf319ea33c468487190e2e22a441d88811d9a33ec2aa85951dce341c7778ec704520a9e5f181c316020a9a777c4030906160423685068807100c776c48506c10b861708cf29dd70b8c6794e51814a207467f8d4f1ca13ba66838ee792422b8a772cacd064e22a2771ca831d553b866a78cfd014a207467f84530dfa33b276fc5991d613b7657a823116b609e2050c0a119dd0c961928143031d3b6e0e4877d04211afe35f86609db336146794ed78fee3b4e11b82789c3338641224ecf86060c1c677809b19d902964c380a49cff280c5028e049cdb119c7368244925b0bac18182ed19f633cc495c92b1259223654d888c9c93165c534492d9d0239fa495c4e71c9115962d98e80814b360c38c8565014a34a445540a59d9e02ac2b288ab125a33fc67a87190f4e341c67784e50ee2229c41d80a519e21c7c02f8ed310d2219c6798d0b05da258475d81250092054c49580a919f2342447c80110b4e202c4608b6d96da0b0415f8ed5839208dc1198e178e2a309c64581c515ca001a5b6ca830b4e0bb45b28b6d16022bec5a18cb519a633a4109821113da27ac0cc81c7131e3aac4a78a53116628cc63585491c2d3b4e4968ed19d3a33fa305c2370466182a75ec6e51a013a7675e8d009b77114c74e818e995327241ab8dbb19513b3e2b287a911553b3672384e909ea3a0470086029c8f181c302856b1c01292e5258d089c7739ec3d4871908a23b3416e82db0b5a38ec27a8e469d9b180c74c84e91d01))) (q (q (ReplayFast.packedGroup 6 0x97c152825884af0a9412f8256837b097c0f881bc867f220c12f81f10bae0a9419f42a1854233c214ec29d19e10a6614c8cf085370a6c678429f853e33c21eac3d519f10f661ee83d887a30f4467b43cf879e33da1f7c3ef19ed10162148cf8879b33dc1e68cf887a70f4c67c43d787ae33e21edc40507b510b62168cf8874b0e9467a43a7874e33d21bfccf906fe33d21c5c38f07150e8e1d18cf487070e0c67a4421884233e21c6c40507190e161c28cf88bab10141528a4d0ba90e1e1c78405070d27664ee89d883df0a940f741eb83e20a940f541ed83e207b20f4c1f1054a07a22c2c25f144a0f742c24dab9a1636ac67c4587944a175c12f83dd0b0d142e4ee838f03e2142a283c9dd071e175c28345679a12159c67b455f99ee157c67d43cb99f20f2c67b45639a12158c67d4a1d943a342a127c24f19e1094e1298cf28b6b33ec2da8d0a8b7f342c2df8cf88b9f175c52682a50b9d17962f28cfa884f109c67c45af99f616bc685442b885633e2211c42319f116ae67c85ab19f516c667d85b119f1174620282a5149a175c2e842db85b633ca164c2c919e529b65368d0a85af0b5c67942dd85ba33ca2f6c5ed19f517ae2f58cfa8bd317a467d45d3880a0a9452685d70ba5173620285d7149a17322e5c4050bae0a942e545c99a1633cc2e48cf88b83342c2e08cf28b7733ec67985bb1a1516e667d85b91a1516de67d8cf30b6e33e22d9ccfb0b6633ca2d6ccfb0b5a33ca19ec25f0bae07c40b582a5067937166838d0b1b8a340a36dc6db1a011b8e3718d009ba3340c6858ced19f237446804d0f99da343c6794d659aca341235bc6b719fd345667f8d011a2a33f2311ccff0c4633f2314c62919fd189e3138cfc8c4b33fc3128cfc8ccb199467e4acf944a27744418a4d12fe2b3a56ac9dd12fe220c52685d715a9365e6768d9719f1372e6768dcb19f127fe4ff8d06845f08bc677422b845633ba116c22d19dd37266778d031b9233b22fec5fd19f518163028cfa8c0f181c67d46018c0233ea2ffc5ff19f502a60f88659071e02a247dc38f13ba19644bf88fa8ccf199c67e408d99fa023467a409f99fa33b404f8cf482ef05dc676409799fa025c6774221844233ba10ec21d19dd027667e8ced013a33ba710ce2119d9023e676808f19dd060e0c18cec87530ea467a417b82f633b2050c0a119f9024667a809119d90216676808519e9061e0c38cec81470e3c0f8816b014502ae1c781f102d61964055445d880a25fc0b5838f07ba117222dc38f0bae10141ee897f08b50d861c7836086bf0e3c1ee835e91f3277432c838f11f114361c785d713ba07c428648f5871e27744bf88f49a3f340c68f8d068d571aac67f46998d32340234dc69f0d351a7635e869c8d271a4c67f46a98d5233fa34bc6971a011ac63588cfe8d2333fc3488d00814f05ac32c838f014d04861ee825f0d3e048208dc25f07ba05ac08d411d87ba1a7c0b5811c82cb1af40b582a502c9058e20282a502d6058a0b3c4050d7a05ac0b34189831233b2172c2e519e50ba61748cf285cf0b9c679418b831633b20c8c19119d91b863708d008c5f1a7c31741c184be07020dfc1f1037d18b632c862c8f3f33f43cf8d068f37340c3cd8d0683cb079467941e783ce33ca0eeccf303ba33ba497ccff125e34221fac3f519ed15c667d8cf70ae233c22bbccf10aee33da2beccf119ee15f468445739a1233ec2b98cf6822733dc0898cf0821b0434678411199fe33b40888cf6889b33dc67a844d19d910ee67c8cf7087633d2228ccf719f61144682444f99f633b42278cf6887b33dc67d843d19f1045e67b811719fd0426676810919ed10fe67b8ced087e33e2440c6bd149a0a944404169880a1af415281689b9b340c52682a51b9a33b20c7c18f19d906360c68cec8327064c6764dd79a0e33cc6eb8cfa822b33fc08a8cf0820b33fc0828cf681ff33fc07f8cec821733fc0858cec9ac7358c68247a79a0e1e9c68146b98d7233fa417c82f19e11ab63568cfe8d5f1abc67f46b58d6a33fa359c6b319fd207e681881f1a1120b6684882d19e1209e6788d09104e340a6e1cd091b86340a40bccff102e3422408ccff1022340a415ccff105633c240eccff103a340a447c88f1a05208e67f8d0310463422419c883144a097c419481b9a12206c678481999fe2064678482599fe33c44128d02906b289412f88830d3e20d244ec89d1a0521ce68588731a01218668088611a05218e68588631a052176685885d1a0522464488d02912b2254681487d8d7a220c52682a510f921ee4418a4d054a21ea437ccf310de340243accf310ea340243ccd011a1621e467948719a1621c467942c5858a33ca165c2cb19e50b6616c8cf2912f225c681486b9a06342c4358cf29c9f340c7278cf290cb33cc4328d0290bf33cc42f8d02915722ac68148a39146340a450c8a11a0522a64548d02906f289412f869f106d15fe2eb8a2507ba15fa568ca2513ba175c526897f15a137566798d071a123754681444799f233ec2238d048883110467d444599f633b42228cf8864f33ec67983271a052ad66838d0b156a33ea565ccfb1a0e2b2c68144599a0a33b422c8cfa867733b4681833b19f525d64ba897b116d0436676810d19ed3c4e51a8a331326281c2334f1193d6316c53dccbb197129d653d84bb14e9) (ReplayFast.packedGroup 6 0x239e68388e719e927f64fe8d0693e727cc6834d679a0a359c68348df9a0a237c68348e19a0a238467e4d699ad234122bccd090af233da2b7cd090ade33ea6daccf11b6a34222bacd0919e215d467d428b851633c22b4cd090ad233c22b0ccf10ac233ea6dfcd0719fa34246788ced1b7e340a338c67119f919b63368cfc8f6f33f468387b719dd37fe72a8d0487430e8467a43f187e233da1d5c3ab19e919d633a8cfc9bfb37fc68343b3876633d21acccf506b233da1adccf706b633d2279ccf509e633ea273ccfb09ce33d269fccf51a7e33ea277cd0709de33d26c7ccef1bfa33b2280cd0719ea140467d4d8d9b1a34126b7ccfd1b1e3412471ccf511c6341269dcd051a7633d20efc1df19dd07860f08cee8c9f193c67e46538ca634024d2cd031a1635bc67c408799fa021c676408b99fa022c677408399de020c676425184a233ca123ccf1048e33ca366c6cd1a010b5616a8cf28daf1b5c680414599f20514676414b99f2052c676414d9a02053467641479a02051c676415f9a02057c67c415999f20564680414399da050c679415599f20554679415b99f2056c679414999da0524679415d9a020574679415799e6055c680414f99e633e40a78cec858f0b1c67948219a06208467847af9a0e269468447ad99fa1eb467747a99a0e1ebc67745d799de1ea46814583944a097c1ee85d70b05219e6818d0b10ce3402322cd010c8a33f234ac6951a011a3e680868f19fd1b2e3658d008d9f1b3c68046d18da23402369c6d31a01192667e86491a01054e6808cf902a633b24b3cd0112ce34126e9ce791a1525be6808d0512de33e20b0cd0119f2058467941519a0233b40a88cf292db342c67c896d1a0910962128cf8875f0ebc67a417f82fe33b20bec17d19d90eb61d68cf4888733e467a844319d9114e67b8ced08a63412225ccf719f6112c67a44579a0a33d422b8cec889333e4682844919d9115667d8ced08aa33d22fcc5f919f517de2fb8cfa8beb17d467d45f38be633ea40acd03102a33c2346ccff0d1a3402436cd0b10da340242dcd0110b6340a126c24d19e136966d28cf08d771aec67f4d539a06342c6a98d009a57342467f8d2b19f9346e6818d0719fa346c6844d9d9a16341c6ce8d029b47341c6d18d0a914b22946814dc79a06374c68348a7914e340a111c22319dd1ece67e87b31a05086610c8cee8f4333bc3d08cfc8f4733bc3d18d068f3b340c3ce8cee8f33340c3cc8cfc9a5333f46948d028cdf19bc67e46738ce633f2335c66b19f91ed66838d030f6a33ba3d5cd070f5633f2334c66919f9198e3318cfc8f4b340c3d28cfc8f6333f468187b11a0d1ef6441865913ba07c43de47b983e2220c4ee87b891e323c467f43fb87f633da524ca491a1128ee51d8d08947b28f4684492599ee249468443f387e633da1fec3fd19ed0fe61fc8cf69307260c682491f9a0a247c67f491d9a0a24746844989931234126d0ce671a0904666788cff023233da087ccf119fe043c6764297852e33c21fbc3f719ed0a461488cf08803100467b4287850e33c21ffc3ff19ed040667b810119e103f667b80fd19d90a4e1498cf085130a246784281850233c2083ccf1020e33b20c2c18519d903ee67880fb19d9040e67f810319e1204e68488131a0536666828e0d1a110c6667d8cf3063233c2191ccf319da0c8c67d431f99f633cc18f8cee864333cc67783211a050c766798ced063a33ba18dccf319e20c6c681431799e233cc18b8cec862b33c4679831519dd226e44d8d02866733c467d83331a050cae6788cef065633ea197ccf119da0cbc67d433599da33bc19a8cfa867333bc67d83391a05348e6818d2319e506060c08cec82f305e4676428d851a33c2196ccf119de0cb4681432999e233bc1948cec866f340c677833719d90cc66818cf1066233b2449c8931a0527e64fc8d06946f28dc6844987930e34122f3c5e719f5226644c8d028be317c467d49fb93f6341a559cd071a062acc6854abd9a0e342455e8d02955f342c6818aaf1a112b266838d05159233ea563cd051a0e2b1c6814aab9a16341c5558d08957f341c6848abf19f52ac667d8d0b15623422556cd051a162ab468449f793ee341a561cd051a122b0c67d4ab99a0a342c55c8cfa956f34146858ab71a052b066828d031582342244fc89f1a052b1667d8d09158a340a566ccfb1a062b346824abb99f6340c55d8d0a9317262c68245fb8bf633ea4d5ca2513ba26aa68bc9dd1a2d1eee4ee865903e21eea56bc9dd144a25fc2eb888315ad23ce32c89dd12fe23ca1b1c3dd06c5048e1ee825f02d61a7c0914d2f99f23664676445f87ba0e3c0b5897f0bae117a08fc25f07ba1a7c0b5811e949b368467c49db9a5e33f247bca4d13b51af632c897f11ed195632c86548caf1af432b4d8b9a0a362c68449799a1625e467c493987ba28944bf869f127124c6512897f0d3e24c249bca2507ba1a7c49b4933944a0f744bf8932935f28944d7435d871e0f741ae49ad93ba26b236fc6df1a0136de6848d0b1b6e340a218c43119f10a8e1518cf09b13341c6c48cfc9a231a7c6888d009b83341c6e38d0a926b0f7434f897f126928865128a209a271af46894a23949a288a53fca7f1a1536f66838d0b1b82340a2c0cd0b19f234046de8d0284b7097c12d4429944a097c2eb858084b3)) (q (ReplayFast.packedGroup 6 0x248c45b4f2986b20d0406a8be51e4f335c5d183ec9e4b0d7c1ff4f2387723bda790cd3b06be366278fc9b313d53c763b586569dfb0bac188830905fe3bf40c94f1b90be340a78cc7671b8503ce175831106120c3c17f808301e53c5e3b88791066e22aa079cee501e53c5611882be9e1b04540074f0b95fa33aa784c2a301820a72783c195042527a64d189e89e0b20b440d871c9e0715442f14eff8b12165c2cc814f1d813bf60c88107051d3bee41d8845109205443704eef908a21240a88ee89ddb1c6c3ad8d109dd320ec42286e29dcb03ec083800e9dc31a3c3704e4992b23922245c48309160eca76cc5950bbd3b3e0d68db29d9b091c1724ec390e61c7275ccdcf08663abe0848d2e9d430c740c84e9b8c921b8a74cca8f136629aa74bc9a31483001c5208c9c9d0f241c6488cd71901339665c8cbb19c9366e5de8d9a9a171f8412d4d078dda1be43478cfc9a0333245dc846699fb1b7c3708763124d0e9e34f83a707ae10ca3d5c79f0f561c7267ccdfb14e933ce24a8743037d33be5c486070b5634fa4bacd0112ea33e253aca751a1529e66838a791a150b8e67e8cef05c633ca681ccef1e1a340a6aecf0b1a0534266808d091e12342a682cd031a0e3c1c67e4cfb99de342467e8d0319f63c146804cff9a0234247818d0299ef33fc6848cfb1a0633bc77f8cfc99eb341c77e8cfa99e333c46778efb19e92cae6828d031656342257dccff15f6340236eccff0dba3402676cd051aba33f2326cced19fe193467e487f99fa21fc67a438f871e3bb2441ccfb19ee3b0c683409b9a0a33dc04d8d02834b220c0d245098a123412278ccef09e2341a72ccd0719e6396467d4e819a0a33ec6798ee51a05026667e809919e9355667a8cfd1aaa33fa73dcecf19e9392e6788eaf1a0534de6788cfb1c9633ca13fcd0319e233dc676827f1a0925866808ee119f9223668089611a091a7e6828d3719e905ae0b5869f111a340a315cd010d3e18aa73ccd051dd233da6fdcd0b1bf6341271dcea119dd23b671d8d0a85bf342c6818d0511da33ca0f8c1f105be33ca2e1c5c319e52be667c8cfb15f233da739ccfb1d0233da03bc07719e9029667d8d0b19ea029467b4e4799ee33ec7238d0a9a9f33f46828d4f19ed10de6798d031d2e342a1eeccf907ba10da6ddcd0519ee33b46dd8cf8880733dc1c784028a1f33e42878cf2864b340c679832519d9159667b8cfb0aca33ca715ccfd1c5633ba720ccfb1a1239046794e7199f6340c74c8cf2978333cc67f8bc119d921a6677886919f50226677808919e938c667b8cfb1a163b346774d859a0633cc6778e9b1a01180e3018cee9aa333fc7778d0093bb33fc6a88d0292ff25fc4ee838f1c6119661c7865903e23ae2512c38f0cb205ac73d42a599fe340c6c28cfc844b33bc6798ced044a33c211eccef054a08f223bcd071a0633ec512847695c734145718d0684c333b41308cf488f333b423c8cee98db33c46778c6d19e537b66798cf11bda33b2079ccef19da03cc6794e3399da33d47198cf283fb342c4ee8cef03fa33ca493c659124d36c66768cf319e236c468045ef8bde33d2737ccef1db233b26f3c1f11bcd35c66808cf519da35c467c4d8799ea33e46768d8719e536b66778ced19f236b46794de199de34046768de119e5068e68381a319e520c667d883119d920a667f88291a110a3e676828f19e537666ec8d029ccf33bc1528e70989f34146858c4f1a010c4e682831319fd2c6e6828b1b19d936be67e8daf1a09396e6838cfd19ee39cc6844e1599e633bc70a8cfa9c0333ec7008d0a9bbb33c46ee8cfa9caf342c5128e571a0539567378d029b0733d467b8d831a0924464888cee9c7b396c6824e23944a341c71e8d02847f08fc6784e0f9a0e342c7438d029c1b388c6764de399f2378c6764ddb9bb6340a6c8cd911a0925de4bb8d0092f734044bd8cf892cb34144b28d0a92d334144b48cf89a6b383c68049719a0225c4685497399f225cc6854a739a6a34124afcd0b12be341250dca1b1a1528566848a151a150a0e1418cf0852b0a546784285850a33c20dbc1b719e106ee0dd8cf0837306e467849d393a6342a51cca731a1527564ea8d0a9397342c4e58d06849333c41248cf2849733c41258cf293df27bc68349cf94723422166c2cd19e50b461688cf2859f0b3c679442f885e33e24d4cd07139e342a2bdccf10af634224d3cd07134e34222b6c9a91a0d097e67d856d19e1095612f82a504a90976152825c836706cc67741ab99de06ac67841af99de06bc67841ad99e206b467741b5836a33ba0d8c1b119dd078e0f18cee83b333bc0ec8cf2842b085467741db99de076c67944ed99ea13b467746d98db2340236ac6d51a01192e3258cfc8c8f33f43238d008ca3194468049cd939a341a6dccd0b1a12341c6818db919f1285e6858a171a1125f66808cf912fa342a2e2cd071a1633e468185c51a1129c65388d0a9433342c50c8d088b8f342c2e38cf293eb27d468344e999f613a467744ff99de33ec27f8cf489f7341c27d8cf489eb33bc27a8cfa89f333bc27c8cf489fb341c27e8cee8a0b341c67a850519dd086e10d8cee89ef341c27b8cfa89d7341c2758cfa842f085c677421f843e33ba281cd0719de140c67d49f193e2341a1d8c3b119e923a667e88e919e9239667e88e51a0d) (ReplayFast.packedGroup 6 0x16ec42f88650f4e3e424fec9fd11521b947274f9f86d60e726b3cf731ee211646b38dff1f3a3e6c6c64f9d8326064405f8121001205a27cdc6591eaa063c7ccc04902d1359e6b3805f184224a47b98f711bfe11642ae880b1592260c6c68ae311be196447e890d1ea63d540c78125029a02a47c980111f31359e61089291ee63dc46ff84590aba202c5648193032202fc092814d024200444c18d8d15c6237c6b388fd121a3d4c7c98f99915622a441d885b10c2219c38e873d1f22131467a85111f2a3e5e1a38f519ea20fb27cac2ed1f2a338c5ac8b8b04f20e741198ef69f2b169c1768b651f1e0b044aa81c71c113e463028f9113fd3e4e3d3879b10b6249c36d4f239e4610727c6c2ed1f1e3e346718ba09f2312ec47b4f8f96ca2eb415f841d083e08cc1dd8ef69f1b01ec1f583bb07723bdc7c5c41f175a338c5c5839c9f13126c4954f879f061e9c40a8f8590be229a7c1c8ab1152208440a8f8190ca1c727b9cc2106662b247b98f7f9ef21e9c7bec8151ef7216c4534f79915622a441088151eef218438e4f759ede16d47008ddd09ee181a7b9c6e51bfd3dc637e8dfe9edf18145c484eb1bb93db62a38f6b876e0faa749c3431d252efe5df84669ed3051c0a6800f1dca064c01282989cb3181c72c8ddc9ecf27fc74f81af135d3d961258eea9ec737743004f618faa1f8414e4f5f935e27fa7aec90b1a853d6e38d875b1eb3350c53e853314413d5e0cc819b13413d5601181209ea70d0c26c8e931ea30e7c7a7cba319ae2e3275fc4cd07393a0e0a686549bd733146f54c2191be349c1894bb7998a3afa5a7cbf117f2331462a8c6515b22edc6108b4f16fa22cc00384670e2a09141aa85a113863a0a7a6ccc3165d3c8e20f83bb1e453d2e74f81c11e9308b40128e9e9e8f0ce44554f4582ae1b827a1c7b511553d0642d871c8b6716b42d94f3f8aea0cbc30345b38b6611ba79ec347073d3ce60e482109e670a7c14e802b19e53c965f38eb399762e3a5d8cc971761397e09284130dc220ec5344e4d8fba1b7a6e5c5ab1b95386637186df0fba1a6a6e5c5b108dd35462198ec10a5e0f6269cc7e704b9044e0808113001d342e1738d0b0ad5025602480949a1f3acc0ea43d587aa10c2496c431125a3b02683caf906b20fcc23785b10861325648f869e97db0bd40ba8b251652335c64b8b5b16d609f413c82c10332065c1198e5e968f0afc1608265046a0724109871509b2393227dc5c908710e8669183a10dfe0bac1918d23063a13ec26f83a1030a035408880ff0aa234940078be517d2335c64b8ba3192a1bcc38286491a461bcc1918aa907d626041da893b1a1e0b2c43c8a319296372a2c1c211073a070c1b2805c87430c8c18e84fb0742348c06a82eb168e15546838bed1a4e3b1c2aa880308d62f945f38beb19ae32ec6308b5b19aa32e462f827d032a1be451885831a9d349e37c8dfe97db341c1478bed1a4e39e25f6c55510062a84147878f1a4e03f40078d3918c62fbc5f68ec69a73222c37c86e71076192479d4d278242031437388791ba61b82683c55510062a8426f80d50222161c2f18be517ce335c65d8b5b197209f40ca8a550a1a1e3c24b898d13d9295646f831294632a8426f850d0f1e125c445898d13ce29545184c9f8f1e01ec1088213073e27ac4f684ab0eae066c1a38d271d6a20f641e888a968f348c599cd630b9b362c37c88e089f7348c19184fb15522a8469d44fb9a460c8c27d8c6317de2fb459985550aa234ec37f811089f7348c18e8e1905d613ec445883b051e17346b7869f1a721bb444686f91e66341a2e6c6ff0de61c1407f887f1aa2003a27dc1811a460c740c283a11c320c8c17584711006200469d811101fe15440078b3300722f945f18be719ae338c65d8b5b17462eb45a38cb90b9a0dfc1d984c509f627ac64f89ec9c331e3c3c68dfc8b9b0a3c06a846908d63c941b28e191a76200c13c82311b1a1e3c445883b1e72016c02b82e90b12173479d86c10d86107a79dcdd30dc53ce6007838d01fe031437388dd110d38662388e191e6b1c146fe4e199e6a003c3c784e313d638644f64f25851e035423883b3098a13ec3c789eb13da3c9470c800f1e6b1bfc07f4f259a761a7c69c880311fa09e444587cd1df1386601c8c9f11161c1437f86f3107621fc6a8c6491aa1327e06a880310021ff40888d4d1346349c64f8757199208341088b0b032e1c1403f4b33863a348c19182eb1c322cca790ca0514653bfe43c86e287430c74691832301aa0bac1a08f210aaa3c941ac83a107da2e8c66b8be51c33349427185ee8743348c18e82eb06463c847928f3506b215544018aa106820a3c70c888b18c62fbc5f683a11a7337ec6b7869f0df21bb4347850990f21b821d0c185063a0c8c1758f370a120e8477f8d391b193cde2cb85de9e6b1e3c6c64e19851e20ec70c86e70242223406286e09c33035407f800f0072386466b8be516672ccc2f14e1996b62e8c13e827907ca065c3e6851f01723862792c55510062a841a0828f01aa137c7928e3d0bc62f945f58cd718c22e8c62f888b10760fb407e8111001e1be4373888d1d353c9637f835f02213c866918f210e0a3c92799c8451df63bbc798c68f1e5f194c45b4f2999ae2e8a792c32305d6348c18e8f211e4a0d642a88f291a4a3cb62718dfc9e57))))) (q (q (q (ReplayFast.packedGroup 6 0x190456f8c668c773e3c37e863a9fa3219c45388a90e661eec38d875f0eba350c4858d108c7718ec4c38f711f1e33b448686eb1f993f3e1b583671c113f364338a0f115118ee7c786eb0c753a2e2d389591d163bda31dcf8f0dfa18ea7b7c6071ede181231dc9871f1e3eb445b890f121a362c7b8838501d20bd40d18d6f00ea13945078f79101615747a88345068e2bac31d8dd71f9704947e24aeb89ca2a0c57a8b2915d6325c5a48eda9f8b1b7c21984350c922ee62d8838a95d72c945938cd719762d6c66a8b8f04f228cc1ce8233046e2baa507cd290cd2216c36d467f97fa30046648c5518ce2b745dc8b871166001c233837b0776283c4a7867f120d3e3e4c382f5070a068c6b18313123e23047b88f8f12ca238c6af807509ca234c46887911f8a15740728fc70262375c5928b2919ae325c5d18b4907d608441da81c712563f262dc84309f8f219c57d4fc5904a229c378886697ef322c5fb4f8f862623347c74fbd9bae2c945918cd719c62e8c5d68e9112553e3e0d18d631506261c7b883131182247c17a83851abe1a7c46988d11ad21e442728fbd0aba039457a8f971ea20d147e2813110aa375c5918b4719c6169c4ac8f8e9f8b1394072855d1ea20d147cb82f515062bd43c88afb10763f0409785a71bae2db47c68b291f471fdc4a78c971d523e8a7e0c0e505ea3e045a381251bad2bee57d88a6968f15742728a83164a2ca466b8c97174633545a48b6b07d6084476d83b5038e39fc2198431146604942c487f7168d3ef6272879105ea209445388ab10761d6c3dd87190e721cd44408fbd025e169c7df80d51bae2ca45938c9719762d245b58cbd171e084c76d82bf093627b41cf83451c893efe14d82a30d761584348825c9f7b0f745c4829d054616ac060825c87bb37742b085b107b93e0636f8ec108661a447c04fb7916a24da7d2ca351466263c4c88e7e9f43158412e4f818b560f6275cc85f1f01114645388a91f7a20da1c2c4511f4a0e141918dbb1ee625ac6d086e5116e223475c4dbb832236ec0c94f73810e3884147800f01fa063a75cc1510802063c084800f0ca63862723ce331f6636ee084828e870b11441c28fa5066a36844b58ced0dca157e200847903223edc0c944038212003a200c0fd028e063a1edcc290e290e167d2896b1a9e1be419d8d9912d6368445b8d831f4a261c1c2845112ca353c37c88d1119e391c7d084010bca16bc1ed8191032603f4084800f0dca05321edc6f90cb20f6c20180950dca14be43386e288032e2453e8a770abe217451043859b423e944c38d830a5e22dc4b58d9908a2068c7e0833b1ee6260c4698385032610041ff83f717123f0c75c4385834636846768791116e35a446888d313063e942288d9912d6261c6c1852f1f820cec7b9880b09ca230404d8659070a169c7e18b890802063c092804902d2003c0088fbe870b3e946d088b708a236ec0bb83850bca109c2014fc3895e142c23585d49f832a0c176880b09ca2304424878f111631646318c5f19ae2fbc6308c4119aa2d3465f8d811ad219ea7b9cd9912d636847d289871b0614bc40581a309ca22dc46084510c0e18147b984010b12064c0c7805f009204944c18ced11a21e440548659002205a437c809b1f7f2db441d88a91a223ef638d87ba96db0bb45418af516d914be2288571065e04343038b89031e100c297842701920f6a7ddcdcf053212441b04fb981fa3ede0848fb5829a003a33dcedb042608440cd81c71cfe3c4c5168a33177a15241318c8b1ca231ac3e9867b11653ece0c8818f01fa09827d8c1c70421069617c878f1116318c5f78b4d16de316466b8cd5034a0afc24d81c9046a08dc1338e5114693ebe0d582989f5b1bf44704f759ee621a42af8f749e273c4c2a4855b08cd3eae727815d0dc53ea66e78299048e0f6a7d3c8670db53e966d0896b0dfa33b27d1ccbd13d53e862dc8385870a2e2256cc2111db6084c0e381c5000e2b6456e8cc519922cbc65589c913ce264c4c881a89f2701d403b4f919a7e0e0457c41a3834639e2201c1931b9e009c20143f5917a0e7a1c2c3f51ce60e142184f758b562e227b9c6070c0a16c47394f718e0e1c046af4f6f8b6237727b3ce9f1cce39663b689fe9baf01d40ba41a38346111c46f831315c629cc486890f1bfe1b9437e8c689acf2fbc5d54c6982a610cc36f805b19f9304e66b8ba307d52f3e42982c0969f12b45b48cbb1799068e0d18a5493fb1aec14d80330c59068e6108ac9034627f406a80e901e20cc422c81931f0e063c4c18d8d1bfe2b8c32c8049121a05a47c98f78834730844948ac90a061ed419c8b4f179e26246eb86050b7616b42c2848d091e068c46f8f90979f0ce42818ac9131239625a7cc2106721ed4281892915922d3c4c48f6f1eea181c29385d504be12e425d8f66969f308419c87b512522b244c485030c0e1814293858508d2123424785d51cce27344ff49fd984227f47b8833a8c771bf4097855d101601d40ba8b2516522c8c66b8c9719c62d6c5d18c13179e2bfc13c827d1eda0fb41f58e93046608dc0cb819b068e0eec5a78ef70c3e1a9c3458c0d195a31a45708c251166001c38a81c50c76011a4fec9891ee6359c4948c211592375c4c18dff15c6237c48689fd0c0a16b42c2848f1f4222a437286db0dc201547c94fa18c0a) (q (ReplayFast.packedGroup 6 0x3c445814d18b2315c4ac8cd719c62d6c66a8ce104f228d45198a6b046e280c77c4c09866a2ca623c80ff031e1bb40a34b1b99c229aa57dc3dd021603fc69786bf88f206421eec193031e051423c41a58626230448f8d630c760e140d183dd16362ae4471896509ca357c46888cf1ad21e440d2833b1f8e2ca435f8afb03251afe2ae82ed027a035435c8f511f2e229c1a2883b10ba218c38e871f1c8a2fbc60486bf1f1a16245c48a770a5a288235fc951116631946628bf10c421afa722cbab16de2d347c441a583462c6c55c831312ca357c3c88d69119e23441c288e309ca247c6b1863b05f22a640d2832f0aba200c376849b02f605e40a681471b22003c62786db107621b4445871d18c618a45f786bb172a1cfc1cf8d97868200da24dcd6315321e4418989651e761b7c41d887310da1aa4356888b0f7a1c7462c8c6319ae2fbc66a8b4d146a084c4c681950e8906960d18d6316362ae418989651abe35a446788d107ba0e1447188c1123e18ec594849b034a064c08580ff001e1bb40a641a58f2219640d2449b831e1ac437686de834b200c2ae8a9905f2049402481691b221b6c41d888b18b2318c66b8bef174633545b78b4d1466126c500892b14ee16240d24d918d1a1b447ac4b2986262c6c4688d5f11c60f7431d810f0326063c32c804913fa05a441586ad1032313c38e4b1b87ba0c4c460891f1ac618ec1c281a3163615745738acd0676260c47088d111c62ca40c881930d72042c07f8fa31f692ca657d86b90d6205dc7d186de95f719640c78049015205a40148afb10c21b444ee86ba96370f74189863b065e043c0c9818f163620944fe88e0963718ec0d18d6307ba0c4c47088490f1e0be4197810f0326063c024812500be2a0c2d389fd0fd620ac40c888b0e3a3164631874719ae2fbc66a8b6f169a126c15f82310dda051c7b48261001e14f42728011146a391410949fd809227f40b4800f004a00a414d86bb0fca3efa4fec0cb018e1aec4fe874105350f7648f8313070a25a41ee8ab916510f766b18385034618ec189896907ba15744608ae706760e1431d891f062625a40d18d6311820f742ae8ae7159a23444698d9710aa238c2728d5f0f2235a454182ed1b223e8c3f586b913ba193c58d874719be33545f78cd716c62dbc5a68cb704f2126c4f68235046e39427d1c8a711561d6c3dd8f818e3222026cbc1531f013646272879101aa064c0c7865902a634bc0148b470fd6193c66f8bef16de2d3410980931b2e16245c4852908612d1e45386bb0fba1a72573ca8305da1e3c42488031116316462f8cd718c2335465f8a351466263c4c88a0514063aa44598c6b19162ef478984d113d50f76197810f07ba064c0c781451a5e098401282a30532206412e846b08da16ac28585fc8c7718ec5a38ae70e020ce2594c8d3119e3c1a575cadf0c822ff46008cc918aa2b745c3800706f2065c30a834500412b9e5738d8b1f5a2d1a573cb470c760bac1c281a3130e2bac7128f71066636442ae880b025e03a40ba8b251652335c64b8b5b169209e413e8233032e2b9c37e8d6e95cf139476d8ae69c4b0e147db81a30b7225b449b890b121e3a5453b8fc9097e3e92575cb470c760bac1c281a31ee20ccc7d18d9115d52fb603a8d6e95d704bc2ae880b150603a40ba8b2519ae2d6c66a827d130a065c57585a7025e15740ba8b2519ae2d6c5d1827904fa3db41f682370332066c0cb8bed06aa214c7128b7e9f472d1c37e8b47070a068c31d82eb1ee20ccc49b890f121a260c2ae880b1f6e03a46b7807509ca3d441a2834715d605d43758fca968f18ec5a38f7106712d1e1c2831311c6238403c88cf11a623444c189871182247c6b1863b05d6068c7b8879101561394199855d01ca3e5c5a38f07025e05d45928b2919ae325c5d18b491f6224aa783c5b91f9229dc76080c90a6e0f625a3c55d09ca03947a8834506822a0c57a8b47025e05d47de8b291f462baa5a3c0e51e0e04c442a8b4702e93c1e07284e51f023f04092815f02b220ec0ba800f0db62ca435886a9192e00dc5a48f069fe332ec5b44feb9fca380427a8fea9f4b1d944ec463b8c761bac7d24fef845e36cc245876106fe07ba7b7cf6f10d216ac2b08b889fdb16c42d5886908de3fae2b786069fd33f9c4ee881110c63d627f3c8a7115621746814fa59abe1bc431d464f9506277441287470aba3e920b2c8dd0c9e3b0421880c902c9302e6628c0a9fcb2e2430284ff10d223e47db85628a5314a41ec473b9ef23df4681463b8e761bf431d4fe399fe340c3ce885b165518ee4c3863b0626247c4688f7115f6216c4308d0313ba3d1a7f0c159001d1cee39d8ab91ba6357c676890d0e023f327edc83b0db63f5e6a1864513b13f1643989d88e77260c31d83851abe03a47e2812f0b4e3f5c4708d6f1b161c043d98f791e8e22a417787d51076218441b871f0e761cfc7ed817500be19d47efc22712223f7632481ee9fb715744058b251652335c64b8b5b17462dac13c827d1d260fb41608233046e0d147ecc96303a2311a7ebc70115993f166af863b130e23846768d6f1b1624344878fc502b238ac7b88fd58f663de47a388a90faa1b5c41b873b0ce93f4e4c7834707da22fc5d28cbb18e93c2e1dd8a03129e29a4785841c9f1f1d6c38f87ba8c77260c31d4adf9166) (ReplayFast.packedGroup 6 0x1dc43c788aa95c32a0c3ff87f3100a22ac3b8865d115a36044958f29196d19765418ea91d5633944f5445180de0d147a841779a7618ec0488193070a06940c880bf02ee048401680110012261c06a81a31f6e15744c1869f1ade23f4486890f08a219747ce8cef105a0e942f28430905b181421583b28cbb04940a98969098a1972228c83b1df6114232ec5a70f22202c176882d00ce2b9c1198237000e2b846568c0d0d1619743538c1517de2d8c5b7827d03e60b02573c279057e38b45ac482d8b4e2a0c1768ae716da20b466949698c0a0ecc25b838c905b26cc4aa83a799c62c6a0bbc0910c7606440c981a51dca05343728d6e8123069431d83850346024455c8177123a362c69d8dfb11c2234c46786591e0e0e9c7cd881b8df23f421d3cf3f0aea2e2470085af090e12241d38a3b105a206c6a1871d0dca21ca1d3c29d1a72292a0bbc0911572069431d838503463edc712817712d223e40438e21001e02bc1d38b28971f2e2430284830b0a11b42854673832e09f21d3c13d09ca157440582ed01e2017c67686731ea63d4447e8345068e0e9c77b88ab11520e7441d885d171a2e3c5c8883719ae32ec64b871f16b62e8c5b48b4904fa09e47b68edb046e38fc38a81f718520b0462a85a1177d2ca60438e21001e051c0c780c516512e563038b8909e638024b4c1a50c76027c0488261010a1b946e9867f828e33f4062818e82ef06940488ab9070a3edc31d81a302ee23e413080fb031e031c33f8ddd09ce193e2da860482ef06940488ab91c4a18ec1c281a3013e021c7108ee5001e063c0578147018e05dc327467f8c0e2e2414c84871c01193e02f8ced0ce623f41d388ab0baf22a4410881510c61c721d3c4e505f21e3c54c88471116318c62f8bef18c22e5465f839d073e36041a28ef682ef1fac3ff829f053622ac12f8739037d024602f81a50c760e140d1864f0bae0e9c6c588c1012205dc32c8f55031e012400780110dca182e27282ed01e21e440a9867b0a7a15bc2b18f971ea211bc1a1849912562e845d18ba719c6335c64b8c7f168a2e346028b5f1db608441ce81c50cfe190c33086a30c1609e20bbc3a71a7502461d38d8b123a175c327863b070a068c79f8575171212bc048865913fa142c4b485ab090e0f64469843302ee0a8c40d8da8812315d413080911a7e13cc07d8531053e0a6441681be874f175c0d2838503463edc47c83a688a3229c454873308a10e9e0d28c17070a175c327863b04c22eb44c183b1074e3a2e30386050a4e175423485849c7f0bb41088213038e07140cc81971a8d305e1c281a51f6e068c2eb88f9182d36a65c482990b560972670c8a70fc2097260bc1a50bae18ec13080fb031e2eb637281468baf175c5b2c91d19d9175e31d8e21010e003c2eb80c51dca02fc06a809f0c9e017c0d28385034615745758b29930619b436f4aeb9016292454182ed09ca2b0c5738cdf19aa2fbc66b8b63169a32dc13c8edb042227b411a8237038e3942573ca83146628d45028a031df227ac6608bef169a3b6c10881c718112b0e3b88e5511561f5441b87171101292654182ed09ca1e3c4248ae7111626cc78845d78c763884043800f015e068c04f84e50c9e017c0d28385031e049469781470b4e256442a867b0a7a175c07882ed1586362c2b7856314922304237849912562e845d18ba5174e338c66b8cbb192e2d945d68c17168a2bdc5af82c1083e107476d81c507762bac36486e70d4222ac13e8da91a512b0e17680f110aa25642d384e515063c2c4058af51ea63d445618345068e28cc5038f948baf068c327863b013e3884697867b0a7a021c007814710aa25641c285a709ca017c0d289fd1506175c6ee8499165219cc45587eb1042205438e8747181233545618cd7132232dc6d74c0995063a72594ca8309ca1dc43be878911561fac74e8ac39506337c6698bef19c62e54670839f068e3aaa33dc67b0c0d27f679f85750cf73f0c5c4464f834a18ec0d18a81159a2b0c2ebc2f90f1e1ffc424888b18b2335c6208cd518c62fbc5b78b4d18ae338c6708c5f18c232fc37c805f013e021c71084e5001e360410882131db6071c2eb818f1dca3c7c33d45d7815e04940a281470b4e256415f8eab14d2066c71f41a58c760e140d18d630626247c46081a5066a357c57d85d71572238c4b288cf1fd22a643c5864f0322064c06a810f021603fc2ae82f31006003c01c814d108e222c62c8cd716b62e8c66a827904fa24ac1f68a35046611841a28991188d193e19a8b291fd1088630382210531175e31d81a5066a2bec6af83131182358c1c281a31506169c6048acd0c9e06440c9812501aa1ae4087810b01fe3c5c45388ab0aba003c41d85d71a06053402887bf12b2238c78589fd098a2ed46718bad19c23a44535892b1df22e8c66b8e45996e27b25dacba1196a24ac5d5c9b713d527f63038db3091a0702327c33515f6169c5418d8f011e11e405780ff031e04940a380cb12b2215478589fd0aba39143f589dd0c9e1d1c66f8cdb19a62fbc64b8ce317562ed463b8ce11d221074746841f14d224ac1b48a0501d60f7c72880071d1622fc57286111916244a722c6bb1156175c31649fd904a27f2604c63b034a0cd457d85a70346358c5418d5f070a21243c58c090322064c06a810f021603fc2ae82f31006))) (q (ReplayFast.packedGroup 6 0x36e20b5ca8102d5089614182249a3f1dc468f45cd85f217322b7cfed0add383e7b98dba9c1b10ec7c84d278dfe349a6f7c75f1eb537b63858e0e934b29344d24de78f163c5a6f1c5971bc5376e4228e4a9bab0bc476f49d18f1e27426e6c31f1c2937163c78e549b27166c6c94dbd89c234b25d3c31f174d20d6562883499df11046774db786563dba6d8c44d1c8d36a62268fb29b3b10f47ba4d7786363e1a6bac31b1f05029622580a49acb2af46ea4cfb958a33ea69bc10f1b612be621e8af89a2f2acc6ce4ce18f36371218cc3191a6d33565578db699a703ec6f64cb9956636f2079c0f31df931fe00f8f0098d72aa46ed4c5f8eda379a60bc5b70869301660b80911bde11641918bc1177a301418988c11ac60e140d1855d169a2ae42dd8c29971e238a5dece6f01fe11e25a6c84510062a643c783051aca31646318cd717de33545a68a33146a280c4c78991116639fc6358c8b177a3c4c26881cd0421305e0488def08b20c8c602810f031e38341474c1585361aec1258d12980b2f04189815112ce063c08580ff1652194c00749d59bba15844ea8a7714fa2eb63ef8a20974f2e2430385ad10d12e8e0ad800e972f05740074b9582063c325c8c1af0e3920ae29c8561053d206641588190e392dbe32986de96db0a8c14f81ab048e003a5adc157001d2ca635880950dbd2bae34886de812326240484ae58faa1c7241ac339106a2b8667f88131a052b0e204839894930d9c1ce49fd867220d44ee879d10c222a24e9c86313a63d6241ac339106925a67bc8f7d1a51206e02481628cff3b6c70b82108cbb15147b545e586860e7a2e6c1c910860b022b7cb890c0a158c434422183860b02048c63b034a024419d85cd04422ae40d283850c760244197833b066a068c1758e250df23edc07888010dce157454c878f1ba635bc67684e511fa242c48684510bca20ec4458c590ade335c0328b5b1746335413c8f6d146608cc11b8a130c9f001c7528cca8bcb1b6c53a8fd68adf157462c8c6319ae2fbc5ad8ba3169a09e47b682331c7d08860d283850c760244197833b066a068c2e688010aba292437c8d6e82ef33245cb4091812205dc55c85e50c9e088414bc56f0ac611ba110c63b0442064c1c281a5032202fc0488177157217943278ddd024200ac017802d0012068c7db8e251f3a374c32e88f9126e0a5c48687ad0f4219a436d886d0e39193e3038b8909ea3802110c177157202440d2863b070a068c04e82211fd51796274864e82ef02440d2863b070a05dc4c385e51b1619fc470881b1f3a1be47f1487d9d5227aa41acf47114e20b642d8d028cff17946c581a5012218ec0418479013a1b9433f481b870a068c7f68fe48cff259c33f45e5930e06941c28177012218ec0d18fb7044206440c980bf0242002401685e511f2197233dc7710f1622a232ec4ff12d220b22f2c63b0442064c1c281a5032202fc0bb8121005600bc004855d1016068c5418fb7130e03c40488d6f0bca215430587710f661eb43d0883505e621f438e888b18b233b466b890b121a2d6c3f4823104f1182e33a8f1d044d17960c98191017e0484015802f00220024092855d10162a0c07881531faa169c745884905e613a45738233046e0a5c3b8888b18b2318c66b8bef16b62e8c66a8b6f04fa3a4c51a82c113223f6214bc675044e19140f74221834a068c1c28fb7012218ec14b8d8e82ef02440d2863b0346261c0bb8f3f0aea21a45c485310a6608840c8852d104e1b9c7b4452d9496345c14e422181063b9411041778122261c1c2863b02ee06940d18fb7052e06440c98ee5020e0534028805511f214b437387b28a5b19d411381af0c5d0a5e47c809c82ef13fc6c786070c0a064c6ee8291097236ca048c1a50c760e140d1809102ee2ae414b852d123a362c6fd88d3119e23847838f9d103514b631d809103260e140d28191017e0a5c090802d001205dc55c80d5024a068c7db8e25101615747ce8dd3126e242c486852d09ca2e3c47c85890b6a3f343c78a991fb60bb4573888b046a08cc62c8c6319ae2fbc5ad8b6f169a09f416081f31c7d14b65ca89691a7e139c2f2852d1f8a3a5214bc63b012206440c981a51dca053414b8d8b0dca238214bc63b012206440c98ee5070a05dc55c8053052e068c02a814d020e02fc0d28fb7130623e449b890b0cba16d470085af1bba181c24386e70c16208440a862f1a5219d232ecb890c0a29dc25a8ddc8c17338414e45ab9156229c245c85d1a510a5e5ca848b1bba3804273860482ef18ec0488191032602fc0d283850346261c0bb8297024200442d5891d1b16230432e8f9d1ad2182c676465d8b562474048863b032206940a986e519d916ae31d809103260e140d28191017e0a5c090802f02ee261c0d18fb710161574524898311f224dc48685ab1f3a283c6e686748b57068c0d280910c7606440c98987052e0e1405f812102ee2e3c405855d14921624541801105da139406a812502a616c42d5885515d62b0c2378ae700ca11c411a8233000e2b946458bbd08ce26dc0e389eb05823fc465c4297834605dc27280910c7606440c9898701aa04940d283851dca052c0a685a70cf627f442a89590a7a377414b8fb71506126478588f915c22c6c37388ab1a521efc5948d770cb92ca6541870f132230246ba8dae9637) (q (ReplayFast.packedGroup 6 0xee41dd8ae8968f035455b81791a5e3f9c7b683b91ad238fa340c31312ca3e9455b88d311c6238452a8de71f36247c4b58d6318522d1c19b8681024a04f40c68efd8cb235425a3c1931dfa3f9c32c8b468d031384460855315360bac19883371d8e35a45f38be915ea37e453d8edb0422084c6c089eb038e07140cb89c91956001c6128bcd0d02036c11983c116093e963768f9b8626259448f8d6311c229545b78f9b156e219c45089d3114e233c19b8f590e321eea5b7c6b10216395c71a8b6e9f370c4c4b28d6311c23e6c71a8987119e23443698c4f0db61aec43686290e393e8e0d4820c9f4328cc51a888b1322263c41f8843122623ac47f890308393e6e61480f306262594460896b1ac629540c6818f1f363e760068f6e9f37017c3c585531536098423c84e11d8e0cfc5f38df91d6629ec76d821104260e7c4f589ed038e0d141a189c9132206a459c8cb29f2b2adc6918f9190d6229a470c8e112d532265b88cb31391256e2ca892091c3256c18986ad191225947c486ed11c13e3625285e29f1305442844f8784620b827c1c4e309c20c746c78bc0905f154c2a8882e92b7256c6af4f7d942628ca4adc7eb185229546b183130d5a259464488e30dda256a644c31312ca358c55b89d313b9256e270855315361e2c17f8ec717ca2f8c5f38beb1c5e3a1453d8e65146627ac4458a01136220ec41f884314fe1b842c481251c6a054c008855309c236044f589ed1e4626444ad8c891225256e461895b1eeb23fc5194f7388f2020c0a38f6f8d2233f27b4c193031e05141304f5b85e2154476c4f53868a0e7a614c09118513c7e4ee88631e3b1e744544c29957229542dd832317822e245de8d6312d60c4c4b28c2913a93c5e4508f1390c6217438e4f1195760ce47f34f0d8e2e1c6439a888111453c1e6078b9c9e032bb460886888c73310c31c8c409dfb3f9c45388ab10c61cd43dd4efb8c4634a438e8863114100a602480289dbf10d4068843512361a743f187dd1d293aae32289610eb619d2752c9471282356274ec7fd0fe21c52355c15f011619243554e8b8012003408d4e5f8012003408d814d010a064272bc10b01fe003a588c343033213645888a43073d39564958d671935394e4bb8971116d392e1ed8cb1138d391e1f483e701b615146a34e45857e0b041198235038e351a615c347185538d60a68147001d38964ae8c43190d385e39686209b2331bc36d4cf7939a21cc6a140a5956a0292671c2a31f420a6a66bcacb0f4e331a664c85b0d1a221a663c8ab18ea22a2014c029001d33160c78193029a051c65dce21001d32b60c78193028e0982650c8cd11e9325e11b884d140a09d45b18bda99171ec456588a099072a5c4c78c2b930230ac6494c81952e263c45f8e449793167c11a8549140e2f22473c8e7116d31f63be8c7b936a27aa63cc3db122635641a5824098ef0aac1044c7590c22772355c6df0d1a1aac639c7a10ce931c60828117001d1e863d687a10e3931be347887e98cf188c3d6867490671f5441946bf866a1afa632c6df18c31a3c6c44c55866a157a629c15f1d82016c37149d5916a2752369c6d31b21059646b816488ef11a423b49d3916a274a0b5ca9702d50896143822497c32b1467b49a58dfe269259ccbe116712dfe5f08b7e973f2f845cf43db98aa0f6a622cc5518a530ee62a8c3a983f315460f4c0f98aa303a600cc5518012fe662a8bf8964331545904b1d98aa2c725a0cc55168130766458c1c97ff322c5ff4b7b99162dea586cc8b16192e6e6458b9a970b322c5c24c43995a394a5e8ccad17a1119e6568466988332b471a4c3f995a32825faccad17e92de66568b78984b33246124bcd99922f32003ccc9000d308e6648cc697e733245f94b7799922dda5a8ccc916a12fbe6628c22970333145c044ad97de12b2240cbef09012d8e5f78b62817b318405e404798c2011a5b0cc6116c130d664b8c34985f325c6174b05992e2c1257fcc9715fd232e65d88ca985732ec6154bd599762f525ddccbb17752c1e65d8b0695ef32ec57b4add99762b72483ccd7120d22fe66b88be8fa7335c3e9473199ae1cc25e5ccd717952c4e66b8b129607335c581402199ae0082619cce318652f666718bd897a7338c5e94bc599c62f1258acce316292bce6718af2920f32044834c359906241a465cc7d119530ce63d88ca917f31cc45f4c3198e222fa617cc77117d30b663c88be985731d445f48b398de22ca612cc671165308e63288b28fa731043e94bdd98861f4a5edcc450fa52f6661f87d28eb330cc3ac4bd7986a1d625eacc310eb12f4e61787588e6330b4398471598561c525e8cc250e292f3661187148a4b2f642924bcb97ae14925e4cbdd0a492f1e5ed8524978b2f5429244ad97a612b25e1cbd109592eee5e684ac962b2f2c256448197921202589cbc309012c465e38480960f2f1424044679776119a05ecb1501792c1658980bc96072c4405e4047960e011a57fcb05008d2bde581804695e72bfc023402195e60082578caf100412b7657b8020800f2b740034e159cde03f418e84791b7536562d38d9489272a24249440f881e397a169c4e305a527564ea85749b231a3c6c8416582ca191a23bc71b08ed274e38d89d28b8b2aac2e24a79955629e2683c71b1cad2c3e1778b0e887710ec6834db99556) (ReplayFast.packedGroup 6 0x13946b186b915062e3c45588a70b123e3c087855d01aa0c4c35c877f1f2e23044538959176a20ec7218ee2864b03cc1d08acd00e22d343c8896b1a462f0402f849b064a063c6b18e33024a0a3c0a8802909ca004401289590f1a15745c7858905ba3e2c45383670fd627743a38a83181235e466f898f15fa3c8a3c6c825123e30521d0c071169a1e44079896b1a462f0402f849b151e3e0c3c6814f031e043c72b83a10606154401c85e317ce37e47598a7b04220e744f58c7d094e26cc0eb837b170a2cfa3c6c49b0b2e01c47c18a8f169a1e4407989670606043c6b1878d0aa6176a4b3c49b0b2e01c47c18a8f169a1e440798d23178217845f28be71e5229ec3c680d5021e03fc2a8826113d626dc4d9892a8f1b2f9c53d8be31d0a126c2cb80711f062a3c691818f1ac638cc092828f02a2360400889591e4519ce075867281e703cc52a46ed862e063a249c53507b103ce079807106462f0402f8c0481e7126c5468071169a1e347c180f30dda124c08781111cae154401c83a100f6178c5f38beb1bf23acc53d8e6512cd0e86038814f1cae03fc085810f04c20dfc5e083a10b863b04539869e969b0c745de8bc092cf3bf464f483d8fe220f246fc19b0ffa09f2376c0710926053c0c78317031a017c737849b1ac625ac189891f0aaa23045a688de8927126c2cb80f300e22a346b1896b0626154c79b8be717d629ec73286ed02a2259c24988d11dd13c863f78f2092a7254c74c4fc398f20e7a7e0ca0714d13efe1b284329e1b3aa448183ea8ee7064c132c18f034b388469740719abe29540488071034a126c132810f0216044472b8d2f0aa23f2c3b9877f04cb25ac0d280711f5a126c1328f0d0aa21dce3b98d629f5b0cdc1ee477390aa0bc4547859909c61e442ee8be517c62f9c7178e2d1bf21dcc7d98fcd0e2a3efc09ac135077b08cc15f426592d601c40a9818d00be06947e0879109c63c34178849b151e16642a885dd17ce37e47de82f109c62a3c2cc85510bba2f9c6fc8213033608440e38efd1db62f947178be31ac63f3460483db0cfe09945df8a07077a2f12786c331104a3da457d8193031e19640148d2f02a61aec012891f0d3a1f9414d407180e22952753c331104a3de4453862d90b61e9a038c0710121184e45386af110d01c60d2849b1f5a01c417582f105ee043c4128193031e11e404780cb0d763c34316407189363eb44ac813d10aa2a3c2d381a500e21dc43c887790f0a0cdc30981930322035408781111cae01442a88f5b0072089c5f28be3032a34cc7168e851c8609cc160841f1c921f442538d0e8c27256409e8855151e169c02f8d8f09c2256c7c58be306d20d9c7168e43057e0b0472487d11a1d01c624d8fad12b204f442a8a8f0b4e01c406a810f0222395c2a88f5b00722f945f18be91e5238b47428e43057e0b0420e8e8d083e392474c8a6b0fa208cc3ab83bb094e3a9c68781d5167a001c6128613069e35346174ea7951e3d6c5f38df909c63f0c7de864f142101c67d681a5093625ac4ac813d151e169c03883370326017c6c784e112b62f8c5f38e851d660e7c1a283471e4501c64ac813d10aa2a3c2d384e30bc22f8c5f38e2d1d0a390c6fc82bf05821074746841f1c923a643e881c5038e0ee40388fbd1c7e352c03d8b8706f101c654784e30bc22f8c71682bf04620cc44128ea7053601c47e3c19505a53eb60d28fc105ee1e447d64fc19f82042c72b8e351f953eb64b5877f1f593f0e5478f5b17ca34cc2a88ed71f8d3eb66b1849b034a3f047d68a8f0b4e138c2f08be70aa229ec5f28e2f1f9a31f47e14fcd8fee3c827d6c1a51f820cc44128fad032632b40c786d10cb200a435d4fcb866e020c0c84fc7951e3f0a3bfc31312ce1dfa7e2c9ed1df227aa7e1cf5b17ce37e45f28e2f1e5215447d98fb51f7e1c527e0c3370326063c0478e349f7f138c7de8aed00ce19fa7dec19700e2084a7dac3b901b60faa7d9c991101228d27d6c1a5066220944c388a6834b069404846218c423e965fc8ca49f4308cc6d34773839218cc4da8bd4834b358c0d2810f0222126c06a87730dda25bc3bfcb6f06251dce4018551152a0bcc4248f5b17ca2fac6998f291cca09f413c888b046e1e343b9877f148e2cbc7cdcc7f07d93dce4e08a6a9dfb13743c5c199042506963768091034a06344b58313123e1e2c46fc96711c63dcc4698efc8f170c4c4b58d630aa6126c54a8599034a063c17588491e6e2f9c5f58a7b1cca237c249ca950f16222c3fd87ef11c613846c089eb0926253c7544f9586fa0eca6b4c4df0bc130a6252895a968f0024005816892cb0cd423c819291c30cbc0c941a58936358c4b58313123e0694571878b0dda03cc2cc88c10aa62a24092884902a63b644718f0b17ca2f8c5f38beb09c238bc7428a7b1cca3e846c089eb0ff61fbc75447bd9ba621e474d4681868a0fb224dcd5f11c21a047ca831312ca126c3768b6e893729543c58c2901e61a047c1831312ca25ac6b18553153623847378b47031a063c02f831710061bb47c4849b0d521a44346804f0ca2003c38e87bd004a1d144c68d78968f1bb40a8468186262594460896b1852358c2a98a551536247c4708fa5156e379c47188d309c21a0406a810f021603fc72b82f100723b1c5f28be71e5237e453d83ed07d636041a28b471aa2)))) (q (q (ReplayFast.packedGroup 6 0xcb48115095863635d445390938f4a3ae2848c051001d423e1258d289e3b21941908f1ca11b1ab43704b5b82ba2d6a845ceeb08460b827c8c3271f2141be3fb884d20dd0c4e1938312a113062c0d58e34a10f0e741cf836b068e3562842c72f08fe258a841c197048142062c48a7ea0ff2644686507b8ec61da46a147dd8fba41ea83ec28f013a0c740c5507b8fc6350a83cce950eca29da09dc13b06d2107a83bc53f177d0cae19581ad04be0a8a83ac329031541ce12382e09977021c65d4f2fa0ce1c743148f2f001d41c60e18226a0df281411b87d2a0db13142f0506b82b22baa834c05f00f63782833c651116d402e32388b68b3b16741db8547201541965038a05160140364c7900c9f8316747e05063873e0e741b48ffea0c3234445b4fe38ee23f8a82fc2350b360afa82ec9dd1122416e4e68a7ca0b3274c47c505390ce331c82988a68917122c152886313b9415e4d989b706f5415666387a71ef6414e4ee86af10c21d7436d50519a2e2774431904f8f3622a2826c68d0f4d412e7f388a71156218c3dd504980f638fa6afc30305e2357a823cd4b199e35645099045931e28ba245c2a5091622aa0cfc34309b60e7a096ca831dc629a45358e991012281c4db88b304fa067c5b84129825a04a41204613998e229c309875d13b901c64c480708adb15b42374e45858207147224a49899e2922821c53904b53e6e59c8f9aa0832dc4659503f817e058a174c2e90bd20b8281ec227122207ba81dca7b13d5028e01180a29d6f154c75b8ec6a0733b5c0938d4898f71de463d503793221e144f6496b92d62efa110c221044d40ce77189551ab10f961f28407073140361a388be9f3b1b8417082e70d1a40327c2c3bb07d522364a7888c8e6326443984e3192aa2ba26cec34707d925ae1dc8d4a80e301c44b54d63867236726afc86b06423c7c4534c95867238c2625cdeb06da2eda378c8930de1225e625805500a21b6c44b822698971b8436f889714ab0164113491f800e0f0c680480d91a60e2a055c0ab1b091c1e41d88a28de31b84055c68d1a0501c60558d5f0e0e01c44c3880d0de218ea406c2eb05f60c1c1858d75104a1b4e7c28d028c770bac4fe830105ea2094189ce4f114d02ae6af870700e202ac55b863b12da358c189891f11a6234446786f110ce3e7436986da8c771c1c52a80710c76357c6b183130aa62a6c46088e31d8e01e42708be517ce3ca47178eb3073e0e741a2834706d20d9c49580e501b20f7c1208ef71ffe312c2c58a0b179628bc51987c713222032055c0ab192940c61da843283972bb40e58b70911b0eec5018906881f11a42bf40ab9ac629546af80710de218ec4c383131182247c6af807100f213842a98ec717ce3acc1ce8365073e0d141a08be9147e2f8c7218e8517ca1c1c446840f20623e7446885992066057c0ac8175001e03540728825206a1aa434686d11142340c16980ab032a00da81ac6bb0db618a47a0503386ca049409380411aa210cc7608d4b07a62e1c2e7849906f53e767ce8d50a063393c0b08ff2881f0e7c1a38343073a0dac1b38ee9081d3fce7f986e0881f0e7c1a383451512165c20781751e4603644a79004881f0e7c1a2839d0252101c209840f200a19dc483502f940628ca31dc0711abe1bc43838acd00e20c4c31d88d1119a0c9c72788a720571ab436d4c6d91461a4c43281af18da319c11388d103b2195a636c08b1c562e546364693864240aa337c66f0d261aea816c31b20573ae445150299bf2287a5dacbb506f1409e31186a90db63d064308f40a04b1a3469450238f6622aa810c327054a219442f89dd1a5222aa77fc1611dfd407e0b0850890b32164628cbd118a10f5e00683d7017e10cc21a901d896e0e2a80dc43300b619d280cc43500a610c280bc00b001a028a7f0c15f1fc1405612f84f5035a125a809ca0514c5404675489e4a01f0b84173900d8a62096a805ca0717951c1e3838d5ea013169c535500791d639fc70889b714cd40161cf839d068e3bda801cdf719d140064c98e08965f37ac59781a69b5f33b447e8dff13d63be46d74fff868a0d0c6a34ffd848e0a7a7fdc41f1ff32ec45b5487590ea25827fbc58b0bbd164e2c985e09feb2e545b6458f8bbe178c2c9858f09a62dc27f9c6911aa13fc659e81d48f1713643c54fed8112003c0d5822e8b8317042e3846e948b291407c4feb873e3acc5934fe9899616442f04fe58bc6177c26b84cb0b1a38425b6c31516d93f8e4d889ea9fb70d041da83e49fb308bc6d9876103dd3f564c98fd49faf2bb41a388b29fab136c4f64fd196ea0d5a7c7c1dd10ea0b9a7c1c1d9001d21be43788750e393c3643485fc9dfb264c774ca071406382264fc5850bf930563fd87ef0e291c1e383807097ef2fdc48943e383fe12941cf83e30bc530161bf815b1d812ef6173853105c12ed60038b8292cf36044f68d5917f2385a3c6c7d510f51dfe42183da8d731a44370449b9af62fa2192ca691e1a29aa079cbc1010e388472b828f031d01c66af807101e6348c1928ac707430e844ee879b10ca22a21d0c8ab114e217c3d3432581e625ac0388d2317822d341d08acd064a053c2db818f1ce22e2407f8e5709060984026850b1d8210bc2368a7307b10c9607983a1159a01c45a6879112d6348c5e0805f09360c9408780ff04c2) (q (ReplayFast.packedGroup 6 0x438e37d86ef13f92b967a38ae51151438630386050a4e12e42374ae58ece2b9286fc85d15762292319c7790c6626d45e950dd801e095c0ec50db83ba1c7286cc7b500e22b1c8658f1911521f5441b4f198f6a2af47a18f191151435e34981dd13b943565598f1f1a2d433617890cca19f2af44118f42a19b0ae473b8ddea1972b1c455487190e217041724dad887e36b2201c0fd080506260ec82cd001e04240c450bd829e36b42b580fd02123e0a3d1cdb3045a1ce43d1871c8df31be4845c70500e125ae1db896aa09706bc3d4822e9a8f147c05c8d469ed704342be829e9e67165409e82be9e0f28cc6bd8cda9be709dc2ef8b6117d529ce6a18917189d15a6557848b0523412c68b428d920a1a2c78383c8850f2a9c49041df954e256a03ccf050a7a36d42b48287052215d42be828d03be01e453989111c76040c3018703158222aa539cf0507ca077a51ec127048116f65538aa9125112ce78d82e080f3131425884b309da12bc03c8095044e0f9653980710e121c2c3d9407981aa15ac17d83e50b7a04bc2ec8be9147e05d402f8079044e1ecc5398de887cb0f945ca8a3d0186003c011822714e71c0437e87b2947b10e4217845f0dd625ba1f2c009001a0474038845f085e3b0448a83d883bf36d424c828d0afa15d414882870ad214f407d81071dca043c23c81df1b66131427884b1096a13b42578a3d07ca34bc02e8a730dd237ca539cd2f1e6611245398529085d37ce32486fb12de3cca1f2d0bd0072035484585bd0ad6176c5f28be71e523acc6f9813307ca3dac7ff50bd95022a9c54790a8a1170354092828f1be62a045538a8f1fcd37ce2ca85db17ca2f8c7948e85155b107c1b5892a947b14f406a893b1be6422c5568a3d14ed422e49d8df31e662a3c4aa85970bb62f94794892a9e6734bc2248ec09be724ec5528f331be634bc21c89a50ad60ed42cc83eb0936176a6f9c94d125638d479485bd1be5304e6098c909e67251c4a189a49ce321b443988190e3a18a435d43f791e222da1e9c94b129205820aac15502da0f4c866815507ee0a5c1e9870b0b6e053c1918e71096212cc760842f0ad624542494e718b6e1114191860499e7248c43f43d382aa15d414b8563158a0f4c75c885f19e639c479987090f4939c619385b7029e11142b58e7104b612c4066842e9e670f4c4328dc3064e2b144554cf387a6393c0aa8297158a16dc2598e710dee111247bc7af13fd0f4e0aa8297158a0c9c1e981e70913370c45343d3864e16dc85e82e682ab0f4c22290cf211605541e98445219e0c9c2db90cb05cd05561e9844502aa433c19385b7158a180422088f709661224004800b211633cc28581ed08d61c6c12d90cb05c933ce0ee821f1b862292244c3d3088a433c84590cf064e16dc5628601096605541e9844111ee1224006850f10d207b43b088a8891312cc007815b03b20794172850b1b8611ac244825b0fce292a0aad0cf064e16dc562860111ee0f4c220882702aa3ccc67982d1114d33ce8678827064e16dc1e98441088a23dc562860102aa3ccc1238cf3001e056c173908b8dee393a679d0cf104e0c9c2db83d30882111447b8ac50c02055467982a30e060452679cf330496091c1248827090e142c2598cf303723ae44534cf399e6003c525815b12160b9c511886a9e67209c799829f053a292c243802b1216142c0df846d09661c64511886b211505562db886904920a740d5821702aa15aa869c64711e943464d889e4a19f0f4c866c70b08892d8e5b18c9aa1971bdc0b050c982c20b9a47bc3d3088a1c2c1938d648ecb12fc46d876511ed431e46988b6a18b0c9c72782e4a17f24ec4a4816108713fce48784389e1b1d943b682e687a716dc7f9870b07a534fe1b2839c91b31924007480d80c201ac6a543d38b6e053c19185fd07a634fc40688d90ad5203627384ff1a7e0c8c0a785b7101a236629a83a5085d20360a781f1009606421e9c5b706462e2455f85fd029e0fdc46c880d1d822454249856b09660f4c1ec8f0d001a07c21e9c4b3029e11ac1e9850b0d7d203646c85b706460fdc2fe814f096242fc4064493819a124a85fc00d00ae15ac29a890f07b123662db83230bfa053c2178c170962236486243f78b6e15cc21e90bd217e0fdc2178c1711b23fcc38583230bfa12c4862c38b009a06427f9cac51fe50d861b08dce87ef10f42b985b707ee43045c4870b064d430e073892ea1831c2c56243f7887a42f419183f7031d42fe85e85b7087a249445b8381119a3b0285ec1610dee053a706c381087a0ecc4668e0c9e1b0c7c78650bb958a2e227f9c32717113b867708ff2a1732a3c2cc8920a16f1e240d44ea3838e07147514ba38fae1a6a0aac155174541ce0ab90729b9b377414a8dcca16b1e8433487d70db542ce5249062895b0d9c25650b18e661ee2857c113053142b66ee85fca157133c1b389b717752f164508d430ee2280471f83b7046a2f121d0cd230741413626f839e9c47228482686e08c5b229c31688aa8f371e6c45487650ece3a7c711849513fd42a619b8fe6a14f20ec42a8d23114d20b619b88a7105a22aa852c3371a0622a2851cd23213e1e944555023866e408a850c0db046609e284fcd231d720a9284ec6451a29426e2a88f5b0bc6138c1905099951e3cda823cf851eda0fac1dc9046a12f) (ReplayFast.packedGroup 6 0xda420d84cf95fa109e64d8980880b2aec19c843d079a0f2c00788690bfa16246e58405084e0ae415f81b1038621543788e9e871f00e40388e8f0e121ecc4c0894b079a0f3c0078e2b116e1894468867482cb2b2c55d8ac51502133c3ca807115760ce42c485a7087a373c2fe83f7071e009c01a87090f66059433a479582562aec038833905720afc0e1883b10aa1c241f288a313ba19143b788cf07ed133e0388b6716d62da47178e8f14f61c244c0893d1286252c475843d131e373c516834114a622fc4f187230c350fbe0e7836d099e16944db8bc31bee0ae203bc2670a7a37a407380e101ca035c17780d5176e31046a58c37173201dc49785490ab645641f783391c1a10f46b18dcf15760d0451e879522bf10f427f83591b9617f23cacde915962aec4db8a8101ce01c417784cf0e12457c3ca8a4302e60e7a3cacb6b197a0af44f589e510a61e528afc4cf094e074c1cc8a43197a27ac4f2879593221e52706c3390a7a04bc8ad915f0b420ce421d841d06ce129c25483c7089613fc15c89030c0e37dc5408abb19d229921f7c0d701c2352c07380e5125e45642a48c41173209b413382ef038e0fbc09785a105722dac5b48bb11bf210ec24e8209094323c47c9443b882e107c48083c687df035407380e50a7a01dc21e8dcf07ee0fbc1c0843b07e71bac4ba43ef8a7a01dc06a80e5087a373c1a080e701ae03846a5892f22b2071c136826705de133403a820916922d0c5218e2d072e12848b0407781ce03946f480d701c2352c13682670a7a0bbc1da892f22b223c41fb83f307de071c03b83cd1c1a133403a820916922d0c5218e2d22c212841ce516185de05bc15c4e0d80e23834384809880ef071c09785a105722dac5b48bb11bf2105c1b3849d00ee08221f7c3b506720fbc09785a122b610748afcbb31d0a37dc64784a3107601c438482a5150226021f7c33907ee0fbc03883cd079621a42fe84050e121ecc71588d10cea1bdc813515d9c16326a8adc0711296253455d89fca2b315242ad8bbea2af15042a68bbe89470afc25182baa2ab23041fb515391d20fda8a8c39d073611d41ab45678ace11ba861c131025e25f2713c0e5218537a60738de8919323240228e26a29f2804516514d8aaa24ba8a5c803125d3456371867502be34528a4c64707ed31ce47888b70c8e1b6c34686a918e53fc620f841d06ce0da46a3891f1fe20ae284ec21922921c7432281e1213a19d28a4c71b0d1a07bc8a3c0590db545161178fd91b661e8402c80511111450e27084df0f691bae37b86eb00e1436e43588a49c0b1d4c4618e04862b0c5417282e70496436a8a0c0710e021b9c301815120d93c1e50385471e0e3db246cc6e10dc61a6446c513f90de1b843718695227b191438e4e19801a192470c513b87d6126c2f151398c8e0e2a89bc09d1d4144d677286eca26719ac3338744a2630cb489747bd82ba1ef2766c1571d9944be42d8815114544b67278321115144ae4da875514d5449e36a86d9224d41de26f85e28a97152c83b512989c61782893c2e109720b92892c2e105ca12e40f651238012388418b8ee502a2062a890c31708ae38ca87bc1c500ca0da409b8046a0db116419181909f373ed432e82449d4305447504aa195322a840d14f1586363c5445188150e393c5618d882111453b7676e8be48f07205412587829c9b0cdc81e47dd8fc61f7471bca7513b135a66d088b6984303a475b48899c9a1b8a3c1c31b0535145653d8be68443024417f822118c6129428a85e10bbe13147b8853d222e15442aa8d988a2b088463184a501220bfc6b4422181220bfc836822109be38f4038809105fe1e0c5f38df917c638b4008800921ee222c38086f91dca1fb43528e211a9e1454092818d089204dc0998241166a2d5448981c9057a38dc106451597c638b45f28f2905fe145415f422181220bfc8368be31c5a002403887010c06088487b888b20ea1fac0928f152235088603887010df2353c3018be31c5a024417f87711112088461080910aa20bfc5f28d3300e203c413c82370f021dd438a8be51a6601c4078827d1e523e6a88fc3690731088600481ab20ea0ca40928220a0db01c488f85e109be1c040d5800b001211e4772832920da1fac151853d0bbd41b6445877120da08ba88fc6f91a9e44762a885de8f071fe43c1888aa237002477281ab06520a6a88cc0630481445e0d5800b001211e477283291fb20a8c14c846d0fb6097283acee520e939ae0e381c91a0239aa28ac2ff058217340e38514a11302743248645207a3b9484451159c6a062a28ace6907b60fac28a854b177d444e1ce839900de0d5a888c235221f0f6c6678a12a21b3a4c6a689a0a21703540789074a2132efc7ff8d4b01de0fb2876c4530abd3ec62668fb09cd302e428f8e68947b16948764491825628f2146c491038102ee05d828ca1e708d48795107846e0f6a882c3cf0869440e2ae8efca203064c87fc191212308bc11680bf0056424287ec191031e021c77250fb998a3b94043814d032143e64a78ee29dfb26145198efd146943de1798801111543d64aa90089cb3140c3038e9f045e012c87084b903de123c72c50f38a8a09e2878c3350a061812877c13d1e4543b62cf8bbea1cf34bc0a590e6a1d725ac72350e982a238d40a690e783623f62872cd4b1d49))) (q (q (ReplayFast.packedGroup 6 0x3bcc0038d4b048232ac5df8525168a2d0c7178bcb1c5a28d43e282b90392244a292c4e51db638344e48a0d13ca29ec2924a6389ca2e345c98a431c5e2d2c65e8edb11b6263c6c08a350ee21fac45048db916635645768c010c7a43da2c0c5b9087a2aec375886712fa29f46298581097e236c1c5458190ce10f42dc897d18a62aec2c080711f922be41e683cf1442003c3848a6297ab189435d48c989ca01d455d8c9b19260a9c0ff8a7b0dd60e744338365119210f42dc897d0b023f2453e8af9079e26c451089e50f7e263c4c98eba91930bbc272807519360a9c76d86eb03fe0e74464839f192238bc64c8af521ee0dac77b8c79131e1fdc51a4bcf95760e3a457cde9008a2aec073841b115e13941c748af81ce01c447e8de9008a2aec20d8a9701ca03544578cdf19b607fc74789810e121bac0b9893b1282297c433839d087a16e42c0836518a62be40078a2114c71894408868d0d7522be073807108362a5c03b88af0fee282451948af80ee106c0738071152e3ecc4588045115e11844c98a2f11fe26046498a7b1faa27943a689df87b632c44e448af81ce01c44578de9008a106c54b80e101ca0bbc4ef874713ba298c4c08c9b054e07fc75d8f1094c72aec038893b127e250443389fd0b7201d43be8a7d1db626c45a58cbf13d5277e03b841b01ce01c454b8fb3115e37a40228abb01c2039406b82ef07b6244c5be824106ae018c1cf8b931d662d2c64986eb130227f47ba81c517a90116073807108362a5c03b80e101ca035c1778c371922326c6478e2f1c1607fc7218045115e280c49e8fb31f9a28bc4c98a63136a277c4899119179d298e5318a6510a630ba5e7c39d073e0d5c5ba8c4b176e291c2cf812b00862f3a75dc2ef00ea1394706839f16f60d5a022cc3719362bf40ff82a7192238bc073807108362a5c03b8de901c2039406b82ef02e61bac384816f22a245842728af51db60e743438045038a0db4104826f1d751a1e6208aed181a1a1c38a51618f66419c7158ffaa2a32a5c2d3894b083a107c1b48ef71882263c5cc8a2f140e0f1a833c15920ce38ac4ba8a5e9c1b139457a8e0ca0cf452461d8cc91a513fee8a48c3b80e219d46509026986f039c038841b152e358c61b80751875358e49e8980986f039c038841b152e01dc07080d7186e2bb461d8d6311663f464a189809c1b3b6c4894d6381ce01c454b82ef09ca2bd407080d7000e2e0c120898f130205bc4a58ce916d233647e68a35145e244c1348a5703920aea674ceb314f60e7482b89e49877039c072807108362a5c1c88de90dee260449d894b14be2ec43329026986f039c17780d701ca0384038841b152e0e446f486f700ee04ac02289809863189404b86748d0f1a1c8374c2f87b628f252ec35716fe22ca022c03900e22a5c49d894b008a263c52f800f0c4a2ec427281c514ba279465b8cc11c5e0a9c51a8bd584de082252eca5d14a6296c51782c11c16337a5d8c7b31c56434c33a4a5fa29241aa022c07112862a5c4598d5916fe303c34380450e1e1c447d98cdf19b2382c0ff8a7b22a20db40218bb105820ae452d823514bd2ec654b859f14ba297e5b884db1451011603889431ab22a5c0228b6919b23f341ed885303a20b0415d8a5904d228ca022c071128622cc5bf8eb322a201140218a5f109a08dc8378b670575297e03889431ab2252c49d83db1d521d1c4298bd513ba1dc43be83391146216c38e83f70c8e319c8358e2a94a33b6c1ed479b92761b84371868f20cd17fe3d88acb0672140c7a389dd10221e6a20dc0e501ce05941c8c70900e10dc65f78ef716ea4542133c97914f905964788d8880ef37a4073807101c2039406b82ef01aa14f4138826704da01dc095816500c207145d8841b087a24bc2ad854906e216e455d85ff171213141048b4916862d2c7168cbf0e120aec375883b12fa29f44d8839120ba37b21c8ca43157601c454b8d63073e2794625898f1fa10dc64978071038a018409582ef06e22a1456584e504122d245a18e8f1c5a0ae415d8a6113010dc629e841b125e10f40e2806102560bbc1b882b9057616242cf85a510a6215452f884d14a217fc2628209169632fc514839111a60fda514ce5113c90e4621e85ff19ea25d457c4371887a01c40e28061025614f41778b6b16d238b46fb8e8f1bf233a4384820904161bac26284cd09ca11cc2ff8589125e1524542915916e22fe461d8c3706e20e444c0893d116630bc3c9861b10a61d346188a2914cd30be3928723185d30de5218aff0e9615248ac8deb18022dd431e88ad22a1106e03881c500c204ac1778369083630dc2d3894b1b473fec15c4c3786d201c40e28061025600e438486eb10ce358c5a48209041613943b88c8b1046277423b8645186d358e0e2803914862bfc318839d09ca1ec4645882313ba11dc61bc1e91b452ec607380e50809278672986471b2122fe7298d908f2b2a144c0441b838a2a045628acb1576156c2d3894b05722dac5b48df7176237e4674841f0412082c1b9878913c21df48328a64880b01c447883ef8e1221fa0b2c53d02ca0ce422584ff0bfa00e403887090f66028411684b903de1d9c3b588a30d6619d20b2c165071f1bac4fe4165825600e429e807105de2a045628acb157615242ad83ef1bd638445f88165076a0e3c5b5840522b6) (ReplayFast.packedGroup 6 0x1cc45158b1283c7129c4a58a8b22562cf45c181d503c605d403a915506f1078e545900282e7177c2f08fe90a2611cc5df401b8e06006c0b981c5129604bc2d381e319362bf420e84a5165a0bd4001870b1072011405a8a4507c21c2437584f10f622a142ef8acb0666331a41cc1750e1220e20b9c94b025e169c0f18c9b15fa107c20e8e0b054e2cb400d82f50e160ae4160851f017220ec42687090e0605cc0ba883980ea37f20b9c2f5008a05cc0498243104a312c1048b531916135423347959076229a278c7090e0612720f1c70303c511760cd81991601078e384849d12961e5200dc01b0e121c2c375870308ba13c4497801b0e121c2c375870303c6117231dca93130113c602282ef0006252c2d3812f1526154476c8be517c62fa47948e85147e107420f817507760ee401e816f1b3a3bda24ec9231b1111762ff883481c711a40da8e6680371c2c00d870b0b4e038c5428f77065a1ed40978717104206bc24e80d505460a6c29e82310a5613c474f904b1cce070c234845d05f620e222ecacb08ba15c224ec1af10420cb43da812f093a14f431d8acb0a0615c412f8e9f20961176870845d075d18ee3da82fb0bbe2fa43848703147e22ac31181750e8a017c4fb822e893b0a8c14e8231018238ec262850305f617845f18be91c5a28fc15c81750386017c11340e38e160cb44138abd1e85000e385800305d60bd417780e315022a2c54282c3904e3d0a114c7171f01038e071883b00060bec17782f500021c2c4a5812f07ca1bac381863b106a44c44308acb0e3a1c7c4c085a71936323c7058afd1c86107420f8a6914d6281425489b51a1e39a416140e38e121c2c00182f50f660bbc17588a300371c0c41240038e161c24375870304522094001805f00d60cb41f28f770e2e06bc7ef8c66800708a400d8a930e06252c2d3812f1f4e038c0ba8b23147e2fa42ef85530005038e2d3894b0e06006c54982291f4e04bc071849d1fcb06f42ef4f778dd60cb41f291311eee228a24eca9312963834001c5430a9e2a4c001894b0b4e38b47428e43083a107c24e85e117d23a3c7f28b551c22129c20282b9201721341214fe580062e6c6b183c6893b000c000849d16e238446598b8517360f1c458890306f229a453284e110a6271a7d3c12f1d7605d4071892e8453006c549894b025e03847d3870304521c240368cf296c7248c80542298036078e549894b1baa06f61f78be880371c2c4a5812f037a2a045628acb003603840f1898119362cb40ba8019002e320a0f1c70b1fca0ce41f2801b01c206f45658ac50e061bac384894b0b4e04bc833817500be01b427f822d0386078c4518707107608a20f1c33900be01b427f822f045a00540708ac5150200444ee8b6303c2078c474838c8e0f228c3838f4096c71fac40e828d0766112c2ae898116c609f2833c1bd1502400e4a58eba9fcb006c07081bd1502252c097806b1f4f05d475dcecb1932260200dc70b037a2b14540894b0b4e04bc673801b099f133c20f47078e3e1e943838ee299cf21345028a6919ce0fbe747898080371c2c0de833315962a04000801b07dd385e267841c9c1b323c4c043ef8e161c0c41286eb1296169c09783e52262228c41d8861080a1c7438f89811936323c7058e43058244ac687401b8e161c0c0de8333104a2b2c540894b0b4e04bc035898119362cb41538e0b02ea0354071801b11e215c414f8231057e20ec4518771042613941f741bd8dd61c2438581bd1bd30ccc4b441bd8dd61c2c38189fd00d61c24008894b0b4e04bc070819702ea2c8c5938ecb1c5a3a146fc8c99083e312c6cd8c850f2a1ec44118c8b1076216c43082c120be1c7438f87af0c461d140de847103922c026cdc237109a0afa642ca8b0e55106e4da841a989712742538208880b12a42538404986f29ac7218c8e985f14d4066825c979f06fc38e8d03179d2fde4ec8a7e979f078c11646bd96d6290c1cc43918fca0972022c0e707220112152c8b50d79011602280e701ca05920b7cbb716120202022c0e701ca37a4022816f072201c455282a519361bac5e5c7b300e223c41fb864718622f3c0078691179602848338981129624ec7d34bcf8f66022c5e5cc3b10fd0a960388aa505de129415284e122a505be0738071008a2a9407080d705de138c0b78c9b054e12945e585e3048209b40308371838a08220b7c0e701ca0e440b7807522a505be02284e301ce03940388aa505de05bc25282a5a29a178a0b7c04509c60cf407380d701ca03846f4839100e22a941778cdf0dd605bc5e7892f0aaa2bd415285e31076219c5f185991f9a38b477382c0854b0a942718071154a155457a8ad10bc62f9c6fc8eb322aa0dc445187711a521efc33f437192761fac4ee8f75146a19144c78d91184a0dc4642895c979f039c5e780448b232604038458d8b1a16447084bcf80e22a944c04bcb9fd2366c7f24af983de08aa531c7f710120f6a464c4d109ba2efa457c1c5058116064c88bf71c2d0fc61f888cd086111de565847713b914965cf87148837214c0e4840594d608a680182c080ef3ecc114404581ce0394497840501ce01c403b8de901c2039406b82ef01aa106c54b8045157622bc5e780751192160409786eb0e1226044338a9709ca2bd44a38a63073e0e74524837106920da42048411131e)) (q (ReplayFast.packedGroup 6 0x20e46b78dd700da018c67d880b150615747498fb304fa3ed462340218dd60f14267804505de0cac2d3812f03a6107420f8e8d077235bc74883691ffe00845478a8319f6375c03a84e51fd50086375832b025e074c74685a7083a0ee46b78e91083e0da47ff836b07760f14267804505de01c425084dd155a15742ab8cfb12d62dc46eb8075032e22cc59286150041137609785a703a6107c1958d6f06d61bac1e284cf008a0bbc0388ba117523ca46bd8e2d1c863b2c5f28cdb07c205d46eb806d0e463fc2250c5510bbe126c25041d386560f14267804505de169c097894f0e02366c0e9883b10a6293c52d84dd0aa2177c5f28f29094235ba393c80b1465128603884a116c913760978acd1ade13743d98339115113766eb807509ca2c9c7598a7b210e13744f5470186560f1402282ef025e2dac51f81751ade01d419583c5099e169c1778e2d17c620e46b78b6b147e2d9c7178d3316d225543758071025e33ec393880b1506070c855910283a71bac1e284cf05de0cac2d3812f0582070c0e98ba91e523b2c5b08be50e021c9c41cca8f22391c9e3d982ef008a05d402f807119f60ce46b7880b0aba3b42391c4610aae426467d880b1506440a380c32b078a0114177812f1bae35ba0e9c3c512aa0cac02281d308c2155c4958d6e8c3b202c88141d38656074c6b74611901609f20e9c3c505de04bc2d382bf0466417c1608d9b12aa253c022832b00e2074c03a8dd7039207140e38da71c8a2c9c7ff8b7115ba185445941d3825e169c19583c505de133c4a7861103a633b2308c0711582128456641d392aa253c375832b078a133c02282ef00e2169c09781d3094224720e9c7b319f60ce42ae88a912560fb47a081cf03a61c7c63c45138aae0fb2267c32b1ee10f1619580710e021bac195898707891286074855318420fac1f6806300da0ee41a38e311e45118e324864501f10f162318969065a0cac21382fb00e2169c09784a1151e0f145f48a3f1ade01d40ba80e91b3112861958dfe88c70cac6ff832b084e2a244b4832d05f6169c09783c517d228fc5f6807102ea03a46a74427959a37a2195c70b0036000c17a82ef05f61c243d986eb0e06078c4128f77035e188c3a2832b172a022c324837886570cac4d54405845a08bc0d781ab0e3a078400743ef89fe3fb4116822f03c22e421f0c9b510a629aa1e2c32d22520cca1cac90912650de641287b318ce0cb41a9cf411145078e1998ac512d1000e4a5801b1516169c09780031c2d03e6196913101032e4481e40038e12078c289851f076e118c07c80810e06006c54580030e16252c2d3812f06a638342d38e2d1d0a0afc4298ff086a71ecc09780a106a60de45918a3f1c5a2fa415c85df03860ce427f822c86f304bc0ba80450dd620947bb914918cd0d4e0b7803d0076368a0f1c01b1516252c2d3812f099e03e4040870300362a2c001870b1296169c09781e311fa240c4c08c911936323c6498e2f1c162bf42528e4314f6299453484a9136a2134384887f06d23fc44908aed17c21c547ea8e510e4228b20f1c0f901021c0c00d8a8b00061c2c4a585a703c600f46a58b9d078e1c2401e8aed17f6352c0b783671dee0e545df8997130230ac649861b14f61c8c4f641e3825e06741a984c51302326c5968175008a1c241f28825065a078a1bac1af045d0d4e213812f165a12940ba85e1008a1c241f2833909fe20940f1c0a1045e06bc7bb419d86d20d9c6a582411c222e7426d81e3078d03e6040801b1516000c4a580f90776067403a84e503c740147598c93130106761a980f9076e020400d8a8b1296169c097819d00c2010c1ba8b5703c6326c5968e0b02ea0ae4160804520150dd6464898119362cb41538e0b06f205d20cec35301f20edc09785a71296006c04080031a9623240ce8aed1516106c5da89b7080a21344c0871519261e2481d419d86a603e41dd83b700362a2c4a588ad118e0dd40ce817286eb333c545894b0b4e383472190f514ca2134508435380362a2c4a585a7025e133a07cc70309420f14040870300061c2c4a585a7025e0d4c5d980f9083d0d4e7658df702ea03540228825066615c4522829f038a0f8207cc70b0e060f141a9812f0b4e252c00d8a8b08360204001837516462d0c0ba80d5008a209407c83330ae2291458c82a319ce010c5e881950f12082a1bac3c5025e169c4a5801b01021c0c001870b1c5a0fbc0ba8ecb19320dd226ec78907b50fbe06a8045104a0ccc2b88a45053e010c1f0c23105710f162d3894b00362a2c1e1d12917d23a3c1ba43798572024c1044375951626021a9c703125d020600d8a8b1296169c09784cf0102323c0f1cc85003505ce4648d5906ea231c5df899313c9020605a80b9078a0ee400280af0e06006c54580030e16252c2d3812f1c5a390c15c82bf0dd644ac253884d03c6247c5e68999010230941a981d5167e2d045c2837909b60d240b98c830c1218445d841738e3e02d405c8823106a05cc5f28be71a6629ec4f687270e4209d47bb4353933213743c489ed033b0fbc65e40818006001409785a7017238b415c84a700361c0c1dc83c5078602d472182bf109a078c48f894b151644ac5e68c2316ee2fcc456836b118e0d4c5328a11033a075459f8b0d1d7605d43848080833b266438484dd0f12067475e861d196e) (ReplayFast.packedGroup 6 0x116456583350f6e027482586f31c6a062c83a810f0c92247a3a1c4bb088a11642478ab51296169c2278abf159621245408503066a157440187050f6e027451c822d032a070c1798705013a26046488c9b1a66382c13e82c1092b0354092818a891f123c24a45ff934e27fa24ac4bb08b20cd424a90cf21c61ba467d44958976116437c86ff0939123e25d84590a060cd42478ae50f6e027451c822d0e861db426081ef0012016402884950dfe062c63381c1021d125628187b7066a02741168a390e861db426081ef00a2003400484bb089e12542ff812103151d0e4ff87431ebd1a2648283b90d112b9625d845508b2113c1528932892b1ed419a873b1155123e281833508d21254300848f091a28e437c87b51ecd28e628183350f6e0274117449588d211ac25d8445066a175424a809d0df2140c3da8f471152218c3ea80e30e3912562818335092a1ed46e4822f036a2b9224ac4bb088a11a423585d508b2140c19a86f90f6e08b411781b5092a27fc4e68a3903de1c7402c80510de6222225dc503066a12ec6d190f10c0e12346b58e589b47368c25d8503066a2b2c6e085fd091a26bc1174dc1866a368c25d84690a062ad423585d521ce06426d1c09d1b46027419a8503097643c4303848d1cb21be43da4db79ce6181a25dc4bb1596024428183351b6e1edc04e86f321fe33126dbc4bb1b471be456544bb897635ae3da89af8df21eda25dd0f11b96140c19a86070a4e38042ea84bb21c239644ff8743135e3d2c79f4d0f835e06b42e0831499130d9c1b58c8899e3268c1ed8ca499cf1a2c6078ea498472b4c6234047808e2f0a610cbef077e37aa5d7cdd10b9605443714a71924637046108a1718462ebc6108a7112462aac6c486f910462282610c923175e2aac61089ff1bea362452586f9104530864918aab1b1222dc4668d430df230825d7cbaf00e22aac49188b71b12233453e86f90dde219a642c33120a1308e3d386f90f55308642e87a6978f166c5e34bed86862fb25fbc367099a35ac7d84bb394962ecc70f4bf38772036c1198b0516be09d25f6c4d90f1634c41cf4be186ce0da420984090822391c7228df717512f3e1538d6703fe3ec41cd836921d52ece3ad8828976328642d78a76975f272c7954b97833207dc5df910705752e462a8892e970b234c1d944a18766234c479447588ea12825bbcb57161a0c84681871d045e08b40d981db21ba09442374b57961a0c8412583748e13359c25283eb0bb6132c26b896a899f1c242674b3f91ae195259ecdb320e60b840d58b9686eb340c1ba871c96332b147204b0d864207743ce822c95bb1cec14e4aad845e08b40d88f8294b706b40d785c3149f21bc18a47cf9b221b843248b95129d13a63e187cf04e9095e27482570a750e061c08a76929f05643668bd5001d0e062dc8fc91d82032448c83d885f70bec1c08338923b35f41f6456f824a10ca274c71b10da2fda223c8b3136e2dc2216c3c9173e22ca17dc2fb00420e04215cabb0dd60f941f8c86711510e06385809085f7024438582fa86b3249443f42fb89fe0bec0488441085610b41ac870322a50d661ac838111e50d6622084ff07660d648af8dcb07e223ca216c2fd01210bee048844109fe0bbc17d8ba916c21c2c21685fd0c0a14f456282fd088e0f94117822d032a1c24375870307de161413e846d0fd60d4c38b8fdd18cd111e234848d1fdd10b627f84410e1610ac17d8f29192216e42d88dcb15160bf44c087090dd61c0c1f2893b228a08b40da8f41213910ae56587b50c0e181472c848d1b950bee22084ff05f617f429e83ed068210ac1be837f05fa3f6438486eb0e060f94116897503de1c5c3b3909c885713fc17e83b285f7110417d90c10add0bee17d855d07da0d046e585b1088213fc38587090f660284116822f076606c443f837f085a10ac0f787670dd6236217dc2fb05fb1c2405042fb9b960f9467842f5824a04c444342ef89d20bec17a891d00420bbc17e8db70e12111a17ec2fb09d20bf43848acc923b0bec17782f505fa0bac55d891d1a0620547f3491d85f60bf417782f505d61d2a274c2fb09d20bac17e82f505de1ecc3a547238e462aec11781ad035e06ac5e78e011ec51d2e55d85d71e8d13a617e82ef05d613a4375896887df1ecc27f822f03560fba320c0071a962ff46ac8641131e26d43a589e289d30bac17e82f505de0bec274802115961bac1bc43ef888213fc6788dcb123a42b41b18f9486f31ecc1f7846306f10fbe3d9912f0122253c1f789f701f2057c650897f1c3127de4308645194225fc688494f8f66002c00680f90e2e191448fc62f0ce913a617a82fd1c5613a438b891f00421bac7a0864502b225d4371491f85fa13a417a87b305f60bac55d8863115124762b8843d0bf913a617a80971c560bf43d982fb05de0bac39d891d035e3c246ee84e91d3e12e425e86eb12d22aec2fa802112ea24b248ec2fd05de1cec17a8f768e772054410871c8e47205486f460f868a183c56e4701951e248237eca8912511376232836708750d2626c8349073d133e37e80708657264451a4021865601c437e802089430d3423e9010878b2a3c89441d3865a1cea036cd4b173900861958d4f065637fc37583c5099e0114177832b00e2169c0978021175e2ecc7428d331e5238bc7658be302ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10744f6888b01721ca477340bd846205440f08e351c42189432386751a82042c47f868d1a520be40388aa30da21dc446788c102a613940088147024a1f4c0db8233046a02f44458c6318ba316c1538e8f14f638fc4c089ed00ca25046a58aed1ab2265438a40bd80e21ff4401914b1d3a0f6c05e8ab115da0d1c53e836900ca3a942c48f8a8fa70be427281df0b2a2f8c5f38beb1c5a29ec73282c113da27ac44581c70e52277a0dbc9bf065e06da3e3c15103c238d471086250c8e19d46a0810b1b1223fc3468d2905f201c455186d10cee1dc4467815310fe051c092883f0fa61fbc11887c71116318c62e84a51d1e256c4c089bf065e252c0dbc1b7198a0a7c70085f513a91fbe41f8aa3119e27cc3f78e2d057e16242ca88ed14fa0cbc4158a2115611fbe41f8be318ae256c44589bf0fde06dc5588e0114f927ce2d3894b057e20f68ae89808fa720fc3f8823711161f4c63185a71c16366a35ec15103c238d47108625116e191c33a8d410216362447f868d1a520be40388aa30d5a1b4433b8771119e23040a9887f0022051c092871f0e7200dc1a0823b137e00144c08c991cca186c41f883d046e1f4a30dc07109ca0d045518981193607fc1cc8367073e01946498a7b13d627b457e8e0b054e0be430d86bd1b2627cc0e487151ca22dc4497847106b927ce17c820d05720aec0cc85a71086322235ec2f91dce02f442182ba8c3708cc7798ee703320832002c071068208ec17c84e51296001411b82331dce02f442186bd1a962bb47528c0317f618fc30d8c81125e2ac41ae8a7d08e216247798e45137a382c5eb46bd89ca27ca05ec715179a2bb45fe83690c7a0e6487b8b92800b0be427286bd108620fc05e800513e70da403283991a6219fa35ec07112960be455184e50fa627cc0e283690d7a0aea4f9c2f900e22a8c27280bd03920aec5b38b6b16d238b47948a431bf2315c1cc820d11160d9c0cc90eb229502f60388715148e0f6c5768bf11d4a186c640892f01b60ee41f480bd17511f4e3f8888b18b2318c3e98e0b1402420415f49bf865e338a11dc2f9154613940ef85950e862f8c5f38be91c5a3acc53d8e8f0b9a0e7c4f5898100ca252c4e48cab179a001c41f823b057d23fe36d86bb141e1d6c85848b185762c145b546d9977e30d45e343a3846e1fc413c4207840e07dc1028197057a40145218b6a872b2f444df8c4283c301c404e86d9072a078434683a30316063435d833511621894414890912ea116c43f482991121b8432486470fc2003c45b890f01a51e366728a6a8747078436c868d1cae1924443886d0e3221bc664888900e20e8c650826a8747078436c8e570c922224484887e83c31e843c686b70f4202743c686230e3a191431286d900e2062c0c68335116220a400781e100ba0e8c22d8975108d20a636c809d03160cdc6f087a10f1a188c38e864500e21b7434888730dbe09ac4848817994221fa3c6c3950db2027403886750c92395c0c686bb1a5622c43a7c90d12650e5604e83950f421d3c72b86b50c9219d23a7c3950f421b6404e80711bc2062c0c68335066e0ca445886ad0d663aac33a88290e3a1924323873f1266242c484890f0dc21e343a78037001e034c12c853108d611b40f7822b075a141c4fd89f314ed1d3e47f88f507550e5636c809d0d1a1f5440b86e1110e192472b818d11620e5403846d99c6a042c31286d918621e8434686bb0faa350485a46d99c6a1894085814d02a6054404e80710c8a191c36686d70db21aec63989dd103220a454e874f0f421c7439f8037207a22dc19a890b1eb62fa47478981129623fc56b8e371a8523fe6fe835d08d213f457c474f8c8a38d408586250d9a1aec4ee807110522a740a8881905e6054c36b809d0db231cc2ae87eb0c8e00440a381250f7e30f44b285951eb623fc5f28be317d22fac1358d891c5e38b47478e6511fa28d45198981128e32cc421888b0e9e0b02659d0851be608d45098ccb17a2266c6214c3d987a11546fe88ff8aba2a747ad8be51c5e28cc1798cb3129623fc4a38a2a99672a74626c1bd1eb530f622d88f5091d2b966ac88eb07b632bc83f4a2b8aba34cc7178a351f6628cc4c289931ab223ac59b8ccd034e284c29182768eff0bcc2ae8c91193238bc7328fb3130a222c3bf8d58920b2614791484798ce1b8c36f88890e3a1d9c42348b180e2113c088809d03160cdc554832905d6378421f8595125e0fdc6ef864717d2319c74789811276252c37188891d85211e0388c610d22003c324805d11a623d2407cdb31fb212f41d946ab9076211c7298d4284d709ac37986ab02a61be437f8d8918c234d436f86e10c8a1e3433286ba8d571bcc13586f90dfe362472b8d350d551e5e226818c8b1f11340c9426b9e6a1be437f826b093912ee1b58367138d09ae135894b091e166455482ff037a163c2f085430a9e12ea239c1bd0bc109ae37f86f912962124247859915520bfc6688c3d189a32cc4828c9b191e32647058afd094a390c73285df0bc229ac5348473098e145c7088b9b0f2e22c44e3870f0eae1d3415e888b145609ac40748b18a2e22c41b58a11083e10642a98133078d1e5e38987110f8a1e5c44549059296123c55489808e87131c1b385e11e4a0e6225dc4c716e1123e25d8459091e2b2c38284bb091e17d42818743222e) (q (ReplayFast.packedGroup 6 0x2e2c5c98e2d16960af4138c263041902f61ae8471068201c455184e5017a2f841cc8b8d17162e4c7948e2d1cca3914445840b04e20fa205ec0711546260430d8e8f046e1fc45ee40938d1e248c4788eab0d76157440c40059a8207840a88e3502a638840858625000a23f4347892311e2242c35d80930a2e157440c879f0179145e6fe80710c4a1aec0db8a9d05f21fac00881250a2e26046488c9b1c5e2bf42528a351db21a0c20e841f1e460da41b3899d12d51a0e2c485a7156a3a5453b86d713e219d228bc071153a0be431286bb0fd604944a589470a2e077c38987771086222c62c8c631e5238bc7058a33146a173482f840b14260f9c66588bb1885077e03889470022077c66f8cdd1ace07fc7da88db068e0f9c204839907361364291c4cd00ca43aa0efc071128e252c54e82f90fd600445198a3503be266c1a3899d0472148c1ed883f141a2f842a38ba917263ed43f7839a8a8f0be45b08df71cca09dc2518b971115148e11c82f9199e32c44e28523107e28345f08bbf099a071c2d08b4f0945148e11c89130e2a284c5ff83b70c7a0f9c5d48b6121ee09e406d8aec847308dc88841df80e2251c4a587eb0c4a004475288eb181e30046668ca30c7a077c7ab8a130d06148c11c45178c4a1aec40c8e7107fb191436d423984ee2fcc5af8d4b1dee07140328afe83bf1efc38887ab134219d4238864506ba1c7439f8036812705440f08d411c6a388431280050d1e042c35d81b705f21fac038815311e2242c49188b511fa004409288f5152e1e3c0498713107e222c62c8c6318ba316c7948e2f1c163a3c53d89811296251c11c88eb116632bc5bf8d0d13260d540ef8a3307ce1f441bbc40b057d077e417855d08aa2382049c1e11a821aec0db878f00e22a5c17c87eb0126252c4a381df06ee222c41d86db0c8a20641fe8cdf19b2129453d8f5b15ca11544c7819313c626c435585ed14fd0ff62ae8a971f6626143e9437798b2316c7178a7b15ca08e64c7898513da34342a3855909a241020efc78f00e22a5c17c87eb0e8e072442188192162222c2ae867518b2318c62b86311c5e382c5e98a35130a417c4de900081271e3c0388a9705f21fac4c08c9901263994421888a836f277450780bd8c8a19d2049cc991cca326c57e8c911c5e3ca40388a970fd61e3c17c888b1076212436d8645103215743bf8fb51f6628cc38a8bd115da332c1bb8a130b36107a002ce350c4a042c710801102a605440928d4103c201c46c4887f116e13944608647119e19d43b888ff0d1a1b443568d2915460be435e871d0e8e1f1c0498005017a071c0ef81c51dce352c65881b71302324c64c8a7b1cca27b44f5872913923bbc44541b79962333c0a881e11c6a388431286470cea350408588ff0d1a34a417c807115461ab43688771119e23040a984e50022051c4a589411d4a27244ca89eb196e33047948e2f03fe129411c895b125e2ac41a38bb114fa0e641c88e01081206dc2388e4683bf00146c4887f116e07846a08e35021618943238e210cea23fc34686bd0e3a1d1c35687c70126054469482f900e22a8c3688771119e054c27281df13da32dc6608cbd1c5e382c2528e8f12b626044a583fd12663d642278193065e17b4401914f11d90ff60a881e11c6a388431286470cea1a3469482f90da20494558870914fa22142c482be84731fec51a8a2d0a2e284a0efc15103c201c46a0812502a6233c71a8e210c4a191c33a8771021623fc368868d1a522a8c17c8093017a071c46084e507fa077c5f38be914f63a3c4f5823913010ff60a881e11c6a388431286470cea350408588ff0d1a34a417c807115461b443b888cf118200440a981250476252c11c89eb196e330470583fd057e2214384898f0b021cc43e9c3db1d491c260a881e11c6a388431286470cea1a3469482f90d5a19dc0858153028e04944978ab117e62ec41c881b687fb233c2c4859b11da29f47288a36847701c44c08c9b15fa364c728892f077210742c485a7156229f211cc94b128227246558bcd132a309205ec4e5041a2d245a18df916963a3c7168be7197e260415c895b13da252c2c4859b0b4229f47288ab0800b05440f08e351c42189445b86470cea35040858d8911fe1a3469482f900e22a8c356877110fe13940a98147032a0014397819b13da26fc66084a503bd001671a810b0c4a388401b8341116e07846a08d890c8e19d447f86ad0f8e1a3469486d10cee1dc446788c110fe00440a9814702a20494038823b137e001430d409382a2078471a8e210c4a191c33a8d41021623fc3468d2905f201c455186ad0ee2054c2728147024a08c405e8849056a0abc04980b9047208cc0db81df17c62f9c7428df914f6105c10689ed13d611fc644409382a207846a08e35021618943238e210cea23fc35680bd055e0ad43468d29109208c417c807115461dc4460815309ca00440a381250fa620ac1068211032a066c397809300ca00dc15081b713b614f41fe8709198120ae03884e516922d2c7478a43197e26044f68941132226544978ea5200a1fbe0328d4a8fa7139438a8bcd15da2ff41b480650c7a19fc5798b42817b05440f08e351c42189432386751a82042c47f868d1a520be40388aa30ee2054c2728011024a02f42d3894b1302326c6498c991c162bf453d8e650582) (ReplayFast.packedGroup 6 0x29ec7478d2d13d626c453e8d430a66172c24c84b7076623cc1a089811f6a23041f38941178a019c576888512d500d6444814d000a1b3401a84a18eba249a01ac895111205fc0bc81531c6a20cc1988867100613bc2a88d231a8201c401a882311222cc42a24035800a01c435d8d53006a128455948959066348c44481530b2a05341988867100613bc2a8807105d6350400284c50bb22f945f38e2f14f6224444a89270eba19446a988f31565225626288671a8201c436d868d0d1e24cc5578d530ee21e9c55289eb136229f46a184af14322eba448c86700e21fac4ee8823113a2a7c4e98a33116e2804347907b0db5222641988671a821b8434790610a5d22164cb88b290f7354c4998aae8d7335040a386b8900735040bd86b904c113be226811110660cc419b8d2305d6350400280711ae21e5c2ca81251c6a00441ad8803098a13bc5528791225221ec5f18be71c5a29ec72282bf058234b44cc8ed489df219c559892f09de0fdc47889cb1eb228746a1487b898a01c4552879122522f945f38be91c5e29ec74789eb0ea626044a08947125e36042aa8ae50f823582419d08b000920be3d78a7090573544487843290072e141fb47fb800a350413080851edd09ae135831c8f2f04443cb47f188aa32b23f7c44f18a91f4e412832f021e2b142ba878f1ef2078439c8f408f8f2af475347b98aa63f923d5c5511fc91e7e66b8acb10b62044453478f90462b14453477f8b2e3ac23bbc44f0676063a398c1bd0bc51c2628187a28db30d14343461390ce2aec30946bd85e215442cc8fe48d531cbc13e468394d20c9430dc2370f8a09e22a3c153087e06322a2c59505e2377a291cab320a111ee54080710676335c54b8a8b1046219c453441586f62bbc459440b85da01c42cc847287f30e741cf836b08f6007c52e43ab89be139419d8cd686ef314442b435d89c63e3219fc1bd20ed0b2e024804f110d0b1e6fc81c304190b1626f90771c3a084a100c4e504022602137c9031425081e70582bc83c30cbc15141df86d23bdc5768a090e29034e4a089471c1102f64db8b14812707146cf403797ca2f9c5f48f291d663a3c13740059a8207840388005017a0b1c04980d30cee1ac4630868d121a1a440c5818d10fe22dc17584e50c8e234c46786e30cea20ec3b8875b112a1ee4551871f0e72077c497843f089e0fe4763803717ce2fa45f5800f1bf23acc53d8e8f1cca01742c18d811faa260444581c300de3a948a58e290419077e371875b031622543dc87370e721c7c0388aa30ee220ec45b88c109ca0634175893303be081c22d8d2517ca2f9c5f48f291bf23acc53d8e8f13d627b44c082c5062e21ec1658341068a0d1c1a180371a3a003c652805d166e070c7d142cb87da0f9c1cf8901016a0194037895d15da3232162c2eb09ca34945f28f290fe20cfc77f82cb127a10e475483b5068e0f9a103c8950eb61dc441d82eb00e21114191832f0bee17a42fd85f310f61fc45d98bb1140209641038341068e0d0c01b8497001e11bc01c849912d63bcc1628ea50db23562162c3db0392102a103c20708e2066423784c3038608345a28b491e523a3c521826f87ce2b0c4c0420784b2081c4c08c9119363ca40ff8bcf07ce0e64032836712d509660758450840f2f841cc8b8d17263ca45a58fb507da3b9c137820c83bf2a8c27282eb111631646318c5d18b63ca40ff84a51d1e29ec692898113da1114191832f12823ed428b900500ca2bb44598347132e2f841cc40d3800a02f46a082c7012607840388eab0dc21b7c31886490c8e19a472b88b707ee062c0c686bb11fa243c49188910fd620643ea8a9d10661c7c39f873d01a6003c01b834107560d7447a846908e20e2c0ef845b067e0b2c21c41df8022224440c88330e3e01c454e87d50fd60bac41d81e1088a0c8c43d825913022f840ef8ba917260e64291839a83bf00440388a9d0fd62d8473290f711161ddc0ef8133082a2bb438a8237040e09da12cca9d192232647948e2f1cca3ed41bb8a3311161ddc11c40d385d620ec05780d304620b1419f8259088a11542fb85fb0a2223d44ff89b10a2e15141bb834706863f3c2a38981191e326461990f715d1151e7e789471d4a23ac4598d4b1c22072c87b84cd0b422f0a1bbc51707ce151c13b8b5916be38b47478981081a0dda2a3c1990a8e32645c9898117c20e64101839a8a8f066473290f7111643ac2d082068a8b2ea47948b611cca324413b888b13021ddc10384150a8d145e1a280eb123a19ca163c6650d521b7a05ecd41197619b45754093800a02f449188f10126157408740bd817a14f40028d4103c2362443f88b709ca191c5b788d311121b7c3718675222a063469486770d221ab441d87710eb60bac00787b90072017439c81c3058e07ac236849907220a8419f8445089e155c2a28bbf081601bc1a2839f1a620842205c96b1de6352c09980db116102f629e80051a820784038800b002238840858625031606340498d8910fe22dc4608647119e222436f86e30cea34a4356875b0f721ce439b803707f224cc1ae846b017a21e4511832315aa292a05ec3f906ba11c423583411a5207843ad87b90e6e1ce438f877110761ab433b84e505d614f443d8391054215442a284450bd217ec5d98a01017a04dc0998d4b177e071c2d083670732))) (q (ReplayFast.packedGroup 6 0x64a085c03500e2208c07a80051a820d8c0858337219e340c0c581cf154a13846c288a300be1af42f18f41128624f45f28be70e3e34cc7598a7b1f2e3d440cf8c7b1ab20d1459b83db034e08dc139410b9a820d8c01a8071000a137c03d817f154a1e4408590771a46393c5f386b920523e720bfc035000a01ec26f807110461e9c55e83a11aa622844918a930b3220ec12c8f971ea222dc83b834311822f945f18be717d23ca47168eb31d1e0fac722839d1302240405b804115d1042e03d84df154a1e4483b8bed058a2f945f3819b032e34cc7948df91d6629ec6ce8edb04223ec41ce8dbd13d607147798cf11346231c13c8c9d0f862e045db8c21160604cc1bd40f5800a01c401a8d4101aa042c72b81111c6a03d42a8817f05d6060419b818509be01ec0f5840b154a1e4483b8bed058a2f945f3819b032e3ca46fc8eb3180e29ec6ce85831b7a18c44d186210cc1102e0388d41006a001406a8111021638d407a855102fe0bac19b818500f607ac41184df1a460d8c07f87a7157a354c549907717ce3acc1ce8365075e252c20543af924635420f5c4df153e41dc5f28be717d23ca47598e8f07d60e744c083b506ca1024219417f822203d42a8803500e2395c01c810b1c6a03fc06a8d4103d60bc40bf852320aa2a4c2cc8abd1bbe1ee45f28be3128624f46998f291c5a36741f583ed1ab20d146a58233214202dc8668a63049f1d5415f41cf90ce0eba0bfc071000a23ec01a40f59a82042c71a836301fe395c19d847b0f3e184c0f580f5039e248c0bf41cf888a169c038894b006a044472b803901aa15744188c91191e3ca47178e431f6a3e141f68fb307c21b620bfcd4116de22da07acd411cae042c71a833b0322013c5944035806a115407a8833067614cc3f88e5f1cad03d601a810f065e1fc2033c8b511e500d603880350e0a001201ac0350a6601c40bf88670a461ae45528261075e02ac2a98067021e209469b818b222a228c2ca814d00221dc4366824f0bb6073c5f28be717d2263c7948a7b1d1e27ac4c088c3128203d445983b916fe0d541f340f580e225044a38ea511662c745bf80f506aa0fb2127c4c509c6445c88d81ab1a06093c2078fd8839f2a940e746cd954a135c4c981cf8bb614546964067806a05fc43386b904c202ac2998067039d14ce088844d1959073e6a0815103d6395c0c540ab82a6110c0c8406782fe219c35c8261015600d41d780710d9a377c5f38a7b1bf22f8c7428e2d17ca38bc7948d330a6615442918aa5000a3ed44a089470f2e049471a801100ce1de40e784cb09ae1fec40183b71c222dc44758cd11057263c4c28a2f0f8a284a401cddf17c63a147168be51e52154455283eb082e010c16090cd0f9a09a451547fb92d62ed420b41cf928e25046ef8be51e5215447da8be714f62a946c081cf15d11de67178fb30ee21de445187eb146628ac11c87cb057d073e4a38941154a15446ef8be51c5e3ecc5f38a7b17c638b47948d2d13d636044c988b311d62dfc1aa83e7076e384456981cf1c0a08dc8664067954a1e442718d811d4a352c03387ab838a08423cbc0710a66251c43383af0aa202ac2918aa51a8200140c586e101aa395c82986af1dae00e445190470ee21bc42718fbc8d9b05fc43386b904c200d46a086530316064472b84430b2a07aa329c1510b2a054a299c07110ce0ebc2a880ab0a462a946a089810f72324464d85891c5e12942f184c509c614cc7f388a30de205447ad81528a670ebc3f589dd1e3e2264519822d14021db453f40ab9a820bc41818f8901561abc6f043af955e208c453417f82fe043c08880711526395c01a8e5f0886350407f810b1c6a07ac2998f5a83d73eac72780591f3905fe01a81eb031605fc0a841eb806a0ebc656417f806a32b46a0818b222a07ac0bf84a083d7110c2cb807112962a4c01a868d0da207ac4518d030f4e0bdc277c1bd225107ae221859700e2252c2268a9303d5128681a8c750db505fe01a818b029a32b4221859700e2252c2268a93000a1b5c0bf81eb9046209417887b882ff1284451403580e20bac4198d23006a2a4c2cc817f098a07ac0a985e117d23a3c277463b8bc214ce5f48e8f0e5513be038894b152616421d8c7911f890d8e346885b0dc107ae0bf84c51066348c01a859900e22a4c1758d41075a0ec41d2818d0f2e03fc2f08be91d1e01c40f5894b105507ae31d807082ff07ac0bf87fa83d735040bf81eb0dbe01c401a8a931066348c2cc82eb0f2e0cc42a885df17ca3ca40028cfd06c6016c4a584431ae210cc1d980d51fb507ae419817f09de1e5c01a83371a463504038868f0d2222dc00781eb0886252c1b143839a821ae437086e31e62003a1b1c071006a2a4c4198d230b320bac0bf87970f560cc20f5c653170a0e0c371805d06c6218423481ea89df01c401a8a931066348c2cc82eb02fe1e5c19885510bbe2fa4747810b1ae2252c2c8417f9066348c01a859900e22a4c19882eb024a38d40a9817b02fe252c2778c4d06b513be03883b306ca107c7428be31bbe3d6c497403590660cc419b8d231a820014433880309de222471a815302fe004444a80350db61a3c2998d41116e1b344ee8823113a274a366c87b00e114ce34685950aa201c443382eb0ee2226c44f87a7154a138c84d8be517c62f9c5f48f291bf2) (q (ReplayFast.packedGroup 6 0x10e44a585a71302326c6478c93094a390c53d8a69140628141d88acb04d30bdc2f0423b87f617d4294857f08b6149c21c41a785460a6c295839082171b7c35d804f0c52003a07ac8611e820104198810f0316063c41280351a820014038800d0cb21a440d786df0546195406dc23b07f501066a0800500e203d406d810b04d20d8c02083371a06063c0c58cc708f2020c34886b90dbe219c7278861111e375432a8be9116a3a3c49983e3087d01066a08269008220747a0908c808300140858303006a137c03d807101b62a7c2aa907717ce37e423d8eb3073a0e7c5f48e8f17c638b45f28d33034e0dec20785991ac60e0c76b8d9b003a02c402086868707036c038810b153e0c0c2aa803520ee2fa47478005081e358c1bd84df00f62f9c6fc847b14f63acc5f18e4317ca38bc0d38d4104d20d8c07a83b10f4e0e0a23dc7870336084a1c1c071153e001401a8d630b3201ec26f839d06ca0e7c6a083db070620ec23d8a6b0952231c725447b89be0e741b2839f153e252c4a18d5906920d1c45d843f145e3b042199065079612642e74383800a01c401a8d6300f6350435c86e10dc61a3c79789811296250c3cd8d590e3a0d241a388bb070610fc2a38a2f004a10cc8328745079612642b6440f86f600d4002807b0216137c03880db153e0c0c2aa907717ce3acc1ce839f17d23a3c53d8c071bf22f947178d33034e3504134852f0c622604207847b0f2236044f686611f7a160223dc8671566388a207c8c5046e1fdc5198a351eea09dc506847f1176310c7e78c8712b90dee03880db02162a7c1818555006a41dc5f38df9000a01ec26f8d4104d20d8c6918e4f0d72228c8078771143d069e6a0826906c6036c085855500e22a7c07a8035000a1d1c4ee81a706f6348c727906903161ae44518479201e1dc48a19077038638e21bdc10b0e8e27740d3826901b615540388a9f01ea00d46a08005081e11ec19b8fad031610fc23c808306f641aa23dc4df00f641dc3bd81c91c71103e085874713ba069c06d8035000a01c42a28be717d237e474783e309be01ec3bd8f3887c73504134836300e2036c0858a9f066e340c451872b10cd09a606d810b0aaa01c454f8005006a04940a88e3502a6194c2a2801117ca2f8c5f48f291c5e38b47428e8f02fe16444a5894707c61c4c0e8824f046a08cc1348aed19a23df2127c2f1049e4332134c235046609a45768d4b1166367420741d180d20da40e8863715fd103e6678b9d14261374517899d177d0f8e038815301b6042c54f8555024a054471a865305e215145f28be317d23a3c2c88947129605fc7168e2f00220f8c3fb880914c60ddc6678d590582417c15f8a13046628bc773898f066e43521f1c07102a600d400280db02162a7c0a88e350ca615145f28be91d1e16444a3894b02fe2f9c6fc8e2f00220f8c1198237046a0bc42aa8a35146608e4659878709be41221f1c15300e2036c0858a9f0aaa04940a8865305e215145f28be317d23a3c2c8894b1c5a38bc15f8df3146a28cc39787cb06ed05fe4a0898082170cec06d80f51a820014038817f0fde042c0c5847901061a4435c86df10c20dee32a823b916a24ca085c33b0f3e036c07a8071152e042c6488e2f02fe1fbc2ae8fb313fa2aec7e68c8f1c86326c57e8f29006a04940a88e3502a600448ad85a71f6a107c1f083691a9105fe19d879f000a1e4401a84e500f6036c0388a9701ea042c6488c9b19263ca471781ff14f60e7c1ce8d8113d612a4463817f0eee063c2ae8345088a3ed449583691ffe352c576900507be282c7528c11120e28cc3e1868482ff0cec3cf803509ca001403d807101ea036c54b810b193607fc1ce8791192629ec4f588c7095226c47ea903713da301c1538c911c5e350409281511c6a054c176809300223bcc0bf823b10ce2aec453423b9db601c44a589f31076213411d867e82ff00443cf879109ca01ec0388a970fd6277435684a10c621d743288661198e0fdc4b38abb0aba40ba085c33b00e235044c0810b1c6a054c4a588671576331c45389dd0d5a1d74250410b867635040c7883110ce2aec37086ad114d036e0028071006a036c19d88fb0f3d036e6a0882306f6103c01a800502fe01ec26f81a7021601c4497855101b603ac1f185e319822f9c6fc8eb3073e0e741a1834708f61e4410982111b7a066c0218e9688f724bc01a800502fe01ec03884df0aa2208c0d38d4106f6103c2f18be71d660e7c1a38343073a2f8c716810b07c6326c4c08923116e230407580db06c62af43d383a11c46354c41d894b0b3224f47228d5900822c840a0440f80e22a045498aa510ce388a1bdc035000a05fc03d84df1046069c0858071024a38d40a98653002224bc2a880db0bb22f8c5f38e851d660e7c802834712823c8a0bfc0f5006a01c41bd8e3502a605fc205c45b125d0dee01a8337219e13840388aa5039e208c41681a7021603d40028d410de2062c6c288a300be11e404185991e822184057869112421c7c36f892f17c62f9c5f4865501d638b47598a7b1d1e23041cf839d18f626041a3893d1ab20f6c6a580411b35069e6a0830305e220b40a886f11b09042e5c8892f006a01c407a80050216049471a81530ca6004422d817f09be01ec2ec8be517c62f9c7948e851d663e5c1f5839d08123c8a0bfc337011e) (ReplayFast.packedGroup 6 0x74609b81d087470cb43a54375865a0dd2179c2f307451aae42486aa8e4f157439340e38e2e038a3bcc75d1dd91cd6074910a8e1721243ca4705950a40ba378ca851ac518ce42786328ddf168c8554569904615a2259c32109651b664a590be8d9b211485343d7916a0f5a35ec3091abd1ae65438f208d0b0c1446f467d8aa63b1a329cf1f1fcd0b0e55282c28c6f0c9c58c462d95663212314c16114b511de23b88228c430254848461395763e42145c28b1b99184655d8c948bdf25f480f45a192fa3bfa2c8c4431ed105ae54c816a8b070e341524581871a45022b6ca9d15410e460678390851b00c4146454f8a7234e2014c4cf00510e36385838c8a67153c73a453180a639e2294c93b129a149e1e684348a270d94256c94b0959014e029850380520272214c7b511510b0e55487b515022aa47a18c6b115100a637c86fb0dde00a20e0c28f0ad5014e73c80530a060e343da833705862a7c0e085050852144c5f48e8f1302252c55983f08a27140c2aa8a9f0f6a13142ed85450b2e2acc8964429871a070402989fb03a50706029838d066e1ed40e0842889fb0cdc3da842993f622aa0e0c38d038210a21d5c531086107061c685050756014c28182c30aaa2a7c1c68337098a165c2ed8be31c5a1ba440e811103160cdc3da84fd0a06144c1788855168e09ac0e090708a2727ec1d043ab871a0cdc1d54505887e0cdc7d68eaf03210eae374852285870e3419b87b5157a22a41c683370f6a1414161838d066e06cc7a086e9219d0b0e029838d0a260b0c1d581ae8587014c289838d157a0cdc27e81c10585144e1c683370f6a141678c822687572af419b84fd03821cfc7a1405380a639e41c6c6f307550a9637c8d4e84d7165409e82c080a709ac3da83371b9208bc02990cb0e7e4362029c3370f6a08bc0ca8dc900a6123c1358f19054a2acc68b852311521cfc42e8836854b155454f82f11baa2f945f48d331d1e0a9406a861102210a960c9872b087d014e029831d071a1ed46e481d90806128428288b50f6a37240ec831d045e2c346f0818b0cae0a3c01982a50ce914161c687b51b9236240ec84030dde3782274cab310d622a225fcaab14950ffe0da822e871b09ac1ff828f063a13a41c681d9097e003a274c31d09d226bc55644e987fe0a3c18e84bf81fa062a25bca7705ba350a1ffc109063a0ffc250c45303250ffe08483fe836306c46d943ff8de63782135c32904d6114c1ff81ab045e1ed438287b687ff0434194818b04d610fc229810d1c6a0ffc3798e35051e0ca43da8dc900a205a4063829f08531ba441243ff87f609ae19480a5821a064a029cd8d04d6044402986ff066d014e052826b01fa003c08685051b1e11346d4909100a2014c3d48db3051a0eca1c6cdb3045a1ea40e0426b9b1e11342f78337032502961ff85051b1e1134004810906b62e141d9838d08da11a425f84b7097a02940c9826b066d02966c78505089a0d6c4738b85021212840528f491b661e8c4fc81ab143610a448a8a7689430ca419a890f0853373c21484a087ff0ffc79a833687ff11347b485051b1e113407e8109001e0dfc1ff83b2899b0cec30344ad927625247f084328943249445b447f8c5a33fc40987a6881f292c485893487073c141c143e3942a36221d8c65d1afa43ca1d5c6ff00090e0e6da8a4a8477019409b81c506d22bca0f0c5171b3a187a0e7c5570217066413e40f58b4213340e384ac81b70d0c28940ad96e2384438a84e90cfa420a002c071000a1c140144041934e29c201ac87320b500a66a08041021e0cc406d88670d720e0c01a8041104a0cc406d88671146229c55d91430ee2073c0388523152e043c0028029032a06ac012807b1a6e062c17b8653015900a606d80410662209443388a715761ae4087803500e20a8c07a810b0476054c01481930373116c1fd410b8082209419880db10ce228c0878d4102a21e0c371875d0e3903d60208331021e2094151829b0a56002406d886711461ae40e780710e321cd412e86bb02a244d4347893307f5036e02088250662043c06d81e11e82393c07a800b037218a41bd40f581b607847a08041104a0cc40878035000a4454085865903a606bc07a410b80820cc4087911500be38d406d87d303c2393c2cc8f410f8e20946a0800508f2042c17b8fc7034d07860208331021e350435c81e1070738d40079115009e1b8a0f0c1e10d7201043e98331021e00d4038823b02a600a4205819280532094014802506f7069c35d423b8d7201044128331021e35040c586e1004a069a0f0c041104a0cc445188a70d721f1c0878d41000a054469b86e30de2013c3ae87bb001e06e407ac16d0545036e02088250662043c6a0807101b605447278d3706c61bb435c86e3114e228c02787a7001e2b4401285f503c1036e020810f1a8203d471a80db0dae1b4425040db81ea05340a38e3500822094198810f1a82001403888a304761b6c35d875d005200cc32a819301b60a8a11dc041104a0cc445188a701ea01c471a8147021e1a3434781a70f4e009456881931266113a07ac041104a0cc40878d41031603d435c86e10dc6069c0278025001d03d60208331021e062c0c78d4106c6209401a800500e220ec7a080f508f20eac085868f034e06e439c81bb001e331c0268a8504760a7c1c88c2f0a62)))) (q (q (ReplayFast.packedGroup 6 0xb9c0678eb91e36207474f87410d7508761458581169a115410d8a97000a11144a6844f1302326c0ff803300be29240cf809d191e390c6488e2f063e070c0ee888f043a27742ae8fb3114a3c447e6883b0c663f045804033851616045a6845504362a5c0028445129a113c4c08c9b15fa32447178c8f036200c4434831f161a2774788889105d215747d9818b1f9a04947468e910066070c0ed82d908de228c23887b3177e18cc1ed403383160a3c58689dd1b9236cc78d8d0300663bac3f286ba85d303fc72b81d90292342a0d8c581063e00c443485b3036216dc14585bb1296086c54b84b3161a0ffc0c8885f0bd6115422788a711521cec4ee87db0f6626041748c911926070c71786ef0911133636988aa8967140c14544898c3a202c2ae8c0913660dac31a88ca8363050c23c81b0851700c4434831f08b20a2c2d985811cde122404a81b0891316cc0188869159a1164266848d1cde0c7c83686bf018212242598e9e89130b6c10e88a8851711640188869063e18142c08acc844b00c4434831f0bfa42b4145822505af076c88d81c08437160410d42cd8e36403a146c7e70fbe3baa129c023023906c616b81b1051d086e562831f112a0c7c562821a84a31ecc050888884373c7424442178cea06ce46883f68063094410d85f90b022b340d980310b5a11ac18f828d1c9e43147c782e704a6085c5bb428d8366160410d86f71599086e0d980310b0216b414681b30b02086c2d6831f0c0200c42c0863705cd09460d980310b0216b418f825117120a3629586eb2189094612881dd0b022b340d980310b5a0a3486282531a0621ea146c581159a1bdc0d942518b0206cc01885ad063e0b9c10dc6eb1c9d085e10e887a836716040d98e4f04362b3410b86e91699085e2c081b31c9e21ac10d8acd12922b2c54082171d721c7c78d8031120e16b4288831f08aa113c2fc84450aba26046488c9b191e324c6998f291c5e07fc7e6828d00be027423c8a49033e09445b8856b0e2a070c319428d8aba3ed4116822f0316070c0ec819501aa395c37780db101639b413d421b8b0206cc78d8eb9006216b418f821b0ad6094423c82270e7e22aa10dc0310b5a0c7c146860504360642146c1b30b023c6c4328e4f08b23d1c37489dc842f16042b181b3863e16b401882e50b02094c68188a9063e16b401882e50b02094c235825108f22ddc2fc86be8063241c2c0831f024a085c12882530a6a14ac16a82cd1a0600c40a7828f02a211e40d98f49044e1c2438e828d09fe00ac3a38e81129a22144928ac50bf2373c545855d022e3bd2442cabb1151045e3f588a28063160410b82531a060b3416a82510462241c2d6831f110a2a045668abb15962b141e98899006213fc072855d0e0626046488d331e5238bc06d83ed1f9a3ecc1a288a30fd6277413d874712c500c6442831f0b5a241c10b825104a60b5416685811a0622642fc8acd0a5614d438188b1044e00c43758b5a8063045c0188dce91630b5404a88b1004e373a44ccf49116208b2442c31f042e16041298d0305aa22a210bc21707ca085c0a8858102461eca10bc581063e221444c8216914b277445148999d720b640d94217910a050c10b8581063e226431088a90bea259244cc581063e17c445448858b020c7c4428eb9115216b418f8581110a3ae477581dd123922162c087171109087e375912c842f160418f82171d72393c78d82d90dd606ce0a1828f08f206cc11342178b0216b418f8eeb042e087c56688a30a7700a43d9421f8c02087c4524217842e16b418f8eeb03ba160429d88991229249618f88a891332b3444c887a923b21ec566453b8b0207744ee85ad063e050c0a884790a762e243748acc8a7714ec48ac6010c6f087c454453b8bf2226411742178b5a0c7c77581dd120e160410b82190bfa180431b8a81159a2aec48a89dd0e7e1c743ec853b076a247422788310aba03c4609491d8b0221ea48ac5810b5a0c7c77582191145241e2c085ad08da0c7c6ee824912020c6417281dd0e762b7414f821704321882480ceb910ca240247fc8ff051e070417281dd1d7224060d78adc91ff041c7d748f3919e2762473cbb7161123867e7839c91bf05844b78c16911f077440c888e91b724ec4a58e949163022471590dd113f029c02482e68f4338ac3d0822e912b3ae478d881f115501b603683c887ff1c7468183fe91232c3419c837516ae217c4478eeb1d9e16ca447c1db03b237747fa488989fe2c34442c6eb1c9e3a0443dc7030dd627746c245638ac62b1419385ad17123904236846b08aa3ae440f8d651156142c78d484d9dd60b9c063825a88bb43cc13c827d046e1172207c297081d13c619d84f1034521167a088a0906725dc010897a8a9f0a74784854e8b170edc2c5841c8aaf0c3c83b44d38aae134c2f1849b01b5200e2298e0e8e1b307c38647fb983a1c32372cc190e19174e60d870c824700a43728070823f047c00581228ba3174423685d2825b155409641eb8aa607aa12bc46d04ad1f7654190068c832a0c32047d3808a40e23e3ca97145101de54180768f872a0c77e47b9953e1ee20c4c31d03111ea65418fc48f470c7485e479f8fee325a3cdc55716211e5e1768e4487df0ccc1f7479580aa253a307c0730c1d1c8e19c87228f0f1c6c3ee477b88d243a23a5cab320b9) (q (ReplayFast.packedGroup 6 0x97c145829f034215d218ac5711f750b6616c8c9b02460cbc374882504be0a2c545883085b300c42278455129a017c09e832f03fe2bf40918cbb015e1ba40528019104a097c748906309ca0a2e56587b11155097e55d848a814b166c6ab408b89b21792018c32f0062113c05240318062043c374809080670d1c7e74031824600c4197827b0116064c22c8033158a2aec37481a08067006401988a7115634a43d287e1053e0a6c12f81be80671cec41088250f3200cc454427b820e2d1c0c5408b95960cbc09187b1115622a439d8821104a00ce3b1891e80630cbc22a8193021e048c3748d6e803300c4048808b066a0064019838d15761ba4329408f85160f22019c08b00320cd4019827b157600a416c403381160cd40198503032100ce0458019066a38d40a38965005600cc43485af011e2e2417dc38d1575023e00c808b066a17c4047838d05b3219c3d988a8811f1bec0024033811638d4047814d05f60b6400c8033066a00c43bd8fd91c0211b464f42fb80320e341d18f110f3a1cea16cc0190116113c1c68610852728d45198993131e23ac70882350a3a0afa0cec3dd0a0a03f423c407d8c1a403200cc0330062022c247833500520e3404e87b305f60b6400287ef0032111452681908033001404e8a970b4e252c4c08c911936323c79481ff15fa390c0ce818b0e6a3a4c7b682e3026e04cc00c841907d20d9c7ff40199e523a4c04e84070032001c4b58b0b00fa292200ccf290f660d141cd839907da0064262855d201a08bc149870685c72a5c4a5898119362bf4648841d083e3a4410a83691f9e25ac30a900c833b252c0928e35083a107c10a8e8d00220ee41b4819d000e2c2c03e42d9811600a404e838d0f660bec0198031091e1ba416c81a105c50bee045833509fe115488042e381160cd42278111032506864a48a971302324464d8c8f19262c5c7218a7b03410b660458335088a2bea0d0cafd10aa169c09e813b20123f041f08a691e16107474889b3140a39841dc81a10d923ab456f86410c2e40320d0c3b91ffe1a247808c0d08ce2f442ac84db0342120216bca11199631046218bd1132a185c6154141857a0b041198140859f0f1c145cb9f19a100ce1458033071a00cc0458ac50052408a145c03101220e3441186e910690a0e1c68090850304cc7ff8399080e0fa213dc08b04a70e3422c408b9c0e022a128c0950ce9089648b86da842b0eec4a0841c83b73ca4699827d07da06541a08496838304ac0938d4a836341ac715800f02be211a0c1c54f070505f676080c90861022e267803101160bec02284ff0f6602841f780210e45022e04583390855038e45480a790c6370a045c6eb0062133c0108091014e2b2c3d9833901c60de40458e2b0e0620945ca869106a6044e31186ba81c7133c0188021014e2b2c0488703022638ac348815901c625d436f40e38062008426783390122029c5658a81158a1c0c0898e2b02b21a44057808b00be45843d986450c8e199c4ee86bb11460d4c06186d502fa44cc4d584f501c505f62ae8031008a00841778195036a372c21c8365071612640be86f11302250c0c18b25171a05d41cd812b068a3f5a0c1cd331e5209cc06d8d9d046a38220bec04505de324464d8d331e522cb413980db07da05d411a834509223842089c7b30203434c61d40a780620244381838e80670244018c5810226060c08081b1006600c4434831f02fa1c6c0ee8b0d10ca3d240538e2b0e061bac5ad86450db9029e0538a250092403a0bec1b10b0200cc0c1887a82270894019410180660f9401981b1006221a418f81010b6606b474f8703111d040618f803110d20704080803302fa07740ed81d9111e08542378ddd215a0944089800b1e121cf480a835f0751044e080803304a6003c5b680270225094638e824b1ec20a6418a80bf04a505f618f803110d2070474f81af02fa160475c417d9d3e0b9c775862100920a0c1428b6c820300cc0188869063e15c412885fd0896160413d81c1020205f474f8f49035e3ae444f82e282fb07740ec817c84f73c6c681879d1eca092c10c8adc82271cf480a41018202044c3108e3b03b20a042b5425180660c7c2b885b3035a0944018886907ca3a7a128c1d9059e42ba112c581099e094210fcd4b043b43e481941b18b0206c210dc6990dbd0706117822d035a076c23741b18066060c566821e83070f94019c03110d20c7c01981b1030611645648604830700cc0c181b1006221a418f8029013a28e411681db08de123430085811595060e0198182836300cc0d882db063e16045658428836316cc0188869063e06c424681c100520e3404e87b304590706019845915922e9a0d8c31f006221a40198e9f030716043da40338b0200cc70a821b036200cc112803110d20c7c2fe84b305161614246853b045d00ce259828b043600cc0d88a97006221a418f8455089e11140c18abb0bea20c44a58c911936323c6498d331e5238bc57e8e430382202c078855d1f6a19747d980db07da3f341a2821d0dde168c748912b007e352210ece6d165e09ea0e0cb5711fd060e227803110d212cc586803303620a2c18f860103062d5c39d82d71bb9060e18f803110d2180410d8585091a08bc37d87b282fb1cec5b64033836200c4434831f0b022d34019808f08f2060c0be821d0382) (ReplayFast.packedGroup 6 0xe741a483671c2100f626f85950bb22f9c11a823300ca352c5768b9d09ba10ec7798393160e267c38a8ee7007a0b021fec2bf0572072442b42fb955e28541548d4314ea27643d842759296253449d82fb09b60e3427982750e06252c4a68867127600a464589dd18c20ff213ac4f5003224ec4a6894b05f6136c1c684f300ea01140978175164e29ec7598df9164638b45928d33128e250454b84e515ea3b6c1ce839f08220da427b87f7046e3b5c26482b904ea156c7e781f71b0113de1bb83bd18f113d649d894d12960bec1c6886709ea208c4508029191634a43cc8a170d1a350c53a86db0c8e276227ac4db127625344a582fb071a1c0c279c8670676001445488a709e6370c3bc875f142a350a279c733000a006404388370e361f643eb87bb1a861b8436d89cb1d05136e00c82fb129616ec26d838d064d0bee4a582fa89b7252c4a688791276236c53e828d18be00348a3815d0fc6410c172428d9dd60a3429c884c8993152420bc23504f10dce3d88acb104a0ccc45542b595964082154cdc3114109c61c680290f6101fe14b89a90b6a387a01ec0290e920aa43aa82b509aa08d4119885110860acc42987530e8e09c420b8be71bf201fc01e84df1e5900f6108820d002a00f4779407f86ce13241b98211041a0054473807e882f377c6e18aaf1aa61ec4552912884e31354002870f0e8e09c42798e1116e2105c5cd8ca71d0a2f8c6ef84da84e3132458a8be3168609c42ec44d58a9a066426a820d1c3a1762279c0050e261c3c3a38e1116e22e6c6688ca704de136426dcdc309b62abc3d88d5289b72a94271912917ca2f8c5f38f291d0a29ec21d89e70aa203c46a689a289b315544058a9f1c06377a24dc0f1101634cc7948e2f04fa09e41f68727146a1f443978f9b1bca31fa247c65d0936123a259cac11e3a370c26644978a3e02e4736448f8a863fda244c94b088628c2240c0291bf9112e077860e81d703ac269442b94d2230c533440f821e0c5c0c54407862e03ca1ffc44921f90fbe4a6841c87cb34045ef85a887a3251449f88ea8753394c5558cf6874710d421986e311ba40721b0c4c90b25086e6c4897504350ce60778680866b0e346ff4315871a01c2126c6470c8a192440c8f0f0d76188c31288b70e3a003c485824d10521b5c3f442e396b621bc443421799ea13dc2808883089e044417183611c42189410b42e387a236220f8c00d028607c2141c38d1c790a064a2893f1ab107864ba8ff3116d00ce045839f00660e7207acd75212a1e6439d408786f205cc048801904a60bb400280f11016157407a8281152e021c6488d331e5235cc7178ed721e642841f58fb30e4e02ec48186a7079207845fc8b9c850303d4048838d088a05cc19d8acb0669021e0a9844502e62a5c4c0838d12760cec66281911976021c06280c30dbe10cc21a8647177103d61bc817304a6157400c82ed000a202c048851701e20ec407a8ba517523ca46bd8eb316c2324466d90a1071a0cec14084e5152e2614859898100ca4392140c0f11596341419c886681eb02441c6837902e60244129855d1f6a006417680051016145c07a8d4b026e03c474983b106760a044a585a705c62b2c19c831485030cec0b9801904a60bb455d88671a0a13946e2809281eb0244129817306f2001400c82830676157407883ed068e3e146ac82ed10160ec47498bbf199e3a9407a8a81150a2a5c4338d0481eb0bb4078880b076215744c08c91193634cc71780f51dae1c9c4e08a1284a70cbc87d845904a60e34140435f81de037c6a5434190f23b32140cacb12d1094e0028379065e43ec22c844502e60064272825312d2078c5408abb129620c46488c9b191e324c79481ff15fa390c53d83410b4e0e8c14081251d1a107c20e8e9105c60da41dc8fff033e3f544c98559040a1202140c5a7129625a4540800503160d7c06a8ee5225e3a4c7b680390ee20b8c4f589b705010e8e2d3894b00be32ec1cf839d14923d4c057834706d23ffc7918fc1056616721afcd29000a062c4fb8ee50e7619243838675068e18246414341865e43ec4b485eb000a05447279123218a3b34125800f0c9218aa129c32f04a643ea0b9c45502e60cbc87d4173813e11540b98e3506be06420b9cd6f02e600b41a087f082e700141bc8d6f013e11546fe838d067633140558191005e04940a8887f11fa05cc33a87710f3234a43d287bf10b61a5436d893b1ca6169c54589811936324c57e8a7b083e0d941d984c509e6139c3d489ad158a370c207417380320bb409280f10cd21b5c45488a315022aec56287eb1296169c2ae8f071302106c6488c9b192634cc7178afd14f63b5c7d98985083e0f6c0b9438f921e373a1c1ca011a850de6227831f06bf0c8c0488341871a0cea19cc83b129600644058a850dfe393c2d389810aba0bb428b8c91193634cc7948e2f1c1609f485080db1b3a28d43cb8f57026e290219accc502a6064465d80c3066a16c421784b10c090cd66628153032232ec06180c5010e25d421991390dbd0c7e6628401021232ec71a8190862b341445488a709ca2a2c6e287991a52370c4c087bf0aba32446498f2914f63e143d442d98c9207b20d0c9091b110326087819280630a0c04880310192048c04f40c985b200c419781231976388487e80fb018e032418a86e9104a))) (q (q (ReplayFast.packedGroup 6 0x2e54127c2ef0b322a4c2a985df17ca3ca41f683451b3a2fa47478a3f17c638b469987b90de2250c4598d59038205d40318aed046642841278a62849b1474324815f12ea319200dc07102ca167422f81f105de166454985530bbe2fa451f851d062a08e400d82e300ea09340228411024a07aa126c51d18c2147412690270d7517c6620834f18850696222851d065e43f40d280c88b63110467786050b620a5a2f2c1a503251716087851d000a1edc04e83290316052c697862503562394305459b8de601c20d8c51d186206c20f8c51d00e2166c18a87b1056a171469180b709d203cc54f8949088610fc2a985b503e215fe181833e83e3147469180f3087e053c412810f081e40b465d824719a60a7c0dd857f0b8611b40f845b58742147404e89fb0b690ad628e82b48b8b1bac2cd45bd864214744128c6c82cb14740b245b58a3a1ec447285a9864214741168b0d03b2435c32b8c668b47147419180f28b3b14746fe459b862a393c0b0851d12ea318437045938a3a01c41e986e305ca0b9c34786450c92124c0f684bd0db1162e0a581908b0b0d2465145818e361c643dd912e827304e46a54575821e0cc42c8456b800a2094198829f0326063c0638f98811f240c047455988aa0c542ac432b982a0cac38a44958b1612547b645638e9e1aea2accd23178238cc0428e568a9f0c8478e89dd0999150e4358d0e89f316dc0aa8161218a0b94567887889db27ac3a9885888df13b427c846e8a7725044a388b285d30c740c58e5705d20764235846d0a0e3722295c9750dc1143e80987c687eb143c1348599008329c402083f48a1f0cdc867426989be09a21facdab12f20fd2281c1c11ab113de55990da89eb393c45140b7957a0e82058c0b701620faa26ed05f1ff202921faccd51b7228642e2431190ce25f43a588a0851b0a3470f42f59c9e4322131c3671d7d08e6411882500e20bd4002823904c6375211cc7eb104a208c4ee874705ea0bc411c807112f200a41fa42fd808a0bc42aa833d0a56148c2878dd485eb20744ee86ad09ee1bac4ba84f50db5079e4ee8747103a208c41287eb00e21ab42808555153e079c18384dd008a13dc1338dd517ca2fa428182f484cf01c44ee88251046207427b8307153e155435986ad10221fac188889d067a226c17a85df0b1213fc54f85df0b123b1c17e84cf0cea1da41334311860e01c454f85550e8e148c2958d0305ea178c76384c505fa08b43b584cf0ce90bd6022874717ca2fa46998f291c5e28fc2648ed704f209f451a8233210a0c4400a83f702ea1bac32882f48a570114183855509c6178c287cbe517d2140e6998a3f061a04ac030817489bb01c44ee86ad09ba079a1e9c93b12920f4c37044dd80521bac0b0887489472a7c2aa84e31d122f945f48e2f1d1e28d47e68fb3131e244c1a4898088d32b446fe4263929206f20f3c07110461404412855513ba2074408800509463ae4691814f0b22062c0f384dd0606140a0f3c14f1a46001403885c90a463c3417381e708d2143c2378ca104c5128e28e852b0a022094178882313ba1d1c3f5823912f20fd211cc2f1000a01c454f85550b22148c7638be517c62fa47178e2d1d1e26047d98a33127e251411c86c50d82128c14943f5902234a44ee886300e2208c54f88250aaa1acc3f5889d066e274c1fa85891bbe2f947178a331402350c83d89cd0cea23d404f452b8a022094002807110461acc4ee852b066e226c014800500e225242cc82f10a76027c33a864b0f720fda29dc071129214d61788a9f0aaa0cfa295c2f1087610fc0c7819300520692280c501088a0cec292c18f0326051465d851d805201c2280c6ad103a277403884f700521bac32282e30db513fe4bc874a89ef1bac7a044f5899e191224bcd331e5238bc13c83eb14661f4424b44dd953e25240de8ddf20ee07746f14469824632ea21dc9490b321ee21d3ca9f1baa166442a8949074e2f8a1fac89d00e2208c54f89dd0fd641e43a58a0109c63972188c3eb146628d4481872f0a4a0f22186c27904fa3b5c7d042e39212205c6c441a1800a1aec78786230c4a235c41982e2803706841fa87b7003200146fe8d890622248c478801b0b2e361418687b887eb24ec4a58dfd0623318435d86650c4a06c2186c30d062200621a4c93d128623aa13bcc61000a1c5c36d8e071e81098e234846b14fe288448c88b5087201341c5403d8b7a006201bc59514f6301c26d8aed1806352c5be80370e26366c11b82bf057220ec41f884b0f961f040e181c722ae17645f28be91a6628fc13b8279082206640f981f7000a3e7c1cf80f109b2190c1ab8aaf07ea22ec3308dbd04e20aa43228ce0806f165453d8df909b6352c01b82bf057220ec0e481c71dce369c8ab85d917ca2fa46998a3f04ee10443f588090ffa201c3948721000a36f442a8aab1a3e228201bc59509b6352c13185d917c62fa47428e8f006e3a9420f8ef711fa26040148aa51b1100de2ca82630bb22fa451f841117c63a145f28f29046a136c6a58b9d069210ec1b383931de6066401e8b0707da00dc4c6899d132e03c45498a7088770e641a3843a84c716546fc84db1a962e745be8caf0aa2153413191570f2e0d9c0e384dd222608345dd8e85115a1d245f189130bc21e2454989c489b70da4032839c882301d402281748693) (ReplayFast.packedGroup 6 0x3d921bdcad1125d099e18a831b104a147427a8e4f1a521a341338b9502bb19240ae888684cf147418a8825063613d4694868d1c9e068413342f9862a209428e801b00e2006484b80a105f20bfe5688cf285f3058c28e83150f66209419688a310c6217438e8081035e295463341638a3a0c543d988250b7a36120a2c51d013a043c194818b028a34bc31281ab06f5044e17c82ff0031031e28e802100e2044c6c886e10c8a192440c81630d76031c311871d1266242c3f4416f8226010c795403b807605ba1d0c7cf1b22191440c41138a3a044a1cdc51d03c21aec31186251fc21b7c414913c87170ad443f437383c21b82188c68f1a6a1b82168cd3510fd0ad648686ba855f285c3f4428b8a3a33ca13bc8790a3a19a46c842678a3a3644370864516b620645ea424d85a2089a10bc44f0b4507ee28e914883e3057c010815c83c301c428e82e2822721b4439881902261c720eac51d22a505964b8887e80831474637401b862a006c020852302ca0cea00dc0410a3a0c543d88ab3003620bc0ea401b8082059418a81e100362acc1d08595000a148c1758071129a1ee20f0c92f0036059418a804115660e842ca8005027a1474291833705d618b43d88071129a2a7c2a2855517ca2f8c5f381771a6638b47428df91d66167426f813b03e204d482f81e11c7e01bc120803683e315540388a9f000a20ec425885111421fac18680b514de369c0098df3055e08220f0c0710082059418a862d15660e8400d854517c638b428e8523066e0bac0028f3304d608dc0e481fb03c2218c42e871d0e3e2f3461c879283c30c540b280410a3a148c19b8ab30742006c038862d0a8a2f8c716800505d609ac0e48595026a2534742859d02762f9c7598be51a6615543d888a10fd60c34537801d209907564118f1682ef275c2ef41658dd601c41c6851d00821ec455988671142277463086451ca61b6a029c01d1489010e28e89e08083006c28e8071129601043f580430032014c00281650b4e04f442a803105da0c544118a851bfa05dc2ae85171302324464d8e2f1c162bf451a8797133a3c8a0bbc04300820c5423b8acb00a60cec28e87b1089e085c6db41658086059403840538086006c038802102c9010e02087eb003601c44a5859700a600140f0813d10aa07c44ee882510461d1c1788555074e37545f28be31a6638bc7168e850e0a09ac09a905f07de107c2558043118e271c6558cb102ee001c5a083c70ce607520f8c0530b3600120f0c053000a01c4549801b0b2e01044a58315104a208c2da80eb8aaa0c0c7f240b783863e1a029c01b0b2e01c4020894b0a3a0c544128823060e36243dc88f080831474020831500a60cec14540538082001405b8855003604f42d3807112962a4c02982f703c216741348be31c5a3a147218f3304d6029409d83ef083e402472480b90fa207241b584bb1cd632ac5a8800701d6090a0f0c0b700a60bdc0388a93003601040028855027a169c4a5859d04d22f8c7168e851c863ccc13583ef083e4024724851f0172072425d8903195605dc1e340538a3a0c543d88041003601c40298337013a167422d8193032213f431040b78a3a0c543d88041000a006c038894b2146348c05b85b5056a2a0407988a310be3ae43118dfd08b6044435d890d07f61a74067829f060606f43bf4041803601c4010804102cb0e3415a40418dd6147418a87b10036165c010807112963614727830b11422af43dc81648037147418a801b0082097c2dc84ff062a006c28e804104be2b2c3d885b9062207841b980191916218c42e8efb03e237f41268e8b014619d44728656849b0c5400d851d00822b2c1338c8a83e30c5400d8acb00821474645885d1df6078412f87b10b720c4421e81f118e236244b983cf203107c635d890d1a260fcc76f404183c2010428e83151046346c00d84f083c3006c28e83150f620cec14589dd0c9a1402020c3150a3a1bac02089dd0c8a25d413b404182ca16740388a850036006403a8041062a14741b98e8b0146322c41d828b0aba07c402282ed15961ec4422871f0c463624472867511fa34d448786d707ea17dc2f481e106ca1d941c589ff093226343cd839b049a26046488c9b1e5238bc59683ed145e375c503812702563ffa126c01b003205942ce8075062a14741b9855d03e201140388a8512860934093812b069222cc6ac8e1115da2fe42cf8345032e186424e8af087370d1c6ce8f4f073512767218e2d05da32bc7088235140e0af40e4849e87eb10d45dc8432849b01141768dd7164a2c8c7948e2d07da036c6ce83450f2e0d242cf85a51c21010628e831500362b2c3d886eb108a188c63086ba8037147418a87b1049a0fd400d864d13b9006e0b2801b00820c54126862d0aaa1474291833700e22a7c175859d20ee2f9479483f501aa0fac1da8185030205e472b8ab30f62228442e8d891df625cc80d43f580e2006c0208a9f062a2acc28e87b103e208e4450826790ba3bec35d890d1b11010618a8040849b01c418a801b03e2099c5598dec80370c540f880711526006c0028949049a16740de83f4849b093400d816500e200144a481f10b32099617887b8849b006c0b28071000a25240f885990b8a0bdc3dc40c9887e044428e833104ca032200dc6eb0a3a12740b2807103e2167400d80d5049a)) (q (ReplayFast.packedGroup 6 0x7840ab8b5b013218940db86ba800f001c08786eb000e2e540878315104a147432480090666097c0f88cc91a52228c27a83f312ea0234038801b0a3a0c540038b950c92043c004833304be07c46648d29104a25fc27a82ef11460fcc41d8c3b009a078c5428969003201d42728103023203546a885eb0bea10e41da8c2f07b20a742888195016a26041008c9b191e324c1538e4314f602cc76d8c4b118e143a05ac2ef00ea24f44a180b3174a2c9c1f48175068e0d1428140b39bf23acc104839d01163a8a004c51d000e2e543248115021e03540468315003601c455280090f6634a41858cc9024a2d6c0af8dd710ee256a004c071011a001c08c810f08be006c552851d172a19240818315187638ac04a804d0012393c43383f30b3209a44bf8be91aa23a3c029c93b1301002618a851d000e2e54324801b011a30ec35882ca800f0c54412851d00e2002400380530166069401880f51d72085c0a28ac4816701c437b8053800e0c5428e833300120234412801b00e2393c7a083f303c60e6c34786910d9e1b440d381bb11ea234c6e58933087a3b02003c08d062a209428e800700a602cc19880b50916031c81140b580120c54412851d00e202d4064886310ba2abc38e81458c46158a064c0b5062a02cc029808d003601c456880c908b605b42b540c9800e014c18a80b3011a20940a280c785ee036205ac31501660cc40038009104a147400d8071125e2b44431885d0e3a188c15a86bb0d3a344c06790fd07f60a7a059c6eb000d014e0038009062a209428e801b00e203d418d886b1d72217c5688623056a1aec0b68ffd0d39001e004883b011a0c54412851d003601c40028e4f10ce216c7a083f3073634a438f868f0d221b3c36886cb03623e4c47a88c111a6001c007c45f1aa1001e038801b011a2a9417785990e022fa47478981127a13845f38eb3073a0e7c6fc8edb147e2f8c7218e2d125e003c095812718f2281453389b720ae10545c1834b000d003e17782bf058205d40e280b300a5002618a851d001e0024199825f016a0e2c37581a4816b147418a882500120ccc4518d290ee2003c038825f12921e3c54288a7011a006c00c84e504961e0c14f81950bea179c2d18f65130235740e18c9b054e083a004c00f003601c404683150a3a2a9405a894d0012165406487b3001706f41344009816a003c0468315104a147400d807101ea0c6c0b188a31a521e941258783053e123400581bf001205b4568887102ce06e420340b5803602342708071154a003c18a851d016a031c06487710f6634a43d282f70f7e1bac19880d90ad219f45f38be91bf229ec7478dbd13d63f546c0898113220f446908b35041a084400a81a881b301c400d8aa50b3225240de892081930c5441288a30dd60cc2063c315104a147418d80c71146053c694840f0cde32ea05ac00f062a1bac064400f862a20940ad88a3066602340028315104a056c451832d00ea0c6c175807100362a94270800f12b604bc5f38be91d6628fc747839f02ea05fc00e80b501b2401205ac315104a056c45182eb000a003c18d812f00e20234196807500362a944ad8be9147e05d42708be71d660e7c00e84db17c63a142ca8267148a405c05a841d127607ec40d86e282b7147418a8d290d1a068435d86630db5003e00d808d09c201c45528005062a209428e80c705de056c007897d058e34a445188a1065a2abc03a867d17ce2fa47598e8f073e0e744c08347118a389447e8932801f01c4046800502b6117c06382ef003613845528315104a14742cc839b12421a3c346869117ce34a475988a311420cb45688075073a25d445b83651dc2191c0af8d15001e05b401282a1185e0eac12e415b800a031c18a88250a3a056c4be82c71a522284557827b03d10b1e28e83150d1a0d8c3ca86da83d307a438e427b811a099c28e831514be209400d86230d7607ec371815f001e00943a289ab08d615dc1c882a083d30c5428e882511422abc451832d12fa023400d80710c8a1b6c371868f02be23d4467876f03d212e42368a2111d9099e18a801b0a3a3fea0adc315104a147400d807107361a34694837b1141031e0b1830b02b5023618a851d04ce031c199825f04f6043c5ca8021011a1bac17c82c684f7031c18a851d0666097c133827b07161bac2ba438b804200c213dc0c7062a1474199825f04ce209400280210741031e28e80c704f6043c5ca808d0dd60be628e831510b63d043248d290c4619d213dc0c710760be413382f7003601c45528315104a14741e3859522522f8c71683f31e6608c4375809f066209ec14f829b091a06fc311838a87e70c54002802110cd0f1e18a88250aea1bac1d0c0410735031e133851d018e043c5ca86eb0c920b1c6c880211ca50b1e28e864902be010444340c785f2099c17b801b00e22a94163859522522fa474780c702df25344c040c784ce0014010804307ee0104133800500420c54412851d0342031c0b742c7862a15d43758041062a209428e81a10741002e00581bf1b49099e13383150636147441286eb013e043c0c5828f0c4a0e2a0adc01b09c6147418a80f515020c6c412807111461dc4694824b058e2e540ad82e505c216242e485c303860f14568857b17ce0a746fc819504190b1e125831b0f060a7c0ca853d091a178c2e18be7058e) (ReplayFast.packedGroup 6 0xfac5d08d7b1c5a336c5178a5714b21e5a021c005001200640308021000e0c0400d804300da025c1398b5d16c229ec66e89e514a628ba04bc20503e627b465b8cc11c5e382c5178a57057501b611a823300d9010e00280090032018400383010036134410181f91a8e09cc5ac8e2d00770aec53082b8801f3b5c6b68fcc80130014003803b001e028474580c9014600ec00d84e100e200145528007060e002418a804310ce16644908be71d66032402f839d06ca028422f855117d23a3c5f28f290a3a011404b8d5b095a2602064c071062a010c00d803b0a3a216c69481008143003c00380050012010c18a8867003601c401d851d10c2277442d8d2901920cf41bd88aa801f147418a80431e82188c43089dd10b634a400483f310ce00ec0028007003601c41cd82b50d221b3c36886cb036223d419e88d311562b44007892e8087006c01d84e1001201c40028007060e2a9418a851d00861dc43d98d291aba1efc408815b0142154483b82c517ce2fa40cd81971bf228fc33f8127082102863468315000a1474638864919921b6c0f88e52808700ec003800500120114038830700362a9428e831500861fac4ee88230e8e19142aa8ec705fa30ec5f4805f1c5628fc0ba81250db9010e021801b00e200ec0028007060e2a9418a88a1155e15547638be91d1e02844c0893b011b1ac404640c98a3a099c0828e2a814300240038005060e010c18a88a1155e15540228071003600ec7638be51a663b5c5f48e8f147e38bc79488a3067a2a94050845f07d60fb44c083b5068a24ec064812f128e05d40319046819314740d886490f2a0e8a050c07100362a9428e83151795010e00d80710076001c0028009008a2a9428e83150042010c4ee8823047219141278c710d5e0b2c61d404380120014010803b000e0c54451833d00861ac44ba808d8a3a006c03890d30db5010e28e839b0d1e25d445b8647036100ee0048005000e0c5428e803b1a52216c408815b03aa3a2c0468043207e0382021c071000a006c5528007060e147418a803b0f66138c0ea85510bc62f947948009008a34a4408885b067a229c0468aaf07d60ed41f68e2f1f66161c0218be9147e2f9c53d815b0d1a1efc3b8897d0dc2049405f817500d602845008a2f208a264c1aa80b516ea291c4dc89ea81431a3418a881110b6001c3f4810f04a9023618a851d007634a4408885b000a001c00487b3067a0324453403b80120014003851d062a006c038808d10ce21844ee803b067a0bfc455403b800e00141838009011a20ec18a88670b3201c40ea855100362a942ef8be31c5a028428e8f41008a2f9479483ed07d62fa47478a3f17ce29ec7178d330e3e0fcc43f898111fa248c4a18fcd08ea00ea050c127077900ee00380450a3a00ec0ba812b0be22e641e48465046a09cc00f8ada807705c400b803b0581023604680410a3a0c5405089dd0d6a1914128896081430234002800703aa3a2c02080090a3a0c5445188a1067a03245578587014221fc4b8903f0dc10286021851d0142001400381d51d1601044be8d910dc2191405f811b005a00ac43f890f1216043c237822b020607bc260842314fd043e4be8007003616fc12b410384560ecc25e81ee81930024002801b0a3a01c40108ad112ea2d8c6c8408d801201c40028007060e006c552851d062a035c064800901ae010428e808c81af0c5443083f313ba0e82064c9dd0472191400188be801301c40028007060e006c55283150a3a393c00487710f6634a427187bf10221a340ad80c901aa31c42a885e317ce2fa46fc8eb314f628fc06b8d5d058a05d44f58211073a066c254803f0eae3ad206bc0090a3a035c0b2827681c30c5428e8d290d1a394c37040d780e2001428e831500121ecc7278d291022056c34680c918e20f4c038801b154a001c18384e3018f154439840b580d601841aa8b75176e0f045f740098a3a0c5400d8009018e02d44ee86af0c8a21d404a8c3a816b006c03880c70012035418a8e4f000a001c1838aa51b0a228403a80b5155e15547638be9147e3a3c0ba812501ae117c02981ea81af031c18a8009016a099c638804f1ca63eaa05ac0b5018f002428e83150082031c4ee86b50c8a094443a40c7801201040648c7101aa0c547278071000a001c183801b154a361445084e3018e2abc2f785550bc62f945f48f291c5e28fc747848f1f0a3ed406b812516b605d4008806104822bb46668981105614ea06bc0410a3a059428440c9862a393c28e815c818f147418a8e4f1142006c17f807080130c547278005000e0c1c00d851d0012138406389dd104619142aa8c3b1d8e017c5f28be71e523acc0f38f9f14920324072892a81930c5428e89dd0c8a1ab41fb88cd0db5031e00d807100120c547278005000e0c1c5528d85114201d40638aaf0aaa41dc5f48a3f1d1e0324072845f02ea2604092893b03d5032600d80710012001427083151b0a01d40038307154a393c45080c7155e155483b8be71d660e745f48e8f147e2f9471788a303f616840bf83f7130225dc20986e302ea0b2407080d711da3bdc5009044818f002405ac005062a361403a851d1c9e22840388007060e006c5528ad1125e03942a8907717d228fc0ba812506e61a3c45b864705c61b8a046c1a10d7619946c8400980820c54727851d06e6))))) (q (q (q (ReplayFast.packedGroup 6 0x24ec4c08c91193634cc153827904221dc408b4043862a393c0b0831100e20024193801b0a3a408427c84930b6e0064002803b00ea164c21c8365040100064ba803b0a3a0c5404b885b1a52099c41d8043001210f4038801b152e00640028075000e02d405f800118e2025401c8649009a1b7c2198ec10cee0ed42c48b0f019201144a189b3186e2602000c0bf016a0c5404b886113ba20ec0218009087a0064002803b00ea01c4003830107360fdc33b86d11182234c2198ec1076a16246e58b0f08e203240228001025610445b98796819324f43788a031d0d011600380090032006c002830100e200ec2728075152e02846d38af507b62e1c0228d5918f2263c1cf8ce917262d745938b4b04e631dc20840bf8036002400c8005000e0c04038803b09ca01d454b804301422bd405a83db0a3a0c5404b885b1a52099c21e855b0a92456451e89b7038e02fc63880950072192402686df086619dc1da8b0f1b4e03845a48b431d1e290c58a86f1073e0dbc63c40bf8086002400c80070036001418080710076139403a8a9701422bd405a83db22b2071c4db855b147a15245e68bfd1226147418a809710c2277421e839b07ee19dc36888c111a618f421983b5161e011c000819701c22d247478a430de23f0a023c24109220db402340b58076147418a809710b634a4133883b000e00140218045001210f4038801b152e006403a84e5060208dc3fb8a05001e156c2a480b518e20254324804d0dbe10cc7608677076a16245ec8bdb0f3e2c3c5a18e0b1c7e07dc15e40b58086001c11b831510c2277441d8009087a0064002803b00ea006c272830107360fdc33b86d11182234c5ec8bdb1d822e2c7058589073a3a8c15e409792ea025a050cedb189231f204bc3150132079c0ad8099062a01c4002803b0086006c00481e7073619dc04b81fb087a006403a84e5000e0c0454b8af5114622841fb85ed0dc6234c092892d0862104400883b5164a2c9c7658bc9161e41bc6fc8eb319323b9c76d80e1073a1bc41ed868703320db45df4099812e147463880951d35025e01d851d062a452413390250db5010e021897b07ed010e0b083151c9e07ec37140419e5238bc1f58a2f132625aa01dc51d062a00ec694885b008200ec28e86688077147418a803b13ba2184322804183c2364201dc51d19e6010428e831500763d040048e4f07e6110438f886701ae20ec0ea804300be026404a80af018602d40508631000e001400480190602039400d80711516157400780bf1302324404b8f26817f01c449e80be81430c5472783f30a3a0b448354097992234cc74780070aba006c0388a8b01420d3c04b40bf800a04ac003800900320c04072801b00e22a2c2ae800f1276250c36f84350c62162405f8b5916be2d847168e431af633741f580c907d902d618a8e4f10ce3d0438f83f31076001400380e50aba01c40048019060205d45928f2907da3b2c64c8b2714f6006c545800f13021bc449d8475086a162405a4043800e001400480190602075407283150076393c00d807110ce2a2c28e8f410c46157400783f308821c7c41d86750c621b5436b887f11fa243c21a85891b9611c402180b50256049c05f8b5916be2d847168e431af63a3c66e83eb07da26044a180c98be22e641e48235140e0af48228d2114cd02fe0028127000e002400c830101ca006c0388a8b0aba003c05f819704e608d415580e1168a2d247948e8f1fa20322070c209041623243be83da81930fac1f6834f085902fe00281270256001c00480190602039400d80711516157400780970fa63b9c6bd877d136a0fac5eb806d040d02d6003855d003601c4545800501ca002400c830102ea2c945918ecb1e5238b47218c9907da1e5c16082bf13020d3c0e4823512861f72021c00502e20014004801900d6006c0388a8b000e1e5c41e800500120064030806b000e157400d8071151603943cb8b671e520fac0368042807700140208009062a228c4508327157600841cd803b012a14aa050c007000a002400c830101ca1574007801b1922326c6478e8f1a6638bc5968e431f6605d404b819704e60ac41598ee2812f0014095800700120064180801b0fa63b9c3be8853136a1d6201dc007000a002400c830103aa039418a851d11460c9c4508a8115762b142ae800f008200841cd85fb0bda01c400d86b71a8219d4370863110fe049405f88fd121e046c218801106ca025c0ba8b2516462c9c7658d331e5238bc7168a7b19320fac7d98981014209cc01d81f703ea1ea2050c23300da3b9c57b4097862a002428e88a1157601044518327000a00841cd800703aa350437080bf0236004443f88fd00320c040728a81158a157400780710036018405089811922324c6998f2914f60fac036809681430c54004851d11422aec02088a3064e0014010839b000e07546a086e1017e046c01580110d6e21fc48588fd024a19d43228019060203945408ac50aba003c00d80a10e8a1c743f4823100862e945d48a7b16c2025e139820504061ea2021c0711286001c002800900320c04072855d001e006c1f583ed012e09cc5ae8b6114f633747d98475016a010a04bc005000e03942ae807107da0fac4a1800900320c0400d82030332025c05ac98f01690286003855d000a03940048019003626344d584710086) (q (ReplayFast.packedGroup 6 0x228c0e1883b003a011447485a8808b006c0388aa50006000400382f104d639dc7ad401d8a3a027c088858e80271474004809f0006165c038801b154a00044a68007062a1554568801d0bb62f945f18e2f1c5a390c00987eb103a1c1484f885505e204f41d38e99136e0a4a009c00300e2006c5528597000e155428e8009013e2b4400e85db17ce37e45f18e431d0a38b45f28d330002253418a90a320461b34178813d011a0e9c1358d9b07c23f0409a8e491d32107c22689b7038a39446d38a03176a004c6ca812d06a22c4a00ec0090a3a0c5400d84c509c61ecc19b9023115237243b389dc80070c5428e80030012007419d825e803b000c4bc801b00e2014c28e8003062a0114557848b001200740c08179030a395c07f88232046138c55280070d7a24bc2a885e317ce29ec04b8d291df619d44bf805b1aa1014e28e8003062a0114557848b001200740bc81851cae03fc497837f12f20eba00ec01b062a0114411851d0012000c557902309c601c455280070d7a24bc2a885e317d23a3c5f38a7b091625e404b8053030e26040bd801c812f0c5455788230036217450b88a11fc6350a029c315155e208c28e8d291df634aa00ec01b00e201141458003062a208c4bc851d00122abc81184e3154a001c35e892f0aa2178c5f38eb317c638b48518001031a017c7108cbb073a0e7c1b28347086624b4140890f01a2124c2c486bb003a3bec41d82ae808b006c0388aa5001200040038555008a0bc404b8ec717ca2f8c5f48d331e5238bc7168e8f01323ecc4c086c50d8224fc02980d51cae36741f683eb00720f441a280bf00da2cd463f827280a70264038804500362a94004851d062a08e40298071012e001c02282f10aaa006c7638be91d1e2a9404c89811276000436086c517ce3acc5f18e2d17ca3ca42708009000602d412c80a3017e0f9c1cc83b506ca10e205fc001000e01c41a183470f2e0f442c640b58a3a0c5404e833703150266003804505e201c404b855500363b1c5f48e8f17ce3acc5f18e2d09c22a940048315022208e44c08009087e044418a851d1f5a000c0008007127602640928d2f0022189415a86bb07ee344c3f1885d0d8223b4051c5891b5611c43cb4099801210fc088851d031a017c65d839d079a3efa04bc00312f2075403880090886001c02282f10aaa006c5528315012e035472b814b06fe3f2c21984e3076a44ea04bc07103aa0024221851d013e011400d8aa5062a063411c80539a5e18942b14045800e155400d8071154a002400183150b9221ac691814f00760b9c22184e1008a0c0c83b8be517ce2fa47948eb31d1e014c004803b088610fc00185c9029e0c544358d2305ce0b9428e80970316035472b83eb00ae0ed427d4097829e017c65d839d019a0d9427d4045862a348c28e87b303ba2292001c51d062a00240018096803b006c003800105da04d40cf8f5302721e5a001c01b00e22a2c000894900061664003804505da0074023c1bd107101160048001008a000e18a800310460004038894900362a2c0038155001200ec221843f0aa215fc01d8443029e0c5469180070a3a006c3d9809d0d26228c17485c305b606d411340038a3a0c5400e80090006011c04680978676111429280ff1cae025665d858a811b001c1768001087601c2023c00300120004022c007062a006419b82f101b2110c57d40038012001c00e855d000201c44a4801b1516000c01d8443088a0c0c021c1bd1d8d007600080070a3a0c540048111087e3eb401d82ed008603648a94013803639845028a07000e000401d885505da04d40098e3f0f12244c8328df103322c4c00e80f68027001c000803b05da04d4088805f002606345378125115d010e21f81110a3a0c5419d85e50eed00ee18a851d1a4603ca004c6eb000100164d9844680070c5400d807100322b442a74001800e147418a8071000a002400c8301000200ec562902107e6000c7298044807701c401d8009000e001400c8301000209d400d83150a3a2a5c0238043157640840978ebb0821011e038801b152e00ec0048007000a0064180800104ea01d4072855d040226041b3836b1ca9010e0f08315000200140108e4f0a3a026402189dd0c8a40aa021c31500120c9c727815b1145000618a80010086219c4be8044808725d402183150002002401d8019000a001c00d851d00e2011442d8d29008e3a2c0518100808f000418a88230a3a01147a0892300122b1442d8d2911561c7c41d801b00320014003830100e200ec27280751516055405080431c4e0e6c33b86910da222dc46088d31aa217cc2f48439076a0f6458785110a6e292c4c6879b012a023411b83db179a244c7738a3d177e2ff44db863d008d023603a808d025607146eb8b73057502560218007001200140008e27003200ec03a801b09ca3d4c1a28b8d1e520fa2046c4e50482352c7088b87147a071c6748b690579011618a882300122b1428e88a11a521a345b186da808724bc000c03b062a0004433897d011a0c540048abb10ce079c0ad88a08003002400c8005007601d400d84e5000e01c41808a9715ea0004072855d08a23d441a380430142003c489849106923aec6eb4043800e00042ae800501ca01c400d8a970012006401d807509ca0c0418a851d2042393c19385b709f20bd411881c30086) (ReplayFast.packedGroup 6 0xadc0e38e11140e0efc0dc402189c21bac0dd8d4f0aa603a470380410042165c727806b0bb60c6c5f28be71e523acc7c2816f07d60ee4802805f00ea357409481b11e2a0a540f141b386ca15ba0d6c71b03d904c60e280e682530c6c0d98f15114607745868227035a0a1428384af1dd5039e10490b7042101060208e070122006419386130b7621ac7408d290fb61f641728eeb05be01860288c5e8083018407381bb060e15546a781290082023c5f2867d1add023e05a8d331e5238bc76b90a109920fac0b5808f04dd01062aa8307016a039c76c83b117ca2fa46998f291c5e28fc13e8ed707d60fb40b58fb3008204be1378f4d18fd04a60dd8d4f1c0e2adc0308307016a039c094896d0b9206d421b8be5140238bc0b541299a9e01840dd8d6f00d7155418380b501ce19f45f28be91a663ca47178001147e09e40b7816b1bae04a43e88b551f3501860308ab91c0e024407a40618376381c55b80f505de07ac2718d4f0aa6178c5f28be9147e01044b68d6f01d207ac07a82ef1bae1bac09281310a5e191439d404181d23ca41f683eb1c5e0bbc0978f851eda0ee40ba8dd7101a01840358ccf16fa20ac1aa84611326010451a87c504dd07ae3d9832d0bae425a0f4c827158242520f3c2830421078e0ee822683673ae448081af049904c609281312186219c29786e11142191c0d941e18636393c003908f114507561fc8212837f066c3c48212837703345b241b9885635620dbc1b11026059c6e141b58aa206d42ef85e309960f9428d85191afe09e20dac4d70a9a178a0d9c7871a5106c63d98d84834b1ecc89641a18af2159a0cac6450c8e1e1c69482a8830b219c6848cd50309061e45488131a51061669480a30c8a0aa2000c49b000105fe26c800082f70d7c00041718896000203ec07d000105be19c8000815b02b4000411f823e00020b6c939000105ae393800082cf27dc00041659c3200020b1c7790001057e884800082bb1cd4000415b974600020abcd27000105567aa8000828b3edc00041398d36000209ac603000104860908000825b26940004127906e000208ec9310001046e49b800082330474000411782d6000208ac62b0001039e073800081d303a400041118d4a0002087c6a30001041640380008207201400041018ff2000207fc6a1000103de3fa800081e71fcc00040f18fda000206fc0df0001037606e800081df183400040ed8cf20002072c0ef00010386076800081b303c400040d7949a0002068c6e900010336381800081971b9c00040c98ffe000205fc801000102de3538000816b202c00040a39a220002050c62f000102665de846e81270d545bc8b52811b0c842594089863601c641388a680b72b1c3da912c8077176c28a87a8803b393c190907301122d5c59e401b871e3ea2009c3a507aa11ba004cd5917de2d0464e81d708c212ac4f440079c9e05841724003899a3c7439d400180e2147400d8315000e0004001894d0026006400e8823158a408409e82ed0076016c27280090676097c58d88ab0e162a2c2d38923012634a426e89f31302106c45b87bf0466326c64788c115fa390c10a82d714d1016e00e828a807724bc00ec013003200040388003129a001c18a801b0a3a2a5c00e84e500120cec12f803b0aba260412c80439922326c6498f291c5e07fc53d8fb51f663f3426d8c7d1a9100ee00983150a3a002419d825f000601c400e80190036139454b8001129a001c10b8111089e064c09e82ed00be21542d380a115ea3e2c1b3803b0fd627cc77a823707b6456201dc0130a3a0c5400481110676113c0c987771976032c33886ba803b075400980190a3a0c540038d5500120cec04f855908aa064c06a80070aba01c400d8a9700260c5428e80090676097c00780010006253409e80190b4e106c42a8f0b1302324464d8c8f19263ca47178e0b15fa390c53d83ed1f660b0420f8a6908ea129c8324013800601c400d801d154a00044a6851d062a001c009803b155e1af40048823011a428a01dc01b003a01c40018aa5000225340038097062a147401d805b13ba1e640048111000e010c181907d036630c2021c0070aaa006c00e807100062a94000894d008500ee00d8071003a00240018aa500022534003845b130200ec64d82f11851016e0038555003601c400e8003154a00044a6805b012f0bc4046c1bd12b5016e00d8071003a004c0048003154a00044a680070a3a0c544358d23114615fc3d9401d800601c4000851d00120c5400e882300262abc851894d0b2a408c00d8aa5000e1af4277401d800601c400e80070a8a2fa4747800300e2006c552816f0001007600385550a3a002404f800300e2006c5528001129a0c5401d801d13ba0eb44c08b0d19360c0c1ae401d80120c54691801310d6001c2aa851d000601c400d8aa50002253400e88a30f660c0c3984013800601c400d8aa50002253400385970026016c046885505e204f44ad8be31c5a3a147218d9b026a417c09d83ef07c2392474c890305ae0b3c508408d80b6004c004800300e2102c01d405b8036004c27080710006165c5528001129a001c2aa8052808b083405b82728027001c009831500e201140008003129a006c5528597104600742a88053837a176a022c013125d007628e8009013e000418a801b098a138c3d983371b92))) (q (ReplayFast.packedGroup 6 0x42920c4c02103110b6e0108dac85b300843d142d7804243b2168c02110590b3e0108e34859300842c842c780423e22162c0211f950aee0108fac856b008420042b38042157a158c02107b90abe0108dba8557008463442a980423852152c0211b610536010814c829700840a542a18042378214ec021066d05e6010817882a300840a8414980420522147c021051d0a660108d22852b008419840838042020a083c021020d0a4e0108478821b0084086428b80421132142c021087d0a060108454810b0084042409d8042027204fc021013d09fe0108ee484f700846f3427780423742139c021063909be0108e3284cf00846b842618042363a12fc02104c10976010844284af008422b418b8042062a0c7c021031d0956010844e84a3008419d424f80420c8a126c0211a5d051e010814684730084194423580420c5a115c0211b7d085e010832e841f0084224420b804209fa0fcc02108a5079e01084588327008422241538042054a0a7c021029d04fe010813e828700840a140fd804203f207dc02101f506460108e20831b00840c841818042063202ac0210325014e02980d103f1014e0148021016a006c2aa80250a620bdc2cc843f01a2035c02885471baa017c04f8e2119762f9c5f484df079a3acc74789811a7e12b2028c021012a1ec429880d5080606043248dfd0cea362426f86091a6a177436f8be50cee35cc05b4027804202746f04025804a0a941c6802580420094691802700a2200c13f812302a1014600d8025004e2b4401480f4804f0084012801b004e0c0c02984531c29009e010801b00a2165c2aa8027016a0094691802908a636ec6d88e1500be13843c885dd03662f945f38e2f1d663e7c3e140518042006c012843f00a20c0c70a405180420144012814f087e02d400d85551a46014c6dd8db1031e026c27080d508063ae42ee804b1dba0b82029c01b0aaa00a40134051803615540138025005200840a7843f1a4636ec0c7809b08063ae40258de2804f00840128d230036200c04a8db10b2e252c2708052804b160c01081e708a60144198820b004a048c2af40258042082c028833103ce0434250827f08a6006c10785d1024600843c882f709c6017c19884011c6a098401280270a1a256c02a8be7047e37e47598a7b042b08441ce89eb0387070c477420f84160144084c12303f101560108331021a373c14c82a3102a30ba028c02103ce114c10783370abe048c010833708a602743d984a10322100c084805500a219d411387410141083e00d82f10aaa166427185dd17ca2f9c53d820b040b1e4471780b518fa0814604420b9a9e079e0f3801b15a200a40f741f980420cc4086843f03ed07be010833101a225a204ac021087e02520f3c0290042006c17880b50aaa2b442cc81e7013a0cdc81187b30a0a22a44a5854510761f540bf8be517c6049c5018a051c5e390c38f89851d5229aa0f3c01b0aaa02d42cc82f109c617745f38a7b18fa128a00dc385071a0084227833b03ce15c40f781f903e2006c0148acc83df0e1401081e70676113c0f78029012908063dd871b024d079e1c280210676113c0f3820683f71f9417041e78402079c0fd4095804207d407e8095080507ee06881fa80370084197810d089e15945c485b30b5a121c242801a83df008401881ee840f00a40f8420589a22eaa101c0dd1a950806014802115960cec04387b1115622a43ea8229024d07ee010833b1b523ee43f841f98042113c086814f0dd907de0108153031d07d6010877283cf03440f341f18042383a0f7c02906f1079e01088fb06f1078e3b58b3e8383154c5449076837702d42aa830c8373154c7a88f970bb60d0c5f28be71e523acc7c28f6d11c106d618d8ab710d6374c6ba88a70e761d7c3ae8a731bdd06ce5478361136e40ec5f341a7956e074a0bac0f707b5056603c852c803b026400e412b9a8629d44794021899e0082001c31b0005018617280611dd501fe3d883e300fe04ac6e189cd197216bc7008cf50bfd01fe14b807f09d626a447b8f12825712fc4d387af1c023c4c53c40a38f622aac43388a10552204c3228e53075228540514117958e35da066c55307d9008601080cd1bfd00860dd80211536045c54b8090823f0564293403f807e079a08cc7db1a5103e634a887e8043033401040e99c9e21d478a908f00d5039e89781670e7500860108d6e80eb1f5c3ed806a8083280c502868a804301040108091003206ec2728d4f0dd60064703842706022b340748075064e393c1898e810ee234a43cc87bf0fae1f6c035812502ea2c9c53d8dae80d71b841708887224e0b62010c0211add018e0ed8be480431bac0dd8d4f0aa603a470384e1004233b447e80e705de178c5f28d331e5205bc1f5806b016a09e4036812b00c63ada035cd4f01d206ec2a984e11c0e1bac01080e705de178c5f28f2907d60ed41f6834702de3a4c5f48a3f17ce3acc6fc8be31c8635cc020859912de01ac0e9898b023e017c19687b3226203a40b086750c1206cc39d871d01f2189c3a0800d112e04640d341b38e2e21847bb86db0fd619dc05b41618f66118a08fc17503660e72073cced12de03a472781610dc21b8c46c913f12361914324866d0cca19a478a83a3023e262c89688a100ea1cfc6cb8f5080d70bbc07480751bae12440e08b3501ce) (q (ReplayFast.packedGroup 6 0x165c075405b801e393c14c8151008200a400580430aa600940498597011603ac02d408b8b2e002c06c808a801f0104014800b0086154c0128599001e044407f80b501e6013410084e10bb606e45f2865f111a00ea007c0430b320104014800b0aa60094007804d040203ae27085db17ca2f9c717807d0489003e0218599008200a40058553004a03646ea82f117ca2fa400784d31a663ca471790a104fa09e4264816f07d60fb451a872f205e0d1c036808b12c60744623408b89be01ec0dc406d876a083c0a9896f00da10b421a84330072230480e404180860094005808b06420e2402081510532393c0a38093017606944c582f88177165c05a800b01b2154c26f83030bb62f946998f291c5e09e47e68f9a8083022c19683230016010c2a980250b320104088810f020602d40798913009a080410d88531fa609a468c821c8083010c2cc808b063a2fd41908c0b0016154c0128041009a080410d84e504d22f945f18e2f1466261451a8a03140a281c4c989911f9e0e541ae8dea8083002c2a9802501b237541788be51a663ca46b98e2f214209f40b783ed02d628d4020872f068e187c05b408b8086022c14c8e4f01761fac05a909511462b4413840bb81160a640a880250016010c05d894b0b2e116c3dc82f906060c1a05dc08b1c9e0a640a8802500860b8407581b1034a009c56880bb1922260449d83d30dc61f5c06286450e3a1cfc4fd87a08177002c06c8553004a3ca46b98e2f02de0fac6ce8fcd02d628d450380bb016e1cb430f8fa5221903ae00580d90aa60c0c83b84d317ca2fa46998f291c5e125c747827907d636743828465130202e44a1842c8117009400580430b32022c4a5845b0f7202ce17582f10601022e02181530116044408180b501e60a544b48ad1016616640058553004a137c17b826908a21ee45f28be317ce250c7948e2f1bf23a4c6ce8349166a328c48981a9221a0724517820914a60d7a045c043004a0c4c14a896915a2022c059c9fb01d5022e0a985990016154c01284df05ee09a43dc8be517c62f9c4a18f291c5e3acc5198a35140e294c1af80b301160e7c39783470b0a26821afc4df0b32154c02f818b01aa3a4c1f68d9d1dd20e4c1aec1c716290c4e2cc800b0aa603646ea82f117ca2fa40bf8d331e523a3c5018a07214236741f58fd10859010e012800b008600a4042c09100a702141894043803200940058253010e03642ae8053010a393c4a5835d09ca2604228804286bb09445658d0486a3154c2ed8be51e5205bc5f38eb30372037c802434b8472083c15882f501f60a4a199c23502a20c0422d8629013a0bf432481d9044e01743d68421149d051e14a814701e90c56322866b1e290c4e1008e4f02a20a5400c825303ce1604140830b0cb2013c08a42e19c9e054414a80f506022b443d8912f1e2a19143718115084a3b32122ca7b18f640dc7598a33146a30245018a051cfe3be41b38a4910fa255432d88ca8437074c14a814684030a545638f7e828f262c180404d852a083c0a9896f050207dc07d827f009a013c2198d5112361b7a075c2950f6a44bc0a9809d0666086c2024093841e25bc0fb818d0dc203140aa40859c9e0a640a8801903ce3a040c7818d02aa031432c866b110d014e14c81510b6e064c862818f031a03040aa402580a60b8414a8147052a0094014846912d1014e17080eb02a2002c14c8e4f010a03ac100829900a600a404f80ab012611a40d240938016036405a8f070b2e0c0c79b817f17ca28146998f291c5e09f413c86731f6a033451a8533048a22ec04942019c9e00640b98029159a068c74083130e660802075c0eb05c31be41c68d6e81d702d400580d900a603ac2d381e305e23d6c0078be517c634cc7948e2f1c8609f47c280cd146a14cc397801f11760d545ba8b7d16f62fbc5238b37194625541f08f5718fd03ae029825d02a6078c1708d6f1b1a03ac14e826103190b860f182f10b3202d400580d900a600a40bf8dd5013e280c5038be5015634cc7948e2f053a09f48508673019a0fac51a853311760f241aa8b791731078e0b980290121021612b826f031a0554042809f018203147a282e103c6221a0a3c2570502021412f827f028e063a140c055031a053413f4217852a09740fb80ab040b021413f40eb85e2166427185dd17ca2f9c53d820480a7002c2a9855d004b085c140831501f609fc12f814d0319002e0128e79071a002c0128e7880170344005401b813e0152005c0eb052a04340128327001605440c5802902a20a5407482ff0d323622005c01b004a0c9c075810d052a0cf4029894b0b2e002a1a2c73b11450cf614582b504be0152075c0531296006c2cb802501d60c9a11dc23b0466352a029c0251cf2014c14c833b80520252010c0211b0d0ce60108494866f008427940878042021a0b9c02102e50676010819c8667008484442538042094a198c021091105060108140863f008418f432f80420ffa018c021006102ae01080aa865b008438643298042100a193c0210a610c8e01087fa86430084372431d8042174a18dc02109410c5e0108546862b00843f8431180424482186c0211c990c2e0109134860f008487e4301804243ea17fc02119750bf6010907485f3008489b42f580423a82177c0211ed50ba601090a885c7008481142df8042) (ReplayFast.packedGroup 6 0x9440058ac50133034402eccff1a52204c7bd400f801636641c6825504a2081c1288255001615cc56286070032001c00784af0a1611ac2ea833a808f08d412b8311031a052413f4007801634ec0688006808708d402e40078086002c003838d0155001e1c68043000e05440058e4f008e370c01481b0808f09cc13081dd01322c32003c38d017203ec003804300160a647278827114600a414c815101d203e46944007800e165c4a58303008d03ee014817281730a2c0218029063e0e3414c40438172010a05dc00b1b3102e61c68029017602e411c800b104e1ecc45180d10f6608e41308301226221841d6837481730e3401480b905ee02ec003894b0b4e002c1e1822a803704341458295003502ee003894b0172313405d40f3853a0aca05dc0bb071a0a2c14e80d1056502ee05d848081d704cc1de40d581263bc475440c3830202f632483288177001c05c894b0b4e0bc41e140b9812203440f14007800e010e0058d3a800f0e340034031838a0832017c0d9039d001e0058d3b005237f4021800b005e01dc06c855101a200c400385df17ca3ca41f583b507da2f9c53d8d3317c6097406b802900b60a7401c84e3017624ec49e8331086631f41b2837d0b9e144405c80d908ba03dc0828475160102ee005802f008601dc2a880d10062001c7f240b9838e02f2055c2991ac900c60a982eb0061010e0058d9904ba034406b8029013e010c18b40938a821534002406d8f1a27aa02ac29d0339010e194837f10fe0f3c69a8432805f09741288ac5005e16c46fa8cee800f09740058589005e166401c8123000d00c612e80771cf60632003c29904ba07dc00380ab0182097a017c251158a181400784e7052d003e12890ba8017003c065800b006200bc2cb800f12b2154c03687eb016a0a54021812301a2044402a8be517c62f9c7948e851c8629ec0358e931eda04ec0af80930f62432a02ac04300da02d414a800b006200bc2cb85530bb6030c26284df2286116c04e83070c420152049c0b50fd600c40178597001e256426589b714ca29ac5138ddb0ee2279a036c00f0246002c018802f0b2e003c4ac855301a201b40618be517c62f9c7948e2f1d0a390c759816f00d628cc51a813b1406281c07580d9052a024c05d80b902bd024e06a8597098e0d9c7488419024a024a075c00f005e25640188597001604ec2a9806b02de352c7498d4d02be3c8c6ac86c31ee5030e0058031005e165c2a98d3d0bb502ee60487c3109e254a05cc99d21de045a049c3df0316017c1cb402f801e048c017408b82960b1203bc2950077097416480fb04fe097c0a5818c805f003c065806d0076083c0128077053a02743d982bb031a053c126814b005600bc81e82270ed619d203bc0b5001603640188553001e0c0c0e0851709a62f942528d331e5238bc13c827d019a0fac7e68a350a3e02e43978347205e0f245cc8c3f0c72119c5e88395221a213c0e6877d17ad01b601d8d6e804b0a54012403984ba0a640a7805a8067097414e87b30576188402d4031801e032c007812300da00ec0f38251001e00cc05a803100b900ce0058043007601b403b800f03ce2b3467688fd0032068c272895904a200e407a80d9171e096478385890116337c6b381ff15fa0fb4019834700be3c8c092818c8117002c00c803b03ce2b340218251034600e407a8b8f0b1201b406c8f0709ca003c03b825919da23f44ac8fcd146a26147d98ef9011627ac6e2883b05ba3b8c0c68ceb00be07fc019408b8016003c4ac8cb7198232d47948afd1c863c8c361832480ef079c128855d01220172036c043001600ec0368123001d01b656681e704a200640488025034616dc5c7406b81be0ee41f5405d860e050c14782ff020e0152021c043001d016e04f818c808700ec01fc1231add00ee068800e8073003c0688090804b07d418381070499003e0058025001e032437c838d0076154c021815100b608d4197859700d62f947948e2f02de28cc51a8a03140e00fc09a815d05fa3a4c1f58d4d007219240ec83b902be2bb402e8499116623041c3403f8016003c064803b0aa6009437c838d0086016c0a88235065e165c0358be51c5e28d45198f2902de2fac7328be71bf22f8c742830f0506137c445884114ae00fc7918e91133a266c832403f82de02c40368065007d01b66208b1f027d01ae2ed84e11bfd016e021800b0076154c012800f01920364184805b1e6e2f945f58d331c5e000473286850d720a0c05d888b16a621045e8405b8086002c01d8553004a003c1c686f9041e0be414184df0aae2f945f38e2f14f61ae46d74043801600ec2a98025001e0e3437c80c9022621242cc82210bbe0b3c5f28be317d634cc7948e2f1c5a390c732816f146628d44458a03140e0a0c392813502ba0fac7498d4d008208e417e832f00720ee410f8dfe8083428413e8279165e311c036813715a500ee007838d0df20324012800b00320a0c129808703ce068c27280d90aba0c140a8824f031e063402f8155015e030406280c310ea237c0358f071076222c62c8c631a663ca471782a703fe09e47498fcd130a08447cf8e6d039a01da007c0250016010c2a980410052003c14c8e4f00b61fac07f80b501e6228c02682010ee2450c2cb803b0bb622345f2405b808200a400580430aa6009402d804d0402)))) (q (q (ReplayFast.packedGroup 6 0x344003406d800a384c3cc8e1f1d2a23544ec400b800a2aec12885aa800f001455d825110ce229c4548007104e204c6e18761001600142dd8151177a2132005c0051576001c1288867114e209c19b80051ca5001e00282511576219c45388a90e66006400387bb0e36049c01480910369001e00282511576219c45488a70032021c694879902a201d2002c007000a002c544806d152624a2058c2f709be154406c85d917ca2f8c5f38f291c5a3acc0578f850161002e036805d001501b60368123001501b60028a8b151e2a0c04880fe80170014005806c816301ec0759004815f065c0b8408580f6098a005c00b000e00145458a8f010a00145458a831b31002e002800b00db01b454986fc80db001c00281a3150a024a005c00515162a0c69d4007800a2a540028a8d1522068a002c00b000a24a4068800680bb03440d14007800e1be400380050669014e1c68d98800f00140058007005224a2003c06d001600140558599157a001c02e829d04d22fa474780530e5637fa029c00b000a08ac05780d900da15440558abd000e166402e829d04d22fa47478be71bf22f8c7218e2d17ca3ca469984df05e21ec46ff8d9d07d6260449e89430692014c6ac87eb01ee041459088a1122620ec0e480b10e9a02e2058c0d907d6001c06d816f1b3a29ac3cb8a67127a02c4290842c81ab153408540bb85e2150420b40b9842201940a040af8016001472d406d800a068c014806c81272afc128847e80db002c0028abf03460e34128805c809b19b41948180801f009c199810c800b0014007800b1665003e1c6800580160014026800f158207a404481231c9d003e014804d001600144138295001e001c021806d08b60434177824b048e34a417f88a305aa062a036c007000a002c413804d01a201b203cc2951a52224c12582e480db053c02182951c9e06c40f080e911461094694804f0d2e0bfa026c00b000a209c14a8007001e13842cc804d0ba2024c0578ac11156229c13d883b0eb602e44ac813d0452220403687bb0fc21f7c4d8852d0a7a36d403c85db05362f8c11182191d0a0ab426140b9801600144138295015e2b0445588a70eb6024c007804d0ba2001c2cc81d31e820bdc1e287390e6e2f9c6fc8eb314f604546da8182815f00a4049c00f009a1744003859900160014413829501262b0484b89691156229c28682f7078a256442a813d1a522f8c3f087df1c5a3a14721852d04d6107c80481c31b69024e049800f000e0134002829508b6025606883008127002c6cc80d1000a0a54005857d104e043415180930f6606bc1a94093809a252c007859905ee0f0a026c00b000a209c14a8093012a02bc560804d041e22ac453875b04521c743dd87e10fbe056415840af8052024a04ac093000a0422049c005004a083c0688005004a083c14a8095001e001c0a9809305ee0274650804e8127001c002800f09c242e45f38be91bf23acc7478981127624f44a1804f00be0bfc7a9819f1e7a02bc1a488b3166a2bb4098809c809f0a540c580fb04fd0016003800f09c2002c0028093009e0234181807b0f22012c2cb870105a606cc5f3819b033237e47598a7b0422136c8268c7b13da075c45d8b3a8097023414c814f041e06340c78103013619641948eb900960b34595404f800e024c002800f09c2002c17880bb12b62f945f384a51a663ca453d80b901b2154406a80ef009e04d44ac8855021d04d614e8ac115c20b42027c007001e0364178895b17ca3ca4252855101de13845f38a7b1a66035463d800b00f61e44027845d17da27b407b8cf0822b1384286807b0f22085205dc00f05e2001c049800b000a02e406c855121722f9479481230175043e00782f1000e42e45f18e4317ca3ca4699855101b2166434140ef868e35340778c2c81ab1e1408286a913d902ee107815312de362c1f588d3206102e600280ba8127001405c404f838e1bba002c02900090116142814f0532393c15a81f7055e0ca4027804b059607ec08a4005800e002c002804501a206da022c005053a001c00784e10016166417885e117ca2f9c5f48d331e5229ec7478045012a03642a880db1b3a0fac4c08349127a250c651805301ee041468e901080a7036487990a108590116003800f09c20bc42cc863a800b001c00784e100160c0c002829900a603642a885e309a62f945f38be91a663ca46fc8a7b1d1e3674068898106920544727893b127a328c37186451b86228c3b88dbd1a3a0112029c0050532003c181800709c202544a5859708e501160078303000e13840058dbd13d626cc06a809317de1c440228c9d0332268a002c00f0606001c270800b21722f945f38be91a663ca453d8e8f18fa034402980d90aa2036c6ce8981069224f4651810f0f12268c48989e501ee43cc002410f800e003c18190b917d23a3c4c080d917ca3ca42a88d9d0692328c06d84e117ce29ec63e8d33001606cc6de8d1d08b9014e003800f060642e45f38eb309c2014c49d894b050a041c02f82ff03220e741e68512820f054c18b832901f725fc0b24053800e003c18181bd2171003e00786f900a602e60058b6480a70e34007c0b9001e001c00580fb00a6048c07f4103831e063432c815481ff094456280ff0f32219474040ff9b862cac84988aa81f702e404840f98f16309c01740b98052) (q (ReplayFast.packedGroup 6 0x3a3c4c081f901fe083a036c00500da021c07a8ab7052a006c003804b00ce116c0868a9b1302326c25284e1011e176c2c480d1012b00140a8834105fe062a047c00501ea2adc00380d1000a14f407a886b052a0544074818b05fe0d0412390730d2e29b414f8dd90ed614ba033c00510d60a542e4814f00ce0b9412382fe810f001403682950096001c54d801b05ee021c5f28be317d23ca47178e851d1e260455b81f9041e25a4071855302de165409e87eb1209021e54d895b0cfa0a12036c005000e012c2868a9b0036155405a83031d8e2f945f48d331c5e3a3c4c08ab703f2083c2c380d9005e05ac07f8a35092e280414c886b131a126407188a903b617040364079875a00143d98295013e08b411781af03563c4c451873b0ed6026a033c00501ea21ac14a818b05ce01e413f81e51e29017600b801f0425012e00d825702da0a2a01cc0050a8606ac147401b800a006c55b803900ce2aba021c0fd031100e6002804b00362abc55b8a81000e010c2aa80391302326c2528ec70606034417c404b800a006c55b80290095016e14a82808097001400d8ab700960a5404a404b800a006c55b8aaf1502001c075800500362adc0148005000e0bc400d8aaf0aaa2adc540804b00ba021c14e807709c639f2025c0050036023c557401b800a001c00d805b053221ac0988141165602242598d3b11521d843af8e6300960c0c6cc80d90aa2040c092828f0022052c2c485d917ca2f8c2528f291d0a03bc791414b800a0a320a0c0050036016c14c886b005204c60c380e2804300140a785c904be008413f810d06fe3014217897307b1028627083030f221bd202dc0050036001c02d80a116ca04c409f814102930a544138147914e048c433414196ca01ec3c8859509c20bc46cc80af81b2154405885d917ca2f8c5f384a51e523a146fc80af01de084415b8f22827f00141748813103e3c4c16f4131800a006c050812d9b1604c45b240a180b6006c0508097052a209c01480e3800a16aa04bc007154a025a050c0a100520092050c01b014200a406bc005053a1ecc07182e28143001c178805b154a031c01480a0818f154419f40a1800a016c00d80d1025a035c433827712fa191c32283a30dc20bec1e687870271016e00d8d3b0052016a04cc00512f1016e0038aa500b6028404c82eb052a06f484d409980360262050c01b06b1026e050867480b7001c552801b004a0bc404c829d09c6031c04340478f0e031409c401b800a001c00d829910d6011c04d88a9114e029402d813f0281050e002886b05323bac1248d068283001414c886b114e1cec6fd9058827f1ccc2708a9b024e1c6c3ed87d90f760aa406c813b0b1206e402f812305e904ee00281fd1dd5016e002829910d6229c3f588a9153603d40f8805b0f6634a42aa858701b22f94286830300c2046671785c1146a26340ed40a5800a0a6443588a70b92053c4b682e5031e063421b87db01820a240aa85391b42288204dc0071536260464d84a50052016e002886b053203d44548ec906061eca024c00510d60a644548119114d011e002801b10d60a6402488a9114e09bc3998d6f00b6049c102804680b7001439988e30e361f643dd8261031a1a7c4af8cf913b212da024c01b005200e614c805b01a20542016c0290071006e00280071536006c01684e1014a04d42ca80490aa603fc2ed829517ca2f8c794807d1d0a05bc791813d034e219c6e98f79114e416439987ba8093001400d802d014a04d409d82950416043418d809b00923c4c14888a90e761e7482c865902d2374a09dc0071536155405a82f11d922f947178123000a219c6e988f91466233c1c14135800a23e4098c8d1024609da08ec005086229dc53e83cb1759042e1788ec8805b006c003802d014a360c084812302150456174873b102a218c16f410f946a28cc4c8910e8217001414a88671ef20a04453825f0e761a7c34c875d189d04260028553153602d41788f5b01b22f941d88d331e5238bc13e8ed71f0a03340b589850a66007c1aa8a1319862dd2033c067023903ee17b9128805b001400d80a512da1a7c487890d02460aaa009c261053a022c15d818d049a00ac016880f08de16fc00940a58052006a03bc0050aa60bc403b401b800a001c54d801b09c2023c2ca80fb1a9e154c2ed8be517c63ca47178e8502de01ac07f829512d207ac09e813b05ee05dc0528f2304820eec666882a81ff00142a984e10b2a2a6c2ed8be51e5201ac0b78be31d0a38bc69980b505e203640b589850762186c7c28f23142604dc32740fb800a001c2ca8a9b1302326c252854504d207aa047c005000e2a6c012855505e23b1c5f28be91d1e26046a7807781b2023a00dc077003635bc00381ef0b2a099200dc007153635bc00d80eb837a151203bc005000e2a6c03b855505e235bc02e829d09c6021c06c85e3011e2f92043c0d100ff001404f8277017a099a02ec0d700b5001e0028abb000e0174049812300fd017605c800700ba00a40d1405d800e01740434075800a16ec4358abb04a2184c04488a91b861d843af828c801700142dc81931711001e00380750246001455d82510016204c40f8d291e2622a203ac075017300142dd886b1576094400c861311521ccc03081270e3a1d843af83191a0d018600287db0fb2018470f40758122) (ReplayFast.packedGroup 6 0xbb413e8279032e08ea01bc0050022001c272804705da2a944ad8be71d66136c5f18e2d17ca38bc00180d110ce00a449d811101c203744c28241006e049429786450c8e0bec45b405f800a004400384e5008e0bb4552895b17ce3acc26d8df917c638b45f28d330006034401485951282251c7528c01188a00d431f805f00de352c11d813304f203dc1fe405f89ca136c01a82ed07f206fc76d817504f9011e0028003000e00440688867154a139449d8277008e1624036805f009501b60a986e1050a047c62980731d820ca409c88dd062e1c6c32a82fe808f001c00880d1154a09a45f38eb3008e017e0028be510ce000c49d81530dc209dc552807700522abc0ca4047800624ec0a984e5050a011c1ce836508660f3401482ff020d011e02f807b008d0146176826d006a01941b8403581c2080a008c005000624ec068801115760cda008c00501a2001c0018aa509c600d42ca80fb17ca2f8c5f38f291ae638b453d801101b215441f583ed081a01446a688bd069a0d3c4f687970efa1e241bb87c901ee02da028c005000e00d40088109155e2a942ca80fb17ca3ca406c855107da19740358be71bf234cc27180d105da000c29d8ea516fe01b43b8877d0f12354c1ed87eb1da50046068802900a215540084051800a027c1458047059e0d6c18f817910ce000c49d8aaf10fe28541c78a750341004606880350052027c1458047059e00440928007154a165407d8be714f62f8c7168be51c5e000c4a084e305da02d44c28a351f6605fc75289930f2e1f2c1ed8e050efa27aa023c005000624ec061852e806b001400384e3154a034443380031276054c13b86e1006a012c0148be5013e1914323807704ce0bec5578046806b00a403f4007800e01a200dc00501262acc001893b1aa6370c4e6803519ee28644e785cb095e27fa003c005000e03440434007800a0bb45598003127602d40688867066e2a7c2aa848109be41dc5f28be317ce38bc7168eb3146a28cc7ba8a011d2a29d42c48007128e172c288801b00a2332c50982370f9637cc0f982bc80a3310c4ce88bb0e86119a00dc39f04c622ec23e80d2800f0014001893b1566219c19b8555016a2a7c7178a3314023a542c4802902a609dc03b80510c920a1418b83a3079a0bfa001c005000e000c559801b010a0a64435807d0156045c2748e791a2e155405a87710f4e1ed43d89143011a03643df83030a2e018403d80f90b1217645f28be71a663ca46fc82791f6a1974108847b1cda07340e5871480fb001403e8085800a000c55980a710ce021414e8428810b001400380030112029c060859510ce39e4034855101b20bc400d8ab309be17645f28be71a6637e475980c7014601ec058808508f6037c45087eb1b861d1c22e40df800a1dc43d382110f7e07241bb40c78aa2036417884df0b2a17645f28f291f0a2f8c7428d3317ce02d476b80cd1d263db40b78fb504fa0d1c77b819b1e463b9c09b81bb1a96057c6ac89c3177503060028dd310ce054c370890d15c502be00289ff135208f2053c0030112025a034c005156601a204bc1231bfd0236002896d15c627c47ae4089800a000c5598089053a1ed406883f08113000c0688089000a2acc14a8f7e81130014068801b000e000c29a80878052028a03ec86b0532000c55980291a0901ce00289732209006e001801b1b1901a614a8d1710421cec789904e8073034410b401b80061202004c125057d000e0028007003600e40018aaf014e1384034829910d603040fc820f011a2cac044867b115201ec18187470ec21d7c2a880d9029616242ec8be517ce12947948df91d6629ec0778f85014211ec26d8f9f001101a60028039014e001c2708003155e006c06081f9041e04fc3c8814905ee01ec2ca80ae80970bc47814003800a00e400d8007153601f414c886b00d2012c27080c1156e07e410781b51aea229c33d80030aa61fac39d8d7900f61d1c3b0875f131e26440a185890bb606e41a88be317d2037c07280ed077630d474281df083101a6002807d10d60a640038a9b0072006c2aa80b5012e13840608ab703f2083c45488a70cf603643998d79024e264c38d87bf0fb61f643dd813b0b12176c0dc8be517c62f9c02f806900e63ca47178e8514f60ce47da904713d626ec0af407d800a001c54d80390036021c05384e1018207e410785530b2a176c5f28be317ce3ca403e8e851bf23acc53d816f00d63c8c09e81a70f2201ec17b8f9f15b103060148038814f006c01c80978052095a043c08704ba04241454039800a00e4557809b0532001401c8aaf01360a5404b8b648137001409880a701c5025e002809b000e00e455780d705ee006c5528097018e0a1204dc005000e00e455780d705ee006c12b825d05162a942a881bd1db101b617b8e3f002e352c1aa81c509a900e6002801b000e012c036829d0f66027404d886b1152228c55b80c10072019c094891108b608fa060ca9b1302326c252809d09c215542ed85890182116c068815105420b9c0ec83288183001404e814f03160b9406880c10bde25fc0ad409b800a01b404e829d000e012c00d808703d62adc04d845b021a062c0688081800a07ac55b809d0f660a74898814d02ce020204dc005000e006c025806d010e07ac55b808f81a2001404e816104ed021e54d810b17d2))) (q (q (ReplayFast.packedGroup 6 0x2a6c271807b06a1005e0028009003e154c008859505ee000c06c80b5002e0ec428b801d09be17645f28be317ce34cc7948e2d1dae00bc13e90a11f0a0fac1f6819b1dce10242068347058238141bb8751177601b45df401f800e024200ec0b50aba0bb428b80d9027a255c4a8859509be17645f28be31a663ca47168ed7005e09f485083eb07da24ac3cb819b1dce10241a38e051629005e0088009000e3634084809080230014003812d000a000c49d8009028a046c48680170022219c0a986e0802f001c1078295007601a447c80248023002400380910aa60bdc00680971d8e2a6c03b8be4801b001c01f4009800a001c6a78e791b061e44272807b1b320e146b48a9b026a0bdc4608bf712b62f9c6fc8eb314f6084c76d839f13d636047ea801f1951001e001800700320024006894d02a2004400b801d08b60b14185401d800a005c0048003001a25340a8886b000e0a74130801d03b20bf200bc01100060024006894d000e0064014801708b60be200bc005000e00340048003129a24ec163801100521ecc0a8829d04c20a840c680c5024200ac1d6822e802300140038003001a253449d800902a214bc01480bd004d00360028007001221ac14e85c9029e0b94001893b001a004406882c70fca033c4bf813880230024016400d800a002443585c9000e0a740a782e51566371a004c007053a00640018009129a25042ca82c3002e00342a980310066138422d85db17ca34cc7948d731c5e05bc0358029060202cc06c80111b3a3b5c6734033800e000c004894d0062005c00680190212098402d802900f100c60028867053a2acc2144017800a2abc09f400d800600244a6800701e60a2c193829d00320b0c49d800d00520274040804e801b13844a082f11d9202d42aa8be517ce34cc7178eb3146a26144c9853b1d4a2dfc00683691f9e00d4264400d873a0e6400b83568013001c0048029011d0026003801900120a74178800d154a00a4018807717ca012c76484c50065003600280070032002414e8ab30f6a00a406b82e311520b0c03b886310ba3c4c5f2873d0e7e012c26280ae8013001c14e833a800f001c004800b817201d2004c005000e0a64001893b001225340a8852f001a002c01483010c92116c13f809f0315002e002800d000624ec0038009129a0544297886b053204340c58315000a000c49d8007001225340a88299001a04340c5800b054a0b1c2c08659121a04e2006c005000e000c004894d0016138c552893b058e19dc0a8852f10d60a64181800d0aa200a42f18be51a6635cc7178031016a19cc0084031800a2abc04d401181b202d47d980b7130a187c5fc8ea4801b054401486450c920ca40c582ff019e4492005c005000624ec163829909d2345c3eb87a68013001c004802900cd002600280070012138c552886b029e0a642e482e504620c0c00580d90aa200a42f1804917ca2abc69980b504f1002e002800710d60a642e4814f05ce0b94001893b008a0a1429484351d820f2c25e8057035a096a004c00510d60a642e4814f05ce0b94001893b156610dc53e87e70a72273462f87a70e3a003427b825b1041001e00280031276004414a8007157600244a688671ef2229c39d875f0eba058c1128d42801300142dc8193001618142b88ddd0ac212c425a8380800f004414a800901a200c4003845b00520c02003c0050012001c018800301a2219c0088295005225a455780370ee2039c4514037800a0bdc552895b17ce29ec7598df90b2a25044a384e31b023f544f689eb0a7630944c88b7f167232ac0ea806f03520d5c106874303922722018c0d1000e00240088029000a09dc0a98867052a000c49d804f0c8a19ac1a24009800a004414a8003006e253443380390012154c5578070801300140088295000600dc4a68039000e2a942ca80fb17ca38bc7948941005225a45578009199e3a944c2882b02223db2004c005000600dc4a68011052a001c55282f7007200a44b48aaf0b2a03ec5f38a7b1bf22f8c7168be51c5e3ca4271800913da263c29d8b7f00610026002829512d22abc433800312761dc43be878911460f6c3f5873b146619143e587d1001214ba018c9ed1326264401883ed00ba0d52018cb3701ca05ec0d480308073043419e4037807200460028007000624ec1768011006e094455d8275001616e40c986050906142c23684b1096a3f240be8a7712320f6408e8572806f001c00884e505da000c55280d1008e251c014895b17ca2f8c5f38d331d6629ec26d807300a200dc06c807c80a30014003801109ca2a9400180d110ce011c01482ed12b62f9c53d80731d66136c6fc8be51ae634cc5f18595128e24ec2a0854d0aaa2abc0c2805f177e34045b88c0100a232ac29d863f010a1c4c38889c9015a279445c80b6810b00146228e2d09ca0bb403f806f1a9608ec09983fc80ff0bb40df8a5080bf00142ca8499038e0d9c2e58bbb1432351201bc00700221394552800301a2011c01482ed12b62f9c53d80731d66136c5f28d3317c6251c02f803700fb01f403f4073800a219c001893b0fd602d45578d530ee201ca03fc59509ca0bb406a827d04f202ec5df82370466071c1b38da7137a2eea03ec00510ce1394001893b180218fc03687eb016a03dc0828aaf07b6354c3be80739a5227ac50b8d4480db) (ReplayFast.packedGroup 6 0x3ca47c28d3300ea00ec13e90a121e62f9c53d8eb317c638b47178013000e003401a8987004633b48598047002a010401880450092012c4898343223e0902020c04300e601b4868402381b200e403a803b21e6004c4c28fb31d2605bc1f580230086010202ec007004b00344c480248037017413f40178212005a007c077002d0026004801b001e005a020c009002e006c02040798012006c1a540278012006c013403d8036047a000c0090001000e0018009007901d6179800280e71aac001407180120bf2037c00900360be2036c00921090046004801080d73d6c00b4005803600143de406992b6005a033c0090561019600d864680c7001400d887880c300142e4405f8036054202ec0090105016e004829280b3002448840578012027202ac0051a85014e00d80051e7501460048272809f002411c404d8036054a025c9d1000501263ba8002808f001450a40458f02000a021c843000500fe0018309002d00ee08980028073154400b40378036191201ac4e1002d00ce05f80028063222c001402f8ada000a016c01b0dc10096004801b04720c02011c01700060014553810e8043000c00b8aa71d89007e002800904e617240a782db050a0b6402182e6803300241308273029e09740c64017803200260028009003e005c12785bb003621e40a882e7000e079c79d818f031a016433680230151005e00180050012005c11a801b10f2054437c838d0f7a3cec13f8645012a062c2e382ff03da41ca00bc003002e15542a88052802f00140018013154e006c05f801f09be0c3c0048283000e1be400b80d90bc62f945f38beb1a6629ec732868504f2222c3e684ec802f001400487bd02a221e479d81f90099002e002825d029e172411a82e5048e092401040098006044c00480070122004c2718aa7003e00944ad8be517ce3ca47178df90016005c41f8843001a2d942a98003065605bc0358aec802f000c00f80070122004c2718aa7022600944ad8be71bf2002c5f58e6517c638b42ca80090506222c08080bf01e2005c29f802f0a960f6c0e48edb005a1732017c003000e024400480170a7e004c553801f022600944ad8beb1cca0a0c44580f1017e138c5f38df900162f8c7168595038e3ec4160802d857a01bc0998e1a802f000c00f80070122004c55380250b2a0024089895b17d63994141888b01e202fc080811109c62f9c6fc800b17c638b45f28f29002e05bc1f5806b16aa3b9c1db82430579009600280070036374c1078153004a162421a8ec1121e431a012c0050006001c00f89870036374c0a9809100262a9c271811305060a1c5f38a7b13d626c4012883b0d561b84371891720c1009600180070122004c00f8113050e2fac7328aa70506222c37c80c916c9007e003801d801a35ba00dc0cb0005005e2ec8be51e5201ac0b782408027055c001400d8df2000a005c00302260a0c03287aa8013160c0014007871a000e00280031276001c55b8009053221ac45388a900163c7416f87b50fb204aa005c005000e002414c8ab710d622a445380031276002c595875f1476350a005c005002e004c006800700120a6455b886b1152229c00580030036007c0da80f50e7625443b0875f003a16240a1401f800a001c004800b00362a6c00b850d0026154c55b829910d6229c45487330fd60c0c06c8587024e3b24030811917c9006e0028013000e00240058553002e137c55b829910d6229c3f588a9000624ec6bb87a7060603642c380610fb216242e08d430bb227d44f78062802f00140038ab700120a6443588a711521ccc001893b1ade1a7c6c6890b0f761d7c6a14013800a001c55b8009053221ac45388a90e66000c49d8d4f1cf2360c47c87bb13a63662006c005001221ac14c8007156e000c49d85c9041e053c05282e714fa1db45954009800a001c55b801f00120ba409f87eb001a004c2a9801705e203641d8801b004a2a6c0858be51a663ca47178ed704fa03341f58fb3025e28ca012c0050036004c004801701b2007c178800d000e2adc09f85530b2a0ba43f5829d00061ed401888a912ae04f441d886310ba3c4c573871f0e7a1cfc11980af098a17645f28be31a663ca4716827d1d2605bc611892a803700140048017002600340038ab7027e007c0848d8c802f00140038ab70229004e0038009053a00466a7812305ad00360028007156e002409f820f00aa051400680110f6a23e43d94011800a001c10780090576022c13f8055156e04fc001893b023600341eb812100560a4c14e88a910c60c32006c0050012001c1078055156e04fc001893b0026046a004c005000e2adc0068009052a209c0a380248013001c0068d3b0022002400f801716ca03642a884df05ee16542ec8be51e523e145f38eb31bf234cc050807b038e0724843807f01ee117200bc0170022002400f8007001a34ec26f82f70b2a15442ec8be71bf237fc00d80b100f611ec06f401780120364008801f0aa2001c0068d3b09be0bdc2ca85d917ca3ca47c28be31c5a000c4ab813d02de036c1f6892b0f2e0d1c0e386c71ab208ec15c400d800a0044004801f0b2a0bdc0038ab7000624ec2a98017052a01a42718a9b0bb22f947178025001a219c7bc88a70fd61cec519875f070500360018951003a0032012c005052a001c55b80e30e76218c3cc88a8803b)) (q (ReplayFast.packedGroup 3 0x18c000800500f2002c0148008800b003c000800500a2017c031806105ca08c4009803f0072036413c8d3317ca008400c400580c202640318285003e00f402d4001800e003c000800d00be0012000c00f00a20044031805f130600b40298013007e00e4006805700de009c01b806504ae0314010812117ca00ac000898b19da19a4023805913b20152002c057000a01c2007c007002a00ec0098017003600e40068d6f00422f940078b648037083c026804f031a006c0334017801a353a00ac007002600ec00a8c63094a01a400e4015801a00540038d4e802b004c003805d002a005c69d401580ba036401c806b17ca) (ReplayFast.packedGroup 0 0x1c0128033000200bc0014001801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700251 : (runProg 6 (evenMask 217) (s700251,get4 s700251 0) p700251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h24 h40 h116 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u104 := (R u40 Z2030 40)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2344,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z578,Z3105,Z578,Z578⟩,⟨(R u118 Z1141 118),Z3649,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z1655⟩,⟨⟨Z165,Z2434,Z165,Z165⟩,⟨Z702,Z3264,Z702,Z702⟩,⟨Z1314,Z3803,Z1314,Z1314⟩,Z1886⟩,⟨⟨Z281,(R u49 Z2694 49),Z281,Z281⟩,⟨Z788,Z3341,Z788,Z788⟩,⟨Z1438,Z3909,Z1438,Z1438⟩,(R u40 Z2045 40)⟩,⟨⟨Z390,(R (R (R Z2862 u24 24) u52 52) u54 54),Z390,Z390⟩,⟨Z969,Z3498,Z969,Z969⟩,Z1549,Z2235⟩⟩,⟨⟨⟨Z61,Z2368,Z61,Z61⟩,⟨Z605,(R Z3156 u121 121),Z605,Z605⟩,⟨Z1179,Z3697,Z1179,Z1179⟩,(R Z1737 u33 33)⟩,⟨⟨Z187,(R Z2482 u104 104),Z187,Z187⟩,⟨Z722,Z3280,Z722,Z722⟩,⟨(R u25 Z1352 25),Z3845,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R u40 Z1926 40)⟩,⟨⟨Z298,(R u118 Z2764 118),Z298,Z298⟩,⟨Z810,Z3388,Z810,Z810⟩,(R u25 Z1465 25),(R u41 Z2118 41)⟩,⟨⟨Z479,(R Z2970 u57 57),Z479,Z479⟩,⟨(R u116 Z1019 116),Z3527,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1570,Z2258⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2388,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z640 u9 9),(R u118 Z3199 118),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1232,Z3735,Z1232,Z1232⟩,(R Z1789 u33 33)⟩,⟨⟨(R u65 Z225 65),Z2575,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z749,Z3304,Z749,Z749⟩,⟨(R u89 Z1383 89),Z3864,(R u89 Z1383 89),(R u89 Z1383 89)⟩,(R u40 Z1985 40)⟩,⟨⟨Z323,Z2791,Z323,Z323⟩,⟨Z883,Z3428,Z883,Z883⟩,Z1503,(R u105 Z2152 105)⟩,⟨⟨(R Z510 u73 73),Z3017,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1052,Z3561,Z1052,Z1052⟩,Z1595,(R u41 Z2277 41)⟩⟩,⟨⟨⟨Z146,Z2413,Z146,Z146⟩,⟨Z676,Z3231,Z676,Z676⟩,⟨(R u25 Z1256 25),Z3763,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R Z1842 u52 52)⟩,⟨⟨Z258,(R u116 Z2660 116),Z258,Z258⟩,⟨Z772,Z3321,Z772,Z772⟩,⟨Z1412,Z3880,Z1412,Z1412⟩,(R Z2027 u104 104)⟩,⟨⟨Z346,Z2816,Z346,Z346⟩,⟨(R (R Z933 u81 81) u114 114),Z3456,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z1529,(R u105 Z2200 105)⟩,⟨⟨Z547,Z3062,Z547,Z547⟩,⟨Z1103,Z3613,Z1103,Z1103⟩,(R Z1631 u24 24),(R u105 Z2315 105)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2348,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z586,Z3113,Z586,Z586⟩,⟨Z1161,Z3660,Z1161,Z1161⟩,Z1712⟩,⟨⟨Z175,(R u40 Z2446 40),Z175,Z175⟩,⟨Z706,Z3268,Z706,Z706⟩,⟨(R u89 Z1318 89),Z3822,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z1896 u33 33)⟩,⟨⟨Z285,(R u118 (R u113 Z2708 113) 118),Z285,Z285⟩,⟨Z793,Z3351,Z793,Z793⟩,⟨Z1443,Z3915,Z1443,Z1443⟩,(R u40 Z2049 40)⟩,⟨⟨Z400,(R u118 (R u116 Z2879 116) 118),Z400,Z400⟩,⟨(R Z985 u81 81),Z3506,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1553,Z2239⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2372,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z614,Z3165,Z614,Z614⟩,⟨Z1189,Z3704,Z1189,Z1189⟩,Z1756⟩,⟨⟨Z191,(R Z2486 u104 104),Z191,Z191⟩,⟨Z728,Z3284,Z728,Z728⟩,⟨(R u25 Z1356 25),Z3850,(R u25 Z1356 25),(R u25 Z1356 25)⟩,(R u118 Z1956 118)⟩,⟨⟨Z303,(R u118 Z2774 118),Z303,Z303⟩,⟨Z814,Z3395,Z814,Z814⟩,(R u89 Z1478 89),(R u41 Z2123 41)⟩,⟨⟨(R Z484 u9 9),Z2988,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1027,Z3533,Z1027,Z1027⟩,Z1579,Z2262⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2392,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z647,(R u118 Z3204 118),Z647,Z647⟩,⟨Z1237,Z3745,Z1237,Z1237⟩,Z1798⟩,⟨⟨(R u65 Z232 65),(R u49 Z2591 49),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z758,Z3308,Z758,Z758⟩,⟨Z1400,Z3868,Z1400,Z1400⟩,Z2003⟩,⟨⟨Z331,Z2795,Z331,Z331⟩,⟨Z898,Z3436,Z898,Z898⟩,Z1510,(R u41 Z2171 41)⟩,⟨⟨Z519,(R Z3025 u57 57),Z519,Z519⟩,⟨(R Z1068 u17 17),Z3570,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1599,(R u41 Z2287 41)⟩⟩,⟨⟨⟨Z151,Z2417,Z151,Z151⟩,⟨Z680,Z3235,Z680,Z680⟩,⟨(R u89 Z1272 89),Z3769,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R u116 Z1852 116)⟩,⟨⟨Z263,(R u116 Z2664 116),Z263,Z263⟩,⟨Z776,Z3325,Z776,Z776⟩,⟨Z1426,Z3885,Z1426,Z1426⟩,(R u40 Z2033 40)⟩,⟨⟨Z352,Z2820,Z352,Z352⟩,⟨Z942,Z3463,Z942,Z942⟩,Z1536,(R u105 Z2210 105)⟩,⟨⟨(R Z559 u73 73),(R Z3076 u52 52),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R (R Z1118 u24 24) u54 54),Z3617,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,Z1640,Z2326⟩⟩⟩,⟨⟨⟨⟨Z35,Z2357,Z35,Z35⟩,⟨Z590,(R Z3130 u57 57),Z590,Z590⟩,⟨Z1166,Z3670,Z1166,Z1166⟩,Z1726⟩,⟨⟨Z179,Z2465,Z179,Z179⟩,⟨Z714,Z3272,Z714,Z714⟩,⟨(R u89 Z1322 89),Z3827,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1901⟩,⟨⟨Z289,(R u113 Z2718 113),Z289,Z289⟩,⟨Z797,Z3363,Z797,Z797⟩,Z1447,(R u41 Z2086 41)⟩,⟨⟨(R Z404 u104 104),Z2958,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z991,Z3512,Z991,Z991⟩,Z1559,Z2243⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2376,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z618,Z3181,Z618,Z618⟩,⟨Z1196,Z3719,Z1196,Z1196⟩,Z1765⟩,⟨⟨(R u1 Z195 1),(R u49 Z2495 49),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z738,Z3294,Z738,Z738⟩,⟨(R u89 Z1369 89),Z3856,(R u89 Z1369 89),(R u89 Z1369 89)⟩,(R u118 Z1960 118)⟩,⟨⟨Z309,(R u118 (R Z2781 u114 114) 118),Z309,Z309⟩,⟨Z818,Z3413,Z818,Z818⟩,(R u89 Z1485 89),Z2143⟩,⟨⟨Z499,Z2999,Z499,Z499⟩,⟨(R u116 Z1035 116),Z3540,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1584,Z2266⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2400,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z658,Z3221,Z658,Z658⟩,⟨Z1242,Z3753,Z1242,Z1242⟩,Z1808⟩,⟨⟨(R u65 Z239 65),(R u116 (R u113 Z2604 113) 116),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z763,Z3312,Z763,Z763⟩,⟨Z1404,Z3872,Z1404,Z1404⟩,Z2018⟩,⟨⟨Z335,Z2803,Z335,Z335⟩,⟨Z903,Z3443,Z903,Z903⟩,Z1514,(R u41 Z2181 41)⟩,⟨⟨Z530,Z3035,Z530,Z530⟩,⟨Z1077,Z3578,Z1077,Z1077⟩,Z1603,(R u41 Z2295 41)⟩⟩,⟨⟨⟨Z156,Z2424,Z156,Z156⟩,⟨Z691,Z3253,Z691,Z691⟩,⟨Z1288,Z3775,Z1288,Z1288⟩,(R u116 Z1860 116)⟩,⟨⟨Z267,(R u116 Z2674 116),Z267,Z267⟩,⟨Z780,Z3329,Z780,Z780⟩,⟨Z1430,Z3897,Z1430,Z1430⟩,(R u40 Z2037 40)⟩,⟨⟨(R u40 Z360 40),Z2827,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z946,Z3469,Z946,Z946⟩,Z1540,Z2223⟩,⟨⟨Z565,(R u116 Z3086 116),Z565,Z565⟩,⟨Z1126,Z3632,Z1126,Z1126⟩,Z1645,Z2333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2364,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z595,Z3135,Z595,Z595⟩,⟨(R Z1170 u24 24),Z3689,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1733 u33 33)⟩,⟨⟨Z183,Z2473,Z183,Z183⟩,⟨Z718,Z3276,Z718,Z718⟩,⟨Z1341,Z3831,Z1341,Z1341⟩,Z1913⟩,⟨⟨Z293,(R u113 Z2725 113),Z293,Z293⟩,⟨Z806,Z3375,Z806,Z806⟩,(R u25 Z1458 25),(R u105 Z2102 105)⟩,⟨⟨Z471,Z2962,Z471,Z471⟩,⟨(R (R Z1011 u24 24) u52 52),Z3521,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1563,Z2254⟩⟩,⟨⟨⟨Z88,Z2381,Z88,Z88⟩,⟨Z632,Z3190,Z632,Z632⟩,⟨Z1200,Z3726,Z1200,Z1200⟩,Z1784⟩,⟨⟨(R u1 Z211 1),(R u49 Z2530 49),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z745,Z3299,Z745,Z745⟩,⟨(R u89 Z1379 89),Z3860,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R u118 Z1970 118)⟩,⟨⟨Z318,(R u118 (R Z2786 u114 114) 118),Z318,Z318⟩,⟨Z822,Z3420,Z822,Z822⟩,(R u89 Z1492 89),(R u105 Z2147 105)⟩,⟨⟨Z503,Z3007,Z503,Z503⟩,⟨Z1045,Z3555,Z1045,Z1045⟩,Z1588,Z2272⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2408,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z667 u73 73),Z3226,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1247,Z3759,Z1247,Z1247⟩,Z1818⟩,⟨⟨Z250,(R u113 Z2614 113),Z250,Z250⟩,⟨Z768,Z3317,Z768,Z768⟩,⟨Z1408,Z3876,Z1408,Z1408⟩,Z2022⟩,⟨⟨Z342,Z2807,Z342,Z342⟩,⟨Z920,Z3451,Z920,Z920⟩,Z1518,Z2195⟩,⟨⟨Z543,(R Z3049 u121 121),Z543,Z543⟩,⟨(R Z1093 u81 81),Z3593,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R Z1627 u24 24),(R u105 Z2308 105)⟩⟩,⟨⟨⟨Z160,Z2428,Z160,Z160⟩,⟨Z695,Z3260,Z695,Z695⟩,⟨(R u25 Z1294 25),Z3783,(R u25 Z1294 25),(R u25 Z1294 25)⟩,Z1874⟩,⟨⟨Z272,(R u116 (R Z2678 u114 114) 116),Z272,Z272⟩,⟨Z784,Z3333,Z784,Z784⟩,⟨Z1434,Z3903,Z1434,Z1434⟩,(R u40 Z2041 40)⟩,⟨⟨Z381,Z2831,Z381,Z381⟩,⟨(R Z960 u17 17),Z3491,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1544,Z2231⟩,⟨⟨Z573,(R u116 Z3095 116),Z573,Z573⟩,⟨(R u118 Z1134 118),Z3639,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z1650,Z2340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2345,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z579,Z3107,Z579,Z579⟩,⟨Z1142,Z3651,Z1142,Z1142⟩,Z1656⟩,⟨⟨Z172,Z2435,Z172,Z172⟩,⟨Z703,Z3265,Z703,Z703⟩,⟨(R u89 Z1315 89),Z3806,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R Z1892 u33 33)⟩,⟨⟨Z282,(R u49 Z2699 49),Z282,Z282⟩,⟨Z789,Z3343,Z789,Z789⟩,⟨Z1439,Z3910,Z1439,Z1439⟩,(R u40 Z2046 40)⟩,⟨⟨Z391,(R u118 (R u116 Z2867 116) 118),Z391,Z391⟩,⟨Z972,Z3500,Z972,Z972⟩,Z1550,Z2236⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2369,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z607,(R Z3157 u121 121),Z607,Z607⟩,⟨Z1182,Z3699,Z1182,Z1182⟩,Z1749⟩,⟨⟨Z188,(R Z2483 u104 104),Z188,Z188⟩,⟨Z723,Z3281,Z723,Z723⟩,⟨(R u25 Z1353 25),Z3847,(R u25 Z1353 25),(R u25 Z1353 25)⟩,(R u40 Z1935 40)⟩,⟨⟨Z299,(R u118 Z2768 118),Z299,Z299⟩,⟨Z811,Z3392,Z811,Z811⟩,(R u25 Z1466 25),(R u41 Z2119 41)⟩,⟨⟨(R Z480 u9 9),(R Z2971 u57 57),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u116 Z1022 116),Z3528,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z1571,Z2259⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2389,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z643 u9 9),Z3200,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1233,Z3738,Z1233,Z1233⟩,(R Z1791 u33 33)⟩,⟨⟨(R u65 Z226 65),(R u49 Z2586 49),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z750,Z3305,Z750,Z750⟩,⟨Z1392,Z3865,Z1392,Z1392⟩,(R u40 Z1986 40)⟩,⟨⟨Z328,Z2792,Z328,Z328⟩,⟨Z894,Z3432,Z894,Z894⟩,Z1504,(R u105 Z2153 105)⟩,⟨⟨Z512,Z3019,Z512,Z512⟩,⟨Z1056,Z3564,Z1056,Z1056⟩,Z1596,(R u41 Z2281 41)⟩⟩,⟨⟨⟨Z147,Z2414,Z147,Z147⟩,⟨Z677,Z3232,Z677,Z677⟩,⟨(R u25 Z1257 25),Z3764,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1846⟩,⟨⟨Z259,(R u116 Z2661 116),Z259,Z259⟩,⟨Z773,Z3322,Z773,Z773⟩,⟨Z1413,Z3881,Z1413,Z1413⟩,(R Z2028 u104 104)⟩,⟨⟨Z347,Z2817,Z347,Z347⟩,⟨(R (R Z934 u81 81) u114 114),Z3458,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z1530,(R u105 Z2207 105)⟩,⟨⟨Z548,(R Z3073 u52 52),Z548,Z548⟩,⟨Z1112,Z3614,Z1112,Z1112⟩,(R Z1632 u24 24),(R u105 Z2319 105)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2349,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z587,Z3114,Z587,Z587⟩,⟨Z1163,Z3661,Z1163,Z1163⟩,Z1723⟩,⟨⟨Z176,Z2458,Z176,Z176⟩,⟨Z707,Z3269,Z707,Z707⟩,⟨(R u89 Z1319 89),Z3823,(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R Z1897 u33 33)⟩,⟨⟨Z286,(R u118 (R u113 Z2712 113) 118),Z286,Z286⟩,⟨Z794,Z3352,Z794,Z794⟩,⟨Z1444,Z3916,Z1444,Z1444⟩,(R u40 Z2050 40)⟩,⟨⟨(R Z401 u104 104),(R u118 Z2881 118),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z986 u81 81),Z3508,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1555,Z2240⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2373,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z615,Z3168,Z615,Z615⟩,⟨Z1191,Z3706,Z1191,Z1191⟩,(R (R Z1761 u97 97) u114 114)⟩,⟨⟨Z192,(R Z2487 u104 104),Z192,Z192⟩,⟨Z735,Z3291,Z735,Z735⟩,⟨(R u25 Z1357 25),Z3852,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z1957⟩,⟨⟨Z305,(R u118 Z2775 118),Z305,Z305⟩,⟨Z815,Z3397,Z815,Z815⟩,(R u89 Z1479 89),(R u41 Z2124 41)⟩,⟨⟨Z496,(R (R Z2994 u114 114) u121 121),Z496,Z496⟩,⟨(R u116 Z1028 116),Z3534,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1581,Z2263⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2397,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z648,Z3207,Z648,Z648⟩,⟨Z1238,Z3746,Z1238,Z1238⟩,Z1799⟩,⟨⟨(R u65 Z233 65),(R Z2600 u52 52),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z760,Z3309,Z760,Z760⟩,⟨Z1401,Z3869,Z1401,Z1401⟩,Z2014⟩,⟨⟨Z332,Z2796,Z332,Z332⟩,⟨Z899,Z3437,Z899,Z899⟩,Z1511,(R u41 Z2172 41)⟩,⟨⟨Z520,Z3030,Z520,Z520⟩,⟨Z1070,Z3572,Z1070,Z1070⟩,Z1600,(R u41 Z2288 41)⟩⟩,⟨⟨⟨Z152,Z2418,Z152,Z152⟩,⟨Z681,Z3236,Z681,Z681⟩,⟨(R u89 Z1273 89),Z3771,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1853⟩,⟨⟨Z264,(R u116 Z2671 116),Z264,Z264⟩,⟨Z777,Z3326,Z777,Z777⟩,⟨Z1427,Z3886,Z1427,Z1427⟩,(R u40 Z2034 40)⟩,⟨⟨Z353,Z2821,Z353,Z353⟩,⟨Z943,Z3464,Z943,Z943⟩,Z1537,(R u105 Z2211 105)⟩,⟨⟨(R Z561 u73 73),(R Z3077 u52 52),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R (R Z1119 u24 24) u54 54),Z3618,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,Z1641,Z2329⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2358,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z591,(R Z3131 u57 57),Z591,Z591⟩,⟨Z1167,Z3672,Z1167,Z1167⟩,Z1727⟩,⟨⟨Z180,Z2467,Z180,Z180⟩,⟨Z715,Z3273,Z715,Z715⟩,⟨(R u89 Z1323 89),Z3828,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1906⟩,⟨⟨Z290,(R u113 Z2719 113),Z290,Z290⟩,⟨Z799,Z3366,Z799,Z799⟩,(R u25 Z1452 25),(R u41 Z2090 41)⟩,⟨⟨(R Z405 u104 104),Z2959,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z992,Z3514,Z992,Z992⟩,Z1560,Z2244⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2378,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z620,(R Z3182 u54 54),Z620,Z620⟩,⟨Z1197,Z3721,Z1197,Z1197⟩,Z1770⟩,⟨⟨(R u1 Z199 1),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z739,Z3296,Z739,Z739⟩,⟨(R u89 Z1370 89),Z3857,(R u89 Z1370 89),(R u89 Z1370 89)⟩,(R u118 Z1967 118)⟩,⟨⟨Z314,(R u118 (R Z2782 u114 114) 118),Z314,Z314⟩,⟨Z819,Z3415,Z819,Z819⟩,(R u89 Z1486 89),(R u105 Z2144 105)⟩,⟨⟨Z500,Z3004,Z500,Z500⟩,⟨Z1036,Z3542,Z1036,Z1036⟩,Z1585,Z2267⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2401,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z660,Z3222,Z660,Z660⟩,⟨Z1243,Z3755,Z1243,Z1243⟩,Z1810⟩,⟨⟨Z244,(R u116 (R u113 Z2605 113) 116),Z244,Z244⟩,⟨Z764,Z3313,Z764,Z764⟩,⟨Z1405,Z3873,Z1405,Z1405⟩,Z2019⟩,⟨⟨Z336,Z2804,Z336,Z336⟩,⟨(R Z906 u17 17),Z3445,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1515,(R u41 Z2182 41)⟩,⟨⟨Z531,Z3042,Z531,Z531⟩,⟨Z1082,Z3579,Z1082,Z1082⟩,Z1604,Z2300⟩⟩,⟨⟨⟨Z157,Z2425,Z157,Z157⟩,⟨Z692,Z3255,Z692,Z692⟩,⟨(R u25 Z1289 25),Z3776,(R u25 Z1289 25),(R u25 Z1289 25)⟩,(R u116 Z1864 116)⟩,⟨⟨Z268,(R u116 (R Z2675 u114 114) 116),Z268,Z268⟩,⟨Z781,Z3330,Z781,Z781⟩,⟨Z1431,Z3898,Z1431,Z1431⟩,(R u40 Z2038 40)⟩,⟨⟨(R u40 Z366 40),Z2828,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z953,Z3470,Z953,Z953⟩,Z1541,Z2228⟩,⟨⟨Z567,(R u116 Z3087 116),Z567,Z567⟩,⟨(R u118 Z1128 118),Z3633,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1646,Z2337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2365,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z599,Z3145,Z599,Z599⟩,⟨(R Z1171 u24 24),Z3691,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z1734 u33 33)⟩,⟨⟨Z184,Z2474,Z184,Z184⟩,⟨Z719,Z3277,Z719,Z719⟩,⟨(R u25 Z1342 25),Z3832,(R u25 Z1342 25),(R u25 Z1342 25)⟩,(R Z1922 u97 97)⟩,⟨⟨Z294,(R u113 Z2726 113),Z294,Z294⟩,⟨Z807,Z3376,Z807,Z807⟩,(R u25 Z1459 25),(R u105 Z2106 105)⟩,⟨⟨Z472,Z2963,Z472,Z472⟩,⟨(R (R Z1012 u24 24) u52 52),Z3522,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1567,Z2255⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2382,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z633,(R u118 Z3192 118),Z633,Z633⟩,⟨Z1228,Z3730,Z1228,Z1228⟩,Z1785⟩,⟨⟨(R u1 Z213 1),(R u49 Z2531 49),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z746,Z3300,Z746,Z746⟩,⟨(R u89 Z1380 89),Z3861,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R Z1972 u104 104)⟩,⟨⟨Z319,Z2787,Z319,Z319⟩,⟨Z823,Z3422,Z823,Z823⟩,Z1497,(R u105 Z2148 105)⟩,⟨⟨Z504,Z3008,Z504,Z504⟩,⟨Z1046,Z3557,Z1046,Z1046⟩,Z1589,Z2273⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2410,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z669 u73 73),Z3228,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1249,Z3760,Z1249,Z1249⟩,Z1827⟩,⟨⟨Z255,(R u113 Z2616 113),Z255,Z255⟩,⟨Z769,Z3318,Z769,Z769⟩,⟨Z1409,Z3877,Z1409,Z1409⟩,(R Z2024 u104 104)⟩,⟨⟨Z343,Z2808,Z343,Z343⟩,⟨Z921,Z3452,Z921,Z921⟩,Z1519,(R u105 Z2197 105)⟩,⟨⟨Z544,(R Z3051 u121 121),Z544,Z544⟩,⟨(R Z1094 u81 81),Z3594,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1628 u24 24),(R u105 Z2309 105)⟩⟩,⟨⟨⟨Z161,Z2431,Z161,Z161⟩,⟨Z696,Z3261,Z696,Z696⟩,⟨(R u25 Z1296 25),Z3784,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1879⟩,⟨⟨Z275,(R u116 (R Z2680 u114 114) 116),Z275,Z275⟩,⟨Z785,Z3337,Z785,Z785⟩,⟨Z1435,Z3904,Z1435,Z1435⟩,(R u40 Z2042 40)⟩,⟨⟨Z384,Z2832,Z384,Z384⟩,⟨(R Z962 u17 17),Z3493,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1545,Z2232⟩,⟨⟨Z574,(R u116 Z3096 116),Z574,Z574⟩,⟨(R u118 Z1136 118),Z3641,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z1652,Z2341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2346,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z580,Z3108,Z580,Z580⟩,⟨Z1148,Z3653,Z1148,Z1148⟩,Z1657⟩,⟨⟨Z173,(R u40 Z2437 40),Z173,Z173⟩,⟨Z704,Z3266,Z704,Z704⟩,⟨(R u89 Z1316 89),Z3820,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1893 u33 33)⟩,⟨⟨Z283,(R u49 Z2700 49),Z283,Z283⟩,⟨Z790,Z3345,Z790,Z790⟩,⟨Z1440,Z3911,Z1440,Z1440⟩,(R u40 Z2047 40)⟩,⟨⟨Z393,(R u118 Z2868 118),Z393,Z393⟩,⟨Z980,Z3503,Z980,Z980⟩,Z1551,Z2237⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2370,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z612,Z3158,Z612,Z612⟩,⟨Z1183,Z3701,Z1183,Z1183⟩,Z1751⟩,⟨⟨Z189,Z2484,Z189,Z189⟩,⟨Z724,Z3282,Z724,Z724⟩,⟨(R u25 Z1354 25),Z3848,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R u40 Z1939 40)⟩,⟨⟨Z300,(R u118 Z2769 118),Z300,Z300⟩,⟨Z812,Z3393,Z812,Z812⟩,Z1471,(R u41 Z2120 41)⟩,⟨⟨(R Z481 u9 9),Z2984,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u116 Z1024 116),Z3530,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1572,Z2260⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2390,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z644 u9 9),(R u118 Z3202 118),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1235,Z3741,Z1235,Z1235⟩,Z1796⟩,⟨⟨(R u65 Z227 65),(R u49 Z2588 49),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z754,Z3306,Z754,Z754⟩,⟨Z1394,Z3866,Z1394,Z1394⟩,(R u40 Z1987 40)⟩,⟨⟨Z329,Z2793,Z329,Z329⟩,⟨Z895,Z3433,Z895,Z895⟩,Z1508,Z2169⟩,⟨⟨Z517,(R Z3020 u57 57),Z517,Z517⟩,⟨Z1058,Z3566,Z1058,Z1058⟩,Z1597,(R u41 Z2282 41)⟩⟩,⟨⟨⟨Z149,Z2415,Z149,Z149⟩,⟨Z678,Z3233,Z678,Z678⟩,⟨(R u25 Z1261 25),Z3765,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R u116 Z1847 116)⟩,⟨⟨Z261,(R u116 Z2662 116),Z261,Z261⟩,⟨Z774,Z3323,Z774,Z774⟩,⟨Z1414,Z3883,Z1414,Z1414⟩,(R u40 Z2031 40)⟩,⟨⟨Z348,Z2818,Z348,Z348⟩,⟨Z936,Z3460,Z936,Z936⟩,Z1534,(R u105 Z2208 105)⟩,⟨⟨Z556,(R Z3074 u52 52),Z556,Z556⟩,⟨(R Z1116 u24 24),Z3615,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1633,(R u105 Z2320 105)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2351,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z588,Z3115,Z588,Z588⟩,⟨Z1164,Z3665,Z1164,Z1164⟩,Z1724⟩,⟨⟨Z177,Z2462,Z177,Z177⟩,⟨Z711,Z3270,Z711,Z711⟩,⟨(R u89 Z1320 89),Z3825,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1899⟩,⟨⟨Z287,(R u118 (R u113 Z2713 113) 118),Z287,Z287⟩,⟨Z795,Z3355,Z795,Z795⟩,Z1445,(R u40 Z2055 40)⟩,⟨⟨(R Z402 u104 104),Z2946,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z988 u81 81),Z3509,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1556,Z2241⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2374,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z616,(R Z3179 u54 54),Z616,Z616⟩,⟨Z1192,Z3708,Z1192,Z1192⟩,(R (R Z1762 u97 97) u114 114)⟩,⟨⟨Z193,(R u49 Z2490 49),Z193,Z193⟩,⟨Z736,Z3292,Z736,Z736⟩,⟨Z1366,Z3854,Z1366,Z1366⟩,(R u118 Z1958 118)⟩,⟨⟨Z306,(R u118 Z2776 118),Z306,Z306⟩,⟨Z816,Z3399,Z816,Z816⟩,(R u89 Z1480 89),(R u41 Z2125 41)⟩,⟨⟨Z497,(R (R Z2996 u114 114) u121 121),Z497,Z497⟩,⟨(R u116 Z1033 116),Z3536,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1582,Z2264⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2398,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z653,Z3211,Z653,Z653⟩,⟨Z1239,Z3749,Z1239,Z1239⟩,Z1800⟩,⟨⟨(R u65 Z237 65),(R u116 (R u113 Z2602 113) 116),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z761,Z3310,Z761,Z761⟩,⟨Z1402,Z3870,Z1402,Z1402⟩,Z2016⟩,⟨⟨Z333,Z2797,Z333,Z333⟩,⟨Z901,Z3439,Z901,Z901⟩,Z1512,(R u41 Z2173 41)⟩,⟨⟨Z522,Z3031,Z522,Z522⟩,⟨Z1071,Z3575,Z1071,Z1071⟩,Z1601,(R u41 Z2289 41)⟩⟩,⟨⟨⟨Z153,Z2422,Z153,Z153⟩,⟨Z688,Z3246,Z688,Z688⟩,⟨(R u89 Z1277 89),Z3773,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R u116 Z1854 116)⟩,⟨⟨Z265,(R u116 Z2672 116),Z265,Z265⟩,⟨Z778,Z3327,Z778,Z778⟩,⟨Z1428,Z3893,Z1428,Z1428⟩,(R u40 Z2035 40)⟩,⟨⟨Z354,Z2822,Z354,Z354⟩,⟨Z944,Z3465,Z944,Z944⟩,Z1538,(R u105 Z2212 105)⟩,⟨⟨(R Z562 u73 73),(R Z3078 u52 52),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R (R Z1121 u24 24) u54 54),Z3619,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,Z1642,Z2331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2359,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z593,Z3133,Z593,Z593⟩,⟨Z1168,Z3679,Z1168,Z1168⟩,Z1731⟩,⟨⟨Z181,Z2468,Z181,Z181⟩,⟨Z716,Z3274,Z716,Z716⟩,⟨(R u89 Z1324 89),Z3829,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1911⟩,⟨⟨Z291,(R u113 Z2720 113),Z291,Z291⟩,⟨Z804,Z3368,Z804,Z804⟩,(R u25 Z1453 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z459,Z2960,Z459,Z459⟩,⟨Z997,Z3515,Z997,Z997⟩,Z1561,Z2245⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2379,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z621,(R Z3184 u54 54),Z621,Z621⟩,⟨Z1198,Z3724,Z1198,Z1198⟩,Z1773⟩,⟨⟨(R u1 Z200 1),(R u113 Z2511 113),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z740,Z3297,Z740,Z740⟩,⟨(R u89 Z1371 89),Z3858,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z1968⟩,⟨⟨Z315,(R u118 (R Z2783 u114 114) 118),Z315,Z315⟩,⟨Z820,Z3417,Z820,Z820⟩,(R u89 Z1490 89),(R u105 Z2145 105)⟩,⟨⟨Z501,Z3005,Z501,Z501⟩,⟨Z1042,Z3543,Z1042,Z1042⟩,Z1586,Z2268⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2402,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z665 u73 73),Z3223,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1244,Z3756,Z1244,Z1244⟩,(R Z1815 u97 97)⟩,⟨⟨Z247,(R u113 Z2612 113),Z247,Z247⟩,⟨Z765,Z3315,Z765,Z765⟩,⟨Z1406,Z3874,Z1406,Z1406⟩,Z2020⟩,⟨⟨Z340,Z2805,Z340,Z340⟩,⟨(R Z907 u17 17),Z3446,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1516,(R u41 Z2183 41)⟩,⟨⟨(R Z536 u9 9),Z3043,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1083,Z3589,Z1083,Z1083⟩,Z1605,(R u105 Z2303 105)⟩⟩,⟨⟨⟨Z158,Z2426,Z158,Z158⟩,⟨Z693,Z3258,Z693,Z693⟩,⟨(R u25 Z1290 25),Z3778,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R Z1866 u104 104)⟩,⟨⟨Z269,(R u116 (R Z2676 u114 114) 116),Z269,Z269⟩,⟨Z782,Z3331,Z782,Z782⟩,⟨Z1432,Z3901,Z1432,Z1432⟩,(R u40 Z2039 40)⟩,⟨⟨(R Z374 u24 24),Z2829,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z954,Z3488,Z954,Z954⟩,Z1542,Z2229⟩,⟨⟨Z568,Z3088,Z568,Z568⟩,⟨(R u118 Z1130 118),Z3635,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z1647,Z2338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2366,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z600,Z3147,Z600,Z600⟩,⟨(R Z1172 u24 24),Z3692,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1735 u33 33)⟩,⟨⟨Z185,Z2477,Z185,Z185⟩,⟨Z720,Z3278,Z720,Z720⟩,⟨(R u25 Z1343 25),Z3842,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R Z1923 u97 97)⟩,⟨⟨Z296,(R u118 Z2762 118),Z296,Z296⟩,⟨Z808,Z3378,Z808,Z808⟩,(R u25 Z1460 25),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z475,Z2964,Z475,Z475⟩,⟨(R (R Z1014 u24 24) u52 52),Z3524,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1568,Z2256⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2385,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z634,(R u118 Z3193 118),Z634,Z634⟩,⟨Z1229,Z3732,Z1229,Z1229⟩,(R Z1786 u33 33)⟩,⟨⟨Z218,(R u49 Z2532 49),Z218,Z218⟩,⟨Z747,Z3302,Z747,Z747⟩,⟨(R u89 Z1381 89),Z3862,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z1977⟩,⟨⟨Z320,Z2789,Z320,Z320⟩,⟨Z824,Z3424,Z824,Z824⟩,Z1500,(R u105 Z2149 105)⟩,⟨⟨(R Z506 u73 73),Z3009,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1050,Z3559,Z1050,Z1050⟩,Z1593,Z2274⟩⟩,⟨⟨⟨Z139,Z2411,Z139,Z139⟩,⟨(R Z670 u73 73),Z3229,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1250,Z3761,Z1250,Z1250⟩,(R u40 Z1831 40)⟩,⟨⟨Z256,(R u113 Z2617 113),Z256,Z256⟩,⟨Z770,Z3319,Z770,Z770⟩,⟨Z1410,Z3878,Z1410,Z1410⟩,(R Z2025 u104 104)⟩,⟨⟨Z344,Z2813,Z344,Z344⟩,⟨(R (R Z931 u81 81) u114 114),Z3454,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1520,(R u105 Z2198 105)⟩,⟨⟨Z545,Z3052,Z545,Z545⟩,⟨Z1095,Z3595,Z1095,Z1095⟩,Z1629,(R u105 Z2313 105)⟩⟩,⟨⟨⟨Z163,Z2432,Z163,Z163⟩,⟨Z697,Z3262,Z697,Z697⟩,⟨(R u25 Z1297 25),Z3787,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1880⟩,⟨⟨Z276,Z2681,Z276,Z276⟩,⟨Z786,Z3339,Z786,Z786⟩,⟨Z1436,Z3907,Z1436,Z1436⟩,(R u40 Z2043 40)⟩,⟨⟨Z385,Z2833,Z385,Z385⟩,⟨Z967,Z3495,Z967,Z967⟩,Z1546,Z2233⟩,⟨⟨Z576,(R u116 Z3098 116),Z576,Z576⟩,⟨(R u118 Z1139 118),Z3644,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z1653,Z2342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2347,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z581,Z3109,Z581,Z581⟩,⟨Z1160,Z3654,Z1160,Z1160⟩,Z1658⟩,⟨⟨Z174,(R u40 Z2440 40),Z174,Z174⟩,⟨Z705,Z3267,Z705,Z705⟩,⟨(R u89 Z1317 89),Z3821,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R Z1894 u33 33)⟩,⟨⟨Z284,(R Z2705 u54 54),Z284,Z284⟩,⟨Z791,Z3347,Z791,Z791⟩,⟨Z1442,Z3914,Z1442,Z1442⟩,(R u40 Z2048 40)⟩,⟨⟨Z396,(R u118 (R u116 Z2877 116) 118),Z396,Z396⟩,⟨(R Z984 u81 81),Z3505,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1552,Z2238⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2371,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z613,Z3164,Z613,Z613⟩,⟨Z1188,Z3703,Z1188,Z1188⟩,Z1753⟩,⟨⟨Z190,(R Z2485 u104 104),Z190,Z190⟩,⟨Z727,Z3283,Z727,Z727⟩,⟨(R u25 Z1355 25),Z3849,(R u25 Z1355 25),(R u25 Z1355 25)⟩,(R Z1949 u54 54)⟩,⟨⟨Z302,(R u118 Z2770 118),Z302,Z302⟩,⟨Z813,Z3394,Z813,Z813⟩,(R u89 Z1474 89),(R u41 Z2121 41)⟩,⟨⟨(R Z483 u9 9),Z2985,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u116 Z1025 116),Z3531,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1573,Z2261⟩⟩,⟨⟨⟨Z113,Z2391,Z113,Z113⟩,⟨Z646,Z3203,Z646,Z646⟩,⟨Z1236,Z3742,Z1236,Z1236⟩,Z1797⟩,⟨⟨(R u65 Z231 65),(R u49 Z2590 49),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z757,Z3307,Z757,Z757⟩,⟨Z1399,Z3867,Z1399,Z1399⟩,Z1994⟩,⟨⟨Z330,Z2794,Z330,Z330⟩,⟨Z896,Z3434,Z896,Z896⟩,Z1509,Z2170⟩,⟨⟨Z518,(R Z3023 u57 57),Z518,Z518⟩,⟨(R Z1067 u17 17),Z3568,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1598,(R u41 Z2283 41)⟩⟩,⟨⟨⟨Z150,Z2416,Z150,Z150⟩,⟨Z679,Z3234,Z679,Z679⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3767,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1848⟩,⟨⟨Z262,(R u116 Z2663 116),Z262,Z262⟩,⟨Z775,Z3324,Z775,Z775⟩,⟨Z1425,Z3884,Z1425,Z1425⟩,(R u40 Z2032 40)⟩,⟨⟨Z349,Z2819,Z349,Z349⟩,⟨Z941,Z3462,Z941,Z941⟩,Z1535,(R u105 Z2209 105)⟩,⟨⟨Z557,Z3075,Z557,Z557⟩,⟨(R (R Z1117 u24 24) u54 54),Z3616,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,Z1636,(R u105 Z2321 105)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2354,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z589,Z3120,Z589,Z589⟩,⟨Z1165,Z3668,Z1165,Z1165⟩,Z1725⟩,⟨⟨Z178,Z2464,Z178,Z178⟩,⟨Z713,Z3271,Z713,Z713⟩,⟨(R u89 Z1321 89),Z3826,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1900⟩,⟨⟨Z288,(R u118 (R u113 Z2714 113) 118),Z288,Z288⟩,⟨Z796,Z3361,Z796,Z796⟩,Z1446,(R u41 Z2085 41)⟩,⟨⟨(R Z403 u104 104),Z2957,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z989,Z3510,Z989,Z989⟩,Z1557,Z2242⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z617,(R Z3180 u54 54),Z617,Z617⟩,⟨Z1195,Z3716,Z1195,Z1195⟩,(R (R Z1763 u97 97) u114 114)⟩,⟨⟨Z194,(R u49 Z2491 49),Z194,Z194⟩,⟨Z737,Z3293,Z737,Z737⟩,⟨(R u89 Z1368 89),Z3855,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z1959⟩,⟨⟨Z308,(R u118 Z2780 118),Z308,Z308⟩,⟨Z817,Z3412,Z817,Z817⟩,(R u89 Z1484 89),(R u41 Z2127 41)⟩,⟨⟨Z498,(R (R Z2997 u114 114) u121 121),Z498,Z498⟩,⟨(R u116 Z1034 116),Z3538,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1583,Z2265⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2399,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z654,Z3219,Z654,Z654⟩,⟨Z1241,Z3752,Z1241,Z1241⟩,Z1801⟩,⟨⟨(R u65 Z238 65),(R u116 (R u113 Z2603 113) 116),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z762,Z3311,Z762,Z762⟩,⟨Z1403,Z3871,Z1403,Z1403⟩,Z2017⟩,⟨⟨Z334,Z2802,Z334,Z334⟩,⟨Z902,Z3441,Z902,Z902⟩,Z1513,(R u41 Z2174 41)⟩,⟨⟨Z529,Z3032,Z529,Z529⟩,⟨Z1072,Z3577,Z1072,Z1072⟩,Z1602,(R u41 Z2294 41)⟩⟩,⟨⟨⟨Z155,Z2423,Z155,Z155⟩,⟨Z689,Z3251,Z689,Z689⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3774,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1859⟩,⟨⟨Z266,(R u116 Z2673 116),Z266,Z266⟩,⟨Z779,Z3328,Z779,Z779⟩,⟨Z1429,Z3896,Z1429,Z1429⟩,(R u40 Z2036 40)⟩,⟨⟨(R u40 Z357 40),Z2823,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z945,Z3467,Z945,Z945⟩,Z1539,Z2221⟩,⟨⟨(R Z564 u73 73),Z3081,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u118 Z1125 118),Z3620,(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z1643,Z2332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2363,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z594,Z3134,Z594,Z594⟩,⟨(R Z1169 u24 24),Z3680,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1732⟩,⟨⟨Z182,Z2471,Z182,Z182⟩,⟨Z717,Z3275,Z717,Z717⟩,⟨Z1340,Z3830,Z1340,Z1340⟩,Z1912⟩,⟨⟨Z292,(R u113 Z2724 113),Z292,Z292⟩,⟨Z805,Z3372,Z805,Z805⟩,(R u25 Z1454 25),(R u105 Z2101 105)⟩,⟨⟨Z470,Z2961,Z470,Z470⟩,⟨(R Z1010 u24 24),Z3519,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1562,Z2247⟩⟩,⟨⟨⟨Z87,Z2380,Z87,Z87⟩,⟨Z622,(R u118 Z3186 118),Z622,Z622⟩,⟨Z1199,Z3725,Z1199,Z1199⟩,Z1774⟩,⟨⟨(R u1 Z206 1),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z742,Z3298,Z742,Z742⟩,⟨(R u89 Z1378 89),Z3859,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R u118 Z1969 118)⟩,⟨⟨Z317,(R u118 (R Z2785 u114 114) 118),Z317,Z317⟩,⟨Z821,Z3418,Z821,Z821⟩,(R u89 Z1491 89),(R u105 Z2146 105)⟩,⟨⟨Z502,Z3006,Z502,Z502⟩,⟨Z1044,Z3553,Z1044,Z1044⟩,Z1587,Z2269⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2403,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z666 u73 73),Z3225,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1246,Z3758,Z1246,Z1246⟩,(R Z1817 u97 97)⟩,⟨⟨Z249,(R u113 Z2613 113),Z249,Z249⟩,⟨Z767,Z3316,Z767,Z767⟩,⟨Z1407,Z3875,Z1407,Z1407⟩,Z2021⟩,⟨⟨Z341,Z2806,Z341,Z341⟩,⟨(R Z908 u17 17),Z3447,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1517,(R u41 Z2186 41)⟩,⟨⟨(R Z538 u9 9),Z3044,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1084,Z3591,Z1084,Z1084⟩,Z1606,(R u105 Z2307 105)⟩⟩,⟨⟨⟨Z159,Z2427,Z159,Z159⟩,⟨Z694,Z3259,Z694,Z694⟩,⟨(R u25 Z1291 25),Z3780,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1871⟩,⟨⟨Z270,(R u116 (R Z2677 u114 114) 116),Z270,Z270⟩,⟨Z783,Z3332,Z783,Z783⟩,⟨Z1433,Z3902,Z1433,Z1433⟩,(R u40 Z2040 40)⟩,⟨⟨Z380,Z2830,Z380,Z380⟩,⟨Z955,Z3489,Z955,Z955⟩,Z1543,Z2230⟩,⟨⟨Z569,Z3091,Z569,Z569⟩,⟨(R u118 Z1131 118),Z3637,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1649,Z2339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2367,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z601,(R Z3154 u121 121),Z601,Z601⟩,⟨(R Z1173 u24 24),Z3694,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z1736 u33 33)⟩,⟨⟨Z186,Z2480,Z186,Z186⟩,⟨Z721,Z3279,Z721,Z721⟩,⟨(R u25 Z1345 25),Z3843,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z1924⟩,⟨⟨Z297,(R u118 Z2763 118),Z297,Z297⟩,⟨Z809,Z3385,Z809,Z809⟩,(R u25 Z1464 25),Z2117⟩,⟨⟨Z478,Z2966,Z478,Z478⟩,⟨(R (R Z1015 u24 24) u52 52),Z3525,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1569,Z2257⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2386,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z639 u9 9),Z3194,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1230,Z3733,Z1230,Z1230⟩,(R Z1788 u33 33)⟩,⟨⟨(R u65 Z221 65),(R (R Z2548 u52 52) u54 54),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z748,Z3303,Z748,Z748⟩,⟨(R u89 Z1382 89),Z3863,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R u40 Z1983 40)⟩,⟨⟨Z322,Z2790,Z322,Z322⟩,⟨Z826,Z3427,Z826,Z826⟩,Z1502,(R u105 Z2150 105)⟩,⟨⟨(R Z509 u73 73),Z3016,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1051,Z3560,Z1051,Z1051⟩,Z1594,Z2276⟩⟩,⟨⟨⟨Z141,Z2412,Z141,Z141⟩,⟨Z671,Z3230,Z671,Z671⟩,⟨Z1253,Z3762,Z1253,Z1253⟩,(R u40 Z1836 40)⟩,⟨⟨Z257,(R u116 Z2659 116),Z257,Z257⟩,⟨Z771,Z3320,Z771,Z771⟩,⟨Z1411,Z3879,Z1411,Z1411⟩,(R Z2026 u104 104)⟩,⟨⟨Z345,Z2815,Z345,Z345⟩,⟨(R (R Z932 u81 81) u114 114),Z3455,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1528,(R u105 Z2199 105)⟩,⟨⟨Z546,Z3056,Z546,Z546⟩,⟨Z1101,Z3608,Z1101,Z1101⟩,(R Z1630 u24 24),(R u105 Z2314 105)⟩⟩,⟨⟨⟨Z164,Z2433,Z164,Z164⟩,⟨Z698,Z3263,Z698,Z698⟩,⟨(R u25 Z1298 25),Z3801,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1881⟩,⟨⟨Z277,(R u49 Z2692 49),Z277,Z277⟩,⟨Z787,Z3340,Z787,Z787⟩,⟨Z1437,Z3908,Z1437,Z1437⟩,(R u40 Z2044 40)⟩,⟨⟨Z387,Z2840,Z387,Z387⟩,⟨Z968,Z3496,Z968,Z968⟩,Z1548,Z2234⟩,⟨⟨Z577,Z3101,Z577,Z577⟩,⟨(R u118 Z1140 118),Z3647,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z1654,Z2343⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700251 ok700251)
