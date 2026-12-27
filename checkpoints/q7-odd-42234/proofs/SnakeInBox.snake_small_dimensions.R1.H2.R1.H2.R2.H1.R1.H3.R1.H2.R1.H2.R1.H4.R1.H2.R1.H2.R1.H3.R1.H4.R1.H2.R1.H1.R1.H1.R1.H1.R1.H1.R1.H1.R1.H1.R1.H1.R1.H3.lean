import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211529) (lf 286739) (lf 286739)) (node (lf 102266259734699) (lf 136354475212896) (lf 102266259734699) (lf 102266259734699)) (lf 1459212463857246274) (lf 15369789635)) (node (node (lf 954848893111279762) (lf 3408193) (lf 954848893111279762) (lf 954848893111279762)) (lf 1466419) (lf 14832738501) (lf 136904835899561)) (node (node (lf 14832378013) (lf 3482023) (lf 14832378013) (lf 14832378013)) (lf 34638710399003) (lf 14832803989) (lf 1080995317645164718)) (node (node (lf 55528357437477) (lf 131953475846196) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 139103053766869) (lf 141304224522429))) (node (node (node (lf 1417373) (lf 3227925) (lf 1417373) (lf 1417373)) (node (lf 15906218149) (lf 139654620758136) (lf 15906218149) (lf 15906218149)) (lf 1468229558850871362) (lf 1062977070778040484)) (node (node (lf 117658348609682) (lf 3342667) (lf 117658348609682) (lf 117658348609682)) (lf 33538661834773) (lf 14027448519) (lf 1941613)) (node (node (lf 86441664369572614550798358) (lf 3441021) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738222026797) (lf 2040023) (lf 132507191877809)) (node (node (lf 1026919682362613922) (lf 105565599039546) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 11806208975238779502624) (lf 53332690034719) (lf 141304358887615))) (node (node (node (lf 1812127763) (lf 3490077) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 1630345) (lf 9076870068535266394310)) (node (node (lf 1269787) (lf 3539287) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 132505178595533) (lf 139104396091621)) (node (node (lf 53330676293661) (lf 116558433779736) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187757) (lf 122610379350171) (lf 2023603)) (node (node (lf 26940786663461) (lf 126456722931776) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728433) (lf 122610245099727) (lf 141304358904001))) (node (node (node (lf 46732801122323) (lf 3227955) (lf 46732801122323) (lf 46732801122323)) (lf 11215908654132681343016) (lf 119860593524939) (lf 66528037642281)) (node (node (lf 981871590655615122) (lf 3506533) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 14698586323) (lf 69826572574823)) (node (node (lf 2886000675) (lf 123156577386536) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697964) (lf 53332555816989) (lf 8121024568)) (node (node (lf 8560081976655523119240) (lf 125358687682646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570650179) (lf 1585320401457250336) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (node (lf 7315234859) (lf 131956697071716) (lf 7315234859) (lf 7315234859)) (lf 15369543875) (lf 1035953273856082082)) (node (node (lf 1237015) (lf 3522881) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 1695823) (lf 16175145129)) (node (node (lf 8117414157133615939732) (lf 3391859) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455803985946) (lf 1540282755446358086) (lf 62129856946281)) (node (node (lf 95119098552483) (lf 1523770) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 139103322218701) (lf 140754468700348))) (node (node (node (lf 647199) (lf 3227927) (lf 647199) (lf 647199)) (lf 3288719403) (lf 14430101703) (lf 1892455)) (node (node (lf 18143619751945) (lf 3342673) (lf 18143619751945) (lf 18143619751945)) (lf 11363464596172608782356) (lf 14966972619) (lf 8389501029)) (node (node (lf 14966595743) (lf 3359103) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 2040021) (lf 9445818464107210014928)) (node (node (lf 56627600613411) (lf 123157785346106) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421873) (lf 69825498701903) (lf 1153061708850118846))) (node (node (node (lf 10403094675) (lf 3277089) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 1712265) (lf 9076870068535266164902)) (node (node (lf 50031738707987) (lf 3490139) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 16175079633) (lf 139104396091565)) (node (node (lf 106113677910169) (lf 125354526933016) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 122610245066907) (lf 135255098540210)) (node (node (lf 89464347826477860678565896) (lf 139650862661696) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7121298999747529801888) (lf 140202699612319) (lf 141304224751809))) (node (node (node (lf 46732801187861) (lf 3473717) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 5436448837) (lf 15638257893)) (node (node (lf 1946378261) (lf 3457383) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 14430134467) (lf 8523735143)) (node (node (lf 11476967587) (lf 136350717116456) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 53332555767885) (lf 141303956185273)) (node (node (lf 1400875) (lf 138552827412566) (lf 1400875) (lf 1400875)) (lf 14161584323) (lf 9445746397716005126304) (lf 3227907)))) (node (node (node (node (lf 17716936713) (lf 3326221) (lf 17716936713) (lf 17716936713)) (node (lf 11879686315) (lf 131956831289446) (lf 11879686315) (lf 11879686315)) (lf 15369609413) (lf 59930430971973)) (node (node (lf 1252047977422446610) (lf 3227973) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12148170915) (lf 7449747535) (lf 7315677227)) (node (node (lf 4228128799) (lf 3539315) (lf 4228128799) (lf 4228128799)) (lf 7010609527555859234970) (lf 14967038151) (lf 13577312605488510992464)) (node (node (lf 125905692565667) (lf 1785946) (lf 125905692565667) (lf 125905692565667)) (lf 1144019871287591070) (lf 9298167940976811344076) (lf 69826438225983))) (node (node (node (lf 1695903) (lf 3408153) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 127008023044291) (lf 13208364209916567371814)) (node (node (lf 10330428900450345582600) (lf 3473749) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101716973740197) (lf 16040845519) (lf 8389500973)) (node (node (lf 12819095703) (lf 3473791) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 1843353) (lf 9445818464106941382832)) (node (node (lf 96218610196643) (lf 136351925076026) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744825) (lf 69825364418639) (lf 141304359002361))) (node (node (node (lf 12013723795) (lf 3309863) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 6107537483) (lf 66527500755045)) (node (node (lf 120407194837147) (lf 3440993) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023605) (lf 6107603027) (lf 1135039063399366828)) (node (node (lf 123708011454617) (lf 139648178307096) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138605) (lf 999920078253867162) (lf 17114783975)) (node (node (lf 101716705222823) (lf 125358553464916) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933327044768) (lf 9371954918370892693662) (lf 141303956250849))) (node (node (node (lf 99516071190675) (lf 3391803) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 7315497029) (lf 132506789404841)) (node (node (lf 6241624093) (lf 3441003) (lf 6241624093) (lf 6241624093)) (lf 136902151184537) (lf 8043744303020015894674) (lf 69826438291503)) (node (node (lf 12013854883) (lf 102266661453876) (lf 12013854883) (lf 12013854883)) (lf 69823350956091) (lf 68725987057693) (lf 2072701)) (node (node (lf 32438747488291) (lf 126458467762266) (lf 32438747488291) (lf 32438747488291)) (lf 15235342531) (lf 6778806339) (lf 3350935)))) (node (node (node (node (lf 368669) (lf 3260687) (lf 368669) (lf 368669)) (node (lf 11879686309) (lf 136355548954736) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 13134568224772871192612)) (node (node (lf 118208171532435) (lf 3227975) (lf 118208171532435) (lf 118208171532435)) (lf 837768498751226002) (lf 6375989319) (lf 1630363545496207402)) (node (node (lf 6375596059) (lf 3219847) (lf 6375596059) (lf 6375596059)) (lf 846779546229620890) (lf 1761493) (lf 141303419363565)) (node (node (lf 125906229469349) (lf 1966192) (lf 125906229469349) (lf 125906229469349)) (lf 35738356228129) (lf 1826911) (lf 1720444884026638398))) (node (node (node (lf 1543675923) (lf 3162395) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 13356277897) (lf 127008828350631)) (node (node (lf 10805780629) (lf 3408215) (lf 10805780629) (lf 10805780629)) (lf 99517816152213) (lf 62128917192781) (lf 68727060930637)) (node (node (lf 1318945) (lf 98966247473176) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 1794139) (lf 679987)) (node (node (lf 95668787273890) (lf 117660629778496) (lf 95668787273890) (lf 95668787273890)) (lf 106115557171377) (lf 140202833862875) (lf 141304358969585))) (node (node (node (lf 7748434236364146507923) (lf 3309867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446959) (lf 120410416455883) (lf 66527500754985)) (node (node (lf 120407194820755) (lf 3375461) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 5839151171) (lf 1957999)) (node (node (lf 1008911880453062808) (lf 105564391079976) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 139101174472861) (lf 1810525) (lf 2039929)) (node (node (lf 128104984289445) (lf 138552693194836) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 53332555735073) (lf 9482770506747171700960))) (node (node (node (lf 99516339658901) (lf 3277117) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026328744) (lf 15906480331) (lf 136905372803301)) (node (node (lf 12684861595) (lf 3375473) (lf 12684861595) (lf 12684861595)) (lf 1116994424494424216) (lf 1531274456545771540) (lf 140203907735759)) (node (node (lf 29139809902627) (lf 119858847760436) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 123709890977997) (lf 1711436585126035516)) (node (node (lf 102816082665643) (lf 139652607492186) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 6913024035) (lf 3514795))))) (node (node (node (node (node (lf 548883) (lf 3227913) (lf 548883) (lf 548883)) (node (lf 102266259726498) (lf 138553498501216) (lf 102266259726498) (lf 102266259726498)) (lf 1459221259950268482) (lf 15369789603)) (node (node (lf 954862087250813074) (lf 3440961) (lf 954862087250813074) (lf 954862087250813074)) (lf 3959857203) (lf 15906480325) (lf 15638241449)) (node (node (lf 12684861589) (lf 3506545) (lf 12684861589) (lf 12684861589)) (lf 33539064487979) (lf 121510330671253) (lf 1144046262788145326)) (node (node (lf 55528894308389) (lf 136351522422836) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 121510733455517) (lf 139104127525053))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (node (lf 15906349229) (lf 139654889193596) (lf 15906349229) (lf 15906349229)) (lf 13893165251) (lf 1044961022799544484)) (node (node (lf 1253401) (lf 3178833) (lf 1253401) (lf 1253401)) (lf 29140480991253) (lf 14966989007) (lf 7584194661)) (node (node (lf 10805829787) (lf 3473789) (lf 10805829787) (lf 10805829787)) (lf 68723839311931) (lf 1761433) (lf 132507057856721)) (node (node (lf 1026919682631049378) (lf 116560715481146) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11806208975238511067168) (lf 53332690001999) (lf 141304358756543))) (node (node (node (lf 3422740499) (lf 3359007) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 1712325) (lf 9076870068535266394278)) (node (node (lf 32437673631771) (lf 3359067) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163571348) (lf 16174948559) (lf 132507057823949)) (node (node (lf 53330676293657) (lf 117657945423896) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187741) (lf 121510733439131) (lf 1859795)) (node (node (lf 89464347826477860678582308) (lf 131954281152576) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197728417) (lf 140202699612375) (lf 141304358772929))) (node (node (node (lf 29139004497941) (lf 3375413) (lf 29139004497941) (lf 29139004497941)) (lf 11216124835161333678124) (lf 5436448843) (lf 13282196226605860044900)) (node (node (lf 981886983952629915) (lf 3359079) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703129) (lf 14295916739) (lf 62129856897071)) (node (node (lf 3422871587) (lf 125355600674856) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697948) (lf 51133398294605) (lf 141303956299961)) (node (node (lf 8560118005452542083208) (lf 126458199326806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 1585320401323032608) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 3244301) (lf 1597603) (lf 1597603)) (node (lf 4094009381) (lf 136354743648356) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 1876069)) (node (node (lf 47830433718291) (lf 3547567) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 5436465227) (lf 16712016041)) (node (node (lf 1302559) (lf 3424627) (lf 1302559) (lf 1302559)) (lf 11584825526706189451290) (lf 1540282755446358038) (lf 62129856946257)) (node (node (lf 99517145063587) (lf 1572928) (lf 99517145063587) (lf 99517145063587)) (lf 864796144299262110) (lf 139103322218653) (lf 139104060407996))) (node (node (node (lf 647215) (lf 3277079) (lf 647215) (lf 647215)) (lf 3288719399) (lf 15503843527) (lf 61029942616135)) (node (node (lf 31338296188949) (lf 3375445) (lf 31338296188949) (lf 31338296188949)) (lf 11363446580124630417428) (lf 16040714443) (lf 7315693645)) (node (node (lf 10671579287) (lf 3383707) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 1745049) (lf 9445818464107210014896)) (node (node (lf 56628003282983) (lf 125356808634426) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421857) (lf 69825498701855) (lf 1153061708849987774))) (node (node (node (lf 12013707411) (lf 3309861) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 1044949476048404616) (lf 9076870067985174806694)) (node (node (lf 10404224882845128286226) (lf 3318163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 1080987069898670284) (lf 139104127590605)) (node (node (lf 123708011454623) (lf 126454038577176) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021045) (lf 122610245001371) (lf 17114800375)) (node (node (lf 97318121824421) (lf 117661971955796) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545776) (lf 140202699579599) (lf 141304224686305))) (node (node (node (lf 10182836931263069331474) (lf 3506485) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 132503030849705) (lf 6241787981) (lf 128108608659625)) (node (node (lf 2214830101) (lf 3309929) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 14430134419) (lf 8523735119)) (node (node (lf 12013838499) (lf 138549740404776) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 68725987057749) (lf 17249018041)) (node (node (lf 32438613270563) (lf 139652339056726) (lf 32438613270563) (lf 32438613270563)) (lf 15235326147) (lf 1859683) (lf 3260675)))) (node (node (node (node (lf 17717067785) (lf 3162383) (lf 17717067785) (lf 17717067785)) (node (lf 11611234469) (lf 136354877866086) (lf 11611234469) (lf 11611234469)) (lf 15369674949) (lf 13134568226422340206660)) (node (node (lf 87421443301523) (lf 3342661) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 5302214727) (lf 7449894987)) (node (node (lf 6375612447) (lf 3252619) (lf 6375612447) (lf 6375612447)) (lf 855787295844221098) (lf 14967038103) (lf 13577312605488510992432)) (node (node (lf 125906229436579) (lf 1835104) (lf 125906229436579) (lf 125906229436579)) (lf 1144019321196232862) (lf 8265136760400524181660) (lf 210015244632158))) (node (node (node (lf 1695919) (lf 3424537) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 127008023109831) (lf 13208364209366475784230)) (node (node (lf 10268893333) (lf 3490133) (lf 10268893333) (lf 10268893333)) (lf 101716973740181) (lf 8781650092566125297862) (lf 68727060930661)) (node (node (lf 14966579351) (lf 3506559) (lf 14966579351) (lf 14966579351)) (lf 68723839311925) (lf 16711950489) (lf 9445818463007429755056)) (node (node (lf 127004935774371) (lf 138550948364346) (lf 127004935774371) (lf 127004935774371)) (lf 106115691323553) (lf 69825364418591) (lf 141304359002353))) (node (node (node (lf 14161207443) (lf 3424553) (lf 14161207443) (lf 14161207443)) (lf 26941189365801) (lf 6107553867) (lf 57731273498665)) (node (node (lf 120407060603027) (lf 3490145) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 5704933443) (lf 1080994217999302828)) (node (node (lf 1008894837821505688) (lf 98967321215016) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557138589) (lf 999920078253801626) (lf 17114783959)) (node (node (lf 101716168335497) (lf 126458065109076) (lf 101716168335497) (lf 101716168335497)) (lf 9445602263833815416992) (lf 1843297) (lf 141303956250817))) (node (node (node (lf 99516339626131) (lf 3440955) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607917) (lf 14027432139) (lf 16712016103)) (node (node (lf 85837127663781805736280084) (lf 3457387) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 1744981) (lf 140203907735783)) (node (node (lf 15235113123) (lf 105565196386356) (lf 15235113123) (lf 15235113123)) (lf 69823350956079) (lf 68725718556749) (lf 208915598770268)) (node (node (lf 3959808043) (lf 131956025983066) (lf 3959808043) (lf 3959808043)) (lf 14161633475) (lf 6778806307) (lf 3416479)))) (node (node (node (node (lf 630813) (lf 3293455) (lf 630813) (lf 630813)) (node (lf 12685025453) (lf 138554572243056) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 13134568226422339960868)) (node (node (lf 86871620378770) (lf 3342663) (lf 86871620378770) (lf 86871620378770)) (lf 1482805) (lf 7449731143) (lf 13355938164704931299370)) (node (node (lf 4228112407) (lf 3375485) (lf 4228112407) (lf 4228112407)) (lf 855786745484361882) (lf 16711868629) (lf 132507192107217)) (node (node (lf 125906229502117) (lf 2031736) (lf 125906229502117) (lf 125906229502117)) (lf 35738222010401) (lf 53332690034775) (lf 1720444884026638398))) (node (node (node (lf 1812111379) (lf 3195163) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 1712327) (lf 135805726941351)) (node (node (lf 12416393365) (lf 3424599) (lf 12416393365) (lf 12416393365)) (lf 103916265447589) (lf 1513262256791076940) (lf 68727060930605)) (node (node (lf 53328528793625) (lf 1245208) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810909) (lf 12765570287955625001034) (lf 203416228479026)) (node (node (lf 126455515512999) (lf 119859653066816) (lf 126455515512999) (lf 126455515512999)) (lf 106115557171361) (lf 123710025195679) (lf 141304358969569))) (node (node (node (lf 1220629) (lf 3522861) (lf 1220629) (lf 1220629)) (lf 62125695672361) (lf 120410282221763) (lf 66528037642341)) (node (node (lf 120409073901723) (lf 3391845) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023593) (lf 5839151123) (lf 7584211047)) (node (node (lf 1335331) (lf 116559507521576) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 53332555817045) (lf 991336)) (node (node (lf 101716705222793) (lf 139652204838996) (lf 101716705222793) (lf 101716705222793)) (lf 5033746499) (lf 1585320401457348688) (lf 9482770506746634698944))) (node (node (node (lf 117110136316053) (lf 3277119) (lf 117110136316053) (lf 117110136316053)) (lf 1080969475564880044) (lf 14027432133) (lf 16175145189)) (node (node (lf 14832345243) (lf 3408241) (lf 14832345243) (lf 14832345243)) (lf 1116998273120665752) (lf 1531270608053633044) (lf 140203907735727)) (node (node (lf 55528088969251) (lf 123157382692916) (lf 55528088969251) (lf 55528088969251)) (lf 11732417495893935505438) (lf 139103322218715) (lf 1711436585126035516)) (node (node (lf 102815948431523) (lf 125359358771296) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 811075) (lf 3547567))))) (node (node (node (node (node (lf 141841429446674) (lf 3326217) (lf 141841429446674) (lf 141841429446674)) (node (lf 3288703019) (lf 139653010145376) (lf 3288703019) (lf 3288703019)) (lf 13758931139) (lf 15504007363)) (node (node (lf 954862087519248530) (lf 3473729) (lf 954862087519248530) (lf 954862087519248530)) (lf 3557187619) (lf 15906611405) (lf 16712081641)) (node (node (lf 14832345237) (lf 3539313) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051498) (lf 990909030104334484) (lf 1144045712428351662)) (node (node (lf 55528894341157) (lf 138550545711156) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117023) (lf 139103053766861) (lf 140754468831452))) (node (node (node (lf 1679533) (lf 3326229) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 14430036163) (lf 1062975421309026468)) (node (node (lf 18143619768341) (lf 3211601) (lf 18143619768341) (lf 18143619768341)) (lf 33538930286613) (lf 16040730831) (lf 8389533805)) (node (node (lf 10805829783) (lf 3506557) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 16711868569) (lf 141303419347153)) (node (node (lf 1026919682631073957) (lf 117660227125306) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 11806208974138999439392) (lf 69825498701911) (lf 140203773386943))) (node (node (node (lf 3422773267) (lf 3178785) (lf 3422773267) (lf 3422773267)) (lf 12819226795) (lf 1908933) (lf 8781695141208057757862)) (node (node (lf 50031738724379) (lf 3391835) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 132506252353743) (lf 132507057823917)) (node (node (lf 10625612834976808796184) (lf 119856968712216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 139101174472891) (lf 121510733373595) (lf 1859763)) (node (node (lf 89464347790445215167578120) (lf 136352327729216) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115288670369) (lf 122610245099679) (lf 141304224751857))) (node (node (node (lf 46731190542357) (lf 3391797) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783085) (lf 5167996997) (lf 132506789404901)) (node (node (lf 1286173) (lf 3408231) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 14295916691) (lf 69826572574799)) (node (node (lf 3422904355) (lf 126455112319016) (lf 3422904355) (lf 3422904355)) (lf 9298023808194401632412) (lf 68725718605909) (lf 16712130745)) (node (node (lf 8560118009301034123400) (lf 131955757547606) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 15101321425) (lf 3195139)))) (node (node (node (node (lf 13020446866) (lf 3260685) (lf 13020446866) (lf 13020446866)) (node (lf 7315365933) (lf 138553766936676) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 57731139264581)) (node (node (lf 47830836387863) (lf 3178821) (lf 47830836387863) (lf 47830836387863)) (lf 11289668610479358230546) (lf 5436465223) (lf 7449976907)) (node (node (lf 2214846491) (lf 3473779) (lf 2214846491) (lf 2214846491)) (lf 105016045559963) (lf 1540278906820018198) (lf 62129856913489)) (node (node (lf 125905424130211) (lf 1736788) (lf 125905424130211) (lf 125905424130211)) (lf 1144019871287689390) (lf 139103053717709) (lf 1153060608667254972))) (node (node (node (lf 148439304618014) (lf 3326231) (lf 148439304618014) (lf 148439304618014)) (lf 4228259887) (lf 15503909063) (lf 61029808365639)) (node (node (lf 10330320810210796666888) (lf 3391829) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363464594523139899412) (lf 14966972615) (lf 7315693613)) (node (node (lf 12819095707) (lf 3408255) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 16711852185) (lf 8892402629997261095088)) (node (node (lf 1324083581899038754) (lf 126456320278586) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 141300197744829) (lf 69825364451415) (lf 1153061708313116862))) (node (node (node (lf 14161191059) (lf 3162407) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 1663051) (lf 1908841)) (node (node (lf 10404368998033204142098) (lf 3375457) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542185) (lf 1728595) (lf 139104127590573)) (node (node (lf 106113677893785) (lf 131951596797976) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 120410684874907) (lf 16712130791)) (node (node (lf 101716168335525) (lf 119860995244116) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545760) (lf 140202699579551) (lf 141304224686273))) (node (node (node (lf 10182981046451145187346) (lf 3522869) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132504104607919) (lf 7315529805) (lf 136905372803303)) (node (node (lf 4093911069) (lf 3359083) (lf 4093911069) (lf 4093911069)) (lf 106115288604825) (lf 14698569923) (lf 8523735087)) (node (node (lf 15235063971) (lf 139649252048936) (lf 15235063971) (lf 15235063971)) (lf 35738356244527) (lf 53332555767837) (lf 16712016057)) (node (node (lf 3020251171) (lf 123159932829786) (lf 3020251171) (lf 3020251171)) (lf 13624729795) (lf 6913040483) (lf 3293443)))) (node (node (node (node (lf 11342651529) (lf 3211535) (lf 11342651529) (lf 11342651529)) (node (lf 12684992683) (lf 138553901154406) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 13134568226422340206628)) (node (node (lf 118207768879251) (lf 3162439) (lf 118207768879251) (lf 118207768879251)) (lf 12550824099) (lf 6375989323) (lf 7449894955)) (node (node (lf 2080595991) (lf 3449251) (lf 2080595991) (lf 2080595991)) (lf 855787295844221082) (lf 16577650839) (lf 13577312605488510795824)) (node (node (lf 99517413531813) (lf 1867876) (lf 99517413531813) (lf 99517413531813)) (lf 1581121) (lf 9298167940976811344028) (lf 210015244632126))) (node (node (node (lf 13825851550) (lf 3490073) (lf 13825851550) (lf 13825851550)) (lf 4228243495) (lf 1035945575865442498) (lf 131407277777095)) (node (node (lf 10805780631) (lf 3539285) (lf 10805780631) (lf 10805780631)) (lf 103915996995749) (lf 1712209) (lf 62129722662989)) (node (node (lf 14966841503) (lf 3539327) (lf 14966841503) (lf 14966841503)) (lf 68723839311917) (lf 2039961) (lf 811091)) (node (node (lf 127005338443943) (lf 139650460008506) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744817) (lf 123710025195735) (lf 141304359002337))) (node (node (node (lf 12013756563) (lf 3195179) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 6107521091) (lf 66528037642343)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 5704933395) (lf 1135039063399170220)) (node (node (lf 1008911880453079196) (lf 1376296) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139101174472885) (lf 990912328639266970) (lf 16577781975)) (node (node (lf 101716705222821) (lf 131955623329876) (lf 101716705222821) (lf 101716705222821)) (lf 4765294659) (lf 53332690051153) (lf 141303956119745))) (node (node (node (lf 117108525670547) (lf 3506491) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607913) (lf 13758980293) (lf 136904835915945)) (node (node (lf 10805813403) (lf 3539307) (lf 10805813403) (lf 10805813403)) (lf 864792845361676440) (lf 51132995510293) (lf 132507192058063)) (node (node (lf 8338730055520019054755) (lf 116560312827956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956063) (lf 68725718556701) (lf 208915598770236)) (node (node (lf 3959775267) (lf 136354072559706) (lf 3959775267) (lf 3959775267)) (lf 15235375299) (lf 843875) (lf 3449251)))) (node (node (node (node (lf 630829) (lf 3326223) (lf 630829) (lf 630829)) (node (lf 15906250925) (lf 139654083887216) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 130307497435301)) (node (node (lf 117657945956498) (lf 3162443) (lf 117657945956498) (lf 117657945956498)) (lf 31339638579221) (lf 7449862223) (lf 1630362445313294378)) (node (node (lf 6375596055) (lf 3391869) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 1843415) (lf 132507192107185)) (node (node (lf 810742502202319010) (lf 2064508) (lf 810742502202319010) (lf 810742502202319010)) (lf 11806208975238779568176) (lf 53332690034767) (lf 1720444884026638398))) (node (node (node (lf 3422724115) (lf 3244315) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 14027382921) (lf 131407143297191)) (node (node (lf 12416458905) (lf 3473751) (lf 12416458905) (lf 12416458905)) (lf 103916265447573) (lf 1513271052884099148) (lf 68726792429645)) (node (node (lf 53330676293663) (lf 102264782405656) (lf 53330676293663) (lf 53330676293663)) (lf 95507501207548606221221916) (lf 12765570287955625000986) (lf 2023651)) (node (node (lf 126455515504802) (lf 123158187999296) (lf 126455515504802) (lf 126455515504802)) (lf 141300197728441) (lf 140202833862863) (lf 141304358969537))) (node (node (node (lf 29138736029715) (lf 3211569) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446957) (lf 120410416439491) (lf 62129454227497)) (node (node (lf 120409073868947) (lf 3424613) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023577) (lf 6107586627) (lf 8523751535)) (node (node (lf 2617548835) (lf 117659019165736) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 53332555817037) (lf 8121024568)) (node (node (lf 6789194545579406164104) (lf 119861129461846) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 1585320401457348640) (lf 9482770504547611443392))) (node (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (lf 1080969475564880040) (lf 14832771277) (lf 132506789388457)) (node (node (lf 10805813397) (lf 3441009) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 12544200348022960848916) (lf 140203773452495)) (node (node (lf 55528894275619) (lf 125356405981236) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 123709890977949) (lf 141304224653533)) (node (node (lf 102816082649251) (lf 126458870415456) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 811043) (lf 3383707))))) (node (node (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 126459138850916) (lf 3020251173) (lf 3020251173)) (lf 14295802051) (lf 15504007331)) (node (node (lf 954862087519273109) (lf 3506497) (lf 954862087519273109) (lf 954862087519273109)) (lf 3557187603) (lf 8707854109071898132676) (lf 136905372803241)) (node (node (lf 14832607389) (lf 3359091) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051482) (lf 1761367) (lf 1974385)) (node (node (lf 10773132750418941878306) (lf 139650057355316) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 140200551866543) (lf 139103053766813) (lf 140754468831420))) (node (node (node (lf 13691617436) (lf 3162391) (lf 13691617436) (lf 13691617436)) (lf 1433647) (lf 15503777987) (lf 1062977070777794724)) (node (node (lf 31338296188951) (lf 3244369) (lf 31338296188951) (lf 31338296188951)) (lf 11363464596172608782372) (lf 13893198023) (lf 7584194605)) (node (node (lf 12819112095) (lf 3539325) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 1843413) (lf 141303419347121)) (node (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (lf 106115691421881) (lf 53332690001951) (lf 1153061708850118878))) (node (node (node (lf 10134659219) (lf 3211553) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 1613961) (lf 9076843046387410583718)) (node (node (lf 50031738740763) (lf 3440987) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 16174948557) (lf 139104396091597)) (node (node (lf 10625756967207516225564) (lf 123155503644696) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 103916399665325) (lf 122610245066955) (lf 1728691)) (node (node (lf 89464347826477860678582280) (lf 138551351017536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197630113) (lf 140202699612367) (lf 141304224751841))) (node (node (node (lf 46732801155093) (lf 3424565) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849709) (lf 7315497035) (lf 136904835916005)) (node (node (lf 2214830107) (lf 3424615) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 14698602707) (lf 69826572574767)) (node (node (lf 11208532131) (lf 131952670539816) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 51133398294557) (lf 17249018089)) (node (node (lf 8560118009301034107016) (lf 136353804124246) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 15101305041) (lf 3219847)))) (node (node (node (node (lf 1122313) (lf 3293453) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 139653278580836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14295867589) (lf 59930162520133)) (node (node (lf 1252017190694215698) (lf 3195205) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12550840499) (lf 6376005711) (lf 7315677259)) (node (node (lf 2214846487) (lf 3506547) (lf 2214846487) (lf 2214846487)) (lf 105015911276699) (lf 1540282755446259734) (lf 62129722499121)) (node (node (lf 99517413499043) (lf 1753174) (lf 99517413499043) (lf 99517413499043)) (lf 1144019871287689374) (lf 139103053717661) (lf 2089087))) (node (node (node (lf 1433759) (lf 3375385) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 127007486173379) (lf 13208364209916567371846)) (node (node (lf 10330428900450345598996) (lf 3424597) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608667668) (lf 16040714439) (lf 8389501005)) (node (node (lf 14966579355) (lf 3441023) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 2040033) (lf 9445818464107209818288)) (node (node (lf 1324114368627269666) (lf 131953878499386) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691389105) (lf 69825364451359) (lf 1148553160883421374))) (node (node (node (lf 10403111059) (lf 3227943) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 5167996995) (lf 62129454243941)) (node (node (lf 87421711769747) (lf 3408225) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542169) (lf 5839167571) (lf 1135039063399366860)) (node (node (lf 123708011454621) (lf 138548666662936) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021021) (lf 999920078253867210) (lf 16712130775)) (node (node (lf 92919941079177) (lf 123159530176596) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595480224) (lf 8265145767599913156766) (lf 141304224555201))) (node (node (node (lf 86321931657363) (lf 3359035) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 6241755205) (lf 16175145191)) (node (node (lf 4093878293) (lf 3391851) (lf 4093878293) (lf 4093878293)) (lf 136902151184553) (lf 14698569875) (lf 69826438291535)) (node (node (lf 11476983971) (lf 1474612) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 68725987057741) (lf 1153058410315186360)) (node (node (lf 3959791659) (lf 125358956118106) (lf 3959791659) (lf 3959791659)) (lf 14161600707) (lf 827491) (lf 3326211)))) (node (node (node (node (lf 11275534473) (lf 3244303) (lf 11275534473) (lf 11275534473)) (node (lf 15906218155) (lf 139653412798566) (lf 15906218155) (lf 15906218155)) (lf 1026937276964839618) (lf 13134550210374361710628)) (node (node (lf 118208171548823) (lf 3211591) (lf 118208171548823) (lf 118208171548823)) (lf 12550824083) (lf 7449731147) (lf 1630363545496207434)) (node (node (lf 4228112411) (lf 3187075) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 9076798001593970114710) (lf 13577312605488242360368)) (node (node (lf 125905692598437) (lf 1884262) (lf 125905692598437) (lf 125905692598437)) (lf 35738356260921) (lf 9298167940976408625308) (lf 210015244501054))) (node (node (node (lf 1204243) (lf 3522841) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 1630405) (lf 131407143526599)) (node (node (lf 12416393367) (lf 3359063) (lf 12416393367) (lf 12416393367)) (lf 103915996995733) (lf 62128917192783) (lf 62129722662957)) (node (node (lf 8191210140627843104918) (lf 92369177608216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311901) (lf 1117015867253227672) (lf 811059)) (node (node (lf 127005338427555) (lf 116561118134336) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744801) (lf 123710025195727) (lf 141304359002305))) (node (node (node (lf 14161240211) (lf 3244331) (lf 14161240211) (lf 14161240211)) (lf 62125695688745) (lf 12175256455500821782594) (lf 62129454243881)) (node (node (lf 102815008776339) (lf 3539297) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 6107619411) (lf 1135037413527748780)) (node (node (lf 1008911880453079192) (lf 102265856147496) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139101174472877) (lf 999919527894007962) (lf 1144050661371723990)) (node (node (lf 97318121808009) (lf 136353669906516) (lf 97318121808009) (lf 97318121808009)) (lf 5033730115) (lf 53332689952801) (lf 141303419248833))) (node (node (node (lf 117110136283283) (lf 3522875) (lf 117110136283283) (lf 117110136283283)) (lf 864788446912544936) (lf 14832738507) (lf 15638257833)) (node (node (lf 10537361557) (lf 3285391) (lf 10537361557) (lf 10537361557)) (lf 1116998273120764056) (lf 1531274456545771588) (lf 132507192058031)) (node (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 123709890978005) (lf 208915598639164)) (node (node (lf 10994520702001000833058) (lf 138553095848026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8338874188302428700867) (lf 6913024067) (lf 3482023)))) (node (node (node (node (lf 147339658756124) (lf 3178773) (lf 147339658756124) (lf 147339658756124)) (node (lf 12684992677) (lf 138555109113976) (lf 12684992677) (lf 12684992677)) (lf 1468220762757849154) (lf 1062977070778040516)) (node (node (lf 117658348617879) (lf 3195211) (lf 117658348617879) (lf 117658348617879)) (lf 33538661834789) (lf 14027448523) (lf 1630363544824922154)) (node (node (lf 6375858207) (lf 3416479) (lf 6375858207) (lf 6375858207)) (lf 35738222026805) (lf 16711950551) (lf 141303419363537)) (node (node (lf 1026915284316102818) (lf 2080894) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 11806208975238779568160) (lf 69825498701915) (lf 141304358953183))) (node (node (node (lf 5570207763) (lf 3277083) (lf 5570207763) (lf 5570207763)) (lf 12819243183) (lf 1908935) (lf 135805189808295)) (node (node (lf 6789122479188201341064) (lf 3490135) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 14027448525) (lf 68726792429613)) (node (node (lf 53328528777241) (lf 105563317338136) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187765) (lf 122610379350219) (lf 2023635)) (node (node (lf 1384489) (lf 125357211287616) (lf 1384489) (lf 1384489)) (lf 106115557105825) (lf 140202833862815) (lf 141304358904033))) (node (node (node (lf 46731190509587) (lf 3309873) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446953) (lf 113263389532354) (lf 66527500738601)) (node (node (lf 837756402579759250) (lf 3457381) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 14430150867) (lf 7584210991)) (node (node (lf 2885984291) (lf 119858042454056) (lf 2885984291) (lf 2885984291)) (lf 7084401006900703232156) (lf 68725987057755) (lf 991288)) (node (node (lf 8560118009301034123428) (lf 123159664394326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 12986944728738600452128) (lf 9482761497348356702400))) (node (node (node (lf 810733705035423890) (lf 3375425) (lf 810733705035423890) (lf 810733705035423890)) (lf 1080969475564863656) (lf 15906513101) (lf 16712016101)) (node (node (lf 12684894365) (lf 3457393) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 14832804037) (lf 140203773452463)) (node (node (lf 29140078370853) (lf 126455917625396) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 121510733455565) (lf 141304224653501)) (node (node (lf 95669055742114) (lf 131956428636256) (lf 95669055742114) (lf 95669055742114)) (lf 55531042086981) (lf 15504023779) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ce4598ab105512fde1b8879497eb1d4c3d34bf38d462fba5f8c007001613c25f7c5ef0c29205e40b802c97db199430f4af395e617725f5c5e311a7235446948ed91da1a625f4c1ff062d2f9e21383f69733002406e8b9897cb07fc1894be386521dda5f0ca9512352f7e49488f9925623e25eec28f06292f6e14a81fe97b32ca43bb4bd78ee62f56594879297a719843ae47fd92521ff45e8c91b179f1a943b94bcd8bba2f2e3bb8bc9923a233a5e3c6db0bea18ba5e2c0c10a792f0e1b587a897830dac38986d90f512efe03b82c6977b2ec43a44bbb83062a4a44cc89900592ee603382aa976f24bc473c91511cd2ed633f876e976702ec05b8058920f1ff4483873a9763001c0048608915b22e448f89088fe71fcc45643f187e20fac2254baf85ba1d7a5d6c31d0eed29965328b9e9757050c2ee4ba984be1c4a5d3c4cf09ed2e9627780de974717bc3518b178dba2c5c30a4ba185d21dba5cfc4cf09f12e762bd8788973719342254b9988be155a561c37115852a9e3a98aa691131ecc3c247fb8ff622225cbc6dd172b16943c94b93899e15ac27c8b9195fe1de20e0c1c10e251fd63fa88dc971f19443ad4b8d8c9a1d6a5c5c6e90c612e2632f875a970f13643f04b858d521de25c1c56b0ee52e062f786ab07fe184a5bfc66d0f8a1dba5bec6a90ee92dee20c844a94c717bc351865b0c251f9648c87e48fcf1f9c1fe8a6294b3296401644678d3e1a64233845696f31a243994b7780c60aa256ac06715a9201e403801e96eb133c5b9c06709f12ade16b875e8fc72adc30947e18fc61f825b8c6a90ee52dbe199877696db019c1544b6b83de07d429e853b018a032422a845114a12da61b88798913b245c44e436387ce11d420b436186c600841b04b6789c21542564c7cd16ca2aec3638ac896cb1e243c3858f15d12d8e028809a95770d6455d447b88fe11ec30f4b618dee2d7e0db864296bb1e9c3d5838515112cc62198b3096b71214013858b0dad2d663208b578c8e1bdc0dc4b558a4214bc4ef4b538902105a5a8c6f70e612d3e4f0864f13c52d265a286cb0d9a2d225a6c5ff0c452d2e5a286c90d8e2d2652f8027168f0d643c44b458f0a1e1c1ab8a5f8b0e297a5a1c4ab093e1cc25a0c6f909861cc259fc35505852cf6215864095031bdc5404b3b8cde190a59cc27507952cde168875e8fe71fcc46785dc966b062c0d881e2966710ac598c6f50c812cbe350861e965b087c0134b2b85d61dba594caa912352c9e3508714964b2be4591caa10a1122ee48a88ba94cb299428448b7925622da43dca9511b10dee016837b103223dc43d4b1d86ba0d6c58e4b218d4a1dd258fc827122e2112575c48f15d52b661708ad8957f0b8455f4b1d8d8e009a58dc42d0a2d2c66147833f05812076170827507911fc601687f110392c5e5838792962b1b743c94b1381ba155a588c8ad123e233a587c0dd06352c36361802696170d543c44b098dde1e4a429c91510a52c1e55488d8960b104c30f4b038d8e1cca574c6c715d12c063fa886695ff1fd44574afd8dc217b43174afb8bda1b84327863095f316943cb4af78dfa1e9a57ac42d0c812bce55488cc95e3092401a47f991661ddc3fc892494c329844944aef90ca2202576c5e115d712443c94865923e219246dc91f11b52ba63648026906b235441a4839922e20e2573c6eb0f292b9601680cd102a20ee48c883a95c71acc3278a9295b72b6c4314ae18b4a2b7e374879295bb142424d879295b71ff4494879695b309d41e84ad786960c5256ac4cf09f52b4e191877695a31b340134acf8cea2b36177876e95971bcc3d44ac98b1a1e1248ec91f12392b1e172876e958b0e045244ac38b3e1e5a560c5c50a2d2afe13a83d2957b1a2c3b7486d8ff621b255dc357004d2ae63fc88b2956f13ec46fc8df120222c255ac2ab156722cc558c8d510d52abe48f88ac955b1fdc4344aab85c206640ef4aa9925624a2553c5c30a2d213e489884e954b0c14437c7fd10dd2a8e3db8784893b1074284849d0c5d2a8645d8a9f922a24ba54ec2e515371f4c3b74a99885a191a44cc8171226226254bc28306520a9a54ac92b11c52a4e2f6861495230d440134a7388ee29ca547c22903ed2a361eb846508ae100c44e891711192a2e311862109061b140134a89895e29e2543c6ff095e00d2542c5ef0d461a62541c1b30cea191a540c6f5006929fe3a6874894fb17bc354869694f717bc3548a450d2e23b648d892b11d929e6126803494ef1d2c3dc87a694eb1b6c4fe4a7388f21e12538c1f9062d29be301874894db1be43d987a694d7251c033897a91d324044744a3f947e0012534c05b09f1299e06e85508fef1fdc46f4a6594c222da531c7e5000929863fe88aa949f00140c28a4e94bf16140134a5d852a296e14b800c94b3205452bc01f0fce202252ac6db0c61294e3f180610fc31f840024a51800a293e00f87e1122e201a526c65b0c29292e409891711452926147833f0629291e3598a4586661dd2521c423148311741fb4a3f805a1f9448c8814947b20540164a3b8ee61fd63fa89209473062c1624a37932e28d632a875a946706643114a3192fe19544c04a2f85a2262a516c98b14570b6c4aa4a2985960b04513c98b05a225ba512ca251416284c3278a18944b2894503865514112896328865b1421) (ReplayFast.packedGroup 6 0x17e42104ce986ee307a66dc88b12592c7e53983f7090612043c248c789a20a0c2ad8ceb1172233c284850b0bb61774246810f19b60b341698b1f0a7a231c4578ce910312c7e08780c50192051458f808e99b712340c184d119de17c42f98ce9115622d4430886d0a7a14ec60e80c50192118c66d4ce98be617c42f68b9f00c233a2677c18309a20a0c40c881b0e76231c55c886d0a7a14ec5cf88f7183a03142318067064a33b60a287ef109133ae26882830bde222a249c49319d31084673c005113533961418aaf10ca222c1558c1d0be217cc0348061064a1f844038ce38ad20ffc27b4ce18bea222a66fc9790b3625da66eccc91335335e4a38cd71289336e1928a5099b321140a24cd789a2156c2ed85dd15d62034424814501ce03ac29e84f9115e231a66ac5ef120d2b6e1b88adb11ed334e41d8a3c99a31a4c29d4ccf89ae142a666cccd05b60b444a94ccd92b20b544b94ccb92aa0b544b74cc992aa25bc663c2d50ebd23de18f88f69987330c66289ed0b5a277a662c59f0b4a2772661ca0513d6166c4fc4cc18b96173401a4cbf897212dc52c4cbd888611143964cbb80fa0d4c1614cb992aa0b7c49d4cb78d52265265ac12902a532ce123824b02e932c63378640995f04cc04f4cad895a10d25c5c5f5171532ae4c48ca998921e5a653cb151331329636d8696994704bc06f4ca18bde184a64fc6a50d52282264ec02f0ba130a61488748981b04cc0504afd8c0a1902541c65d0cc2282a495c2910e9205b4160491f85860b24148819e9233255416c893a922f2654486896e922b0a4c27287489217001c149890a92272f8c3b986b312f92446321843f0c95243e5808774919705a4465490d83062a5a485c07712130b14161821f033d23de14182cd03060a9a46ac14305b20e92465c213033923260c08a92918b194c61448c389d2303245fc64f15f921f63a68a82803f21f400f400590fa0012416c87d1059201643e8804904b21f4412402d919600b23f6c8cb0fd9203647b880c8fdf23dc3f747eb91ee1faa146c91305191fa648987e89053244c414482192262082401c9131005227e48c889e90ab246442a484d922e2132413c917104d206648a88189117247c4844877923e2312438c91f10e10486495812090c324ac461420f9116083a42dc88b10ed20de445883681e72354079484391aa2322420c8d5117d1cee488873a9037243c39d481992161cea408c90d0e750a36430828c841f216c107412190860482079c84101e500b640d802c901b2064016401f9022007a405c80b003d1fbe406801e800b1fbc00247ed8fda00123f5c7eb00091fa63f4800497c3193c5f04c258bda30925dec05517792e662778b9896971f345a54acd8d022b3256bc28f15ad2eee3298bba96c3181c5b04acf8e9a2b3a541c607150531be1098c6e98e31f246384a8f85ca2c62102c205151d309e23a8c269937062c0ca81fe9933050c167839e992f041c2cb8c95804a0da2649cbdf0f2932460a683d2991f12c4251873092031cac252873291e724044794b318eaa2cc257ac75515e9219e48a8866991b1d543a448ef923e23ba40ac7510f5120263a587a886730cec375802d102a246440483390d621abc00f4c8b8822189a644c12f0629321e26b89ca9027204c0164c85842e07fa19dc57106761dda19cc7750ee60cec19c856f003d018e031833b0551203e00f88cb101d320e39a861281af035c0064c818abe273263fc72b08fe1cc263ec12907a131ee48e88b88fcb1f940024c798c3e10442cb4c778dd2276a448c913112131d601781fe98e72294447c919111d31c61a2878698df05a40d14c6d802a02fa635c21303fd31a60b8816f06252f963a2860317c9319e36c84190c8131962af87728623001c14b804f03fe0c42631cb1513a9292e25e8a4b00593186351871298bf170c3d74c5d89ce1d2262dc12301ea054a62cc6810edd23e63598c5091c723e44714c5789ae273262ac7d718a713243984c518e261dd4627c91d11f52c36208861e8da31b1458646cf8d9e00943684bbd80ae2ef244ac9171129313632e8ba898971e54624c3711315311e01180210da5311627085810f122d9c621c54f044603e45398026871f10ac323438d871e00bc1c640ed924223442b8877701da1772620c5b30f2d30fe2c7858d004d162e2c4858b004d30f62d185e1091a142261dc023004a0d7a61cc2c50582040c0404c378d0e2e82484c9090e7530d637d83870f5130ce13586fb0e6130c633c8626985f0a0c4c44c29830630a45dd4c2d8262145a615c0090016301a1f9c5510aa60fcc22f4813922e204a614caad054d309e1f3845e984b18bc43d86129847040c57448ad8e7622b42844c218f5e1e9c1c087de983f00b4047881911ee20aa60ec283054d306e0528b9e94771ec43a587a691bb184c51d88dc9833193c3094c178ee62bfc27b48af922a22ba60ac91511b9304e45f88d512661e4a419c91510652f863598afd17c21dca608c0770585303e02a80de981b1d5400484310136145a605c2ed079130263d986f30ea21e9a45ec5090c5e23a445e4c0785321d22442c8ff11092a7e39d8793153e242a602c59f1629300e5db8792980306cc3214bff8cce190a5fec91b125324ac4948bfb8dba1e5247fc90111fd2fe6334861e956317fc0cc866b0c45)) (q (ReplayFast.packedGroup 6 0x20fc41c8845028a24cc46987ef0ad217726acc53912aa1e4c497892d10e2352c4338d3b050630543c487870ab2161c6a68d530556019c30dc61b1aaa2d246abc5351291355632e8b4b1a9f14d44a6461b80ce1a8449988d3125e30546a7861b07fe33b42ee4d53830635465a489949a9f24c447f86a115d22d2450482578e261c4412b8cbe9a9b1a842c38a5f15d21b344e189bf0bde060c32e86149a97219c69d828306e20c7c60e82a9060e05e403080cd1a9320f46a2cd450fd1351e33c876e9a8b134c2fd88189a87019c64c8aef05513506267850a9a7f0c7c09e839e9a7b133c40c4d3b85060c9c69bc0690551334e49a87fb125a21c4497886705060dc418f8307060a0aa41ce803b019a08a46694ab5841e344c55a899c9a6b04a41e74ccd855203a41834c45882614125d1c5ff0cca188255ac2fd156a25b44ed8a2109c2160416a87890f0a310c1118d2b141e2d2469a835e956b2e8c55a89d695b71ad425c8710956b256c16a8adb0b4a2ad44e54ba389c216046668c4505aa0b344e28c4316922d2c2cc8a0b1432060c5418ba2988b33342c087851a6e34ec2cc8c449a77333417e8d3b1a7a34ac5a48b4b162a282269ecb4b162a286269dc5810f121e1411184e106be34d46214d398306186a69bc5810f120c7429c892f1a22219c3af89c5183a2d240c18a0a999b16043c4878509c20bf44b48c430ebe3334691c359157629cc24185551a461412688c9350ff624b4438892f10ce0a0c1b8831f1a21344e294898c95cb08cc5724c438f121e14621855095b70a0c29c8adb13a22d244db8371063e0b3468987969a1f00ec6874adb83062b6c4db8b4b13aa19745d14d3581f2040c2aa85051a6712a46134cd795f2335c1834d238092328a107c96f041e264a66bc85b1269122645783f909f5083e4cf8d230912255466b820e9a6315b42b48a569a3b0a0c68e4cd7998e255255ac75d0c9a197c32c866113a2274c4ea87550bfe10b457a86c10dee191c31081670371083e1078d29156933461ec8402956b26444cd87930f2e0dc41bb837905062634268855b156a149466b88d1119e206443b8cd0956b156c268828305a6019c5b988ab116a2184436853d06020aa2347c2d307c7019c55a8b72841f24b443b892f050614844eb89f509a2156c2cf88190a7a14ec06280c78192031c107425382d21892107c3e3125a21dc49a8b6b0bfa1144229868f0fca1f844038a3d064a05fc129820e9a5f0bc449d4d2d937e199c4e04d2b8cbe1d72694c59f1321349e0a285e29a4b06ac0d48a3e9a4714642444d218c46187c110819c9a3f097c1ce4d1d864a33f60bf82a699f3097c46a4cf58f262c5424dc6e91421122624d8cfd09122672463c4cf125e24cc45788bb19f22062244c489118e28844b68cc7130d231e24488c712de330c2448d1d1322264c141860b09ae33d454f8d2099eb135c4978933115e22ec40c88d30a12347c3af82d519ea256a690c4d70f261b6469085ff131a156c65386c10e52187c25a83f90bb62c4427b4d219426331c4b24d1d9a3a2e344c14d1d9a3a19343ad89f49a3b0a0c26b8a9f1a39347e4eb8cf58ab633d268ec64d0cd2346e3ad8a12891312244cf4d0b96d60c12244c98f0cfe25bc4c889930506330c26b8a9f0911225e08385928913135c6618535091222e4557893b1a322632244c9970e9a17fc26b82830a12142c20c8d030c8e1b641258793125e20641ef81b9049617fc0ad81671a1618843f286c1112e1c0c24484209a33019c2ad84f899fb14a467e4d178ff624d268ac25f059a0e72689c92f125a24d443388710ff63446154830719320e7c073803b021a343e066806d104220f254fc5f50dd22a7a686c92d0f25342e045893a9a0717fc333874d0c8133f667e8985143e331c4b54cfd99fa254c4c18d031a1333343af4d0395922604330875a99fb33f46814d078d82187a682c4e3081a0fda681ccc912d1209e26b89908937265417e849b104d34061bc837714b133fe4aa8cfd998e266a24dccc3131e126c4c84ceb8cda1dba4d3c74d132d126e4c9849b12dd22660648a508937126c4aa484385960aa224dc49b0506135c2f7888b125a15763cb899e8937060c14184d709e617bc483881b111622b446688631082210c49688f70a16267c08d83770f26126c4068813104621242ae853d0bba031444c455d850615842ae8807064a0ab460e803905a601b244cc301028a0b4c60e482986ee1e4c24d88990841209e41389ab12e217bc4d189a709a220a4617888a905317bc4d389a9134a166c4d184d10ab622e4467850b0bba30bc08789a3134e13444d4855b120e206c455884309f214f4033806119d620f4414808e904f209c4c7899319f7166c4c84cf991a6142467ac8950bb5231e4f3895d198e25da413c8c713a227ec4be89e113de156c14184cf104e2abc43b888b09f213dc29d83e300c2119467a4cf78bea281a67ac5fd000b100c0028892904f133c141855b1172233c284850b0bb617740878cf5120e22ac27c84f700ce01841ea846908062234413808e99eb156c2ed88951156218429e853b019217d41ef85fd092522561ef848d09f213dc03084691129231e4c6898f1322264c4b788c712a933ce141888a99e324bc2f7881899df1d2c3d54ceb821e010407380ca912b100c44688950fc2) (ReplayFast.packedGroup 6 0x18c68e837706f22f8c3ba856f1aa2201c6aa88130b521a44185885b126a0ce2348c691103213644c6851b131d00fe433832905060aa43ac853910ea2494469803f0ae203ac2ee85a51a99198e28d852d128500fe43a892511a6246c55488671a3a0dc41bb8379007e098e2d483df15d615bc67685e0807f0ca44338c1d02f2243414182a91a3a214c406802d102e28f4411884910a2217c475880314ae01b40a2856f007e178c40c8cbf0bea098c008866290eb0ca44338283055234741b8837706f22f8c19d87750ade35444038a570fde211c411814500da00fc40988190b521a44185887510b6234c49a8aec8d6324843584d5b8826189a6acc6e904c6198e33181af038d1ac649783290eea2f8c2b7833b06ee0de419c837706f216a451e86b114ad355660e8d1d1aa705e4528404189b601042854d518506347415487ef007620fc066433986721e4a107c20f133d34ee08885dc841f02441078d3b13251a56141892112362064437869506092a9668e8209154a218a69dc56b17c6246c55487970b5216ac3ca8329050621bc1828233060e248443388af0a7216c44068a3d107e033403482ad09f2057c4394b2380d20ab2584c2831a760aa403080cc95bb0ab427c817910e516c626a806109f1083e0488cff041e264a248c5b115b90fee2d88b231611083e4aa83fb05a615ac5f183291276246c554892511a60f7c49088bb10ce22bc1418d5103060ab403084910b4a133c107850a9aa312442d284cf0bb6142444a890687f715ac5f1892511a6246c554892110ce22bc1bb837905060ca460e8d3b1a3a0aa40bc806107f5353649d84918a4a263a072c5dd0f26176c09c8491079a0f44409821b108a0d9c072814487f70fec1efc5a907bd0fee40983fb14790246048896e9a4716043c2878909c2348c6214d4b8e9a192a6a2cae90f0d33a63c487870d9a297a672c66f15e90fee40383fb0fc9335644f8a3c99a717cc2f887e497df16946a040918122264a55ac6dd13fd0246048899c91b334c45b9887389a613543f2482987f2188a107c37919d1024655a820f0122267a347c31f1a8518b626789ea846f22cc5cf4091812218b411b8ccb12d108de3168091045f0b544cd41c3845e08dc0e143fb89a60fec27b462d8122186e3af899a87bf2bac2ed40918506255404882cd05a6262c34783df0b4a21ca1efc28312aa1a3c1698d53168a334c30d88d9116e2aa43cb837910e6133c28489070c5a0f7c41448739696356a347c2d305962d1434785991aa2060c30d88d915521e541b585ef120e133462187831a891a3e1698b450f2624bc60a8d531aa2186e3508bee81232554048861b10e633542cc85a50f222d14141868f0f120c7460e886310de0c1c060855314e62aea347c55919a61a845a58d5b00ce1a3c155873510d21fdc30a865d0a42279266accd312aa2d1466a8b4b194d33563508283125e30544338ce490e72554048861b050633542cc85a50f22352c6a68873110635543c4831d060e03042a884e7131d35562c38d55063e2ba46ac4d4b85fa1b643c38785063a161c60e835f10ca086c4408d4b04aa356664c839d04be35626a5c6850e5533564aa861b19aa3534497879706e235542c38d5d1a9626fa6aec789063a307443188b712aa3534497879706e20de43508283118a14844dc84cf0a12241c2f888289aab2ba412a4d4d982a219c60e831d063e35343c44cd585fa1e1c18e8c1d10c620d65548caa8c37060c669861b030632a42cc85a519aa20d436686c114be310c27386dd13c920d64f084e71886161c574883499ab060c0bb86d905fa1e1c3c2858706be086c6ae89bf19aa355431089c30bfe1b844e04d5d8f0e086c18e87910b4a060c36c8d5f10ca220464c839d1aba097c6aa8d589abf1e1c10d831d03061b6414182a900ce35746aa8d5b8dba35664a6852513c9355633c872a9a971b04696cb15138533564df8d2d0cf21b844e1461b8306334c30d83791ab1334e5a48b4b106b1b74504461b8a7224b4438892f1a96262a12ac6dd138502464aa861b0b3216ac2d485a504aa334c3ca836b06ee312c6a88283168a3554431886b106a2d140488c43099a3352048c5590f06297c10e83cb079e34bc09c80670d1e02bc40684d5105602426aac283183a0aac18e80670f1234bc6a2c3cb043a297a669c92f182a219c60e831d063e1e243c38d4d19a624bc4338c1d063a1e1c350831f0f1230546a6828319cb0aac0338bef9aaa2fba12ac955030609546a88c4a84ab25540c1861b0b4a16a42d5859919a609525a3c587168d334e5a4852113c109564978867182a05e4141825506ee0dc44dc881709ce310c6a68787063a0aa40308d4484ab24bc4338d3b182a14e412a8cd3137235342738c4284ab24bc4338d3b125a21c414185390f0e0c74154830700c2033441d898b126a1fec1ce82551479186e4aa82830f2624bc4968935182a219c3fd8d1d0c360de469f8d5b183a0aac18e80670f121e1c2ac86a11a9a33944638b491abb252429289e099cb019c6aa86150e6a33926adc3790f26060c6a88d59926a1fec69f898a8c3714e44aa8793125e24b44388d4b10ce34ec1418d591892354c60e82ab063a019c3c487870ab2161c30d4d598a7225543c9892f125a21c46a588671a760a0c6ac831d05520c1c0308067019a))) (q (q (ReplayFast.packedGroup 6 0x1dd2107c2d902860e8a0f5c6b70e2507162fc81a90c6106be12d86a70e25006600c896e82331ba44bf40e586e20392066c0a917c5031e25c84710e21018e3008603001900664cf8019132500b6194802c803300644aa402d925a00a648e8b208033031c1948cff050600b4014801907ba26342b58be3123621bc55483070f2e2b9c3ca81190506246c437830504660c1c4908867101a28f441f869509aa21cc0668179164500fe5808be280330064624401d85a62db200cc7d300320074296898d0b3e2664141832917c62484433891b10de22bc2d4837706f20e7c40b883b15ba018403480cd061600fc0f588730fd220641ec84f6807f2f8c1bc80690b520ddc4068849124a234c1b884dc803b0a0c16980630652113c14182d300c61e442d4856f0ad6175443489d480330ce45fe80190abe246c554879305062484430820f18c500665fe892511a6246c554879310de2484433885306e20ddc1bc83290506098c00c801d02fe00fc296898d00c20f7c1cf87f1102e2b9441d88a91006213c2ef80cd002212f418586e104b61c340f581af03890f7e372899884c72ff449288d312362aa43c98283065224844338c0518c6098c00d8069055a05e40c184fd07be0e7a27ec8af111e21cc40c8cd109f9098e1b8837706f2098c57285dc980b15c42b7856b1a021b944ea4bfd97c614b62b5898c86730ca414182d3064a248448d886715520aa40338c62864b0ca45f1822f8eea15ac35289d48053031c194828309e60ce4192859f0b5631242968bfd045e00a4490891b10ce21bc1548d0f060d2ff6166898a9253137c2708cc28a5b0a0c16980630b3e14b2192c4f318920f7419287968cc71364284433999fe031c01689290672169433143398b3e1f4c1698999180a2ff419c4c0585a60a0c0318329180a113e5f189211246219c47982a9152e34742274c058f220a0c16980630b5215bc2ea8869873e34046aa825b0d7621a447f8714889f01740bc844e96132f8c5e485da925333fc01687d3018e24a4496891d13322b0e1948b2092531f4c653461b859e186a063c95519fe00b466c80c7133921fe2678508818f1f243e28b091586031c1b8831f059a097c1ce892910fd031e14189b71376167c268855b180a24bc496881910ee031a561c28313aa27cc4e18ac30b3e13442ad8371063e24b443888771a152c2629c8d59125e24b449a88710ff62c246a8898a9613219c14189d513860dc418f82cd1a7e0aa460e8307007605e46a48b089ab3266458a85a51ab20dc45fd4d598a4226e26aac2d3064e347452b4d5186e2345618f8d14958727cc56189c29a9b0dc43cb4cd98a5233fa576cd330aa90c9666c898a807f0a0c192803e908b2bb42a74145902621144518145003612f2063cccd0a76031c29e4ccd8ac23332693c5ef141534461b88ced863e326266cc2cd1a2117ee2fd888a999b031429e46b18bfe1ac2640c6e914292dde097805895db04bc2aa4ae5828a20344244aa5984e1552486c0f7009201fa475c871110121d607b804901be217e1f384750062117a41ec6dd13311ac63348af48d5f1b744ea432785060c9c5bb461b85061a3a26eccbf1a4d0e7e1bc837714790cee1b880ea805b00b44b740eb864603960a1839e805b00b44cf4091814a1772016c955005a024407284dd132503964c980eb05a60b3416a82cb005a024419d861b1322157c5f1892511a6246c554837706f20dac3b882fd01ca3122107c4d1041d1a4e2b58c8081d7255407589928d23104c5a640eb805a024407584dd87ba2642075c0eb10da249c5f184638abe2642075c37106ee0de41418329183a347415481791322157c2cf8be3123624944308aa911a603ac031805d08c503ae5f1892511a6246c55483df0bba204c0758cd888c7167c1ef85db147a295c3f2846309ba14ea1eec55f0b3e2f8c594879686772634141856b17c6248448d8861155226442cf84d10f26083e29d8693103100b6016899e8413047c2d18a3c80db17b43298616805b264c1078091005a25541418329131a01b416a82d30c361e5c497892d10ce22ec4388307060a247429c828306522f8c19d87750ade08244cd866310161fbc410883f07b9186e2d28663133501b629c8283065208bc0368029845e00a219cc339045f0a0c194861a80db248448d886710de2aa415483070f2e00ec2d580cd107a2084296806c80530a0c1948be30eea15bc11783390f2e24bc496893310ce21c4469830714ae35444528029021a1a94287c4bd0bc10f76020806d019a0ab408a81790a1e142c1ee87e88c370cec490891b10ce21bc666406386762c04031452d8b5216ac14183290672248448d886710de2aa41548307060a1e5402e8ae4867316a42d5828306522f8c3ba856f045e295c51e86ed0f2a24bc496886710e23544183422f85062a92016c02d12a902a649288d30bb900b61078091005a02a44c682d30a5a24ea01cc03909b6142a054c091041e08bc016403f82fe0ab2016c61b0a721ac401f83290506219c154805d00c630740bc890d1a3a214c3ac837706f20ce4491891b124a23cc55488d3089e1e4c01688070dd6204a016c79306e20ddc1bc856f07be17742ed802d015232fc428885f11d63562227c37706f216a43c88817147a1fa452b844f0d5e17ec34b433986520a0c43382a900ba) (ReplayFast.packedGroup 6 0x185418e8177058134ae2af8b7085b70b6c6954df5925e22ec6a04c938dba324c6264df383ce07940b381a282371e5c08d850a8e1322ac4578aa912421e4c3ad87090ee50cde19b85750eed296612c8a588c1f183c2014df1811a16cc2854491916e2aa42484a6789de299a6f7c6e10ffa1e4a6f6c92f125a22bc48e84f7165f1dcc1fc8b2e9bd70c8c3ba4de981020b1a5e0cbc107390fa61f487489bcf037418c4de58d521852410c82100d5021e05d808689bb137425e4de38156177246ec6b311b937862b58c178d4a305a6efc5650ee53776473862e9bb714d4294808687d70fac20b4dd981ba15526ebcc690371014602980510e91192639e864890a321440d64dd584ea1caa6e9c34b051e0c4a6e8c6a30d2d23ae47583049b930b1416081031b91373e14782c11b9b0d1c1a480269b970a4430182c50582188431181030906372611180269b8f1d0418a831b020e08540134dc585d20bac00b4dc3850e29426e0c017089536fe1728d2f16ea25ba6dec6030c4936ee2778db989da0032669c485020e009a41fc28f1659205e303800c901b21dc29d886f0f2e125c08b803b01d208e44068817147a20fc3f48cd301960a244454db78f121e141a78ae89b6b19c40da86429b6706e46d8c4270c8d36be1c287aa91eb1ef4567485b8caa19844cb8ab112a90c263e682750e6507be2f786ad03de1a74184885b11e936b61488dab852600326d4c42700192f4e2708bd316cd2c460348d8116222e7a6d3c4b90ad2361a6c0c1410ada1772041c04d01052a5e162804d1871296612e8a588cc70f5433148d980ce050c54b8d810162236440080129b4b041c07d831697db2fb45cf4da38b5a1e4a6d0c52b00fd367e10d827a9b3b03e406f4d9b8bea20626ccc35b187d365e23e844a9b2b0d5408087889b2703f41e74d918202054a6c7c0fb01c1363616182c705d2067a6c5c7550c9536262d983750f35361e2d285da91931ed43c2449986661dea0c3c3ff07fa061a0e1c50d0932142a0bdca93119205ea0d5c1ab038618c20c0c18102f705ec52840f1899e13ec0c18a9707fa0aac1578737050e03c430a87e9041a202a54bc17d050a0aaa01fc03f152d36163d987a8866b1afc19a87749b0716b458a471b8e3617a26c0c32f030a0aba6bfc4d70b5a142a6bec143015d35e62b58d789af70cbc12c8cbe9af3355439c8b729aef0dd452c4d758f661eaa6b9c4d70b36142a6b8c4af0f5935be2b58ba682271f243b741118222044c3cb4d6d8956117a6b5c91d110135a63418626891f178c24784bc8e1f1c3c1d24d678aca1dda6b2c4d10aca13e267ec32f19f9358e1c383129ac315ac5f14d5f8ad62dba6aec6710c85354e0bf8d529a6f0cc469b4d558666019c2b58d549ab3091c18d48b380ce22cc5ba4d558552219c4908b6e9aa306e43254d4989c2141269fc42b08952ce63e68b389a770f5c22b4ab389a22aca69cc73f0f4d34662d38d3a90f3196c3ad433d8fde21e419e4d0f8ad62f3a11ac65d04692ace0338ab297fb00bc5fe4d0b86de34fa680c4d109f133fe3db8b5c81e303c40778b9e99b309a41274cd18b721eaa307c91d0ee62abc445860f09ed318e4008010984b04d409783168be317c42f987e0983b078c0f3823d04f5243e48782a89837050c3f98b74980b19cc3214bfd80621c025f9c3810f7a1eaa5f6c5b1030a05f403483ff07fa29425f0c90712352f7e2fa88bc97a712a42aa4bc9817e04a40aa4b6d8b4a32aa16fc2df0ebd2da635f83350ef52cb603d82c295bb008c01086d6947f106c20e8a3e949f0d6c1ae802691c71e1c3c28621020e2cb242ec4830f09212e2688d188d2b133c03388b309f513f607d831884630c5410a831a82c308c40b081f689772f7418c8245190911ae0cc862084c3313446d88fa846b17bc34a84fc845b2da45ef8c4c8417119420041c18be60a1440c418782fa293a08fc6b30bda193c37081870f26047c3178c2517c22394473846f11b6247447e8a930eea1c44078820b003e2bac2ea88a90975047e37081870f2a08b43c9864f0bda1acc08f88fd11f6305448e8a930c261dcc3ba846f01e2082c11a411f8dc2061c3c984990f2a08b408f864f0bda1acc38888130fe2228c44d81c10c261fdc491877308d6175425d41c189320f54234841f0b4a12ea0c3c6e10c9e17b4359892f125a24c460a88e7123a23fc549861315f607043b987750e26082c0ae846f045603c452b880f10ba212c1308a45030d08d652b8adc845b1b8432786b3046a08b457d88e30e252ace194856505522acc27c4b2385c62c62580c7530b961bf43d74ae78256026a56ec499023e28f202ec05d050e0aa2568ccbb152129562fa8a5494c710545f642d585aa34aa447c273079d21be268853c86730ce44aa48698cb6258a19cc0190a5e266419c899a909f246c430853a9093216c49348039572206a3c8c2cf16d91c36111835e8d77197427e46b98a5e0062353ca63160e2c5234ac7f7102117e63658ad089fb060c5f944dd803e22a2227c3ff0d6a34e21efc5ef0d46184a1cfc6cb15761e221bcc56309ed0dde28c89b886730b545e9432b86560ce4403856f0d721dca19cc571065a1dda195c32b0d761dd2185c8bb115e306c6a041c195f61acc0e08a9284c722bc45d88d3173e02446a0425b8bb62f243b942338656)) (q (ReplayFast.packedGroup 6 0x3cce4f385a514010b564b38a0914320b544c04f318eb6282a797c93111fe1b743894f2d960e184a795c56b13253ca650d8a1f1e4f21e45064f258b4a27ea791c7570e913c862b589fa9e3f0b0416382e701013c763ad8a189e371d6c4cd4f19948a1dcc4db8f178ad626f257bc75115ed399e6e68e669e2b04ac02780a09e27066417082c89e2309d433881e497a70d6c3648786954b13845e98aa49e1f36b41634f0d974e13dc26889dc88e71014225847307ed2bbe0138a9115dd3c2e0c582069e130b2c3ae4f07899217a2782c67d16593c0e26b859b0a11216e42d896e9e0336b43a44eff8e8a0b12776c5ff03663bb204cc4eb0132145a77ec195059122664ca86a31331031606288989df709240dc4ef986c6112a6ccc7b31b313b0e2ff8ec29c1b1aec351826090930ca47068849060d3bde19883a4873f0e7c5514d858df6361277ac6771de13bce33b81de83bb09a40ee4ef18dfa3ac26aec6f31ab93bbe218800c9ddb19ac3234e638962398a274c4eb09d20032775c7310e52087413b4ee98de61f043d64ee786a6054a772c8130ffe004a771c10501013b8610c82789dbf064c1624edd89f22bfc5e74e518dfa394276dc29100193b6626788ac97bf28244f789d1140e278450784d10dc22f7a5edc4850f922f6c1e783cb02020bc40138217062e0c4c62d8123052e15ec0704bdb890a087401380fb1b4a0c5411d8bda9daf0bbc1e583cd04de04040134aef80f20b0a1cdc34b1c0a0b0c03c8ae8872f15ac57787770ebe16941cb839b15e62be2577c56b0b4a246c4928aa911a61d7c57c83990bb92a461a98a90854f0e7457782a685bb24ec16e898a9b332d9458e87871b321e1210ac21504013b561aa874105821e1c5858221090a1b4a6fdc74d1bf5300e0c6862297171ba46018b8a841f097c1074ed383160b02768c789163a1e12767c92f125a23bc40c83030d313b364ae8cf912853b2e3a3818f06b60b1a764c6ff0f513b1e18c812d01c13b161a18341004d3b0e3348b3c9d830d3c1a680269d7f0d3c2fc4ebd869a30fa75dc7b31b6d3ae62f78b7d0d5223b226fc4df131d3ade75b89630cb2281a75bc6510cbe259275aca010ab627d219ec20d0679363e18c8313025a363a759c66f0dea3ac621585949d5f160c2bf802695a301ec5684de58bde3792756c21f03453aae3038ea98c0a0032753ca4f0f0e3a9611082c69d47171c750c5c900693a7e3f28a57050a298a6e4cc3f0da92cb60cc846b0c46120c6e44ad1965a0b14568821f1d3b041c1b24e9b844608841644e998ad62dc274bc13d0b4e02a274ac6731d27112c29a80169d23145c291809a9d1f13b40138a5f08b6153a38dc7190e353a360cc82c49d17313c3884e8989563a1e2738557154e153c742c0fb1c793a0e4cb899b1d0328d44cc4e7f808e026a644c135191139f63a087450c8e2bf473dc24b037139e60048007082e00940d14bb78f362edc6fc4e77813a04da0f5c25d03d539d63608e73961a238a5bbc7450e8604cc5bb4e71801607fa737c74d0cea190a736c677153139ae37f87ae9c7b04ac71e4e69826a04b42a84e6781aa0c62732c65112fd398e1268135006939863448e20964b133c5924e5f8dfa00d272ecbcf1301396e00a85369cb31be43d34e25870a389272bc099001933362b585a5099e24bc4968933115e22ec48e88d3174e2e7c28487730eee361c1ff80ef083a1afc26e425b8e621cac25a86a104b5076e0ed801690e7024c00645d786161772196c0a916e108a65fb8b291bd5081e0d981e282bf222c496879c81e72f545b840c9825a00d202fc56b16e2248c4798a8514fa246c43088ff1242305449286a90bde23745c086150e221c4c1fe815f040e12dc1148cbf147a215444f88730fca081422b80c900be333419685d701e539564c086dd130d33660b38cd90349394e5948d4c9ca31bfc01a4e4f8b36176a726c9c1137a270c4df89b7137217b42b586b31c97133c724cbe10ee5391e4d5818312ad245e48b89549c8b0b344aa4e438aae153c07d80de9c8300842cb4e3f935e1acc4d54e3d809e037a71dc9810db625fa71cc693139e15944f6443d887210f42434e3782ee069c12881de9c6b11dc22f4e339c62155c2a780fb08fa165a718c49f08e6132a717c3630aae153c07d8e2d8902165a715c1430fe62dca6bec067059e35f2714c10306d1389e12687009c4b0e0c01a4e23802a079a710c01503c9387e12580349ba3262c67e893a96db33f44a148958d261dca39ac735112919261ca8b6c86731e3c19c464581ee009a2cac6490c8916462c880230b290ce614d833895670a0c5594d558bde374267ec2cf1aa9298e1668cfc89271b0c531444f8cba113a1edc3db092536d637b8db484170f5c1054d058c023412573c04f15cd387625686730c812cf659e80349c370d143c44e19800e064c61c4e17852a1d2203fc00700fd385649082631249384e33c8a9c9c232fc43a44e0f8652243a706c3290ee9382e3a887489c1319a43214e0782d2067a702c34b0f152a9e2738aa699072abc46d8c829c070e043d44abd85d22af2700c435089537fe3db8b0a9907320c27b45f38f6e0e2a0aec5f302ba185259dc7510de62cea6fec00900fd37ee339811298f71694267856b0a1231ec3b94df98bda18c26bcc2cf1af137de35485ef16fa) (ReplayFast.packedGroup 6 0x424e03b8d48a123113434b508f91e624c2846c079059117de2fb862ea0f3138403e9078a1170d0410b8312a1133abc5b3506788be37627bfd0671efd39662e38e58a10f0c3c22e8556a10b0d3452f508386fe0df401a5081852a0c6c1278de89bcf0a5c6f3507f9c0a066c52f507d80e2018a83dd063001941e67578504a0c70a3c06e906314cd41de22d800ca0eb13b42a8854f01aa116c01350738ab211342a7507181ba299c11883150aae3abc2be810708ee165a82cc4e11d5e36842824a4394860032577c8cb20b20672171c2e315dd41be3a3831aa0db36942cb457d8af215f2835c28f09c2001c06e8a6700ee418c2bf819b1f4541a61188eaea0cf1174006506588ba00d2720c0251c81418e2ab84771b9a41865ee8319048a07fa82fc193001941760318748a0b7087c1b45059843e0c5a82bc2e512114156276803501b6155a829c74f0a2d4146624899e911f223c013504f8e8e150c118504d9b9a0a3c811504b832a0b12824c9df12f61a544a34fc59d8a0c5a64ecc9d1f892d163e48b449b17091c1218d8a94e30d345385047a0362c84812504589621c0a821c28f0e9114b62968992a0830a3c19f82e5207f0c4c11d83ca9fcb36747f24ec98ea23b2281ec9750306256a806c34103f2403281dc74b0f7230d2397c6fb0f821cba81cc54f0aa211d406a8026a06f036c18d4f2f9e5e2c527b9c2950c0e3dcc0db8034a06b266435d895497ab126c5ea48ed8d4a23b4590503382322e52812d02513a940c61998b20a02f1d1c3a19016a05f0a3c303818b03663dca816c6e9199a2e52815c5490635405e7b981b100693dce7b980349bd3036c01a4b23851e0cfc5918de8993b006480b89ab12ae25c44d086dd1c19245e0198c9c922726644aa8d15131521d62708fe110ea2a9201fc989122628244b38981030600fa489c9131242219c48b50299ff2274a813cf7513d1409650d856b13fd3fe67fc8a14a0470b1c16082eb010140863a38555108a303a668c74b0f76334280fcaaf174d394e7298ad2a03b1ddc7d8897116de268280dc7730d4a26bc56989c2a033312c4c45017935e0ce44c04ac189ce2b0280ac9b3135215ac4d15013935a0dc44e04f339e662882316c62d13b53f9e5ca89929f933f9c5fb8fc91351404600c8988a01f16ec2a981230bd140361328224a017086c1b35009956e24ea803c94112b633e44db5005939e277c4bd8ad5128d400e4d28f7517c5400619989a09fff1d1c6598dba9b27040c6c94f7593be15ac4e54f659eca25c24b1cf7512c53ff64c48ca9133d3fee4cf86a7932a266c35389989ff315ac4fe4ff785ae24ea7fac9e913b2261456a894e831306240ba4ff38f5e3fa42a74ff1832a0b027f7c99d1fdb26547f5c11f13313fa62558c269fcf27244dc8b9513793f862a78fe10aa93f967ae82c69fc730bc4b74fe1825e3d72517ca2f12dd3f7e4d98371138d3f762c08b528e5f09b43974fdb96e23eba24dc6dd09353cc617282c296272c4c00641a1851e0682470c245047e08921efc8e11e621d6c1ef8a189fb329743a44fd78bde27827eac28f1b9a3e8c109818f06323f4e06e800c9fa30e447d4c1351f51068614a81a09f470a3c7d14fcf923a1dcc7e6c6a513313f2e5e789c29f932e544d24fc78f922d227e2c01913693f0650289db130e272471589508afb15f40134f899f823e243b94fc393b2133c4f44fc197c639727dfc105020e0b1a7deca911e253eee12687a69f2b3e544cf4fb99346276c19c89749f6f1edc5a44fb587f23c727d9c96f0652268a7d8c329064625ca7d7c9ab15a626fa7d6ca9105853eae0c7800c9f5300c40968c270aad23864708ab90eb6275c5d389e69f4f13b42ab4fa581f604b406f4fa39b9a0b1a7d0c12d001a13bc2a84f799416288450f8f7914253e7e3c5834d069e3e7620880269f37299c6dc8f9994ce0f9c2a74f97806a12a46ecc4ef1bb12b0e4d88a1f14322b0c4c14bbf85262efa117c22f0eed3e564b7833913112126141884895cf145c2928ae69f2326d47c88a229f2726c450c898305061a944244f91943a2b0c4c34f8f95220b1a7c6c5c700693e2e03980589f131a944d74f878d4a28727c2c40900193e0e019838a87cf0f9c0064e479c8e25c2023c0470019354633a874d1aa128be517899a9f0324bc3cb4f7f8b8e3df66dd854e9ebb01247ae4f3793ae287c4f384cf1e6d3c6e3268f1a9ef7327c3ba4f79823e28627bbc9b3130a271c47b896a86cb008c01283649eeb097c4df4f6d993e3db45064f7383fa05d27b8c3871edf0e2401a4f6d8d46286a7b5c2dd0eb93da64ae82db13713d9e3cb87951e8a1b847a34f6593622adc49e4f6392aa083c49d4f61826a04b42a94f5f806200cc1c94f5d81ee037a100c02104013d6e3a8864b02e21d22676c9fd135a27044bf8ced12953c764ce8f1d1eb326347abc4cf131d3d564ea84cf13c93d4e2fa89d29ea3269426789a29e433c844e84f4f806600c41c84f4d8dd2281a769c2e91da53d2e17482c09e93288c4f485a514053c9679289e09e8f27f42d289e29e8b28744f285a513fd3d0e3038a7e9e83345c1074f3f943a2e2c5084b07960e2e5a67bc5ef19ed3cf60dd81749e733ce44f54f379e6e286279dc75b143d3c7678e875b1e6d3ce65028d6f13b53cde4eb8de114013cd60ba86830375)))) (q (q (q (ReplayFast.packedGroup 6 0x6a64d289cb13be26e430d894281873c6c06181a90f621db42bd8b9d11921c8c3da476d81863c6c0d487b1224e1db48964235937e08d44ac514793c225dc4dc8e0d12b929465de91428edb449c0d480c31e361ec46778a3b168a2d1c1c28e270956294452f8783043a1db41e991458a6a054a8a1c00909de35b42ab4a518f6233bc3c28c4714a145062c28a5f149e08843c3513f81f203fc1f98553093e17a20d4cf1b0cfe06a2624cce92236293a0d4cf1b018606a462487c70af62e743c28723044644e461d86d2a2732e742bd8b47157629cc23f900f1749312678d868b18913a6e1e98f5f024e2bc2624c1a920212c1e4df89ab12fa283c4e889fb12920dc430d4339960e1c1c4d5897d0672283a583cb07136a261c4b6862d050608d2583d139003226944ab89a9160e1aea0d4cf1b0d1606a44cb4bf7899e33c25dbc7c70af62e743c28a4f08f211fc80790f894a33d845d241a99e36030c89e8999009614bc29081a880972d143e482e5168e0d545858a5f0a6a088474d804b058108b64d289b51356255c4d489a10b4a097c3518f2e835326244c9898b12aa26540d4899f131e1b842d2822c835326544c7864d0d6e1ad42f6899f131a1b846248bf70b4a133c5db88bd125e24cc0d4841b117620644698bef00863604528513d8f8a2f4c52f8ed0963b2c743c4404b80960202061c0c3132d44ee169893aa27300644b851379776255289ac249037944ce50d86e1144544c650486e1141d3f7e4d989d91446280c4a789c7130a3f7c30d50f7a1ee253a459c9db13d622cc4a8512f8c0630a2896c74b2259412e849829300ee412c75740c3818614a478d512d99de1e9c7c18e2681873c6c33f80c2a25703ec6074feb81fa0f32745c2911c3134ee04f80588187030c2908f1a8187030c2978f1a91bb3a2c3b940c3933a449c3268f6d018626bc4d289a31ea226ac4d490150db6017c3b985a71242249445d88d30a16043c2ee40c39e361a2c4ca91271e363fac4cf8f6d19ee193406190db1242248c4928927182a234c3fd898b131a26641158323027734ec895898e824327944ea8b9313fd030e3a58f6d19ee1ef467785350f4e0dac36c898d1326263c4cc856b1c9623743b9828b07fa0ffc490891b12aa24ec60a805f011a05ec2d3813b01860482895c5ed182a184c1fe84cf10320a2c1448955132605ec3f2825f1b02050410483a09fd7449c7f59129941227ec79089e10ffb1ff45cb51278d0a3c6a892c1670019448e4df8f251ca53f263748fc8a24327644db89a313a2276c63b86a90451447e08c89869e9b3d3450750f18afa43c288ec4e10b02310a88bc75317ea445c3d5511b8d9616143c2511997fa433288bce891c4d3a162a78e850aad317e3a98f8318bd392e2b58e4a91f334f44f346e384b21b8c47c51158d9a06443125113832636ea888c9a9134625c44d08d7d1279443e038800ca213002c3008c068f6b1ed42bd910917fa444439f84ef173a1eac6ce910f1c4d44462bd87b51885443e25585529f0700c47c1510d8062002422e80df0aad442e10f80f9004d44262bd87b51a72310a883c98d12de2dcc49d510592fa17b44bf4daf8f8636ba744c4af1d11440e2ac90252052153c3529102a007400c4bb5103889a32962fa8ca4a203255436d82569f5f3ebc71fc7730eee38fc3598323138543fe170818b05913eb61708faca1fb09bc1e450fb933a14b43b94f279e4e286a87cc023090a2e9287bc9d913d22dd44c250f58df60e0c3d650f387120034838c4ef20e143c62a885e921df048c01a50ed88b2009a875c4770aad43a65b38d49025a3d726eecddd1241439e3a98c5ea1cb0e1401a50698a8241a2871ca671c82418a857d0af1d21438601880330df20e2c3d650dfa0ca117a86ec91d133a436e7ed90151e421aa46f589b71d3226f286cc14f0bd1435e17683d0a1ab3ec43ba50d389c215447ae8504a1a3176c8515079804241e284bd097004d433e3a082c2a19b0e142e487ac91d327a481389b915a62692115c8e911fe1b8c6fc822b0e2506b60d6888c9a6f160427087890f0a0d2c527848308f2339e7f08d48883f339c20f4c83859e236c557886519062a4c5b985b1030e1ce469b484d8bda2a4c0c38612900b201444941ad909a06b2865ca5f0efa09bc1e550c9848605bc0de4d0d99e63432863c373197d431622c845b0869430e02d8ea6a183047c4ff41dd8362077207ec0fd01fe0b0a80dd01b133942fe4ea811f13b142f64f2811f13d1427e3e6878d07a6053457447238e46427c5744d35826a34d2122c245062942ee1418906974b153c5d2855291bf237c5dd50b983f20c4a85bc58116ca1e145748c2301f22a946a450b5899e2632859cec506fa0f3a858c007010142be5d890ad852e1d22855c9a5050625da854c9a9050625ea853c9711a9a25ca35fc56f0d7a1dca119c6bf046542963eb8abea14726a45f1897aa14326b456989c0a13f03fc2f44e67851e399c0135099832a0892072c2d901c922964529098a13b00d406d8231211141c614b9070866f0dcc19b509b8dde10743175099947a12f409e85dea12f111483c4e07949e1e2a6bbc2131c0d0cde19b8d769a770ffc35e8612892b125469d4df791b624746fb509580d20cc415750739a9214ac4864ecf91de24745b8907314f900a64968ecf0051) (ReplayFast.packedGroup 6 0xab456a895502ee0fe4566873d0c4500b64ce8737105200b226cc49b172900b67f1802d10d626b2016c98f132e13644e789db12ea275463b802d1729136626788c9093613647f348c9940a3e1c2fa8e4a90531cdc01f800f01861d2c3de8cef0f4e1dbc5668b5d07060bc400b8fe30e0225bc252844b07f2263c34a832913111a56165898d0d2a34ba39bc997007e3f8c39b882910d726a44d28f51136a20d62d28a9e9053030c007803f0e6e14d400c87d3159a09d4177873d0e7e415c2a785511686316c61383d30c3e03e436847378fa61d2c67783a59cb2389201fc52f007d04ee03388af10ce2b5409d82ae807f00fc4ce436f863e0a0c267814300ce0b3c30d8791046e0dbc1b6886310d6219445b88d3110230f41d28a3d04ba34c201fc03f132d1366670892c82fb05f45b743e785e61dba01fc989007e26344c9856b07ce2b4c4c543e792362aa47e4899e86c320d448d42b18ad6449a100c9cf139626dc4ed897512820dc46888d1715f100fe01f8988827705dc41440839f061eba01fc00f0e9600fc4c680830a6a1dac09d82010e8e13bc2768e190019080689780c304020d8406f87450526303c011802101f61b54158854e86c315442ab8e4108ee165c74e86d5020a0b0c3a2829305630f9c30f420180622ff43d7812d1f5215442ab8e4108ee1b5422f81bb8c02187a09dcfb1027613347f1904702fb366c490413b9f6224ec7f190471242248c457886711e625bc8818b750f2226e2041d12d007f14d44c487b919de1d2c00780c30ede29dc37c86fb0716049c096898d007e1ee4677874b01861dbc53b86f90df630dc0dd80830e861d1c27784ed001a064c545820102e9020e0968fa90aa2155c23b845f0c021d241588622807f0d847d882f5007e1d0c27784ed010600340c68a8b0c42188c08486a107f215643bc89251572133427b403f8aa2155c23b845f22864422007c52f133a04ec464800f05960b94177852d007d003e007813b0e961ef4061876e827726744cb8995132623240be84d905d214844c6856b131217b44c6898b1c7e266419189211246249449386b30c9e305446987fb045604ea26cc99502fa232426c89cf135227f44ff89bd0bda1acc6f58921182a2b8c5aa81770a6a133c40c828101be0b041628c3906ca01cc27785970aa113664cb8521119226342b58e3f124222bc60a817d09b20a0439c84f900b60b140bb86e395c6266226cc8c9131a15ac71f89210bda12767ab881882fb1484464817d13f6273c4fe89ff137a42a44ef897b0bda133c5f08a4682fb05f44d689d3138225fc1418cfd064f14d44a5417d919205f419387370bda44147268cfd1aad0c9e464817d0ad6407449288d31242239c45d88af182a2db439c8327135e26ac4b88ae3054613e2193c7390ad63ec41418289051626044be897312ee193c29a8d6f0dc6127449c83fd02861f942ee85a7147905f64d189d1139626dc4ba89d51f6217b43278a4705061b8c4908925124e14d460a88671032234c3fd894115c6136426d82cf19320c9c0a1818502fa1f946858cbf041217825b6c56b203a248440c84cf12ee14d45b648c9801e1d2c3dc8cef1cb238944ce800f0f7233bc3a580c30ede0b2c1b588c905d6264c86d89270ff626245c2c98b01d624ea464c00f0f7233bc53b86fb0a421b6467b90db12423f8c1c588c9103204b422684cd0aad2a6e4d089bf1f622e12464c921124620644798847099e29f44f0484794fa27423dacd3d125d1db650189fb13fa4304502400f932e26744cf800f1fd915d608f8994828f0a0c72540ada17e2742007c993001e02b450a8a172052404c850891b15522be429089e2815b148405640dfa29e0b0c1628365221502b64ce800f015a15ac89040ad801e1c1c8a4899f22462622007c0df2296003c16582ef05e2264c290876d133a15ac464400f81be452c1ca80c30a421ed450189fb139e26a44fe8a0512f6277c85483290bda133c6798819120e20c445c89211156218c85185750ae614d44a3900500ce37c400e82ad12c205dc0c2818704ea079c52b808b001e211c0a380ac8f6b148406187d301be452c54d873f0aa2153c06087b5204e14d462d899d0ad6335c4ba47b58fa61ed429a827518b62d0c1e983d101f204b41b38af1043e077a54dc0c31535335e80a82830ad60ca44ed876d04ea0f441b58cd6a2971f4c0618a9d05ca1cfc2a8854f22a645448a55153a29e433c8a8ca9108f2131c22c87290e660904382514f809203dc040514ba19e02e47ae812d0799037e4cb89930a42037a534c2810e7229a416140df8e0e037c3e98559229626228a6c28319f945268a489a29e8f2bfc6bc4b6da03a248440c84cf16da26e206fc0df0ab21c1c290898913263d1c8a5c99f22922674891d123131e262c6668648a29327644ed89cb136e449e2d28e529e8f26b450a8a171e8e394c4e040df8ab2037c16582e505de0bc429088c881bf030c06f827520af391c89385969c8f121472340df81861dbc3a785590f6a030c3b787410e7e1c8c2cb848508ee11f42ab87290e66090438280311eba037c0039056a24f041c08083d29c8f11f439948c99fc61db400c8f5112e2391c1f1893c8f6b14d47f1876d00323d444ab89711c8e24f489d83e28edb00644d1472386a6041486740c39e3614a478d867f0185)) (q (ReplayFast.packedGroup 6 0x3294446820b1832274433f86950e6d36164c48b4b1b0a2632735cb7512a136164c78d43932626742678b429787171c2e480350e960e0c4dac7b90f6b1bec3d4417d931214d40be898d131e262c4cc893b06de264a0bec17d131112764da829b1fc61ed20bec3a1131a16640be8283133e32ac24e892e82fb0e840be898d0a6a1ee42e485c70e962f0c4c5874b05060c7c73589df006a250c6c2836b1a8539ae267831f050642ec431879112752f0e1418a03138e253c01a831f1a861bec5e148b38f8a19e445943e78f8a1a1c1f3417d8ee205f44c6898f099e2d0c4c94e4f8012002c14c4e4d88fe132a0becf5113424054617817c9c7f09bc0cb8a509c47087c3134b03898e2c0a698c0690ada13e2549cce3030a295c698806909f1061635b818515252036268880c82f7194c0bd4c938d46324a66cccd903451e0e3c18c709c3319ec73a47cb8f962f4c2c58ed091b30b3c46c4d43859e350a66ccc6f19b10fee20e83fa9c1f1604839422b8c9e08aa1bec37d207d3826147906097b7181c7ad439b851e0e6a3c1c78317b5372e0128ea6962315b458844bb851e12ea6e4c37d2081290e6dd8a4290eb140c43a4daf826a3e82573c74f15cd366e0058e7c9b2b156c7274d5d8b863a1a69ec2831c1d192617e86489a2f16fc6d74d0b9f2e299a67ec2911da533ce3a88d5c99db17fc7044cd7890a3722669c7511cd531e63aa8e6c987b0edc6ca4be18f8243d224ac603222911962328494976f1d0c7ff4b9d85223b7a249c5ff09252e1e1118cd296870a0c2b58be117c529461768e22818f031c201483580d215b45cf423780d215b411b47e58b4e0e9e09e85dc8743003c4cd430586e61bc43cd41db9fc620620add051131a263c3708c4b126a1fec49988d3125e24c4528898b132622ec26785a517de369c2b68509083624ec0a18df1011626542f6864f10320a2451f87e904b208ac405820d0741003e29a852113120e9c0ed800f02b61f1c3e49051133e3d9c4cc89350ff61f945a180c3060a1f1c3e4898b132624ec107895503320ba441a877f1916293a41ac2c105921d1c8a78550860b41444cf8f67126a1fec24d8ced0bea0c123f2c5211312076c1d3800f02b61f2467b899f0936312c4978931133226344c78995132e239c45f864f1176133c20e841b10320a24145893b0fca37c4351822b14791ed64d689a9134a3d4441a4305860a3f8c4c4820120a21ed46254b5d88f21b4a5a1c53516852d263b582c09687056c00781db074e14842ac87c70f92267c4c4849b131e2946625893311a6264c2d285dd1276050c4c5430593b60c144da47b58f6a06a2182c9eb12a2261c4e48a0506de28720adc00f02b608b62bd8bb7173a1e141119139187644fc1af415b874e076c00780c3045a310c3c48743099a1cfc273831d0ede29447e38c491b7614d40ad8fe305960bd44c4818d20a2080431181a907f241245a1849b18961694497892d126a22ec43887fb17de1424183830519da24ec045811503e628fa5a1c951130e186c4e44a51801e030c621873f0ede1e143c4822309da139c0ed8c470da629cc241847f174a00c421a8a5118760bac1748dc094a30bc41778dc0845b0e9c0ed800f018615642c28587045a3f1c62485f911c617ac290853514a108b629a800f14be16142ac81db074e030c5a19141149e2d240258521132e2d741164b6d9232262a116c9ab135e193c1164b5d931a33dc4cc86db131e133c4cf8c4b125e22bc40c84f90502430a5a4c2e91e961d043b74b438ab20e9c0ed800f01862d0c7ca8a5f168a0874110858515760bbc8658e9b03bd2d0e67b83a703b61484528cfe31312080482881a9099e222c483892d11563d9c27c895100ce261a0edc00f169644f43e281db0af62e743c28c3b15d203fc07c85e9098a0fca0edc5350a42003c89e8fe3074e2d2c3e280c3131241440ed88b399d21b043c28a5f0436087c39984431861076e89e87c503b600645a588b30401076e3e2878518861e2457486c70e7e13b407c876f082e154c1f98b43094e127c0ed844a916733dc2ac858714be2ba413887870e56240418e821f0db21c1412581df059625bc4598795125e219c40c82a9099e019c4a141a9835225da1d3c00f01861d2c3d88b6d0ede33bc51d912d1c4e2ff45a48b4505de0bc45ae83a7094a12ac87c80170f12112c5288fa51f4e3f725b6c00f14761ec4677824d16960e2c5b681270af61c6c4444b6d801e2d2c89e80c30e961ec43b782cb19de0dac29a88c99fc626244c5868f931a25bc4c9868f12750cee5698d6b0675003e290800e807f00fc4ed45d7948e06640f381e304d206f201fc9c9130e288c4da8a05229a2542007c52f001d007623c861e801f26744c788c9018600fc00e800f00520cae29a85d680530b9439b89db13a6275437089cb139e16943c9892d11de24744d1832b1ea61a9434c81f50052136e26d8b86948f064c6e545d7932e26643708fe7125e24cc469893b132614b42d285d69193030c01f801d05ca1cdc4cf486b83322cb4391c623081236b2007c0c3001e00fc00e82e50e6e2a748a5873d0e461b4463c48298902187a39bc74b0f7a1dba156d029129600b65f18aff16e9007601f800f005a26744c78989132e26347f1896f099e030c29987d5065224ec03385f50e76241c43688ab003a) (ReplayFast.packedGroup 6 0xdcc3ac800f05fa14e401589e9140628544ec89c7141a286c26785ed0c9e3db401c86db11e223f456d84658e261c4412e8259096e01a42d38b11117a203c00f841b10b2228422b869b03ee0584000863110f62132034c4b70db6193c2f684cf147a32fc42a889f00d22c4469887e308ca22ac34d8a9502c2295201cc867106622bc60a8a0d1436280c35d88d90a6a253a015c3730a72263437189e1137e27ec7908a09099e0ccc64f8499182e24845c98a092062248c49288f311a61f9445d8a0719ee26b440c802b0b460a1401c46e386e626344cb89990d661b8c4908f188dc71acc2f68c15115e2b8c60c86e3137226f42b58bec8dc7229437189de914b22bc6bc88a50a6a250a452c56b115e30542678d310b6222920d6c64f0bda18c40d68a8c8073142401c8a3e951b193c2f6862f15b6106c20041eb8bda133c32788bd083a234447e892f1b4e0c146c4881303d6201a534c64f0bda1e4c4978c15115e070440c818519c6370a4d6ca09193e2a3465248a58d66193c42646e3932617b4267856b16de248460a88af10322e7c15186e286e71d64007837310871f146db85850b0e3b046a247e7852e32241188e2900b10dce4d6870706e625fc4bb897512f625f44c28987199a40ca1b9c99d131e22944d6899f099e0dcc4df89fb1e4a3c847158d5686e7133c383884313fa27048148b6f1242246c45781c1155212442d88af906e61f9a421c7071326169442148a5935a267c4e589d3114a27424d6c759001e22263a586949087210c199888915bd22964e789b718ee0ccc5ca888996522df2421d02d13791f9e2d2856b099e2dbc4908925115e234c6718d6f0fce22923dac02f01b615442ab8477192e390418c8e7108bd1a5681d87b91cb23a843dc903b1ede33ba2bad0bd13c102b605689da874b24b448e898b133a3f346f543579332267c2ba899c865715ac557891d165e35ba156c4091b55098e3e082631cb23a8c71287b484c71f041d287aa8457066452381db83ce078c11e81bc82b71a8c36d87f711e608ac66a82ac819b1ecc5e98a5f00532c74444400f9336265c0ad80cd0bea265c0ed804b133a0d5c00782630096166401489eb13ca409c6f7402986ae098c34a80290656267a014c67f00511a567f6899e89ab37b4570441f8886187a131c98f00962674342898d083e003c1ab89170726174425884a3095a1f4c1728599153a0e8464787290e8209cc29a8dc104c6120c18e8feb004d107e4c687d300960b94007813502520f3418e898f133a003c2cc853504c7264c2b582630eed0d5e00785c70b920d5a131c921124a098c49d43578f7a1d2c172803507061ea412083d1079614d477341db801e16644b8897712ea133c20f898106ae076c4c34357801e25c44bb841f130225d44bd84cf0b8e17243de80351fc613545a3914506ad13564ba8985120e15ac5e8441f9786006434383a082b7265c2fa899702b626220bec92f11762fba0adc98f1326056c066800f131a05f420f90510b3226644cf8cf5126a1fec4c585351ec5056e066800f131a05f420f84d502b60ba400789170cfe066452381bd03be367c13d82c1043a1d14235415b819a26340be841f133214d40ad899e89ab133c2cc89871fc6336c853441f82fa003c2cc874b083e1ec44c7899312de312455e898b133226544aa864f0d461b6c26788bd1752106c47e8903182a20644698b810c2a0a2c6c08180883f003c2cc841e89a72abc48e888b175a29a224ec56b099e2b4c4908925115e22ec40c88d31ade2e7c331828b051236042ee87e10286207c035441f933a3cac4c98535131624ec5698325828602a20bec00f0b320c9420f913d130e25dc85384cf02f9107e2cc899d1316267c2968e52864b0c9489e896e864b003c3dc874b0a6a1a143b782cb133a171c2e487b90e960c944da8034864b0dac731838b047e0c94350872a864b0c946f58f170ee50c9649387fb170a264a156cd551702115a066c0cd1335076e370879302fb076c49740cd8a5e03342fa89e3055a26b419289c113a627f40be8a1106de0c9a156c5f513c6274c4d68a150a6a0ab21d0c7d305de09d464785d1026a31f2192cfc719ed05f64598cf6819b265c1d08599053605f46c280cd064a26944f589cb13ca1b843c98d0d125e24b449884d509a63054473891d11fe400c4f48fc7168a27845a786a115f622fc388815d091a107a192c0cd093a0c940668d850b32133c4cc86db1a1a267a192c0cd1b0a16644d189d5139e276c3708793125a247419289db13aa1b843c9892f11ce305414d8fc7168a27443508fb90c9e185457d8f2f0d160bbc71b4325864a2762066c5c90b8e361434a80cd134a26bc01a8535108523164d489b3202a1a94054877290871ef414d893d10860d5c5a38152908726cc80a86a516ea2bfc3b940cd9b0a171c2e486950a6a1ef42e485c70b320a6c0668b47196a00d41abcb451f8e1ef43a583830f5209041e883cf05de2aec1ab8b87034a11e45db8555177a3672066c2830f7a1d2c6a189df13d2409c01a894306520e0c0338be3019a1ea449081390482219c42183d08d2b1ef43a589a3006a0a0c1c187a90db2090434a8fc7168a2d1c4e886a1228a0f441e782cb05de0c74462895a8d2b0a0c4e789cb13aa276419488ed0d4a08bc0fa89211246305440c88f309b6))) (q (q (ReplayFast.packedGroup 6 0xa3c624834b01e205843be85850b0e297c83f90231b9e13bc06e8de70ed22b5c0fc8fd10c4d05861a58e050bf21b2c36680d51cce2b5c25d81fd072204d401883f28277189422286208003263c0008996823316c446380138cc60962008c559073a0e8c18e85d9164e1e2a000c759001e004436c80010dd228143a58a75002627fa000c759001e0044000811911121b6c4e141198dd22722000c759001e004436c80010db604642e385c9006a40ec4cc411994ee2662009d03b0f7229dc72c8ea0800326340088001133e1bbc37881190b4a15ac5b78c1b1242249445788bb11a616c45f787e5183d00063ac800f000200440098c811445004e45980f10db6126c50e4011931a00043ac800f002224844978013137a04ec4e3856b172a27244448fca827726f445980f113862e5c4e440138026264a058c23103fd017617a876e80730ccc67c401380262634008892100021d64007803901e205844c287070ad6397201cc013002224bc570898680272634008892100021d640078013002224bc570899e802703c46af899c8023262c4b789930a6a263401c80110cae017445d8833115e0004305893b00ce0b3c0a18b7515aa02c42b480130cc6031e2d2899e8023264c4c68039000204ec30581ab099e22bc69888e7038e214c4aa80c7059a097c0e285690386004452984fa838f106c2fb40118ffe201c008817f0391070e47388670c1607ac201820911260a1c531801e818f239c4aa81c504be0b3426788bb115e214c30584f70b6207ac06387e10fd604f43ff882b0022023c0e381c31a4906ae45788e71066019c167814316ea35f456a80b10ad2022c0f581f7002504ee000898d0a6a06fc4738833115e182c49d8067059e050c5ba8ad5016215a40f5801380262014201405d80ba25ba063c7e1111a001406384b917d6240a02ec759001e0004078899d00721d640078001115e263419981ab0d4a291449188f300ba193429a8947059e2dd409d85590bd61804301800d2122376202ec5350666239c43388af0c16251c80282cf16ea1e4402e81eb0ae609661428004835715ac0d542098c1600140e2895483ef071400241eb88360f6431741ab899e14d40c3c8af220d061629a82f482c31d2c0c24039931a00040b0803912f626044c388b30b4a26142b58b95126614d44698bab127100e629a898d02c200044cc88b3132622bc4ce856b1af200e44a84161931a00043ac800f01e205820c2c6951301060e2e483890f55058629a899d132622bc267815d8ad6441a0a0c375218d04fe12f8f2e81e31ec4046cce922363b02000c96f132a00044c5402b8ada04fc2ee400186e603c44f289e3000227ac370802b228e277c4f5815d125e05842d481bf11fa234444189e513c61b840c181410ada0cc42f1853512860b3c387808c8307277c4f585a90b5627944f1864f0dc22b6c52c8c6082c3278c56f89ea82bb27944f189eb0dc2193c60a885310ce239c0c2815d12ba0b340c1825f089e071403681c907fa425452b880710021f840088287177105760df853513be01a44a140f1805600040ae816113fa061c4b28a170b4a2c4407881aa835b04f42f040f18cba097c0c182cd099e3054457885310ce22ec22780f103921424030806700221ffc40085f11d3e0f5430b418793fa285c0c381ab925e2e5a0c3c1bf00d20c9a0b0c99302ba00ac0008759001e05840c385a50dc22c440f58955059a097c0d5418785fa14e44b682cd04be061c0d5c183099e193c60a88af10a6219c22780f1152607240338c6282c300ac0ae80010eb2003c17e853902c2061a046c2cf0c9e1c4438985d504b202320c3c64f11fa1b6c56d88f10bda133c351846482c31b6c0b085a511ce17b4327862f0836133c4578d3114d105860df80690a6a25420aec373133100ae1b980011396274c4e789b713a2276c4ea864f0b4a1b84015895b207a0b3412f815d0d6e058444188fd125e1c5c6c48305197e050477b41618dc2057435b86b504be0b3432785ed182a214c4738617035622fc84d81c507aa1004446889310261f8400f8375050e0cc4153415d84c22eea015c9d5136e06fc37085a50c9e17b43518b9717163cbc497893104b2305447388ff0c2605740d64001932a25bc0158759001e1ec42d386a106e614e44c589930002263a046c14300ce320c2ee88311afa02c408e8ee480d322bc419886711b100064c68cf705fa061c44188d111e223f44cc89970f6201a4046864f041212dc25c84cf0baa15b436d8713117a097420d801f101e228442c84570d36058431888e511b609640fb800110990236327874b0fca3914046832f06624402104c6db0e2102363278bc104ba096427a40698f620aa42ac85690ada1e2418e81bf0c9e1d2c34585350ede0b2c5e0825d04b224ec03381431932295c4008209002617840588069105e023445b8d4085531f9415444f58db601a438842a98c9e1b6c389871104ba0964034418799ee3054457883310ce1b8c0c386bb11b20c9a0c3c4cf1a621ec43a58c190c9e18543f1855909ea1e2418e8187109a0a1c72282a8830f1a2c3b782cb05520a1c0c347e38b62061a371c8af10ce20cc60a8a11177623646a745a78f0a42143c3402b86e600ac4bb897512f625cc4be898512fe2604327856b1cba38ec74b805e80732dbc5948b948057) (ReplayFast.packedGroup 6 0x2b43b68a071422285481486b3173e2bfc5c140ed80ca0004078804b015a1db41728759001e0a3c19f82c300b62a3c0bb829b072a0bf40e3856b173e22ac45888af15521fdc490820b15c61dcc35e8f45124215ac3bb877301da0cf2105ca0f22622e520e3c00101e2012c4ce40f180ca00043ac800f01e21d2c3de83810f5644643d485c70e0209040e2898d1326071c4ca899d0ad636fc57f8e98838f1ef41c083cb07a20d0c8a241c587021ef40bdc7831c3503c60328cf7038e3db4078876d015a0714725817b0ad61dcc490891b182a2aa426c8987141e2874151864f0c29071e4c9898d00021d6400787c91c362d1452f821d133e1f2470d8559038e1e0c1b583d9125e22bc6df41c78f92386c2ac834507960f4c1b581390b4a2bcc1ec41c580ca28547f78a2280cb00043ac800f00ca2a3c19f81930336071433c8e130e7a38240f580dd0d86187c205800c838b000403282e5038a1d2c3de8bb4838b26340008fc70eb2003c03282e5051e0cfc161899d00b6264c0bdc56b173e22ac4578aa912421dcc26c8f8682b715ac2d2879714c22e7a032c759001e0194444800100ca3f1c4c68993132e26742b587d30cf2267c3748b95038e24bc39e88af1b7e1dba032c98d132e264c0008fc700ca1d2c3de8759001e0e043d585990f521b644ce8acd0c1617d42b584cf12de26644aa8fcd182e195c72588dd117a0a1414384b908360012032c065131903c64fe8a11142e285481487fc80cb00047e38065132501b66fa8ade80cb267c305849b0b4a1e4c497892d115e24744ce856b045e39745cf82a1118d010e2ab80d50b2d00064c7898d00da1d64007888902b603c4000806d227a1d64007828f05fa14e44cb899d099e33dc4c9804305d626542b586a91c961dcc490891b182a22bc5548d6f19c62e7c1fe803d15c225b44a8806502f5056e078800100da44f467b8759001e0a3c0b2815b13a6273c4db89d113b631dc4ec85a5172a1aa4079892f125a15bc2b88c15123a23bc3ba8335108e0c744058f4b112205dc105861882cb1d2c3dc8c3682b7265c000806d227a0ba40788759001e0a3c17e85391326010e2678cf702b6010c4ce856b09a61dcc4968921182a22bc5cf805b058a05dc30a899f18f618ac5ca404382b6010c3548a028087056c67b829b0d52133c4e38a231e9232041fd8793153e1ab4355892f125a24cc45d88ef11a62fbc2848d810086106c4058807051a22740b2846682b7133c67b89fb141e28347a6856b038a2e52036c98d01e21d64007800100da0c1429c8997132626644ca8f6d133a133c327819f0db62f3c60b88dd124624941fe84b702b6234c3f2898a8243048450d440193f62e4c5064305851e0d2c3d887870f12311c52f9141042e379c811406d81e201b418243d5989e3132036c06d0eb2003c000828f069610041ea899e8803001c2c38a5f031e408a1eac0f100da00043ac800f069633f44c989950016001c67b828f1c0a1a84623902302ee063c0b48e6716ba374c241847f06d63d841c883d9006624bc21a8c150c2a1934749406d81e201b4182cf6d0eda02b44ce856b0ee6246c55484d9133d067e2b5899c80db03c43ac800f00020a3c1a5806d17620c141ea80d5204635dc0cf8dd304420dac70287870ab210044c9876b1212016c5cf88ab1552267c1ecc5a507b110064db89d113aa276c649895a86e727ec4ff8c9312c10c163ac800f060a0002036c759001e00041a5828f00da13bc06e8de70e92382425d82130f0e1d8c160406d8eb2003c000834b01e20a3c1b9898d07aa035481181771aee067c6e9822106d638143c3800d0ab215144c98543051e1d243b1890900b6031c5cf82a7115622c420c8aa90fee0fdc1fc83d9142e283c036896c87b3126c3cd43d5851e382418c8025004235dc82643738eb2003c182c34b051e0ba47a582c3032a3824154c535229d0a9e2678a64827f35dc0cf821f1bcd02b605689d281e31d64007813f111203c2130c5c921e503c609f8261054e19fc30186010e861d64007800101e2018c154830505d609640128e411bb2299c254845e860b180c30087430eb2003c1478eff0582373c038834720c61044656862708fe3702154c0dd0e960a3c7a582e918b20d1c83185c70b921e8c01a831b0476090c0ef42a784c2180c3a18001027e018c0cd8759001e0a3c06e90631c12172415f80590a6a027a130c759001e000409f80f10e960a3c3a484ef1b76064c33f82088387008c0e1425d97262672104c6210c46120c82681c380421b5209fc759001e0004078828f027e19e429a81c304121d0c300860300c6037412c82310d8a066c72083471b5e23846854259851e418c06e8caf1c120af402c4209851e07dc104800b03262a2c0118fbf069203547338bdd03fa0e44018845f1ec108260fb81c903d507de010819b151507ae6e6802701aa38220e1c535000204fc33c8759001e291c0f5802503921d0c30081c30822131c0cc8dc1195a41ea0f5c28f1b9a373c161819b229e38220e4c6c31619071e267899d132e15ac26a41c589a624b20e1cdcf0d861044618413f8eb2003c00080f1051e1f6c0e28997133e070c4e789b713aa256c4ec85a50d4a195c09f41c38386264a0e2c2e902c21cf45da41c38b4a329c496891d133a06ae7e68b8282c31a041748b2c81e3)) (q (ReplayFast.packedGroup 6 0x139c04d869b0342139c10582f3852a3d0a105c69b041205ec0d090710eb21c3c2738e2f05e6082c2a8470f89ce05ec838874d0cce119477787ea83431a6c104817b20e21d643a681a10e1e1ff4401880f0ce60e3a407c00b16a631a40d98ec508fa20162158e9490071d6434d8dbb001a38bc400c42f14811ff60198e410e9a199c1c784d50c42187c0b3848103fe41b23acceab0d351c3e0d0869b0e1e19cc14a869b0e9a1dec38182470636150c7a1470f8d3608240bd9071001a19cc3a684a1884e1faa21ec28f14fd06963e48ace8343082434d874d14ce0f5431781a10ffa00340d286cf087a153c266867308560e3c250887d224a31a41fc8a8f063a1ffc7b6899d22520f644908c15206a32844c0865d12a512861c78c691d8a121c25284a10c8110f6019874d09561bbc22c84a70cea3b146eb8d4a834b1ff4533869b0e9a199c1c7912518d2188c2088ec4834308241ea8a670d361d340d0874709da003438786cf0ce61fac3bd863d0e0609045db82470bb20c4c2a6833f1d8a0d0421e81a505de0792387c69b034213b43a68a67001a08241ea8747099a199c387877b0a6a1c0c1238313063a26644ce8b21124222bc371c52d220d06861048a670d36153c2a880db006a068452e8f430019102e7bd899c834316a41ea874d20ea0fb41a087eb0eb20c4c33381a10d9e40321eac7c91c35026e018843320a6149404d42f39c82003477783f708ee165c6d28d8b03fd0826290820884171d343a482951dde2b9a104c69b04121d143028607001a03748388a670462297a104c2f3006600c4104869b0e9a19cc2158b3d094a082c1ea90710816002c43e8b531d29102e6dd8e2f14850f56105869b05e61d340198673071e082452f86e3209e06fc3a4828f0a6a102a105c2f30d361d3401980310ce62cf425286d9071e10ac1048a670ffa0034634887d063a3a5420b8483041638141ea47ff93b6281450e8de114450f567b683d513291ff6019803109da41942a742f38d360bcc8388eab05e641c434d874d0ffa19cc3f5842714ba00343a4877b0a86356438147fd85e641c43ed869b0e9a19cc3b787eb084e297400687490ef61c0c5db85d90b52035418982bb20b51fae323864104961c0a3acc74d0cea06d432342f38d360bcc388c6050c0e1d64317c69b0c0e181438842f385e61a6c3a6862f14be413c3a48a5d0ce61f8e2138d9a8f231c0c6a84783956a2812317c2f304121a6c3a68a670ce618bc3a384ed001a1dec38185a9176e0c4c1a68dd303491dee32181b702de40dc01a42f38d360bcc30286070e221d662c28b9900191c46533800c85e71a6c33a874d05e6297c827874914ba109c3888647036a4152179c69b0cea06fc104874d14ce18bc276800d0366190c381802f048240bc179840b9332262c4c68993132a263c4cf896f1276102c5cb47178bde3b62389c44103c918be3a4854f0aa218bc52e471194be0fb42a2864114e21c0a362c9d113c2283c792887e8c5f0fb406d862b8c8e387c32042098d36199c2ff874d0d8a1f6c838876f0c5e0e3c21585350c5621f40b3820905e918be34d86670e9a1b143ed876f20e217fc29a862f05ea0a3c53f84ed0e1f199c2ff905f041118be362869b20e2199c2ff862f1c821354310861f031a3e12317d0710d36199c2ff874d003a036c01a862f036a11942a786470de30fb400646c58d36199c2ff874d0d8a00c4019838f0dde10ac76184a50de21b8c74a8a67082218ac7608c688de317fc07681b31ef91bbe25584a70c811b8e2c28ec11bad185e30b8ebf0c3d1b1634d86670bfe1d3435e8a5f0ade413c2048fd88d7b007406a85f91f3e187a00ec55307e611d400e46b79cb200d235ac55701ba0c3c82e46ab870e00d2179c68b05e6388234dc52f00011a5610b8de68d0f17d434c46319446283450d89c7192625aa317c02f006636ec0c690168c573e145214619852e2c3a30bc6231a42232c30b43b3898a16dc3988273076615f42f44617852a0c4a186cdcd061a2e1c23c85528bef08840d145f1937225dc4f08a7b13d117662d4906f0aa1175639f8dc70aa116a653381fd03f2169e83a800c8aeb15bc30f8479004d15ce2ba89e28adf188c110861e87ab26744c5899912aa14b41ea877a8adb0e043d544f580621ed21abc357132d13665ea8772810f0a5c06e803500b20914081808689ab121436a44d3802a29440f28c6f02ce3ab418944b985de1f4c343876e893706f40f24467806200bc06d800d20aa07fc23b8fc482f71f240bd44658c06385a122c2450631115e3998729048209da227c58715d10c162b58304881701a449743fb8ad625bc182893a87b31ddc3ba86a91e410cd613581e4860b3d1c5b742a9933a2dbc4b742a39352273c4de894712f60c7c3c840018a420002146c5571c6a1542117c5570aa200c471a420b932a25bc4c589991c1a25520e3cadf132d03b62c38a5f0bf2065c3104065843e0692000c001131d012e4018b72800303b400082e50eb2003c147833f0586012c3e98dc9151e019407882a9063103c664d8d7681db012c3ac800f1112265c000804b169626344c9899d133e15ac26785350dd22e540c3892e809700043ac800f01e22a3c19f82e500961ef41c087371b920f2c0ec8ee0809703c400082e50eb2003c147833f0586016c032804b01da) (q (ReplayFast.packedGroup 6 0xe843e984b9153a1dbc75584f50b82144c04344f58ba2245c0dc8eb2874314bc179869b0cda0aa4303874501363aac06e84f500661bdc48b85110b2a2bc41d0430d88ee325c83342f38d3619cc34d82a90c0e181404d830d0b821444179430d8a661c3c34d82a90c0e18143a2809b0e9a174448b800d095a12c406e8d0b0b2a02c40dc82ef159e044c1d68e41061914ce34d86730552026c2db870f0faa16d434d86070c0a1d0c3a685330ede2b1c04f808700191c3e34d86730e1d1a7e847869e8fcf297c64b470f8d36026c297870f095a1f9a387c69b0552181c302874501360bcc019800d01ba13d61c880b085e70bcc578870f0b290bce17980350b2a00341d0c2430c310bce82282470c320032154c09b0b321a6c3a682a909ea19b4421854905e616ec06d813507421d1c6dd8c8906361dec18e8ec503d21b644cf899d03921e4475c8f2087431a6c15484f505e600bc04d85bb0b8a036c09a866d07421ff43a68e170f6b00bc3da47fd8cda1d340058db28fcf10b42e8479197b21e4a378cd7706310bce34d867305e5152e2a5845b1f890bce04d869b0e9a152401a87110be20bcc3a3902a85e71a6c179869b0e9a026c2a486f08553026c2cc869b0e9a13d433688430a920aa414a8b61006a16ec06d813519120c6c3bd831d02d21b644cf8793125a24744ce83d90eea1a845d142a98d3613d46dd843d1086026c3c8802f0b76036c3f3800d05520fb44228e41192e07fc61242a98d36026c27a879110861d343368dbb087a16ec2cc86410db2267c15487928f231d3433685490e221e4400680350be218623c8c74d0cda152400480350ffa1bdc31787d10bca1cc22a4c4ad0962190227ac09b0d361d3427a8791052a3d0c2a4880f005e04d438186730ef520ae4f28f550a11203e3a6803503fa0c6c3ffc6730e211e4634d86730f211ff62e88eef0c551f9e09981350fcd1e463c884f501361a6c3a687eb0ffa00bc48b85f10e22186477747fd8d3613d404d803501b604d421387b594ba02c6058831a8f231a6c3a684f5013616ec378c7110c5600d42f886191b5118be120823d0c8517c612182470c8513d634d874d013612c470e430d83fe379a105c6730d3506864ed8e6b13d5026e297869b0342210c04d87430c0e3aac06e8a670412155c720803308b218ba104c0dd09ea299a04dc69b034219b43a6820916c2026c01886f081371a6c3a681a10cda08245b082951086026c1b5871106fe036c2f887b504161ff43ff8dcd068e0c3426382770f22200e31e872c8f230c743a686430db21e423ffc295000e0c640b4902300463efc1f947fd839200740c98597020a3e8a105c00705d2062c10547b5852a19b43a686410c8e1b640b3816f06320c741a48a8b0f23267c3ca892d123a0f644ce45f18412026c0d08843052a1a6c3a6866d0e220dfc06d836b0a860c640b786430db2267c3ca82a9925a24741544543992e0fcc23bc0231929082634d81a10cda1d346dd82090dea1bbc3208557085e3f4a104c1a11086026c34d874d0cda1c441bf813101b60dac21e87911f52155c1408297089a00341f686411b36191c56086d9131a08244cf87950be22fdc4ca42098cda1d345a6861f039a1c643b741a18d36068401982090e861814303800d01ba299c2ab84770a861d66720862f8b2e07fc0838de68a87068410487430d36181c302800d01ba155c5338477006600c404d8ec11bce321463883908413068404d836b0d3608242a1862f0eb219cc34d84e7099a00cc018874d071e06cc0b38a8f08562cf436c84a51d2a0fe429a87ff0f2a24bc45786e31fe91d6610482951e861a6a318c5ef0dba0c3a2a1c209052a1a6c3a687490c5e0f542a182950b0a297c76081fb0631082604d81a10d361d34104462f81363d3c0d042099b7608243a49087001906860d087430eb218bc06e84f5a1d62e620d0c69b0ce6026c27a829503420dac34d874d0e220dfc06d87db0ede0b2c38787eb0c8610dc0d9816702de2d3418c8f6d0c620c743ba89991236249c55487fb17f6272468f896c8553262c4ce852d05511e4634d843d0f6913d604d90830d3619cc0d0809b0d361d3438887eb1b76036c34d843d09ea155c1f68a5c8e2318ac5788a890c85068634d87110d3619cc04d869b0e1e1d343218af101b60682387c24d0e05068634d809b03420a541b5816f06323b042c2801d0aa611344cf899513320eee36e86a30bde0c3e34b908f0f2906863a682091b721d3410481a10e920c3c2ab800d07da1e4412682491a95082627790ac83431d3400684ed0e920c3c2ab83ed0fd5026e34d809b0cda210c83883bb09ce3aac59882f3041206821ddc09b108641c434d866d0e9a3aac59983ba8de31bd459e4401880227821ddc84320e21a6c336874d0de21f4c104829516c200d406d83150ede0bc41dd8e768413210c838869b0cda1d3400684ed0412390423384270c551bc642190710d3619b43a681a1052a2d8401a80db04620c5418d81690de2008c08383f28de30da410582eb02b302740ac8136841714d461c41a1908641c434d866d0e9a0034276820903420fb482a85570dee03543218597047a121423e872c8413153c2a880db0de218aa0d0c8431c821a6c336874d0c8e190400686f71c3e13b40ff80db087a325c18b409b8d3608240bd90710342) (ReplayFast.packedGroup 6 0x7440c442658b52358a130c28f0a5213843a8842f1c16181c30282651842098472f42658b02424c006409f8a52266c0fc8a45105e104c4d685811d5e027c0c88264813f14642958007013d0646019841300c6290c2b7819103f60a5479a42658a5607e45228413135a14a42c0882f1d5e160c270820905f21cf413242f998422ff43808e2700c6054c3d5856f0fbe1a0c17c8830905f104c3a88669105d291647b88a4935b13842a88a6701aa0ef23cfc38901b608c20fcc1f9114909965c6856e83f31e7c75781f9082617242e388dd0a56364401a838304ca1d6c3af864d05960f245c38e228f3f07e420984e11a9226b483c90930f3e3f845c680630ae91e7e0fc84e1135a1724295841320f2054c84985c7051e23741c0833f062600d4031823b0e921e7c1e74a418bfe382a4d6c1f909c2104c6a4852b121a15544d689c9140f28dc4cc49c98ea219a443d49ad83f214ac7db886492231b6c4cb41fd9c0e311c3698c0f03f91a1e477868683f307e4452c529133507e62e485c703f200d234acdcd114907e60fc86ff0a9507e62e485c7006a23dc0fc85810a8215fc2e184e10d2a2444149807700b232bc4c28ad0922307e434a88f70a523abc4d6840710ea11140068291031e24441628a251e1126b60fc88f70a5214fc27088e10ea2224675588911db61d224c2c2cb0ebd24463a88eab16bd22467558be68d2b15042bf8529070e1a546e387a883f317242e380350a5223dc29581f9212610dc22288e10b2a06d4237ccb90ebd07f67038a4f1d4907e629484e103fa11bc367852909c223dc0fc8d491fc2238427087511d561d244888291056e0ae411e8243001a0bcc112845b212d11be270852911ee34dc3cf898503f2224423749858c9a28941798eab185111be2958f6a88d311bc23485da92fb19dc0da82f30c0e190a4b1c5eb1c1633da47bc52b11e31d6c80488e59302196c4be481598761e2a0fec407001a10dc5ed88e083f317242e380350b92171c1c381fd051e20546e688a5062607e40f548158a521384147840f212623847558e0a83fb07f42a5c52911c1102e48e840a877b36846a441fd83fa0e1c2e485c70a521d4440a87df0a960ef422f8ec511c90ef63ef802519b23dcc006829701ba1864122824304760ef47798cc88a97138420384270c0a192c1fb82430a9507f60fe8aa311bb14ac43241fd870e14a427086cf188e23741478dd315ae34dc0fe80dd0f3e00343a4860511c328943ad48dd870e17242e388dd11c2117c76088e59bb2229400648e189c2103c23c8e0f0aa92376004840720b2383c53848db89c215444868d4884c7098c3a087c117c20e043d686f921392366138819503cd232e5df800c913f1f0441984e10aa21eb437c90ef006a3524068890d0176227a463c6030322188245fc5f9004e1e2c10f8620917b1edc88e48b384e2079c110872c914b0a5401a81fd1ee20c4a450c2e71659227e1e6900b07a11c36623870c913b088c5ae48918f6e348a444c0d9051921ee2ff86ef184e187c0e1857490cb0b743af48598ea200c438948559436196c50641cd84de0f240e6822490a7282c4b489c51c1a260a426c7510dfe334c3d383830fbd211e3e085109087219448e8fdb1eee2832419c7b3216d20063028801006920c61a0826507911a56757857f0b0215040fc8fc50fbd127e00680dd0aae127c2538595037209c439682230d290aa63a886050551203e3a8880e905f13842ff84650c3e15bc3a48cd720ea296a407c6ef0c0e3dfa3fec14918151eee0a1893a8d7723dc55686ba8f4b3a1422f828d004638f23bdc1b50b291d661478fa3068e084c18c47138f5e04b414685570e1f0fb457e46b7805e1d2c3d7812d051a155c005860507da3542041c6fd01051aae3a587b919d51a7630287488b6f1bcc53b409f89c2002414b80dd21e6027c533850100b116d606d81588a870b3449b43f587161e940968557051a002400583f5180d1266490896f09322a6a299c5c715ed14461c18ec889eb1ef42e4838519dd10061498a7e845b1f1c11643a18dde0fb4315430d8d42187c7b6409b8d361d34043809b006217241c480db03062fcc66887b120e2055414a8f43062a139c2a183490a6a05620aac0db07121724017803104c202c4276828f0aa2150c7208be88137021c34d874d01361ee481d86b68137026c043869b0e9a1ef41c08bf31d923e3204dc69b0ce6021c0aa85c70b86026c34d874d0a2213d400484ef052e037401a82450dfe0e1c764831d0c3208c43d881e90476090c2f8830d0b2a17ac2ff85130a6a096420089d512b627644e883a10cba37dc44044019eda037414b84ef013e016402d8121080226745be89211246249c45788f30ff6262c34e844d1bb215645cf8ecd13bd144e17487128a23181c14a80351ee21bfc3bd44f5810e05542e3869b0e9a00d4179c6ff001a109c57e41558136021c34d842f09ea19cc17940fd81fa055227ac69b010e10bc00384ef01ba299c01a85570dfa116451d8758885f0e1c66942f38d360bcc30380870e9a00d437e8b3c873b258c1ce43a1939e401c4ea42f3810e1a6c3a68ea9001a0aa43888cd300690aa637e842f0c81026e043869b0f7616e46688af70d55021e34d809b05521814303808701b604d43da40878d360bcc33682a90c0e1d0c04d874d0a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d40c48e6f083217ac7f183511db226e21a8cfe30a6a264c4b783511ba21ec44ce43518a6a3b2449d836b0c3508d67f1823512e50bee04f869b0dfe1d2c17d42159336085450342fb8b92171c14b4215842a266a091cb810c2a184c6c08122842b08543ad82bd93321bfc3a885c90b8e196c4ca82978bfe33b433481b70c5636ec2138f00842b266c4cc8215146d098e04f898c842b266c37f8751042a33b40da8d08842b1d6c47282630cb60852131cb371385085659b89be831319dc3bd412387fa0602069c7890e1a1e12064ca5f0a8229c204fc527013d02f60048296813f027c419852909c23c6c05e80c90c662f843e081230826101c20780d3152206242a785571d5e09cc5a0829721de3e941e74123817a027c31987c117c203242948f1b1066138429582150ab23abc13983511682098c15e80350db20e143d583cf07961cf409c812305960b842b78557002e09f422584b50ebe28045058a1f0bc63b3c467426386a20a3c1c0879f1b220f3a10ac0bd013e18cc3e080c90a56146483c8be10a523c6c270854f0aa2316c10a82bd21d21bcc1318a91111d098e2638479218a1ccc2258275002d0856295809f0f822f841c0833f01b6207477487ad079e419400b86f90e423802064c0bd0a52027c78d883309c203242098407081e18cc5f087c101a606242a785571d5e09cc5a0803521de0a5c7d4800d07a23ba43d583cf0e7a1d0410a821f1e7a0bb417d41898f823fa461384c316821ca413986d681a7098c04f40c9817a14a404f8f1b01a6062431987c1057a1bcc37c80c91d5e00d41c287ab0e7a15bc29582fb93361d7c3ad89951fee3992064c09f0df213842a880c9113d0af604f87c1219a434c7578273168200d214bc8890069099e13e85568313034c05e809f0c661f041c087ad0f561be43a081891d5e1e7c01a40d38a52027c05e8be10b4d02f606984ff0179063e0da8153802a0782069c0bd081e027c2e385c902a600d437d85291e362a94069802704ce18cc3e08582817b054c2e184e1017a0a4c84980770a5615046578058817b027c2e385c9006a1bec29480bd013e171c2e48153006a1bec004852909c2063c31987c104da3c6c63f845f19cd063e004809f106603746ec8297070e0c5422f84c708f21cbc23b41539d46054c2078407077a17242e38529001a0a4434a8875057a3abc0c78f8f0b4d0af62e385c9081e101c006869510ea0a44209809f106614a4552852b194636747f28add0586110c0c5872f05f5054e2e485c7006a0ef483c85c90a56054c294809f057a3abc13383e10f820e0c1a883ce857b0ef483c85c90a56054c04f8d490c661f04136838307a20af41e746578ca2265a1decea3013e1bec1de85290c661f041368f1b0b07110c39843bd9d46027c37d8529077a02f62c18eaf04ce3c6c31987c107061cac5c383cb079e02f465a46338a52169e46e899a8a97077c637824e877b027c29483bd1a9207e43e0826d0706364a2a2c65113290f86432899a878f197c4b342f9970e3a9215bc6b30bda37743b942618d06300a0fdcff712dd07e64cd819192de2cdc4c5409f8a4e14a44cd85290322104c0fc809f05f223842948413081e07ec426844510ea138427f82608567073c0dc42618ea2153c7f98fe9184e3ea41c587a7101e2a441d881fd85260b0a0fdc87509c216042a8854f10be07f20c8c2f9013e07e41f081fb20f2138413080c303221cf42ba856f1d5e153a0c8c0c309c244bc0c88eaf033615bc3138601170e232a0c8c4e10aa2064486942618ea227242ff912f17ce245400641fb8a9614a41f086cf013e0be429581f909c21d44426851903f63abc2bf82b30dfa00d446e8351070a1eac15b854504c2450c101809d0ebe04dc65c83c721310ade2ab80d911210ace294884d0ea213843d387af0fbe0e141d883ad100224ac006904b121507ee3a883e1013e0be429581f90a5213842a78551212643a46a48e3118b63aac3d587490fbe0a4415982b720ee00341e48645084e09bc0fd43e183f222f446e42f98a52266c17c841311ed0be604f81f90a52138452281890ab23abc2c08295018615bc2f586030c02003401b82f9142628645008983143e26c456186db0d4a0a0c19489211246249447688e711e6234c0f981f50d2e11342ab80c11f2614644f38d191c9228fc1f08bc70c661fb432b885085f307e452281891d5e027c14a80c30ade180c2708601001a1d142c0852905f20a3401885190a56140469d42f98ade180c39e82950a56316c66481970c4e2e1c10e82f90ebe0b2c51383d30f420f2217cc7a70f5e1f7c1d88383037a077a14ac6690bfe15ba13ec4a707da0a32130c00b08be35b42538bda83f714ac3ad8017173506465fe812d0f5d062629588da813f07e404f818920d620bc0fd828f1d5e0d1c3cf81d1032200d20fdc1f90312027c209882f20d60a3c270854f0aa2352406d81fb004a0d1c0e8819121bd07ee32284790b4e064c6de4189914a027c0fc8261080e103c14a86cf03123abc2818fd48313103c6e68407051e14a4270854f1f3240e4132845f095607ec0c78c21062608946e7873d0702062413e4295813e09842078dcd080e0a3c0fc852909c2160445e8e050a9e3e6481c822108be12ac2538a2917b628943b04261813e14a40fc826111c107461c390b88313) (ReplayFast.packedGroup 6 0x13bc27687470ea202943d786d91812010c72f80db0f6a1e7c56b831b062a09ec0b4816f069e16d4091815301d609ac50c83c7141109ae541886912d103ae075899884871d4405287af0dfa082412184650cd217fc8218287001a102430b42438ea202943d786fd04121b64604809f0086397c06d8eab0aae2b5c146827d0e92090c091c1231331090e17b8d9a8247193433b80eb8eb6214a021c0a5013e010c34d8cd3049203ac04f869b0dfe1d2c3a18c0481d700cc04f80430d361bfc0528cd304921d2c017809b024633b451d8a771eda08fc1c1836b051a03047ae86730e2216543a286071312262c4c986730a6a267486d8849124e24ec4b787fb01d6144c16589088087266c02180a5057a2f8413580c3132e090c14b40c9923a26244ce80c913150bde72d8264857b3a0c135c26b0ea6139c021802f0066029466986ff0492048c113c7a5085a2a9a021c043070e089c37d90e7131d089e4cc8a35044d09ae021898e844f029421789968087266c11380a50086030c13582bd17c2265c121c60b0eb61d7c43286590596289c1218a2b05e7005411542438ebe0b2c12142bd844e3a0a135c227052d07465c789948087089c04f81d1006602941c3826b0df63c6c3d7873d0e7e0a5c15e82d50c3e309c240804285ab1b4436180d50ba90af601985d90a9e03546138574852f1d6c2a2899684d7281c113c1d1014a334c4268383049208fc4cd875f10ca0b2c7308a2c83a3029413582bd03a23edc4c541d1844e0744052826b144a141c04f800f8eb6003a0e8c0a504d60af44c583870f6e0d143d5874103a109ae37d8f1b0f6609ac69c8296857b266404f8507044e0af451b800e857b266c1c38395044e00cc05282bd05aa091c30c80630eb60bcc32a8659050e259a179ca110cc20a1c4b242d5811a0e1c01987af0e7a1cfc3a0820903a21e041a7877f069a16a481c8e8f0c4a00340b39081031a09fa15ec22711c10a5e11f872b089e310a132ce311df1074613281d114bd0a1e34180ed0d7909ae37d87b30f59048e00486050246192a113c0a519a6092460486ff0ea2085667681eb8302266a0c7c5ef115906064cc814590f22652091c4ed07da390a087c6670bfe18aa052c0a51d4503262968ad2814b027c06480a50d361ef428840a5933603241c1810f0b86029409189e3146a2792052c0c907060294087cb4b0df61f041368f1b18fe1cac4c280a787960f447628a91044603fc1b340a58246027c0648395044e16640c0818f014a27fc8128a1b14221d6c512865912ce07ac45c88cf1a8221fc2ee85db0ebe107408780a7028907ae2678aaf123a33845cf877700b60c741508f13146102963ad86550cc227f450a8ff912ca343c4908925115e22ec4698b9f1a821d7c2ee805b014a0224165813918da252a0c7c0c902463edc4704181813e275451a89d28247048c4cd413d87fa19740c08de48247032437f88470ea20e0c3af875b05960af40918ced036a332a091c64d11ca331c091886905a9048e13481b50a95032604f81230df6032434d874b136a1ee43368249047e165421d8b508193170c4c7818f0b86027c064800f02463c6c2cc813d03d60a6c4c6875f0eb60b2c4cb8b8f0cb2090c2fa8214848726fc4ac826b0332079c00a8864842b264c4ce849d131107ae04f818f0b8603240c8800e827b063c2e1809f0192003c09180cd819a064206ec9a1217625ca064c5c3031e048c78d809f0e0e089c2cc80c901ba28044f389c51426275c50f85f50ad6133c09e8983042a282c74c8921124a22bc45d88d319c621fc2ed87e5083a292a09ec56b1426279c5b78921124a22ec47c88d3027a21fa0d8cb8f13c1037609183870b86063c78d85c903220a3c06e82150ebe1d6c1658eb704d6219405080151cc223640f38243036207ac1898023057e2f2212ec9d3171e274210ac0dd0b92171c03181c903ee1a540f5413d883610741438285147e1f843f2813d114615a428740c9870e032475d418f82461bec2e485c70ea2063c2ff8db5052e08520c7c751013e170c0918599031e033478d8b6105e603744ca898d0536097450089e7138a287c4d885ef0939097614d87510df60bdc12e8419196217ac4ce875b0cbe25844ac8f69093a255a17bc189083209764c7887f21ba22e206ec6fb070e037430c8bdd04763734263872d170e11e46ec418f82463c6c0c782159a12266a0c7c75116c209ac0da8215031e0bdc77942158df631bc0d1824f04421e8c39541239332085417d812304ba255432e899484bb027c2cc821501360bec09185c30d360d4429a898d088232bc32686ff0e960ba45d0897d0f6213bc1498f6d01be016402d898b1326263c4ce832304b91106326874b135226844d5893d0cba050c4ab88c50f622e821a8c3511319048e10a82fb0246266217dc09f0d361bfc3a586670bfe340c17d8643036a06dc21b8d208247085404f869b0b86171c2e4809b04c60d442cc86730a6a11044c589950e96264c4aa893b0286048c76487b1133a436c2b580a882471a8c2f7836b0e22083c7558883110e00dc60a88d30245110610a809f0d3619cc37f874b01360ba45d0897d036a062422081e30f6213bc14981771eda258c4ca86150fee248c4c4898b1bd626721a8c98906a20ef44dc84cf04690ef64ca896f0d7625521a8c6ff0b32)) (q (ReplayFast.packedGroup 6 0x21f413e85851fba132c74a42b7814a003c3d88cef056604b427a8287013e1a6c51d8af718121d2c04d80431f520fd42ab8e31157a3a52159c09f001e1a6c05287b115ee010c01a4287813e003c34d80a514761ec457b8cef0c6e2a1c31a812d086e0a1c14a8a5f00390a1e04f800f01361d2c0528cff0f6233bc34d8a3b0a6a26341b586d918122624135899284fb1e143c4889d1ec109ae4c58999132a226449d861b12de2af44aa8c4d110a083a113cc4d12ad07ce420850c82ab28645098a0b144a0ada007c00f1335026606d828c801f0294007809902aa3a245fa81f30f823a0c00780a502aa089c04c8e890d61089e04c800f02aa02947448bf503e61f041138aa721ce0eb41d880310a4639fc5b182c311e1098e4ea887913a105560aa80990062003c3a984e7014a089c13e800f014a1d4c13581550132098c87387ab0df21f7a131c75309ce029435a846508ba098a141c5ff0cca190213ec38120e23a42135c00f014a139c3a9822704d6026401890ae84d7027c00784e702aa029471780990062010c58084330dfa20041c08bdb04c7010c052809f001a299c72081ff20c61f9c6f34227801e10a404c41f39d12317a0aac1551f6e0334007415582aa02640078753014a29b4018804303e63a2488b85f321cd07ce0aa80990062003c3a984e7014a10a48574155801e026429987b7019904ae0d98cf28133029400780430ea600d40f987ab21ce026438087c1019b148c4324099801e139c052809f00861d4c01a81f302aa09ac7748e3321ce033404c85ff044e35745608fe902561e942a8800b0cd2390426a864708960acc3134227885a003a04cc0cd014a003c02184e70ea600d40f98155013e09ac774842d013235745608eab024a025c09587a50aa2116c2cb8107020a1d7c47882cb19720b241e481cb18f108264d78879135507ce2738131025a099c55341558086003c87380a50ea635d438080cd09ce089c021800f21ce02943a98d750e021eac3db803508622b0404b886481e3265406acd5513310336007875309ce010c052809f1ede439c3d580cd01aa1c043e0803501b60554005828c81ab003c052804309ce08247b7809f04d600d406d828d0aa2002c7208466819b0294021800f0ea600d406d84e70aae09f4560809703e62192031c61f10f62d342b784d503263df2007c99b131e033405280d50186003c03180431d06098c4ce8297099e1d6c4cb85f50cb2264c4aa898901e22d0c4b7427b94a2059c0de42438486264a078c27505c22aac52381bc81ab02940078063019a0e04838804304f6266478d87c10f561eb439e873f0df20a1c06a82d50c3d03561c087c10f561d0404f8283067e292418980d501e22c8a143c09f184e155c2a780d51c590a0e3af82cb1996265413a8b8f09a63fdc4bf427b819a1c1c74140cd814a018c13d80cd1331094e2f78e4a819b263c00780a500c609ec1318283019a094c4c981450ebe0b2c2ff84cf0ad6343c60b892107f222bc5cf875b00b619344e48295173a187c36a84d51b76211487c4253814a09ec7f189930ad63e2449088af11761d7c3ad864d131e133c6b788190bd618344ca8ccb008602941438e5f04a50a1e66582cb0ad6027c2678d6f173e0fe402d910704f61d4404f8149002a31b4044850d08323bb42258dbb1c65094e3a880eb167903361418263014a018c13d8751001e010c61086fd04a60cfc14780cd0069094e4c780a5070209ec0218287132615ac267875f199619ac4cc85ff182e0fe46f482530c3e15bc26a429d923a06aa143cf6d132615ac3b98921115e2e7c3af875b132a23942f7829d1c950a0e007899c84a7154400e855307e61d1c22284790162094c18d427b8ea21bcc3e087a680c7018c4cd426b8ea21ebc3d586f30fbd02364fe8b8f13f5018e04f800f011a3c6c031898f131a0a5c4cb899d131617d4267852d13122b4c59b892112de22bc40c875f10ca2e7c14082cb1456228402d81991dfd033606d83890629018e046800f1e36029414b898b166e25bc14780630ebe21944508a2a80c7027c3a180630c06438a046c0cd008602943a8808d0106266437987af07161d443af875b0c9a1c4c3a18dbb0c8606cc516408d8ea2029404686f30f5e0e24021875b1d86262c02186f30ea202943d783890c9a00d41548995166e197c4b78955024636ec006849f20c5090e74c8994819b28dc00787070fbe02943a887ab011a05143ad864d1316010c1c5875f0596289c5158a47156236ec7d4408d801e1f7c05287510f4e010c0c18e5e801f03340078b4b1331003e04f808d014a03347db8707144a003c0f9c7b707020d143d587870e82422c52f8e1a819b266c0f980cd1331054e20e815283e728dc046c043014a1d4404687b70f562bdc872416f863e0a0c1b681f311d63452046c99b014a010c0468751010605bc01a875f144e28b42ff866b01da11ac00e80d10bf105be0528c0903d5054e2d1887e81d71d4433b88590e8630046dd408d8ea2010c075838902a602343d08ec282a703ac1c480431cbe029460480eb0712054c0b78a191386282416d896682df266c0528c0901d60e240a9826b0eb5054e3a88043014a027c33b8035167a0aa421581230e860bdc58941238c0e06cc1c740eb8ea202943d786fd04861d0c07586690d7a413c52f40eb8486) (ReplayFast.packedGroup 6 0x545d082f705260a440ed80a1056a04c40a483cc85ef09d41768b3f11420b3651282878eb63de20aac57313d5054629a8523050e1d5c00a82ed219e05440f283bf017e09a43a0873d165a2cfc7d682c5031609d41d483c10a6a14ac1438155006a148c0508009059a32b46b84155944a14c4291873f0e7a024c0998757001a003c3d684730db2106479d8a251c721d6c0aa428785da433c00a815103ca0efc2918531017e14ac29a826904ea1d04162818b067e0c747d68b3f0e7a2cb439f875104a60bdc01a8093050e003217bc42b097e09942ca844b0db212c41fc8e851e3a3cdc66188551c721e420a8c2ed0e820b140c590cf067e3eb459f873d165a1cfc00a81cb02a214d429882f70ea206d431d863f08e6003415e8393006a0f4425f87d905f7112c2418cbc85ef0bb43a082c503160bec01781bc82a30bb43a082c50316433c0a8814907560f0c29a852305ee06f4019824b0eae003c2e787ac869b289478e42f7802a0bb43a08fad058a072c0a88149219e0f0c291852b0e7a2cb429a8751036a18ec31f8253006a31fc17b84bf0966112c2cc83f90d4d0c7e21a800901410bee17680150a6a02fc28a85310eae06f400780330b9e2f8416ac8e113350b3617682bd219e1d0459f873d165a005413a8269077e00d429a852b017e12fc51285150a623ed4225426b9c722672129c2ed002a19dc78582cd04a6003439e873f0e82109c2398fac84a70bb400a86771e160b340068605084e1904323824b04a60bb400a8747051e11cc54882c9032a072c013814d017e0f24098839284a70bb400a86771e160b3400684270a6a09ac5078fad080a112c2638252859b14d4176867704d6283c00a8293057a2cfc1618fad14460c7416681b5006a12fc215844b0a6214ac29183f9140a276c79c856b0ff10b365118a210cee3c440f28a1d04a209a4359865b18a200d436c8eb0857b024c159c14918d90a1e213847284fb17fc5fc426b83323bfc4354253944221e450e423789c61394006423584ee08ec11f8312844f0d543e48786842b1f1c3c387850b12293a0cfc42d0c55060e3a68b7e82df1d34676410f99562ca480e40f58bfe3232075cca7133d0366007899e818717bc3518f2d1629018e43c85ef162e2882007c00f0a5e018a052c21d04460f3a04fc19b0c41020e335846a80c7266c041800f0b72036403185330186027c05286f907661eb2052c0d900c614cc503409f8106003c2dc80d900c614cc8708a0680c703ac03180d9013e003c2dc80a50e7e00d44c583852232052c866875f05960f44390827321e103ae04f800f00c61d44052c98b1a2e00d204fc00f072a02943af408380c60364041809f006a266400785b91e36131472c86f90e521cc439f821d0afa17a42a7855101ea43b2041ca37013e020a06cc00f0ebe1f0c052c53105b9027e00785b90712036c0c185d50e7e15e42a840838a6600d2031c99b001e16e4031809f0106030c50386fb0f5a08fc629409f9336018c00785b9070e1eb437d8999001e16e451b80838ea21bfc3d340639336018c00787bf140d018e00787bf0b721d4437f8cd304920852021c14921ad003e052800f013e1a6c2db827d0e96026c06c86670bfe21ec02184e70e92153c2ab80eb2255010e04f827d01e2027c007869b04fa02942db80431f9a2672021c0a5001e027c34d804301b2020c08784f51316027c007869b04fa02942db80d90cce010c041810f01d61d1c2ff874b1b76089c0cf86d9099a042c04d898d133a1dcc490892310ce23fc4c4816f00c626641fc8c1682df3f8c4cc8323131e264c4aa896f059a097c68e816f046e32fc38a42278bfe06cc0c682610c4205d424182170da9067e052800f013e1a6c2db804301b2043c07584ef09da1d2c13e866710f617fc3d78ced1ec2449472084d50c41043e2ff86670e962cf4543810e81d7027c007869b0e9609f406c866710f617fc052854f0aae390426a80d11052009a041c74b013e026c34d85330f7a020a06cc00f0a42003c14384f504fa1d2c04f809b0d36029406c8cef0f4e0dac3a586f31eda262c29a899313321b644c680eb133a436c49188ff04d6089c4d540eb8de63db44c686730e961dbc165898b0a6a264c5d08fe30d1e08d206fc6751741036613e809f01e2027c007809b04fa0a1c27a80d909de1d1c07587a1014a094c29a819f0ed6037a129c09f001e026c13e87b9050e13d4129419f806202740ac8137004604041f940d984fa027c06c80f19326067c4c640d9801e1ee4052809f04fa38bc075828709ea00c404d869b01e20a3406c800d1e860a44129cf6d0a6a267424c88af1eb21b8a078c6d90f72109c30283f7089a406c49188f301e108d64d289ab04a626ca075c00f013e1a6c33987b9050e13d4018827d01361d2c05287af056603ac1b5812d0e8613343a384ed09de190c8928999057a156480a83f300460d9481183bd04690af615e85350ed630e215ec84311022624489896e856f3efc81142b38e9600c404f869b0d6e1c4a143c287001e027c34d8043014a2bdc01a4287850e003c04f809b00861ef41c54287801e1d2c04f869b0086029472f87ae84fb027c007869b014a1ec46778af7056604b413e86670bfe33a488d801d170e238a13ec2b3050e027c007869b014a1ec457b8cef18120adc27684ef001a))) (q (q (ReplayFast.packedGroup 6 0x398412e82c28153005417681d90a6a2894143801505da06c402d81d90a6a289429880530a56148c63681390151023629a8f1b011902a63ad80a11432275c4fa8a1f1416279c3598eb50b3602a4632408d80a60bb40d8805b18da05241d88095002a07740c5808d03ca09a4166c00d056b101415a8034811b014c17681b100b631b40a483b1012a00540068405011a2bc415ac4230569023600685350a62014c17681b100b631b40a4815103ba072c12e824902720ec404a801503b214ac29183cb04f61f64125891706ca131c39683ef07da1a84242854f1336330c1a68e390ee6249446985dd01190926291853104f600cc125824906c61eba12ec1b100b607740e5805305da31b40a483b1012a00540ec85230a620eac1e1827b0066092c1b18c7f0f5a0d5a0eec05305da31b416483bf14a106c6176801503b2014c00a82ed03ba04e405f80710a6a06c420c825d059a0ec417682750d1239841b28a510016449212ec1dd0272148c29585310a6a003c1c582750d1209721c5ca251e7628943ad80a11432275c4fa8a0b0d6602d457f8c648363077409c852b0a6a148c29881b1001e0eb412e8275144a02841a6875b0d26275c4fa838b13cd0eb6326868901421d6c4eb89f513ce3ad41c5c59b054d09761c5827a8363148c29585310a6a06c20eec5230a5614c429a82ed002a077420c843f08760764741827503621f04619827a836309744f381b113c5097612e89d7143e0bee5008f330ad60a9a12ec25d0eb6023426782fb11722abc27c90290ad6194450642fb8d8a21fc5c785a5142d07761d883ad03ba00cc17d43b180a60bb403c814d18d90eb601782fb8a6a3c6c13d82751d050a1e007828684f70bb400a827b03c9077629a82ed002a07740388035012a09a478d81e51c3e3a0c26382fa83bb14d40ee8f1b006a0e2e029801505da02fc1348097057e29421b2c2ed002a23641c5802683bb005417681dd0a4614ac29885350172076404a83ad06ca1a241c543ad8a62148c1b1852b0a6a005478d838b04ca00346dd84051b2e153a1c5c015098e112c1c3c40500190db646c802686cf06541378a5086cb0284512875b13ae27d44f38eb5016a166c3f941dd8316077401a43638b9e003c2e8431f80023a3c78d819503b504ce2428592816b02cc18f84f88167134426789dc814328044ff887913f5024e0c5829106aa3c7a036ca9121fa009a029c2ed002a14d429880b30a56148c03686771e16098c050803106c60c741aa8a9100a6024a050c01505da01b433b8351026602cc0a880b50a4614ac2988535006a10ac1b28a9101420b240e586470e8a3eb2050ca910cee0d4401a842b04c602840048293167e105c1e9844b09861f621b2c06d0cee005402982d486a306d413481e481270224049800d1d56109c239844b09da131c1a84363816601b433b815105da005478580b50592025c01a80930262003475583c9084e072c32342d588560ad625f844a80a702cc0368263026619dc17680151e1602d4291852b0a6214d420284830902003414982bd00a6013c59f82c306c619dc18e833f056a07940da839307a21f645408cbc856b022413a855506a1098e1318fbc826701b433b85230a5602cc298853501120bb400781330592294418e8355152209d41a8826388222ac2099c5350a4601b433b80b302a20bb400a8f0b0a5614c40cc82d5063a0d54548813304d2072c15a4133801e19dc04481e5036a098c1c281331dd20d4679482f7124222ec1a8836510f227d44f38d7314010d964f989ff1ae627921a8c9ef13f635cc4f04263801e00d4728842b097e112c1fc84830e5a3cdc7938e3905ee098c49088af1e190b5603686770166054417680151e1602d42918097056a072c1e4838503fa028215acef1006a024c0068eab1b6101b603682ed0a6a02d400a82b505a90d3650a8a0d171e287a16ac1d905aa1f0455f42b580da003c00a82ed03b202d42958535063a0d5415a81771e360d3413a87c11682398456c838515e10d36512875b1a3628644eb89f5143e282c57187f51acd0ad629a8f1b05690bde71c8776856b02cc176801514a2078c13481bd05220b12036c01505da02cc0ec8535056a01b416483550599076634185d680db0bb429a80b30a460ad41a88199069a0b345488b3f0526028409887fd03b201b417b43518e8a3bfc59f819905990ad605a82ed002a09d43448e6114a2059c0cc82b515220d3426383f10c110d360c58199016614d41a6800d06ca10141a882cc86cb062c1a6800d0a4602cc176801506aa2cfc3a380a102621ff40ec806d08e50d4600a8689098e01b4225434d8332148c29580b30a6214d4176801505262cfc1668689098e01b40c5819908960fe42028483001a0a4c59f834d04ea1cb40f2824b03790c7e71c855b13ed0bde2918f15031606540cc8535016602d429582ed002a2a4401382b5021209d42ac8a2505ee112c1fc83de85ef148c29884cb006202841498fac856b126c04bc033005e09a40f28af1079102565488efd004d01b6176801500da02542148425012e003459a803480db0bb400a806d03ca29440b381bd006600bc18f406d8832022413a82b507823c4c87f85350a56289417b85310e8e0a4c1478c0d001a0fb47428cc317be0d3c51089d7142601b44f3434f90f2266215ac15105da) (ReplayFast.packedGroup 6 0x27da026c52f0e9a055c14186f30cda013452385ff0016064c5d185210d821b6436180a115161a8417582911f7e058454e89930a52267c02b914f133a07942cc8553198907963c9892d123a2e0c4c64057858e3e8c18e898d203224b449a891d0ff62e0c02b41578bfe19b40268193086e188a026c04d0e9a19b40ab419f8166315a0abc409084e2ac40ab40cf9286277c5d589b8809b17fc336874d001a0a4c0b081570a5214bc21b8d070e9a19b42ff800d0526058402681570ede0b2c59581f7153a07240138073086e10ac21d8b4d0576067c01a81b9019e2cec0fe81e5026204941888209021107f62778e0904d609220cfc62f16a1055e2ff8156809b17fc33681f703fa19b42ff874d001a0a4c0b0804d02af2d5c14140e5936e050c4a04057929e25ac4e380e5136501363e887c50cda17fc3a6800d122a0a4c3a484ef0b22067c3dc8057009a133454e82510a6a055c084834904d6330c2ff898d133e26746f68caa84a317fc006829302c200bc0dc874d0bfe19b43218719086e187a104c559049107f63688b0d004d067e33685ff0e9a003459881fd0412067a124c9931316267c4ce893b06762622104c5ff0526058401781b883fb19b42ff874d1531079614980cf1f15078e51191330f25077669e9001121d076e6948992836306c449341d9837a329a0e6ccab037b24d40d8c7fb132625bc49d898b1a2226220d3cff1004d068e0bb82ae831f3ad44eb40b9850a17f444540a18dde117a04bc7f11136133c6a08509183e000c21040939c7e3e72042c52b0a4614c405c801505da0d4401a8149010a09bc528821f07a5021600a82ed06a2014c0d381bd006a04b409a83850a6a018c04287430c0a18e414680930895021602981a7002a0bb41a881bd006a04b409a83850a6a018c042873f0c7e0994225855701270fe46618ffa810b014c0d381a314a20ea400a82ed06a206f401a837f0262052405f8385017214d403180850942024a042c05b1fc604b409a836b004e0214004804d012e190420c81b1039a02846618a5f1cd102860508a0f13d618b40c741cd93ae282c4f38f330e2d06c60d889d7143e0bec4f341b1933e02847a288791e4902867c088bb105621e436240978db218f4132844b09062d4c3c685530142330c0d88aaf012e02d41048975139a27641ee89da837b07940f1826f0345069e2ff81a70ea20e1438841a79c7e00541768351006a0dfc0d34093806a024c00641a7802a05442ff806305da0d440298393029204c409a812d017e016c006806f004e0484208844b0832069a0d8c92d0f36267a0d3c4110bfe09f42ba84850aa6330c0d3892d01d5069e6618aaf123a3e444c98ca7016a24bc4e589cd11763c0a05cc063002a0bb41a88053076a0edc0f28a51006a04c41c28135025a14d4298852b0a4602fc3ec80b9034617fc0908093224a054621384090895048601385f9161902e602d80250042065c0428009009a39e4225841908be155c66180b9117224b441586c5194e21e451040b9955e060404bc9d71d6a02cc27c4063802a0bb41a8805304ea3c4452881b3006a0524031809700420884109821f032e07341e9813106fe0e143e687d70a56148c05f805b010a39e405c863d087622ca05cc0090b2e112c25a836b1b5e267c6618797125e24b449988af123a234c05c89d9016a280a05cce3921a1025e00a805304ea0bb47888a510366018c0a480270346024c89284270812112c04b804307a604c408180be812f1c9413e409385da01bc15e40638046009426381a308221b44401844a80a70bb400a80530762018c33b83511e16024c013809704ea3c4452880a9006a052405f807106ca109c89240a9898e0b5437a84830e59025e2958535012e0ec404980270a46014c031801505da19dc1a88531015201c415e803504c631b40a884bf08560b5413283f901720c741d583c3024212cc79b85990f523c9c1298f7b1652329a090c01500c60ec404980270cee0bb41a880a900e20af401a82d507f2098c2988535012e14ac29186fd04a63cdc793834f225102e617680a900e207f2054c3b10126009c03182ed002a19dc78583871b520ec4049802700c60bb400a86771e160d44029800d056a0acc05c805b0762024c013801500c619dc22584b50a5614c45588265012e0bb41a885350c0a0ad45f3808d0e7e13b457e86470db202a415f81cb07920f4c1c287d8815314d429580970a62028403182ed0cee148c52882c104a20c747b681210e2a23f447d88af123a02d417b89d8812f0ec4049802700c60bb400a86771e160d440d8809700e2003421384050895024e031867706cd018e29a8f1b00c502363a2874707ed018e04683550762148c295853505da0054031826f04d2009c04b80710172024c00681b1080a0fc415a844b07de02a479187b7070a0f32054c2b903b5025e1aa805305da005459f8c6d21fe0a4c0a482cc80c7023405483550762148c29585310a6a014c176801503ca29440d38177033206540c58027012e2cfc63690cf04f61d143a3829302920924006891708e6106418f8cc3144a3cfc5ef86a300c5025e528818b05da00540f2808d06aa02e404b81bc83630d5423e847f0f1502a61aa83b10a5614c417682750d122d2c574909f061211f42c9408d8a6a0bb40d8805b011a0a4c78d80a904ea)) (q (ReplayFast.packedGroup 6 0xc840d9818b0d9e0cee338827503bd0cde03b84e50a090c8613781a7090611e4190432d83160c86006860509c62f9a0d3c2e119762a440d3426f85220a4c006840705260a443a2800d0e8e0cb4137867715621b3c13a874105260a443a2800d0e8e0b84548842717ce19041d08719064109be33b874105260a443a2800d0e8e0b84564840715620cdc369822104dd0cde3a38745065b11e45f3426f8da609bc0ef81b5084e2f9c32086ef0e06003c230432187a6049c053431f9d8a0dfc1e74285885632c20e6c78f19860a6c0e6403993d20a144a1897712ba2dbc6b58038862327ec32e896085f7172c2e6842d0313062401a42f793a2196c4ea42ad80fa009a115c2e7002a1a0c0cc88a1148e08ac1568b4c84731e4c11c879685d71a0439b42bf8d062c1215ec99f1b46263a158c999132a193c4cb41bb9f061ea425887aa80f300c40718d3a80e30ac4038800700f21f1c0dd82bd00f20d2c147807100920afa15ec28f06960c647048021004a085c2c98e048567324c4ae41bb80e201e4147834b03750ac603880790f62021c15e8a671bb234cc84941bb80ee0afa038c0790f8a01c4147834b0376381429482b105660b0c166cc4701010ace03c82b10a52026c0dd8e050f8a0a3c1a582e90566311c81142b39aee311c15942b180f20a3c1a582b1057f1dac16142b183763814366834b051e14a404d807900e2453c704800b1d161d8c537852109e1084e343892c837701e43d88071051e0d2c3be82bd1b1e06ec61f8213169106ee15b8169042600340dd810501c20b0c30087690ec60fa430f41bb801a020401382c31b1a12043b481ba80f30d2c3c482b100f2003c15ec581010d0ac61a587870f121214158828f000e038401384bb0092372a070c021020a363203cc34b0f0e1e2424282b1051e363c10b8c3f004e0adc08281691b1901c6147834b05d620fc16082c3013601e403882b30426009c0708787090a1e22070c28f06960bac1618071058220fc04d8079056605a410987c90f6231d414780e1048a0e445ee42b3851e0d2c15942bb86320ae6122816918d50ace7638dd285630a3c1a587870f1217e436680fb1f7e064c70442af8f620b9411383551bfe14d429782af079a33bc0808cb4855f0e141c18d9107a6087413c42a18d663192143c55b09a20f8a12cc74704b10a0e13a868918a909766bf85ad182509661c0831480af0ba402b4253901a1e4a106c74d0bfe340c0f7ce7b0c8d03be3a0873d05c22cb205cc4d10ab61d7c6f184f8803f0d5436087cd0f0d000e48e8aaf09a2359c3b984f7041a03bc23888070fde007c4118893000601ac15085fb0171000e001803d0c1d02e655785b101721f8209fc5a50b36267c05ac00f132100a62978993027e00a42cc85b7133d00a609f81ef016a07bc02b82eb005214bc026866d0e9a2a74007825904a62dc44f742538cda1d3454e804d0a5e00a402b82eb03de096437987b905d23194350872b0e5212d42ed88cf10ee0974268877104a6146c143425d8eee0c7429e80c11fb60a3c18c82110469096649288d30a42033a0f7c13f00ae0bac17480290cda1d3454e81ef12a2003c3dc86f3128a135c12c8921124a22ec46985090bb6106425a85951dd608f4398425980ae0bac02682af129107be336874d153a262c283813f00ae0ba4014852f0cda1d3454e81430bba233c48e8ad3133e26243dc86f320760a0c3d4413f80ae0ba4014852f009a19b43a68a9d0f1e0324124813f03de265209fc78f05d60ba416589290b3e169428c837713ba250c19d89a5051e10f47a18605001a04fc1a3825883df092402b82eb005219b43a68a9d131624ec0a1832c827f04fc5df40578a42015a063c32103dd015e4c7852f0d56015c06389928307288c2cf89f680af01340c185290cda1d34014852f153a097402b89cf136e27644e585251282050c2ee88cf123a094a02bc25d16aa1aac12e8057016b14844f540578cda1d3454e804d0052060c12e82b1016a2abc45788cf1242176c3b9846d1fb619b43a68a9d009a00a40c1852904ba0ac445789210eee083445588611552026c02b84d10a76114c5b8868d137e0cdc3cc40b58cda1d3454e852f0052060c294825d05621484159828f013602d402d82c30a6a0c745e580ce856723a449288d30a6a033a158c52113d1097629a852f04ba264a157c02916e10976336874d153a262c02680290d56060c29485071eb2097449d428793c22dc44f4428593be27a42af89dc805300a417481830a5e2674294852c850729dc775838909460d8a134c60504d100a6294802884d30f945ac40298a5e03242ac800f0f7200a413540c98a420324131c5351275094e5b889d08193032404d804d04a614bc135866d0e9a2a740598cc30492262c12ec98f028617744668aa9119e247446888af132a26344cf899d0922338c5b4833715f1094e14787c51b6e0d2c3c38ae91f7e03ec37840c98a5e19b43a68a9d0a6a032489e8993127626244c58cc3131e09464c68143133e2644324855b15e50326336874d153a14bc29a898d049203244a8893d127e250c158894e849314bc4c940c982ae09244cf8af9019224b2124c9e91eea27ac4dc89a512320cea104c5a5164907f62d6887e83cb18b400780b2833f06e42ca40b3833e02cc4e54157a0a2262202bc9ef0d52) (ReplayFast.packedGroup 6 0x2d6c5c385590d8e1a8429085350166330c0d0801705ea075c1e790b3063e0dac01a84c30e621b64257815f08960a041f583e916a506864c3896d141e285c46f81a082db089c07087c50ede009457481010d9230fc52f81d516b62e1c29a82f5079e14840b642418bde012a0b6c16d0e6210ec65885950c0e3bea0b6c0b306d61b643798a8119860dfc7f1899f065a057a070c7c5004a1b2461f8a5f03aa2d6c5c3855915d21b1c54e8071186e05b43c785210376079407084610e8a1d1c1488293001a09041348be6848333dc140881b157221044c9898f131a3c340b183f9083202320b6c0c919ee148466180b301c20a0440c892f1ff903867df80e102da3842083ccf7020d084e37482130f39089e01286c9187e297c3a780b303aa2d6c3a68cf70e822ba408280fb170e15643508107044e1d9416142278e9e02cc3a5874d0e82075c18a831906d607a44cf874d19ee1d2c10d892f125a30544778995134e44dc88f869884371d2c3a78cc30f3a1ba44d341d799ee3f8c40d8ab9037b14d488341078ab2028c29a807901fb3f8c05ec81b1572441a03cc2e9058500963e287850f0e041c05e874d004a1204013821b0e6613fc240869b0992164a012c0bd0e9a1d2c3a083d10f8a1e143c381bd004a391c2c485850b1a11f439482410532089c22b82e9133e01e407e80310e0901e63a5874f0e9a1d0439f80710f8a1e142c285891986089c0ab86d90f3a24bc4c788bb115e0ba403887850b1a1614059858919861e1c08385590a1614240448419163e01e402d8b9f131901e612082c50316075c382800d017e01e214cc7c50e9e02cc3a58cc303aa0a646388275134e26547f1874f0bda206c420898d131e21fc20c8e928533041c22b80a306bd06f605e87c50f0a1e1c083802704361ccc26481bd0a52164a0dec74d0f8a42dc00040bd87a21f143c28787020e1dbc1e38027149e2aec760821b0e661cac48085e70db214d4294843b076e000437b8647017a06f43a48dbb10fa0bd20dec171053102f600784ef017a055c2cc899f037a1e721e8c7c50f0a1e1c083873d0e860f1c0138a4f04361ccc39589010bce14a46ed83b700022a0437b8eab16ee02f21e3c7c50ede041c0128e470b12163423e83b908ae028c61b835e83ab1f1433c86c1078e0f4439e876f0f0a1e1c083821b0772009c240847d1862075422b43d18d8219e43e28e72878f1b0433c87c50e661e143c38e47020e009c221821f18610f0e3a587bd1c05072633d81c886e726a41b8837283df07bc32043c185ce4232099c78902661e1a126c35d049905f60be8b96877f17fc17481990106079c10e819918390ef65f8912e876b04d41b142158f8e08541da835d0bf10ede3c288970f0d0ed63c387890d9a162a039c0730019027e366809e875316f41d443b397e211921d8c2e51bf50eb6258836284f30f341e9823f04f10eae33f8120875316fc01a43918cce15d20f9c1f310350cc63e3878484c71d346754205851e0c620edc795165243520b1ccfb0a1104762f683fd11ce134457d86e110321e4c0b1892d10ee23bc43780450fd2215c3518f2f150a2dac10240a39326263404d8591015e1ec405180710ab204744cf81db0662098c4dd4331813615642c88071014602bc3e2898d023a1ec44cf81db06621344883433191562aa41318d2c823b149404d8591015e1ec43e280a300e2156466180b30a6a3f044b7898d1986047419889df128e2dd44558aa90f06368a189c319062604b41c843a38dc2368a198c98b04c726444b7893b09a238aa057c5211326263405780a30136164403885590a6a24ec4c5896f1836263a126cc470f0d04764bc89bb13da38ac4a240af813602bc4e789cd0b3614844e540af8b32028c04d859100e21564131874b0f4e1eac126836b071200d45368521132602cc66f80af0a6a25142cd8942815f1a2c3b782cb00ce2dcc4c588b5155e050c41b87fb119e2664057811d1932178c1d183311af5098e04d82628147026c4c8809b0b221f246388485068a3b5c1c080a304c7148466140a3931a098c04d85590b2201c43e48c71090a0d1476b836b0702028c497855c8147028c26881868727167c5eb407580ea00320f1c1e314290e2e4ad89d113a617b43298614870f377c1c1caff1ac90dde2af884f18c90d9e3eb90d886cb1394271800d0e860cde20982608643181c0db8cb30c850bde27284e3001a064c34842cd8dba25420f5c5490c55063e3a38a9681eb283c4fd859f13dd03be6b285651721011e029835505c2011c0778293167e0b040398221004e121458540ef808e0d5417080ef1e262c2c242809502022afc62340ef808e09bc7718b0a81d71d5458d40478cee1f34190804701de07aa05cc9910ab6264a023c7cd0f6e0d5413782e1066e0b3449580470e8a0a4c6d68eef0fd600c42a488c2808f0d54170892b0efa1f3c3e687b7064209bc3508b3f05821d2407a805b229e05dc11085eb0c0a12ec5ae80471fc22c6c2cc80eb125e24cc60a88af11a602e40c789f51a02275a05cc9950c2a293417b89f3129a02e44ff42cd85c21d0c3a384eb165a0b3459f434d826a30b219bc26f06421f3c29b432d8bde2652190c74d0cea0d22137c2e104de069c2418479090a0cdc1908355065a0b021a4c7c9158d0c8613781a70906121419b8ab105c2)))) (q (q (q (ReplayFast.packedGroup 6 0x13e032805d0f8e003c2948087003a13bc004869b0e9a020422f84a9094e15440278517004a14a4007808702ae06a44cf89930b4a0762040c4791029000602e87c7003a13bc294869b0e9a003c04385ff08021d2402a85550aa20004699802307210176032801d001214a434d874d0f0a017433385ff1892446c2fc876f0142048c17a405d8f0a1e24111801d09de310c03280250a521a6c3a6800f010e034c5ae86d301be2114241847f0a420172032c01d09de14a434d800f168a1f243c48c43157629cc241847f108a1484567805d900a14bc2e8401d8a521a6c33980250a521a6c3a68eab01aa003c043801d1f8e2d1462390210e9213b400687c90f122aec23f8acf16160194190805d006a403c808405d8062152487c401d8a521a6c75580d50e9a003c04380810cce00742fc9021117e1e2c3108749222630ea00ec5290d3602043338eab01aa1d34007808702460564005801d0a920e3c116855302e2449407b80f9058e404200ec521001e14a406a80810d36056429786670e9a3aac091808700ba153c00e874701a200d4190819302ae0684464405d81aa0094294869b1d5602040ac800b0a5e199c02e8185001e021c2cc8363122e211409480d1208a1334084816f02ae267c4c6805b224a1e5c5a68489125d061601285290d36199c00780f90efe154c310891702ce41140b7405d8a521a6c06a80811d56048c333874d189201720acc6671d561d340068dbb0aaa21142a780f903d61524674843102b1048e01285290d36199c3a6800f0a42048c6dd8555108a153c07c854919d205663e383628247199c3a6818d024606cc43e82611cde10e4381862f03c1020601285290d363aac06a800f010e020406987c702b2311c3c580f90aa6155427384ed122e00348228185193905660078529010e009404080d30f8e1a6c75580d5193a0094294869b0cea003c04390210e9a31743a4820b1b76048c0d987031cdd020606a80250a521a6c3a6800f010e08640409021036e05640f942198046311c70341b781aa14a434d874d001e021c81081b703e70034276869c836f14a4040869b01aa003c04390211e863b2c0138673004a14a434d800f010e40843a6860718ba07cc241833102ae26344c9899f036e00c42a48ba48417003c0178917174907ce294869b001e021c810874d0c0e31740f9847f131e14bc0078529010e055c00b898d1326267c5bd820883e70094294869b001e021c810874d0c0e3174198848702ae26344c9899f036e00c42518ba4836f1d343f5841902eb08244c740d5804a14a434d874d001e021c10c878b168a082c0f9802308b630ec040800d1b5a181c0ac8475072203520acc2e914710356012800f0a521a6c3a6820b03e6116422d800d0c0e0864198878b010e2d1461d8dad18ba3d0c2a68547004611341c68159006a17c40db8175133e1b6480c8995125a23bc06a420b8a52082a10cc0250a521a6c3a6800f08f219cc0f9c1f30e1e205c050421388622bf20f9c4ab0e0635b40178eab0741075618c824503fd073671c838316dd06860d0893f0a8624e20d0c1a105a60b3c4ac41a192e60b644a94175849e05d410c827e830b06cc737416d8ea22b2a012c6850049041e61183d281c3209c4c740a3806200bc382402581c21f140518ed1020e1dbc0128ae90f120d640c24107804a2ba43e280a30f120d647688db703aa14a47f1874d19ee1d2c0ab874f020d03860128ae90f8a028c3c483591da236dc0ea8fe301c21d2c3a6874f02ae33dc29481078d3602cc40c892f133e14bc10d405980b2003207fcb771d55000600085550aa212a422f860518550386297802515d21f14051878906b236dc07081570ede0b2c1f38ed10a522322070c7c507ce028c7688db7004a2ba43c480ff06b2041c29480e0820f041c38d8a76820f0ea42f28c3281c31e3c29081e5001e1f140dd81d5053209a43798cf7131a3f8c39d886d054603f405ec55b1321028e01286c903aa1f145ad8c3f017a1c74070874b0a421ea43d382690ede0ebc11f836304ee028c0dd40e1817a009457481050d9230fc52f81d516b62e1c290816d014609d408380e107ce0732083c0b303aa1d043a6810682db075401286c916b6297c2908c3f017a2ba408280fb170e1a843e2816d0342247c3b280e08343330c2ac81a1131e33dc059896f03e627440258d5683e720443fb81f3207a0e2a0f9c81b157220443fb8b7503e62eec19341f38a6a24da0d0c2811fc608d418a831906d60ebc0f4876f134e14d410981a082db075401286c916b6297c2908cc3187e02cc05e871d15d2041407d85590f8a1d3413180c9044e09dc11f823d047618bc2ca8da50bd61d0c3a28605102e106402c8bb3011205b48558509118220dc00c911082db07cc0b6422781660ebc0bd8fe303af25bc4ca8d2f048226320b6c9771396250c7eb804a817b00943648c3f14be07545ad822701c205b41f380a3097202f429081cd92de07344cf40bd804a1b2461f81d516b605b4051822701c21f147f183e70ab21e3c29081d703ca0a6413486f319ee02f2134c7a9026a1e9a0b6c22701c21f143b781d5004a1b245ad816d0a42075c29a8269053300d41b186fb14ed09a65748101170e0bd41c283ce83af323c536416d804a05b411380e103aa33dc3e2876f0d9230fc574810114be) (ReplayFast.packedGroup 6 0x14d429081b680d30b941a487c900d2433a0dbc99f107a2db40ab899917f6264c4988933126a23fc46987fb131a262c0db855b0022097c4af41b799861eec2ee40d98fc636b2057c99d007f266435284d8805b14bc0168521131d00b641e899f132600fc2908999015e06fc01688f5131502be00785291c7214d4057402d807e06dc36c81b9005a1e0c4de8961001e0f0c0eb89ed131214a429a897b0346273c5598946805b20f406c803f037206fc41e81b70db2074c2af874d133e262c1e187bd03ae2624294876f12de26340168d2e83a727e44dd83c303ae2624294853512f238e44e6802d128906e629a81d9001e00fc4c98463133200fc29080af132503b6019802f06c610ba057c00912760c945e7403f8db206dc0df85210e9a267401f81d9147603b43d88529026a1dbc1b18033095a152477882a90946181c0dc88f503a606ec22580af10ba105a01fc1bf107a06dc36c85ff1a0610ac01f899e83bb21fc80f88b8807f1d3451d803f01d9076e31181671a41076641e899e83af0b9439b40f981f22a846f841cd8b4a361c2ee870b061624845c141bf932e1b6c4cc41b7933219cc48841b194ba29020cdcc3f06b6066a0acc60302b1066e2c78c3f0bf2066c0d882c70e8a36b42068624836330fc0cd858f0bf2140c312849502b102462cd80911ae506b610b831683531acc6f541a3a27625ba001c5650005067e3eb827509922de20cec0db1491062e0c5833a823716cc08d4195931a377c4c841858b5e0dd43cb417580ce07320a0c25f0286240c48288d30ff6178446a820f065e05020b8c167033905be2d581ac827f167c579813e82b31804006414f8b3e156c268864f074624bc457811d09ed051e2cd85651c2a0a8209fc59f195504b629d85db08d20f5c245840318e612f2091c27509921a2414187330d821b245748b5b06ce053c2588d3514f20f3a07cc3751881000e55780031ac903de4ca865b133103b63d8880881bb009476a40d78ee2436a06ac11f1999032606b87b480ef015c064400d80ee0032037c06f00190126024800c81a7156c1d3405585c2015204ec18303c50146028809c81a316b44c740a592d6256c6ef895e81432adc4a54087899e1242040c78b0c4e0c740d140798e7213e2034c35516161e1c08291410bf208842428b5b19ae164a023c355008e1e1a032c2ab09f6198c6a9405d8abe0e4a02ac353079100fe09a8710806f1d146088eaa8013264c09f898e800f14d434d874d000e12e40078087001200dc000851f007e3f7c0d890da809f23cc53e40378002002406c800f010e14bc5838fdf21b6248448d85ef0d5200dc02782011345013e02789df13720c144bb404f955222bc267881901ba42a46bc85a5214d00de4a0893d128e24e40a38942800f002400780870002001c4cf8f6d00aa267402e8fe3009e00dc0338255059e077202ac94d00aa253a02ec9b713b6268c357837103b501564a882cd127a08a449f404f92e639544c3822912e1001e02787d50012003c04380010a42267c003899c809f2b3c34d403782ae076c4c440079fc6001c7b691290bde3ecc01b832912f6392c4bb4037927a25c480a8f5100950026297800f133e1a6c02b8001133a03c44cc8993132a1b74290898f027e03ca003c99f000e329c205892c800f263c2d28992800314a40008a5f0a6a001c027835b001206541748f4b05920a4c77140098a521a6c33980070002161429480250d361d3452f804f06b6002400780870af600dc29080550e920fac7a18157133226344cf808108323a5426584a50066067a02ac745052236b421381ee800f00042c2857b0b0e297c01285290d361d3400780870cce17fc366861f118e001c6dd874900aa148402e40559b76003c02a83e5221a1faa02acdbb0142003402a855680bb245c82281b90c85013e294800f010e03647f1804f037e00dc000857b0a6a003c0128529010e2c1c4cc805d00ca268c49e89a912e201a4290892f172e2692032c037000215ec29a800f004a14a4043899902ae148458382010352133c6788bfa80bb00dc4c5404f806e00042bd800f004a14a40438c9c806f14d400085850af6297c2ac80250a521a6c00780871f8e2d143e48abb043a2b3c00e82e51fc600dc2f5804f0a420ce2027c9d5129a260402585211ea900de000857b0a6a1f242c28abb14be2d1410e801d0a521a6c7e385590e9a003c04380371fc61d2426681d6806f00042bd85350f92161455d8a5f168a0874294869b0b0e1d3400780870e8e393c01b80a51ebe1ffc69a812d051900de65a8c5b045e364200ec3d30796049c6c840098e8e13b42778fab056d001e2ff80ec800314d401285290d3618a40078087003a002401b806500ba1f1c000804f1b5a055c003899f0a42266406880c10092034c18e807881a3003c294808700ca009400e8001133e13bc4cc8555089a03444ca40d397f624b443880d313120c1c44c899505120f6c31840d3931a05d44c940d182ae0eea003c529004a0074032805d0f8e0004027800f001236b42778007010e1d9c3b589091fc2005c0ab852101a20992040c0811315034620c898d1332262c4cf808186e6265410482b2809f01743e38065003a13bc294869b0e9a013c2aa854f00aa1d242f58599004a14a400780870a42055c7f1899f0352329c49790b51031)) (q (ReplayFast.packedGroup 6 0x2c409a8b67211215fc2808758804314a401081f880a31d043a2842719610086011800b0276029406d802f09c2003c1bf819d01621d143a0802116ce42242ab82670ab216042bf844d1f8a07a41088c6f00a204e40a481250a2e028c29480991e3606a40ef90c90c821b640fd81af0359028e09c82cb0a52026604c807b124a234c3af8a01035e177204cc75f143d01461bf80db00422d9c2bf8fc5211208441a08023001600bc05887410e8a04dc1e480b70a320142010c37f033a008c00580db09c204a404c8845017a116c28281bf1d8a3f1401082111bfa02ec1e44099801e008c005812906fe036c01780b10e8a029427085811d5e15fc29f83411f8a085c108831f079213fc3b583f70fb22f9c21f843b01461cb203dccb70ee5008e52e80db0062138404c8135063603240b9802302c21d22011c4e114ba00c404c813520d2211422f802301b603245528505036e067403d83e0836f14ac03f41ad9442349c34f87928277036c01884e1035a06e40e98a5d036e08c418d873d1d5e211422f80c908f205a409d41d3881a180400581ad0372036c01780b1051e074c0df908883a73c6c2b741bf801600bc2708eaf03fe21142828c2508b63b040818ec506d106b606d802f09c2058423281ad1d5e42244228135154a14140db845b004e07fc0818c24836f119406441ad81b613840d6840d14ba3ea411841ad89c2058423280db036e08c43a2828f0ade1a045778625044606b20dbc4e1026a19fc0db41b981b604d484484e103723c6c0db41b989c23ea20dbc0310ade180404c41af9402279c799859b001e27d20d4cccb1335068648e826b179d05860d0899d000209240d0899d004a1d3c4c7874b133e26444cc89a702c22654294814f131905864c8874f131e06844ce80250e96267c2d6874d19ea24bc2e988af01c21d0439e8529002226340b080b903790686294874b133e1dc43a7898f134e1d3439e869b131a26440d08fef133219fc1d1892d065609220d0c74f0e96267c3a6869b131e26444c689a7035206844ca419b81aa066a0d4c6850e9e1d3434d898d13221594059873d1bda1d3c4c7874b133e26442d68adf134d06860cd80d50491066e2d68ade832f202418d812f825e0eb20cac2e101f1060e0ca80530eb62e2432686590cc226544cb8183133106560298954830717fc06c81c903ee0b8a0bdc753067e0a3c2b6837d1981056e17080f90cfa066454886c31915055618e80f88283356c0cb8c3e82670a943bb41238d12375208fc26b0166441a08ec2a1132904660cd8505082a10345278f0e81e709d407940f98d06066416087450e4503d60cf81230d8e2aea079c2ed1cc103966d681a681bb123c2ee40d38cfa3752068c29b03462552061c6711ba902f66dd8aed1f3502be25b859d0bb502b62d080d2814b15dc06d85bb16cd027610f8103004d022e41e80f3225101ce1b08fae80d326644cf883d002214d42908013133e267403980690116262a034c0690f25022e4968931123a23fc4ca86b3189a0292039c99f133a2db404d898902ae40644968935123a1fec4c581a906460e72032c01106ad004e297899f0022004c339869b00560194135876d015a19347b684d9141a286c4fb8a15013a030c08e892e80cb1db407a80bd0b3e060c08f89f080570d543e4824d0265004e290899f00220194009853501b201cc04d89890012267c7b6883d011624bc4968931126622ec47f88d3015e25ac5068a1b13b227a47e18a03129e19746f8802b035e095a057c8ef123a3db441e82e522520f643b9831d204e40947988a851bee016c17f83110cba056c4ad408b8f26267a039c99f00223db441e8cc304d62f5c4ce40138d36004a032c2e506921f2406e401399863db4056876d02aa09ac26c8a0d143627dc0a78a148023267c008852100e6004c2978cc304d602ba009c06500260b942908073016619fc5238011133e20f42ff852f04d6330c1068793083210dc497892d061a22ec48e85090ee627a2039c67f002601941728a470a4200444cf869b0bfe14bc1068419086e0c344ce898f132631ec4c640138026026c0394013802214d44cf8521011614bc1358012817b27cc2cf89fe813f2ca46ef408b93ee286c4f48d83125e22bc87b852f04d50196008899f107a019404d8989074a312a032c521002226744cc899f00ca01a6068899080cb267c653892d123a1a940ca40139986329c7e7892c802314844cf867f00d2000441e852f013e182c0598cc30a6a0684072801113da25844e7894713be25ec5358da304ba158c2b3892f011622bc43388bb00ca004c56a4011817a068405989d5136e256c4ba89cb1282273458a825f028603e42b08933126a050446987fb0bc233e4008832f218d040649988d3125e22ec4578ba71b4e0462072ccc30166005c07289ed139e251c4ef897b1b4629845ba40e58f2629843c9892f126622ec46980cf0bba176c28484b50832112c1fc84f701c9027e04f852f000201a44cf87c918e205ec1a283d50a421b342fc836b0ab2040441e80b319861e7413c892f05e2061a04fc06900e71ae44c44069800201c429a867f00d21cf41a482151312264c4c585211986263c128893a80d319fc04f83ab06ba01a431184091b5a0b0416380731f7e1e243b18521077901a633f809f07560d74034821500e2) (ReplayFast.packedGroup 6 0x131c22b81ff0906002c656844a807700a4001852100121a140eb829b000a264c4c48039932e263c4c585f5093900ce0b087b9186a02943428299075a130c77540298a4214d44b7893b000a0024001800f132213444c9856b02c2019c42588ab115e2a5445b88611242265c29d853d16de1134060898b0f7a00a40688ab313120f0c1c0856d0db200cc1d6810b131e0a9c0a9804112aa106c6928039132a194c6fc4039801e13cc0b083b3054e106405880c908120232014c003001e264449d8993109615ac457892116de262c05e89950006003c4c8893b1326212c2b588af12422dbc4c582ef0f7a1344002899702c217b40e6804b133230bc13a813b07860e0463e83ac800b00140018cb700c2000c014867303ad00a60148005007e14d429080090006003c4c884d1132615ac03d89211236249460a88af10c2234c27c84f7131614f45d58d81133200ec2348995027a24da002c0030cce00140eb804d007e14d42908009001e264426889930ad6058401c83f909ee01164578921035500e63b885ff0ad6188c18681930ee607bc492841911a6019406740058a42001400186670a6a00fc00b8009001e264426889930ad625bc01c88ab155e22bc43088cf124214f42ed8d6717c6030425a831d1312054412c81b0807313cc268815c800b182c01f85350a420024001800f1322264c2b5877112de0bd44c58b6f06661aac4908925133200e445788bb11a60114002403f8a6a13cc001800f132200fc05e8057131625bc0ba893a80af01340a0403f800619d42908009001e264426889930ad632dc034829b00ae075c016807b06ee2484491891b124a22bc479886111a613e427b898b0a7a36044cc846907ae00fc01d8995103e208c54287e103da1fba034c003196e018629a800f132213444c9856b09e6018444a4065865622e443f400589a215ac6b38bcd1242246c49288af10c2234c27c84f70a7614f4057846900760f5c0868403000a223441c8813000e1b7c0f888ec808b21fc39a8d94807f1344490891b124a22bc43088d309f214f45d58d81007601aa00dcaa910c21e5c3c982390a7614f408b849706f5001e01d80e90195000e4c9899f0ad613cc01f869b1322167c290800300d2001c6548e531372270406a89be800f000c4c98007007e0194383899f09e61a6c4c8859f09a215ac039892112362494554886111a61e4c3cb8239132a14ec29e8997092e045c2f68a3d103220ec02280cb0036039c0ce85de80e7000c1214069800613cc01f869b1326001c0328685132215ac0b08a9d0a6a01ec27984d100c1000e2908993000e00fc0328685133e13cc34d89910b3e13443b885910ad605840348395153a1f4c0b981bf131201cc497892d036e22bc48e8f0d09f21dcc6b38471067a019c00140738b3e13442b587930f2e1b641b5825b04e609b41e283b917ca072401380730d4231941c3891b00b621845e2810880e7107c3944069932600fc4cf84f30d3626442cf81c70ad624b449988d3131617740a1800280cb13cc3b88064807f148401f899f0012022c01f8007132613cc2b580770a6a00644c4809b016601ec030c187124100fe01f8673000e264c4cf84f30ad6058400885ff00ee148400481731312026c0598ded0f261b6406d8640807f19cc0038993133e13cc2b58161007e00442ff80770a4200244c7810f099e0cac04d8ded117226443c98c6703f900fe2908629000e264c4cf877109e615ac004806100e601a404d898f132a26644c880b305421acc490837712de31ec01f838680c318a44cf84f30ad601dc4c78995021e133c04d8991037207f465b807b06ee25bc1c38921007f01840e083da800f001c01f8535025100fe2908993133e13cc08e809b1322167c01f811f0117264c2b584f30115047e2908993133e13cc08e809b1322167c003829b0d161dc42b582750fa614d412d86d90f2624bc457811e823b26242908993000e358449088af09e60a6c2b58f590379001e01f84f3000e058401f8993133e26442cf81550972329c496891d023a26620aac1610d161dc44b78ba10fb6264c4cf8991007e13cc03b8521132e26540cd898e807f264c4cf84f30ad6058429a803f097204a40e981d91322167c49d896f02860ba40aa8bcc83b31a6c026896e83a7058425c898a82530a6c0948992807f058429a8771132600fc3ed8abd02530fec4c5403f8a6a1a2c4c9899f05de14840048129133e15ac01f41298bfe03e44cc812912dd03e607c8ab108222a42094c60b0ad624ec4c78101065604a45ca41cd8bda1acc45588b1115e241c3fb892115c60a7c3bc41bf82c21f4c6a341b9917222ec557892f174e13e41fe8252836f24b443b892f115e159c27c80e90a7906b60c28239147906765758a4a82f728b43af402f805e0e2405841738fa6058456680188283066433a83bf088e2d32052c161014900e601c89de814b1eac3d383890df2029209dc7ab0f4e1be47124043870a010a09bc1fb0ebd04be17287bd0a5e0584562856d02f604bc1e1411382c20bbc34581128253233c0e640db97fe10dc0ed408d811a2972019c033005e0d8a03fc07f0a0902f617782ea81771a0c2c785f9028102de07281a7080e0232052c16106c600d47dd8cee814718145f3409983321a0c6ad402386ca3112010c02f01b6008c0058021051e))) (q (q (ReplayFast.packedGroup 6 0x1a0c2098003146601fc0264003813202ec1b2852b008e02843af80990176006c011860100ea17e41b280470a3214ac2938683082601bc03280770052218c5548b150006267a04cc52b013203a4050c1fb009901fe3ad807f01ce028204cc68306ca104c04c8a330e8a056428282f909a903a63af804c81cf0b5c51a894c81c71fa445340e182962a0205bc7d7016e052c7834019829a006206fc001004a033a06dc2b90409023e05c80b30069010624684d70842226c416808f008214f206cc2470405035616a803481a321cc01a40cf94560132007c671001d032e29c80e2819315544c840c58afe264205fc45b132102f62c28990817317144c840b78b762642059c5c1132102c66dd8990801f0b8400740858cee0212057c4d1036d02860508060815319bc05440938d06024a031c67700c501b6170806c815b1f3c07a40a58dea0a1204dc6831c7d02561708094811b19a40a8402b85ce00aa045c7550425020e07b804c810317fc041407f94620192000c001145d01f600081a880ef00040d7407380022712038c0010fb901be0008a1880d300043ec40678002279a032c001130501860008a1280bf37ac63289a880af000416e899a809b00044cd401d803a1e32023c159008d012e1388224808f141408c84150c3a381a022c607025500ee3db839e807309d417083ca80570664016822a804b0b9c34182f280330bb403780be802300442948413156214ac09b899a802319a42ff80110a5614a42938413169a2c1401284930da200ac0c9816902ce05ac59d8019007214145c384fc8073243404e8318803300647b2402b8cd217fc01284930a5614a42098d2101b200ec4cd40258cd217fc0088529160a00942fc8413052a30fc282807d19b90096012866908262d340c98011052a17fc5828cd7038614142ba8be70019009633485ff002214ac2098295160a348466b81c300fd004629386690bfe104c5a6836505ee1cfc14a81710c8e106427084cd09be264c00888b702c50086170886a8037180c19b4013831a19ac10340118002266c295893b156e25bc48d875b10ca1d7c32682cb197200fc07c826f132a03dc13a8011133a1f3402340118a4e1464004898f132600144cf8d2b132200443968cbd0892131c83c836c80232dc42b88d2b13221aa45be85ef0d7e1b645408b95004224b44c488ef04661a6440381f505fe0c0c26d815e801f09d41e58abf1baa049c54040058002266c00789910a56149c28c893b1326000c48d8ab712de00144ce855f18ca0b7c03d86a101322552002c93b0002266c55b896f1b32266451a88650ebe265c3db80471971000e0018999127600044cd8879132a104c3ad8ab710b5000e00780e1000a26743d98003120e17ac2f78e19132900164c9898f0002266c0078991116e3c0c20c88610012038449d855f175e14ec4c5844d0f821d6c16f8ab70c9a25544b78275007e02dc3798c7e800736643d98fe300722d92000c529009a2634001899d004a00140088001132e01344c68003133a004c4c585f5004a14d449d852f0d3602e44c884d1055e07144b78fe30095004e4c680030a5e2674012899900021a6c4c884d10a4200240094005931a000c297899d004a2664000869b132213442908009000a004c4c540058002265c4ca898d0006267401289990a5e264c29a869b132214844c7814f133e17b405c84d10056071407e40018a4214bc00480570002003c0708005131601144ce8d13002726444c9804d12aa14d449d80b91c562eac4b788cf11ae01c443b87fb131214f4107830119f10016000800f01c2264429a893b1326002402689550a52263400180b9133a07144c483b112de068c8838fe311560a1c430817f02f214ec29e801b08aa0312000c057008a267429487070012263c026898d1eb2017c1ca8001132202e4009899f009a14d400c8005220d017e4c689930a6a24ec4c5805f00e2026c4b780b91835017e4c5899f009a255429a893b02ae3d04655404d809a015e02b8998809b14a429789930a6a24ec0268045133a06944c58521131e00240b0898d00be25bc06f80710f6226244cf86491266234c5d580010171017e4c6804d008a26740d2898b0a42263c2978009132614d449d8c1b0172026c1b7898880af0094022899c809b14a429a893b131a1a6c4c8852f09a2264c05c804d1316015c4b78e2b0a42002202bc98d0d362644001852f017201344c5868b132614d449d8143133a05845d080710f6204fc4cf404d931a000c089899c808b000c689403f932e28d40e8815b133100ee3af8865034e32e201ccebd1d7500ce0cc85f9149e0f02016d07d1dfd00a6282805b0101006e22885630a75005e1768c9080170f2439383cc800b006c45540038a5e14840018993000a00a4004801713120a6c01c40038a6a00a400181d71326003c4c8800b133219fc4c78995028e24ea00bc00b0052000c097828f0012003c4c884d1132615ac01685350cfe00cc27c84f700b60fe400b803b053a22e201dc4f30ad61dc44cc803b0342233a00bc0171b8a3a32016c00b005a0014001800f1322264c4cc856b00f62494469899713162654056864f00bd00ee2ed80cf096a2dec43f4033801601144c9400b8052001400181610f72059429a86850a42005c0eb803b051e029461a8033191204d46e68347032e) (ReplayFast.packedGroup 6 0x159401e4063800a0a0c07090a480bf017c63289bc804f247406b4023800a009c3ae802b004501667828004808f00140cc8d688047008c4cb400d890e0034282404383060012020cc651bbe273a01ec55f139d00e604f8792806706d419a40238cb22552000c0010385007e0008adc803b1bcc3e080c2803700041ab400b933a0006026800b000a000400f801a8017002c4aa8b891329002e0118001015a008c0058005800a03a2005c0010f9a0d541708abf007230f4574800104ea1f343448b0300162aec00e4023809a006e00d80590306000200dc46f0302000402c8355032900662688c86800301340c880010099004e2ad84f709f2166c7818d731b2a024400c400180021d7c02388648003265400081810f6600cc01180010ebe2e3c009801b132d00ce768834b051e018c5748fbf01f6036a011c9950f960d3a000c04d1316008c000875f01be2192011c001032200cc360808102f5001e6d6910f05890006026899f1316000402180330e0e008c319803d13f627442ad875f09a2001c497892d126622bc43b88d3025a13da01ec6330066010c000898d175e134438385ef00ca156c3af82d1000e24bc4968933015e22bc40c887711a613e4020853b0bb600f422984bd00d6209445440078ab613443c98797030a35343758399035a177441d88d1119e22bc43b84f9000e21ba000c2971316265403380650086033431480330e0e18cc5d782db0ebe1d6c432895505960004168864d131e3d6400a85ef11b23c2c0348157131232ac104892f126622bc45d881911a6338c14582891b020f6c037830f0d5a1844405882109f501be5f786eb0dda025c0b78115018e1372034c39b06960a3c70480bd0c8a0b0a021c0cd0085019e319898c8087008c0044033809a00cc02189c3146a2702021c033008628dc5d7894d01be1d7a032c0231325010e0218033933206042ff875b0ebe1934330800105ba00cc235817a80671b2c019895480c70d2c3c3402380460132030c2cb000a2cb4009402380460166002875e80471f2c01180e9000a015c023c02b0025010e158875a808313441ff8378807742c48a784ba804f009c4ca401b98121bcc17d801a804f195c3ae401b8ea21ecc0b68c0903760ed200cc6630081003605f800c802f032c02c4013819e28b4039400b808e048a002c019009a07ec298807d002e265c2918009131e19dc009831d001626644c98005133e25bc16b8001072a182c04d85ff0022263400d899d01e21c243c88bcd020220d437386e502222b9200dc3590241005e026800b1d01004e000804d03f6004c0a6814900fa0054165801901361a0c04980270076005a009c013002f01340058a068027005c0058005009a07ec298899300fa005400082cb0cee148c4c780190136024c2ff80130022009c16a8121003601a404283cc803301340058180802f01340058999028a01340058999146e01340fd800100fa14ac4c6800b133214c44c98005133e005416585230026263c00d817d011a022400c400b809a07ec298807d002a25bc00082cb04ea1a2407981e702ce010c03086d10c3a0534032800b002e44d43928d3f00c5019602681fb0a6201f4021852b12de0b2c00080610d821a8487d892111761b440a6898d020631b429180891eae263c004850a80c314ac04d80470d1203cc00a827503ce059c4c980d30e5a1f3425a84c3098e26740788063004e44d40a683c90686262429180091611010e000807d009a07ec02382cb0d12005413a8995008637ca023c0f30d1209d4125827b0dea018a021c0150d1222cc2618063132e2e3c0264005809a07ec03e801500020b2c00282750d1203cc3e080431682079c70f8c7f15e2059c6ea80a70d8217da002c04d03f60004002814d0292266403e8015059621e44ca809b0d06024c013875b0caa265c01dc35101a9008e0418022805314ac4c640238eb60132002c04d133202d403e8001004600143ad8a350c9a020c4cb809b007617fc0828120800b02d42988023000a264c05a899d0abe016c4cc898d09a23b72011c531132625bc03e82cb18da14ac2918089131a263c004855b1ae6008c45c899d155e24740998b9e804701345c6804d03f601f400082cb0046006c13a80f30986131c52880631576059c89a8b388047008c1fc804d03f6263403e8001059600a44cc80150896106443f82a71176016c46885dd0eb628d409c8083132e31b421583510026023406840298f9a09d418486c715d22aec00b4023809a07ec4c6807d00020b2c3ad8ba703ba19344558aaf083222dc4678d410bba176c0448139096a0054636844b00461f3413a81070611008e02681fb00fa005400082cb1332020c32a80230026265a00dc98d133228d43ad865b132a265c2e98e31096a01f40fd801500020b2c00980290046006a014c5070ba6022478a80091a8222ec4688d950bb602c42ac80c88047005420480190125006e341801506a217fc2e9801b0e7e09f47268031094a2cf200dc01500261a0c2ff85d31c62026c051801908f6009a001c0110826006c34185190132149c05d802300b6000c15f8a330c461a842fc86cb02ee027403a8029008e0184037806500ce01dc2fa86db00e200ec4cf8cf5125e24b443388bb11de1a5c2268d050556106439c850880e300140388788808f1d7c014c0110a56)) (q (ReplayFast.packedGroup 5 0x1e3c1478cb7052e148c076852b007a0794020875b0ebe246c32682cb145a00244308045002a14f446c80c103aa00bc6e68035056a3bd405481cb000d004e00282e7033200b402c400d800a010c006802b02f50036021817b001614c44cf80050d120b9c00a88d9008614ac001828f05fa00a414b852300663c2c0ff8313063a0f64490891b001222ec554898f13261e5c11c84cf010e046c1cb837a80071d7c001805700061d7c51680050056000c005800d016a14c465b852b00be248448d8925115e22ec43088d3052e18a4291800d016a0064005803d001214f44c78ccf022a264c009898c80071d7c00d8005000600840ad8a06800700144ca800d016a002c001898d0aca21e44cc87c104ea01ec3ad89210c9a194445789971aca0074379805b003e31fc04a4003800a005c0ad8002802f003414b8065030100363af800d145a1d7c0068057000a00ac00b400d801a1d7c00dc04319710036006801b030200862ff806880371d7c013801b000a066416581830d0606540058e8b031e2634010831d1522180477f84110092016c02386a108f22e1c07780c88037003400d4027801a000c00d4017830200363af800d002e14c402b4017801a267c002875f145a002c02b85230a5600ac0048cab004e24b2006c0050ebe01ac00b8025001a002c0028067196e018c0cf8283063a2a4424286d915021dd405b8b2905790036002802500ce005c3af82cb0306267c0058993001a1d7c4c9800b131a15ac4ca8707196e01ec4908925115e234c4c4893b0bde01bc725898e801b001401f827500ce19c41378cb7001a2a440d380e5006e003c3a0842700a2101c38f8647089603640e7804b055a0b22006c005046e131c207872d0db20174062800c802f00143af806b0a3a005a018c6f509821cb200bc0050ebe014c005802500ce26544cf82cb007e13a413a86710eaa10b428c8cb7131a005c3a28dad1b6a2bd4598862b0db20d3401880eb024a0154027881c8063166401c808e802f00143af898d085a002c0338995059600fc27482750ce21d5400b803100e204c472b81250116015440e86d9009f01b418e840507b2028c491844d009d00c60028275006202947598e7f1dfe3eb40e780a8802f13a40758599085a19c465b801700e202e41c3803900b61b6407f8ce480e32a040c44017996e13a401886f5098602cc045872d070e007c02d8016807f00140d9818a804b00143af803f145a015c012829680a7014c002403f800a1d7c035803f000901be39c828b051201e467184f701560ff407180dc80d7060c65c4069800a19ac0104067800a19942ff802080cb0014137801c807b) (q (ReplayFast.packedGroup 3 0x7c0008004801f0044012400d830200260098009001e000c0068007002a006c00b914f0575003e009800f0049004e0038864801f000c0068007002a19c40138275005a00c400790830fae0c5462d8018800f004c00385ff0086000c00a875b0c9a01843af4007800e0602009c013008628b4011401380560a5a003c003000e0054021801302f5001601d8004805700ac002400f801e0012016c26f000900a60408004804f069c00240219f46001200fcdcd00090076558800480372c640024019903a001200bc2c3000900561478004801b0cfc002400b83320012004c2e10009001e298800b000a010c001800d016a) (ReplayFast.packedGroup 0 0x134000800708dd0006006800f0006002c0128029003a120c01080070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h53 h58 h59 h61 h64 h91 h100 h108 h122 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u44 := (R u108 Z2223 108)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4144,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R (R Z1715 u2 2) u36 36),(R u121 Z2522 121)⟩,⟨⟨(R Z469 u66 66),Z3615,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1216,(R u70 Z1949 70),Z2688⟩,⟨⟨(R u70 Z674 70),Z3830,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1431,(R u108 Z2156 108),(R Z2855 u117 117)⟩,⟨⟨Z858,Z4059,Z858,Z858⟩,Z1564,Z2361,Z3200⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3415,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1102 70),Z4166,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1769 u3 3) u36 36),(R Z2589 u122 122)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3670,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1275,(R u71 Z1991 71),Z2753⟩,⟨⟨Z709,Z3876,Z709,Z709⟩,Z1483,(R u108 (R u100 Z2257 100) 108),Z2895⟩,⟨⟨(R Z895 u66 66),Z4077,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1611 u64 64),Z2386,Z3246⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3456,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1146 71),(R u108 (R u100 Z1834 100) 108),Z2641⟩,⟨⟨Z580,Z3724,Z580,Z580⟩,(R Z1317 u122 122),Z2040,Z2790⟩,⟨⟨Z755,Z4021,Z755,Z755⟩,Z1509,Z2306,(R u121 Z2938 121)⟩,⟨⟨Z952,Z4096,Z952,Z952⟩,Z1628,Z2419,Z3299⟩⟩,⟨⟨⟨Z431,Z3557,Z431,Z431⟩,(R Z1184 u8 8),(R (R Z1902 u69 69) u117 117),Z2665⟩,⟨⟨(R Z628 u69 69),Z3782,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1412,(R u121 Z2096 121),Z2811⟩,⟨⟨(R u1 Z804 1),Z4040,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1529,Z2333,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z1000,Z4125,Z1000,Z1000⟩,(R u1 Z1658 1),(R (R Z2460 u44 44) u64 64),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1067 6),Z4149,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1722 100),(R Z2537 u117 117)⟩,⟨⟨Z474,Z3619,Z474,Z474⟩,(R u57 Z1234 57),Z1958,(R u100 Z2692 100)⟩,⟨⟨Z682,Z3835,Z682,Z682⟩,(R Z1452 u61 61),(R (R Z2191 u44 44) u59 59),Z2860⟩,⟨⟨Z872,(R (R Z4063 u27 27) u91 91),Z872,Z872⟩,Z1576,Z2369,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3425,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1113 7),(R u100 Z1777 100),Z2594⟩,⟨⟨Z538,Z3696,Z538,Z538⟩,(R Z1292 u58 58),(R u71 Z1999 71),(R u53 Z2758 53)⟩,⟨⟨(R u71 Z721 71),Z3880,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,(R u108 (R u100 Z2263 100) 108),Z2906⟩,⟨⟨Z902,Z4082,Z902,Z902⟩,Z1615,Z2390,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3472,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),(R u108 (R u100 Z1843 100) 108),Z2645⟩,⟨⟨Z599,Z3739,Z599,Z599⟩,(R Z1321 u122 122),(R u100 Z2054 100),Z2794⟩,⟨⟨Z771,Z4025,Z771,Z771⟩,Z1513,Z2315,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z977,Z4101,Z977,Z977⟩,Z1634,Z2424,Z3303⟩⟩,⟨⟨⟨Z440,Z3568,Z440,Z440⟩,Z1194,(R u6 Z1918 6),(R u100 Z2676 100)⟩,⟨⟨(R u6 Z638 6),Z3789,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,(R u121 Z2104 121),(R u53 Z2817 53)⟩,⟨⟨(R u65 Z824 65),Z4045,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,Z2340,Z3096⟩,⟨⟨Z1004,Z4130,Z1004,Z1004⟩,(R u65 Z1675 65),Z2485,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3380,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R u70 Z1086 70),Z4154,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1731 100),Z2553⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3635,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u121 Z1251 121),(R u7 Z1968 7),(R u53 Z2707 53)⟩,⟨⟨(R u7 Z694 7),Z3841,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1475,(R u108 Z2201 108),(R Z2880 u64 64)⟩,⟨⟨Z878,(R (R Z4068 u27 27) u91 91),Z878,Z878⟩,(R Z1585 u91 91),Z2376,Z3231⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3433,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),Z1786,(R Z2616 u59 59)⟩,⟨⟨(R Z553 u44 44),Z3712,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1297,(R u71 Z2004 71),(R u53 Z2762 53)⟩,⟨⟨(R u71 Z729 71),Z3884,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1493,(R u108 (R u100 Z2267 100) 108),Z2910⟩,⟨⟨Z925,Z4087,Z925,Z925⟩,Z1620,Z2399,Z3291⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3505,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1163,(R u53 Z1860 53),Z2649⟩,⟨⟨Z610,Z3760,Z610,Z610⟩,Z1388,(R u57 Z2070 57),(R Z2801 u117 117)⟩,⟨⟨Z784,Z4031,Z784,Z784⟩,Z1518,(R Z2325 u125 125),(R u121 Z3036 121)⟩,⟨⟨Z982,Z4116,Z982,Z982⟩,Z1638,Z2433,Z3307⟩⟩,⟨⟨⟨Z450,Z3591,Z450,Z450⟩,Z1202,(R u6 Z1924 6),Z2680⟩,⟨⟨(R u6 Z653 6),Z3805,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1420,Z2112,Z2824⟩,⟨⟨(R u65 Z832 65),Z4049,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1538,Z2345,Z3158⟩,⟨⟨Z1015,Z4134,Z1015,Z1015⟩,(R u65 Z1682 65),(R u57 Z2496 57),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3386,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1095 70),Z4162,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,(R Z2566 u58 58)⟩,⟨⟨Z513,Z3645,Z513,Z513⟩,(R Z1263 u91 91),(R u7 Z1976 7),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u7 Z701 7),Z3868,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1479 u125 125),(R u108 (R u100 Z2251 100) 108),Z2887⟩,⟨⟨Z886,(R (R Z4073 u27 27) u91 91),Z886,Z886⟩,Z1593,Z2382,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3441,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),(R u100 Z1829 100),Z2636⟩,⟨⟨(R u108 Z566 108),Z3718,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1303,Z2025,Z2767⟩,⟨⟨Z739,Z4016,Z739,Z739⟩,Z1499,Z2276,(R u57 Z2928 57)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4092,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1624,Z2411,Z3295⟩⟩,⟨⟨⟨Z417,Z3524,Z417,Z417⟩,Z1172,Z1880,Z2656⟩,⟨⟨Z619,Z3775,Z619,Z619⟩,Z1392,(R u57 Z2078 57),Z2806⟩,⟨⟨(R Z791 u72 72),Z4035,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1523,Z2329,Z3052⟩,⟨⟨Z990,Z4121,Z990,Z990⟩,(R u1 Z1650 1),Z2450,Z3311⟩⟩,⟨⟨⟨Z459,Z3602,Z459,Z459⟩,(R Z1212 u72 72),(R u70 Z1941 70),Z2684⟩,⟨⟨(R u70 Z667 70),Z3826,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1425 u91 91),(R (R Z2140 u44 44) u58 58),Z2840⟩,⟨⟨Z847,Z4054,Z847,Z847⟩,Z1550,Z2357,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z1032,Z4139,Z1032,Z1032⟩,Z1693,(R u57 Z2503 57),Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4145,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R (R Z1716 u2 2) u36 36),(R u121 Z2523 121)⟩,⟨⟨(R Z471 u66 66),Z3616,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u57 Z1223 57),(R u70 Z1950 70),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z676 70),Z3831,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1433,Z2161,(R Z2856 u117 117)⟩,⟨⟨Z860,Z4060,Z860,Z860⟩,Z1569,Z2362,Z3204⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1103 70),Z4167,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1773 100),(R Z2591 u122 122)⟩,⟨⟨Z527,Z3689,Z527,Z527⟩,Z1277,(R u71 Z1993 71),(R u53 Z2754 53)⟩,⟨⟨(R u71 Z714 71),Z3877,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1485,(R u108 (R u100 Z2258 100) 108),Z2897⟩,⟨⟨(R Z896 u66 66),Z4079,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1612 u64 64),Z2387,Z3247⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3460,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1148 71),(R u108 (R u100 Z1836 100) 108),Z2642⟩,⟨⟨Z583,Z3733,Z583,Z583⟩,(R Z1318 u122 122),(R u100 Z2043 100),Z2791⟩,⟨⟨Z758,Z4022,Z758,Z758⟩,Z1510,Z2309,(R u121 Z2942 121)⟩,⟨⟨Z973,Z4098,Z973,Z973⟩,Z1629,Z2420,Z3300⟩⟩,⟨⟨⟨Z433,Z3563,Z433,Z433⟩,(R Z1187 u8 8),(R u6 Z1909 6),(R Z2668 u36 36)⟩,⟨⟨(R Z630 u69 69),Z3784,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1413,(R u121 Z2098 121),Z2813⟩,⟨⟨(R u1 Z806 1),Z4041,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1530,Z2334,Z3085⟩,⟨⟨Z1001,Z4126,Z1001,Z1001⟩,(R u1 Z1659 1),(R (R Z2461 u44 44) u64 64),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3375,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1074 6),Z4150,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,Z2541⟩,⟨⟨Z478,Z3620,Z478,Z478⟩,(R u57 Z1235 57),(R u7 Z1962 7),(R u100 Z2693 100)⟩,⟨⟨Z686,Z3837,Z686,Z686⟩,(R Z1453 u61 61),(R (R Z2193 u44 44) u59 59),Z2862⟩,⟨⟨Z873,(R (R Z4064 u27 27) u91 91),Z873,Z873⟩,(R Z1581 u91 91),Z2371,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3427,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1116 7),(R u100 Z1778 100),Z2600⟩,⟨⟨Z539,Z3707,Z539,Z539⟩,(R Z1293 u58 58),(R u71 Z2000 71),(R u53 Z2759 53)⟩,⟨⟨(R u71 Z723 71),Z3881,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,(R u108 (R u100 Z2264 100) 108),Z2907⟩,⟨⟨Z905,Z4083,Z905,Z905⟩,Z1616,Z2392,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3495,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1155 71),(R u100 Z1848 100),Z2646⟩,⟨⟨(R Z601 u5 5),Z3756,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R Z2061 u72 72),Z2796⟩,⟨⟨Z775,Z4026,Z775,Z775⟩,Z1514,Z2317,(R u121 Z3026 121)⟩,⟨⟨Z978,Z4113,Z978,Z978⟩,Z1635,Z2425,Z3304⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3569,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1196,(R u6 Z1920 6),Z2677⟩,⟨⟨(R u6 Z644 6),Z3799,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,(R u121 Z2106 121),(R u53 Z2820 53)⟩,⟨⟨(R u65 Z826 65),Z4046,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,Z2341,(R u108 Z3097 108)⟩,⟨⟨Z1009,Z4131,Z1009,Z1009⟩,(R u65 Z1676 65),Z2488,Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3382,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R u70 Z1089 70),Z4155,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1733 100),(R Z2562 u58 58)⟩,⟨⟨Z501,Z3641,Z501,Z501⟩,(R u121 Z1252 121),(R u7 Z1971 7),(R u53 Z2712 53)⟩,⟨⟨(R u7 Z695 7),Z3854,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1476 u125 125),(R u108 Z2203 108),(R Z2881 u64 64)⟩,⟨⟨Z880,(R (R Z4069 u27 27) u91 91),Z880,Z880⟩,(R Z1586 u91 91),Z2377,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3434,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1126 7),Z1789,(R Z2620 u59 59)⟩,⟨⟨(R u108 Z557 108),Z3713,(R u108 Z557 108),(R u108 Z557 108)⟩,Z1298,Z2005,Z2764⟩,⟨⟨(R u71 Z730 71),Z3885,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1494,(R u108 Z2268 108),Z2911⟩,⟨⟨Z928,Z4088,Z928,Z928⟩,Z1621,Z2401,Z3292⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3510,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1164,(R u53 Z1866 53),Z2651⟩,⟨⟨Z613,Z3762,Z613,Z613⟩,Z1389,(R u57 Z2072 57),(R Z2802 u117 117)⟩,⟨⟨(R Z787 u72 72),Z4032,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1519,(R Z2326 u125 125),(R u121 Z3037 121)⟩,⟨⟨Z985,Z4117,Z985,Z985⟩,Z1639,Z2435,Z3308⟩⟩,⟨⟨⟨Z453,Z3593,Z453,Z453⟩,Z1204,(R u70 Z1935 70),(R u100 Z2681 100)⟩,⟨⟨Z656,Z3806,Z656,Z656⟩,Z1421,Z2117,Z2837⟩,⟨⟨(R u65 Z837 65),Z4050,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1543,Z2346,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u53 Z1019 53),Z4136,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u65 Z1684 65),(R u57 Z2497 57),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3388,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1097 70),Z4163,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,(R Z2567 u58 58)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3651,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1269,(R u7 Z1977 7),(R u53 Z2723 53)⟩,⟨⟨(R u7 Z703 7),Z3873,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1480 u125 125),(R u108 Z2252 108),Z2888⟩,⟨⟨Z889,(R (R Z4074 u27 27) u91 91),Z889,Z889⟩,Z1599,Z2383,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3443,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),(R u108 (R u100 Z1830 100) 108),Z2638⟩,⟨⟨(R u108 Z569 108),Z3719,(R u108 Z569 108),(R u108 Z569 108)⟩,Z1306,(R (R Z2033 u8 8) u36 36),Z2768⟩,⟨⟨Z746,(R (R Z4017 u27 27) u91 91),Z746,Z746⟩,Z1500,(R Z2297 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4093,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1625,Z2412,Z3296⟩⟩,⟨⟨⟨Z421,Z3534,Z421,Z421⟩,Z1176,Z1883,Z2658⟩,⟨⟨Z622,Z3776,Z622,Z622⟩,Z1393,(R u57 Z2080 57),(R u53 Z2807 53)⟩,⟨⟨Z792,Z4037,Z792,Z792⟩,Z1525,Z2330,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z994,Z4122,Z994,Z994⟩,(R u1 Z1653 1),(R (R Z2456 u44 44) u64 64),Z3314⟩⟩,⟨⟨⟨Z463,Z3610,Z463,Z463⟩,(R Z1213 u72 72),(R u70 Z1944 70),(R u100 Z2685 100)⟩,⟨⟨(R u70 Z668 70),Z3827,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1426 u91 91),(R (R Z2141 u44 44) u58 58),Z2841⟩,⟨⟨Z849,Z4055,Z849,Z849⟩,(R Z1555 u27 27),Z2358,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z1035,Z4140,Z1035,Z1035⟩,Z1698,(R u57 (R u53 Z2505 53) 57),Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3359,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1060 6),Z4146,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1720 100),(R u121 Z2528 121)⟩,⟨⟨(R Z472 u66 66),Z3617,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1225 57),(R u70 Z1951 70),(R u100 Z2690 100)⟩,⟨⟨(R u70 Z677 70),Z3832,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1450 u61 61),(R Z2168 u122 122),(R Z2858 u117 117)⟩,⟨⟨Z863,Z4061,Z863,Z863⟩,Z1570,Z2363,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3420,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,(R u100 Z1774 100),(R Z2592 u122 122)⟩,⟨⟨Z528,Z3690,Z528,Z528⟩,Z1281,(R u71 Z1994 71),(R u53 Z2755 53)⟩,⟨⟨(R u71 Z717 71),Z3878,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,(R u108 Z2259 108),Z2899⟩,⟨⟨(R Z897 u66 66),Z4080,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1613 u64 64),Z2388,Z3257⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3469,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1150 71),(R u108 (R u100 Z1839 100) 108),Z2643⟩,⟨⟨Z590,Z3735,Z590,Z590⟩,(R Z1319 u122 122),Z2045,Z2792⟩,⟨⟨(R Z760 u8 8),Z4023,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1511,Z2311,(R u121 Z2943 121)⟩,⟨⟨Z974,Z4099,Z974,Z974⟩,Z1630,Z2421,Z3301⟩⟩,⟨⟨⟨Z434,Z3564,Z434,Z434⟩,Z1191,(R u6 Z1912 6),Z2674⟩,⟨⟨Z633,Z3786,Z633,Z633⟩,Z1414,(R u121 Z2100 121),Z2814⟩,⟨⟨(R u1 Z809 1),Z4042,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1531,Z2335,(R u108 Z3088 108)⟩,⟨⟨Z1002,Z4128,Z1002,Z1002⟩,(R u65 Z1670 65),(R u108 Z2466 108),Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3376,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z1077 6),Z4151,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,Z2544⟩,⟨⟨Z481,Z3632,Z481,Z481⟩,(R Z1237 u27 27),(R u7 Z1965 7),(R u53 Z2703 53)⟩,⟨⟨(R u7 Z688 7),Z3839,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1457,(R (R Z2194 u44 44) u59 59),Z2865⟩,⟨⟨Z875,(R (R Z4066 u27 27) u91 91),Z875,Z875⟩,(R Z1582 u91 91),Z2372,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3430,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1118 7),(R u100 Z1780 100),Z2606⟩,⟨⟨(R Z549 u44 44),Z3708,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1294 u58 58),(R u71 Z2002 71),(R u53 Z2760 53)⟩,⟨⟨(R u71 Z726 71),Z3882,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,(R u108 Z2265 108),Z2908⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4084,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1617,Z2394,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3498,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1156 71),Z1852,Z2647⟩,⟨⟨(R Z602 u5 5),Z3758,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1386,Z2064,Z2797⟩,⟨⟨Z777,Z4028,Z777,Z777⟩,Z1516,Z2320,(R u121 Z3027 121)⟩,⟨⟨Z979,Z4114,Z979,Z979⟩,Z1636,Z2427,Z3305⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3570,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1198,(R u6 Z1921 6),Z2678⟩,⟨⟨(R u6 Z647 6),Z3801,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1418,(R u121 Z2107 121),(R u53 Z2821 53)⟩,⟨⟨(R u65 Z828 65),Z4047,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1536,Z2342,(R u108 Z3098 108)⟩,⟨⟨(R u53 Z1011 53),Z4132,(R u53 Z1011 53),(R u53 Z1011 53)⟩,(R u65 Z1679 65),(R u57 Z2490 57),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3384,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u70 Z1091 70),Z4156,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,(R Z2563 u58 58)⟩,⟨⟨Z504,Z3642,Z504,Z504⟩,(R u121 Z1260 121),(R u7 Z1973 7),(R u53 Z2713 53)⟩,⟨⟨(R u7 Z697 7),Z3861,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1477 u125 125),(R u108 Z2206 108),(R Z2883 u64 64)⟩,⟨⟨Z882,(R (R Z4070 u27 27) u91 91),Z882,Z882⟩,Z1587,Z2378,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3437,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1127 7),(R Z1798 u67 67),Z2626⟩,⟨⟨(R u108 Z560 108),Z3715,(R u108 Z560 108),(R u108 Z560 108)⟩,Z1300,Z2011,Z2765⟩,⟨⟨(R u71 Z732 71),Z3886,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1496,(R u108 (R u100 Z2269 100) 108),(R u57 Z2926 57)⟩,⟨⟨Z931,Z4089,Z931,Z931⟩,Z1622,Z2409,Z3293⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3519,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1168,(R u53 Z1869 53),Z2652⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,Z1390,(R u57 Z2074 57),(R Z2803 u117 117)⟩,⟨⟨(R Z789 u72 72),(R (R Z4033 u27 27) u91 91),(R Z789 u72 72),(R Z789 u72 72)⟩,Z1520,(R Z2327 u125 125),(R u121 Z3039 121)⟩,⟨⟨Z988,Z4119,Z988,Z988⟩,(R u1 Z1644 1),Z2437,Z3309⟩⟩,⟨⟨⟨Z454,Z3595,Z454,Z454⟩,Z1207,(R u70 Z1938 70),Z2682⟩,⟨⟨(R u70 Z661 70),Z3809,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1422 u91 91),Z2135,Z2838⟩,⟨⟨Z840,Z4052,Z840,Z840⟩,Z1544,Z2348,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u53 Z1022 53),Z4137,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u65 Z1685 65),(R u57 (R u53 Z2499 53) 57),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3390,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1099 70),Z4164,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,Z2586⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3661,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1272,(R u7 Z1978 7),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u7 Z704 7),Z3874,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,(R u108 (R u100 Z2254 100) 108),Z2889⟩,⟨⟨(R Z892 u66 66),(R (R Z4075 u27 27) u91 91),(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1609 u64 64),Z2384,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3445,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1142 71),(R u100 Z1832 100),Z2639⟩,⟨⟨(R u108 Z572 108),Z3721,(R u108 Z572 108),(R u108 Z572 108)⟩,Z1307,(R (R Z2034 u8 8) u36 36),Z2770⟩,⟨⟨Z749,Z4018,Z749,Z749⟩,Z1502,(R Z2299 u61 61),(R u121 Z2936 121)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4094,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1626,Z2416,Z3297⟩⟩,⟨⟨⟨Z424,Z3546,Z424,Z424⟩,Z1178,Z1889,Z2660⟩,⟨⟨Z625,Z3778,Z625,Z625⟩,Z1394,(R u57 Z2081 57),(R u53 Z2808 53)⟩,⟨⟨(R u1 Z795 1),Z4038,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,Z2331,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z998,Z4123,Z998,Z998⟩,(R u1 Z1655 1),(R (R Z2458 u44 44) u64 64),Z3315⟩⟩,⟨⟨⟨Z466,Z3613,Z466,Z466⟩,(R Z1214 u72 72),(R u70 Z1946 70),Z2686⟩,⟨⟨(R u70 Z670 70),Z3828,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R Z2142 u58 58),Z2849⟩,⟨⟨Z854,Z4056,Z854,Z854⟩,Z1562,Z2359,Z3198⟩,⟨⟨Z1041,Z4141,Z1041,Z1041⟩,Z1701,(R u57 (R u53 Z2506 53) 57),Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1063 6),Z4147,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1721 100),(R u121 Z2529 121)⟩,⟨⟨(R Z473 u66 66),Z3618,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u57 Z1226 57),Z1952,Z2691⟩,⟨⟨(R u70 Z679 70),Z3833,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1451 u61 61),Z2170,Z2859⟩,⟨⟨(R Z866 u2 2),Z4062,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1575,Z2365,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3422,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1110,(R u100 Z1775 100),(R Z2593 u122 122)⟩,⟨⟨Z533,Z3691,Z533,Z533⟩,(R Z1291 u58 58),(R u71 Z1997 71),(R u53 Z2757 53)⟩,⟨⟨(R u71 Z720 71),Z3879,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,(R u108 (R u100 Z2260 100) 108),Z2900⟩,⟨⟨Z898,Z4081,Z898,Z898⟩,Z1614,Z2389,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3470,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),(R u108 (R u100 Z1840 100) 108),Z2644⟩,⟨⟨Z596,Z3737,Z596,Z596⟩,(R Z1320 u122 122),(R u100 Z2049 100),Z2793⟩,⟨⟨(R Z763 u8 8),Z4024,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1512,Z2313,(R u121 Z2944 121)⟩,⟨⟨Z976,Z4100,Z976,Z976⟩,Z1633,Z2422,Z3302⟩⟩,⟨⟨⟨Z437,Z3566,Z437,Z437⟩,Z1193,(R u6 Z1915 6),Z2675⟩,⟨⟨(R u6 Z635 6),Z3787,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,(R u121 Z2102 121),Z2815⟩,⟨⟨(R u65 Z821 65),Z4044,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,Z2336,(R u108 Z3095 108)⟩,⟨⟨Z1003,Z4129,Z1003,Z1003⟩,(R u65 Z1673 65),(R u108 Z2472 108),Z3320⟩⟩⟩,⟨⟨⟨⟨Z141,Z3378,Z141,Z141⟩,⟨Z1079,Z4152,Z1079,Z1079⟩,(R u100 Z1730 100),Z2547⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3633,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u121 Z1249 121),(R u7 Z1967 7),(R u53 Z2706 53)⟩,⟨⟨(R u7 Z691 7),Z3840,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1466,(R (R Z2195 u44 44) u59 59),Z2875⟩,⟨⟨Z876,(R (R Z4067 u27 27) u91 91),Z876,Z876⟩,(R Z1583 u91 91),Z2374,Z3211⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3432,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),Z1784,(R Z2615 u59 59)⟩,⟨⟨(R Z550 u44 44),Z3710,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1295 u58 58),(R u71 Z2003 71),(R u53 Z2761 53)⟩,⟨⟨(R u71 Z727 71),Z3883,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1492,(R u108 (R u100 Z2266 100) 108),Z2909⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4086,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1618,Z2398,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3501,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1158,(R u53 Z1858 53),Z2648⟩,⟨⟨Z607,Z3759,Z607,Z607⟩,Z1387,(R u57 Z2067 57),(R Z2800 u117 117)⟩,⟨⟨Z781,Z4030,Z781,Z781⟩,Z1517,(R Z2323 u125 125),(R u121 Z3028 121)⟩,⟨⟨Z980,Z4115,Z980,Z980⟩,Z1637,Z2430,Z3306⟩⟩,⟨⟨⟨Z448,Z3589,Z448,Z448⟩,Z1200,(R u6 Z1923 6),(R u100 Z2679 100)⟩,⟨⟨(R u6 Z650 6),Z3803,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1419,(R u121 Z2109 121),Z2823⟩,⟨⟨(R u65 Z830 65),(R (R Z4048 u27 27) u91 91),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,Z2343,(R Z3100 u122 122)⟩,⟨⟨(R u53 Z1013 53),Z4133,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u65 Z1681 65),(R u57 (R u53 Z2493 53) 57),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3385,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1093 70),Z4157,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1744 u66 66),(R Z2565 u58 58)⟩,⟨⟨Z507,Z3644,Z507,Z507⟩,(R u121 Z1261 121),(R u7 Z1974 7),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u7 Z700 7),Z3866,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),Z2222,(R Z2884 u64 64)⟩,⟨⟨Z884,(R (R Z4071 u27 27) u91 91),Z884,Z884⟩,Z1588,Z2381,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z368,Z3439,Z368,Z368⟩,(R u7 Z1129 7),(R u108 (R u100 Z1827 100) 108),Z2632⟩,⟨⟨(R u108 Z563 108),Z3716,(R u108 Z563 108),(R u108 Z563 108)⟩,Z1301,Z2019,Z2766⟩,⟨⟨Z735,Z4015,Z735,Z735⟩,Z1497,(R u108 Z2272 108),(R u57 Z2927 57)⟩,⟨⟨Z937,Z4091,Z937,Z937⟩,Z1623,Z2410,Z3294⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3521,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1170,(R Z1874 u5 5),Z2654⟩,⟨⟨Z618,Z3764,Z618,Z618⟩,Z1391,(R u57 Z2076 57),(R Z2804 u117 117)⟩,⟨⟨(R Z790 u72 72),Z4034,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1522,(R Z2328 u125 125),(R Z3050 u91 91)⟩,⟨⟨Z989,Z4120,Z989,Z989⟩,(R u1 Z1647 1),Z2444,Z3310⟩⟩,⟨⟨⟨Z457,Z3596,Z457,Z457⟩,(R Z1210 u72 72),(R u70 Z1940 70),(R u100 Z2683 100)⟩,⟨⟨(R u70 Z664 70),Z3823,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1424 u91 91),(R (R Z2138 u44 44) u58 58),Z2839⟩,⟨⟨Z845,Z4053,Z845,Z845⟩,Z1549,Z2356,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z1025 u5 5),Z4138,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1687,(R u57 Z2502 57),Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3412,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1100 70),Z4165,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1768 u3 3) u36 36),(R Z2588 u122 122)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3663,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1274,(R u71 Z1988 71),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u7 Z706 7),Z3875,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1482,(R u108 Z2255 108),Z2893⟩,⟨⟨(R Z894 u66 66),(R (R Z4076 u27 27) u91 91),(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1610 u64 64),Z2385,Z3243⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3446,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1144 71),(R u108 (R u100 Z1833 100) 108),Z2640⟩,⟨⟨Z574,Z3722,Z574,Z574⟩,Z1312,(R u100 Z2038 100),Z2771⟩,⟨⟨Z752,Z4019,Z752,Z752⟩,Z1508,Z2304,(R u121 Z2937 121)⟩,⟨⟨Z951,Z4095,Z951,Z951⟩,Z1627,Z2418,Z3298⟩⟩,⟨⟨⟨Z428,Z3550,Z428,Z428⟩,Z1181,(R (R Z1901 u69 69) u117 117),Z2662⟩,⟨⟨(R Z627 u69 69),Z3780,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R u121 Z2093 121),(R u53 Z2810 53)⟩,⟨⟨(R u1 Z798 1),Z4039,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1528,Z2332,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z999,Z4124,Z999,Z999⟩,(R u1 Z1656 1),(R Z2459 u64 64),Z3316⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3614,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1215 u72 72),(R u70 Z1947 70),(R u100 Z2687 100)⟩,⟨⟨(R u70 Z673 70),Z3829,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,(R u108 Z2154 108),Z2850⟩,⟨⟨Z856,Z4057,Z856,Z856⟩,Z1563,Z2360,Z3199⟩,⟨⟨(R (R Z1053 u69 69) u117 117),Z4143,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1710,(R u121 Z2516 121),Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
