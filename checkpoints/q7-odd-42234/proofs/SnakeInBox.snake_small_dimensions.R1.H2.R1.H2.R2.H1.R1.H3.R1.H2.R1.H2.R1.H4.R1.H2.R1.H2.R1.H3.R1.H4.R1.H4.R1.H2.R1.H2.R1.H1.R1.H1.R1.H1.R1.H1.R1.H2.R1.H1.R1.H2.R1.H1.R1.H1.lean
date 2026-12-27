import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 811059) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 3408255) (lf 127005338427555) (lf 127005338427555)) (lf 14161633475) (lf 999920078253801626)) (node (node (lf 10182981046451145187346) (lf 3187075) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11879686309) (lf 2080894) (lf 11879686309) (lf 11879686309)) (lf 110514274869385) (lf 6376103969)) (node (node (lf 50031738740763) (lf 3309867) (lf 50031738740763) (lf 50031738740763)) (lf 33538661720085) (lf 7449862223) (lf 1071983720075411622)) (node (node (lf 2214846489) (lf 3342685) (lf 2214846489) (lf 2214846489)) (lf 103916399648923) (lf 121510599237829) (lf 132507057823917))) (node (node (node (lf 13423149193) (lf 136904835801273) (lf 13423149193) (lf 13423149193)) (node (lf 92919941079177) (lf 136349643374616) (lf 92919941079177) (lf 92919941079177)) (lf 117111747289283) (lf 8389369933)) (node (node (lf 1237015) (lf 3227913) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 138552693194836) (lf 7449468967) (lf 7449468967)) (lf 8560226109437932765320) (lf 15369789635)) (node (node (lf 981871590655615122) (lf 3522871) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163571364) (lf 5436448841) (lf 128108474212521)) (node (node (lf 11208532131) (lf 3539301) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 1540278906820018198) (lf 13503584176538181550126))) (node (node (node (lf 1204243) (lf 141304224522429) (lf 1204243) (lf 1204243)) (node (lf 8560118005452542083208) (lf 102266661453876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630151028807) (lf 1135028616360984732)) (node (node (lf 117658348609682) (lf 3522835) (lf 117658348609682) (lf 117658348609682)) (node (lf 62125695672361) (lf 131956697071716) (lf 62125695672361) (lf 62125695672361)) (lf 14698504387) (lf 130307766132963)) (node (node (lf 12684861595) (lf 3342661) (lf 12684861595) (lf 12684861595)) (lf 1396149972701069334) (lf 5704933395) (lf 15906463915)) (node (node (lf 55528894308389) (lf 3342703) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022027194524) (lf 119311441764505) (lf 140203773452463))) (node (node (node (lf 12013723795) (lf 140203773386943) (lf 12013723795) (lf 12013723795)) (node (lf 837765199746654370) (lf 119859250413626) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023109831) (lf 69825364418639)) (node (node (lf 101715094446217) (lf 3277089) (lf 101715094446217) (lf 101715094446217)) (lf 3557187603) (lf 14832771277) (lf 56631493189671)) (node (node (lf 6375596059) (lf 3375445) (lf 6375596059) (lf 6375596059)) (lf 136351858458792) (lf 8043744303020015894674) (lf 68726792429645)) (node (node (lf 1026919682362613922) (lf 3424633) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1144019321196232862) (lf 12765570287955625001034) (lf 132507192074417)))) (node (node (node (node (lf 1335443) (lf 1859763) (lf 1335443) (lf 1335443)) (node (lf 126455515504802) (lf 3539327) (lf 126455515504802) (lf 126455515504802)) (lf 55530236715075) (lf 6241869909)) (node (node (lf 99516339626131) (lf 3260675) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 125357748158536) (lf 15906218149) (lf 15906218149)) (lf 119310502125705) (lf 1585318752055590944)) (node (node (lf 10404369013426501156891) (lf 3309873) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11363464594523139899412) (lf 16040730831) (lf 128108608659625)) (node (node (lf 10805821596) (lf 3408225) (lf 10805821596) (lf 10805821596)) (lf 105015911211163) (lf 990910679573217476) (lf 139104127590573))) (node (node (node (lf 147339658756124) (lf 136904768684216) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521160359) (lf 102265856147496) (lf 128105521160359) (lf 128105521160359)) (lf 125907840344261) (lf 105181121517887267174711324)) (node (node (lf 5838675991) (lf 3244301) (lf 5838675991) (lf 5838675991)) (node (lf 11879702695) (lf 126458199326806) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 15504007331)) (node (node (lf 2214830107) (lf 3522875) (lf 2214830107) (lf 2214830107)) (lf 846777897163456660) (lf 12396716465226540220488) (lf 136904835670185)) (node (node (lf 11476983971) (lf 3457383) (lf 11476983971) (lf 11476983971)) (lf 11658900734477227884572) (lf 119311441748167) (lf 16175194287))) (node (node (node (lf 5570207763) (lf 139104060407996) (lf 5570207763) (lf 5570207763)) (node (lf 32438747504683) (lf 117659824472116) (lf 32438747504683) (lf 32438747504683)) (lf 12027664488512367419458) (lf 8523604059)) (node (node (lf 31338296188951) (lf 3277077) (lf 31338296188951) (lf 31338296188951)) (node (lf 97318524526761) (lf 131956831289446) (lf 97318524526761) (lf 97318524526761)) (lf 5167996997) (lf 130307766132933)) (node (node (lf 14832378013) (lf 3342663) (lf 14832378013) (lf 14832378013)) (lf 8120639541) (lf 6107586627) (lf 15235375275)) (node (node (lf 95119098552483) (lf 3457393) (lf 95119098552483) (lf 95119098552483)) (lf 8523341883) (lf 136903762026697) (lf 62129856946225))) (node (node (node (lf 7748434236364146507923) (lf 1153061708313116862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009387) (lf 136351925076026) (lf 4094009387) (lf 4094009387)) (lf 1035945575865450695) (lf 140202699612375)) (node (node (lf 119307817394313) (lf 3309861) (lf 119307817394313) (lf 119307817394313)) (lf 3959840803) (lf 15906611405) (lf 1612345298024710182)) (node (node (lf 10805829787) (lf 3490133) (lf 10805829787) (lf 10805829787)) (lf 34638710399003) (lf 46734814781461) (lf 13429788191944442740780)) (node (node (lf 2751782947) (lf 3539321) (lf 2751782947) (lf 2751782947)) (lf 6644342851) (lf 12765570287405265141786) (lf 132507057856721)))) (node (node (node (node (lf 1122313) (lf 3080313) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 1245208) (lf 26940786647049) (lf 26940786647049)) (lf 55530505183301) (lf 51133398294605)) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 138551887888456) (lf 3288719403) (lf 3288719403)) (lf 114912455598217) (lf 6913040483)) (node (node (lf 102814874558611) (lf 3473717) (lf 102814874558611) (lf 102814874558611)) (lf 101716973740181) (lf 14966972615) (lf 136904835915977)) (node (node (lf 2617548835) (lf 3514795) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 990909030104334484) (lf 62129856897103))) (node (node (node (lf 13691617436) (lf 208915598770268) (lf 13691617436) (lf 13691617436)) (node (lf 101716168319113) (lf 117659019165736) (lf 101716168319113) (lf 101716168319113)) (lf 1026932878649893058) (lf 139103053766861)) (node (node (lf 10256777031044749778962) (lf 3162383) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12819226795) (lf 139652339056726) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 59930162520133)) (node (node (lf 2214830101) (lf 3309885) (lf 2214830101) (lf 2214830101)) (lf 4228276263) (lf 114912791199944) (lf 9150634525732254580904)) (node (node (lf 8338730055520019054755) (lf 3195245) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021037) (lf 122609976533143) (lf 140203907735759))) (node (node (node (lf 3422773267) (lf 210015244632158) (lf 3422773267) (lf 3422773267)) (node (lf 11745468587) (lf 131953475846196) (lf 11745468587) (lf 11745468587)) (lf 118210990497987) (lf 6376054815)) (node (node (lf 10330428896601853558792) (lf 3490073) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97318457409704) (lf 136355548954736) (lf 97318457409704) (lf 97318457409704)) (lf 6241755205) (lf 1062977070778040516)) (node (node (lf 8117414157133615939732) (lf 3457353) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339638497305) (lf 14698586323) (lf 129757540335786)) (node (node (lf 125905692565667) (lf 3391859) (lf 125905692565667) (lf 125905692565667)) (lf 8523341855) (lf 1117012018962530504) (lf 1657386792661942320))) (node (node (node (lf 29139004465171) (lf 141304358969585) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315267629) (lf 1736788) (lf 7315267629) (lf 7315267629)) (lf 40136939708425) (lf 140202699579599)) (node (node (lf 7969822186296669536392) (lf 3375401) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12148170899) (lf 5436465223) (lf 131407277777095)) (node (node (lf 10671579287) (lf 3424599) (lf 10671579287) (lf 10671579287)) (lf 11584834534455804051482) (lf 1531270608053633044) (lf 16175177901)) (node (node (lf 6912548903) (lf 3391869) (lf 6912548903) (lf 6912548903)) (lf 97322144410151951708749891) (lf 121510733439179) (lf 141303419314353)))) (node (node (node (node (lf 145140367032329) (lf 25233924152) (lf 145140367032329) (lf 145140367032329)) (node (lf 10920724719606218145800) (lf 119856968712216) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11953940561512800755778) (lf 68725718605853)) (node (node (lf 954848893111279762) (lf 3547567) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (lf 128107668971721) (lf 6913024035)) (node (node (lf 120407194820755) (lf 3408183) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447589) (lf 1712209) (lf 132506789388489)) (node (node (lf 2886000675) (lf 3375461) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 47834326425623) (lf 69826438291535))) (node (node (node (lf 1433759) (lf 1711436585126035516) (lf 1433759) (lf 1433759)) (node (lf 128105521160329) (lf 131952670539816) (lf 128105521160329) (lf 128105521160329)) (lf 1630279) (lf 1135028616763703500)) (node (node (lf 118208171532435) (lf 3293455) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (lf 14698520779) (lf 1603340847750594628)) (node (node (lf 6241361941) (lf 3490115) (lf 6241361941) (lf 6241361941)) (lf 1396149973103820838) (lf 1728595) (lf 16040960203)) (node (node (lf 55528357404707) (lf 3162479) (lf 55528357404707) (lf 55528357404707)) (lf 851282596235411612) (lf 999917878962077846) (lf 16040911023))) (node (node (node (lf 10403094675) (lf 1720444884026638398) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 1523770) (lf 102816082649251) (lf 102816082649251)) (lf 127008023060679) (lf 69825364451415)) (node (node (lf 101715094462601) (lf 3244315) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466419) (lf 139654620758136) (lf 1466419) (lf 1466419)) (lf 13758980293) (lf 1062977070777794724)) (node (node (lf 4228128799) (lf 3342667) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 14430134467) (lf 62129722662989)) (node (node (lf 125906229469349) (lf 3539315) (lf 125906229469349) (lf 125906229469349)) (lf 105015844126878) (lf 1117012018828214424) (lf 132507192107217))) (node (node (node (lf 46731190542357) (lf 141304291885296) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 1884262) (lf 11879686315) (lf 11879686315)) (lf 1477224663142137864) (lf 1144036915530088606)) (node (node (lf 50029859676187) (lf 3162411) (lf 50029859676187) (lf 50029859676187)) (lf 1482805) (lf 6375989323) (lf 1071984270166999238)) (node (node (lf 14966579351) (lf 3359067) (lf 14966579351) (lf 14966579351)) (lf 105016045559987) (lf 119311307530389) (lf 16980484301)) (node (node (lf 10847144907794660253730) (lf 3506557) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 15235326147) (lf 122610245001371) (lf 9445818464107209818288))))) (node (node (node (node (node (lf 548883) (lf 679987) (lf 548883) (lf 548883)) (node (lf 95668787273890) (lf 3441023) (lf 95668787273890) (lf 95668787273890)) (lf 8338874188302428700867) (lf 990912328639266970)) (node (node (lf 86321931657363) (lf 3195139) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 116561655005256) (lf 12685025453) (lf 12685025453)) (lf 119311039013063) (lf 6241787937)) (node (node (lf 50031738707987) (lf 3440943) (lf 50031738707987) (lf 50031738707987)) (lf 11363464596172608782372) (lf 14027448523) (lf 132506789404901)) (node (node (lf 2214830105) (lf 3318163) (lf 2214830105) (lf 2214830105)) (lf 103916399583387) (lf 121510599237781) (lf 139104396091597))) (node (node (node (lf 368669) (lf 140754200363224) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 138548666662936) (lf 128104447402149) (lf 128104447402149)) (lf 125907840311491) (lf 8389369885)) (node (node (lf 1677910035) (lf 3260681) (lf 1677910035) (lf 1677910035)) (node (lf 7449600047) (lf 139652204838996) (lf 7449600047) (lf 7449600047)) (lf 8560262138234951729288) (lf 15369789603)) (node (node (lf 981886983818403986) (lf 3359035) (lf 981886983818403986) (lf 981886983818403986)) (lf 846777897163571348) (lf 62127843418185) (lf 136905372803273)) (node (node (lf 11476967587) (lf 3359079) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 1540282755446259734) (lf 16175194343))) (node (node (node (lf 1543675923) (lf 140754468831452) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123400) (lf 1474612) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687899719) (lf 1826911)) (node (node (lf 1253401) (lf 3178773) (lf 1253401) (lf 1253401)) (node (lf 1369121227842879528) (lf 136354743648356) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 981897982156300482) (lf 128108474425541)) (node (node (lf 14832345243) (lf 3162439) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 6107619411) (lf 16040878283)) (node (node (lf 55528894341157) (lf 3375473) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 136903762043081) (lf 9372026984762097385646))) (node (node (node (lf 14161207443) (lf 140754603065566) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (lf 963883583378350274) (lf 69825364418591)) (node (node (lf 119307280490633) (lf 3391779) (lf 119307280490633) (lf 119307280490633)) (lf 483379) (lf 15906513101) (lf 61029808136231)) (node (node (lf 4228112407) (lf 3391829) (lf 4228112407) (lf 4228112407)) (lf 136351858458776) (lf 1744981) (lf 68726792429613)) (node (node (lf 1026919682631049378) (lf 3449251) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1597507) (lf 12765570287955625000986) (lf 141303419363537)))) (node (node (node (node (lf 1597587) (lf 1728691) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 6241869901)) (node (node (lf 117108525670547) (lf 3285391) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 126457259802696) (lf 15906349229) (lf 15906349229)) (lf 128106595147913) (lf 193520355377184)) (node (node (lf 87421711769747) (lf 3375413) (lf 87421711769747) (lf 87421711769747)) (lf 11363464596172608667668) (lf 13893198023) (lf 136905372803303)) (node (node (lf 10805821592) (lf 3440993) (lf 10805821592) (lf 10805821592)) (lf 102816351084699) (lf 8117540287063797563540) (lf 9298240007367613317292))) (node (node (node (lf 1417373) (lf 1153058409375531192) (lf 1417373) (lf 1417373)) (node (lf 101716705222821) (lf 1376296) (lf 101716705222821) (lf 101716705222821)) (lf 125908377215173) (lf 121510733455565)) (node (node (lf 2080563219) (lf 3260685) (lf 2080563219) (lf 2080563219)) (node (lf 12819243183) (lf 131955757547606) (lf 12819243183) (lf 12819243183)) (lf 1486230763086635074) (lf 1859779)) (node (node (lf 1946378261) (lf 3178813) (lf 1946378261) (lf 1946378261)) (lf 3825623063) (lf 132505178595533) (lf 9150666052579048063176)) (node (node (lf 12013854883) (lf 3506535) (lf 12013854883) (lf 12013854883)) (lf 103916399665325) (lf 122610110881991) (lf 140203907735783))) (node (node (node (lf 1812127763) (lf 1153060608667254972) (lf 1812127763) (lf 1812127763)) (node (lf 1342097980676988962) (lf 119858847760436) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 12027736546106405347394) (lf 6376087583)) (node (node (lf 18143619751945) (lf 3162391) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849709) (lf 136354877866086) (lf 132503030849709) (lf 132503030849709)) (lf 7315497035) (lf 130307766132901)) (node (node (lf 12684861589) (lf 3375433) (lf 12684861589) (lf 12684861589)) (lf 3825541145) (lf 6107586579) (lf 130857723248842)) (node (node (lf 99517145063587) (lf 3482023) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 119311307448473) (lf 1657386792662171728))) (node (node (node (lf 1220629) (lf 140203706269886) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 138550948364346) (lf 7315234859) (lf 7315234859)) (lf 1035945575865442498) (lf 122610245099679)) (node (node (lf 6789122479188201341064) (lf 3211559) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840787) (lf 8707854109071898132676) (lf 1612349146650951718)) (node (node (lf 10805829783) (lf 3539285) (lf 10805829783) (lf 10805829783)) (lf 33539064487963) (lf 51132995510293) (lf 16175177957)) (node (node (lf 56627600613411) (lf 3187075) (lf 56627600613411) (lf 56627600613411)) (lf 5033746499) (lf 122610379350227) (lf 141303419347153)))) (node (node (node (node (lf 40134926082057) (lf 25233924152) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 109961363914776) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042054213) (lf 68725718605909)) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 139651399532616) (lf 3288719399) (lf 3288719399)) (lf 128107668906181) (lf 6778806339)) (node (node (lf 120407060603027) (lf 3506485) (lf 120407060603027) (lf 120407060603027)) (lf 103915996995749) (lf 16040714439) (lf 136904835915945)) (node (node (lf 2885984291) (lf 3195235) (lf 2885984291) (lf 2885984291)) (lf 846779546229620890) (lf 990910679573102740) (lf 62129856897071))) (node (node (node (lf 385055) (lf 208915598770236) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 119858042454056) (lf 128105521160357) (lf 128105521160357)) (lf 1026937276696404162) (lf 139103053766813)) (node (node (lf 87421443301523) (lf 3211535) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 125358956118106) (lf 16040452267) (lf 16040452267)) (lf 13893214411) (lf 59930162520101)) (node (node (lf 4093911069) (lf 3277119) (lf 4093911069) (lf 4093911069)) (lf 4228276247) (lf 131955422773452) (lf 9150666052579047833768)) (node (node (lf 1351717) (lf 3244397) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 999917878962176198) (lf 140203907735727))) (node (node (node (lf 5570256915) (lf 210015244632126) (lf 5570256915) (lf 5570256915)) (node (lf 102815948431523) (lf 136351522422836) (lf 102815948431523) (lf 102815948431523)) (lf 127007083520195) (lf 8523604047)) (node (node (lf 10330428900450345582600) (lf 3522841) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 131953275027628) (lf 138554572243056) (lf 131953275027628) (lf 131953275027628)) (lf 7315497029) (lf 1062977070778040484)) (node (node (lf 1302559) (lf 3162443) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 14295916739) (lf 130857051963562)) (node (node (lf 125906229436579) (lf 3424627) (lf 125906229436579) (lf 125906229436579)) (lf 11732696719070832476190) (lf 977398781112287384) (lf 1657386792527724592))) (node (node (node (lf 46731190509587) (lf 141304224751857) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009381) (lf 1753174) (lf 4094009381) (lf 4094009381)) (lf 1477224663142154308) (lf 140202699579551)) (node (node (lf 7969822190145161576584) (lf 3408169) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550824099) (lf 6376005711) (lf 131407277777063)) (node (node (lf 12819095707) (lf 3473751) (lf 12819095707) (lf 12819095707)) (lf 11584834534455803985946) (lf 12544200348022960848916) (lf 16980484325)) (node (node (lf 56628003266595) (lf 3416479) (lf 56628003266595) (lf 56628003266595)) (lf 13356277955) (lf 121510733373595) (lf 9445818464107210014928)))) (node (node (node (node (lf 110512261243017) (lf 141303956185305) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724719606218129416) (lf 125354526933016) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11953940565911115702338) (lf 6241820749)) (node (node (lf 954862087250813074) (lf 3383707) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (lf 119311039013001) (lf 13060754226330580041762)) (node (node (lf 120409073901723) (lf 3424567) (lf 120409073901723) (lf 120409073901723)) (lf 103916265447573) (lf 5436465229) (lf 132506789388457)) (node (node (lf 3422871587) (lf 3391845) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 52232641372183) (lf 69826438291503))) (node (node (node (lf 1695903) (lf 1711436585126035516) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 136350717116456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655337027) (lf 995415378645057692)) (node (node (lf 86871620378770) (lf 3326223) (lf 86871620378770) (lf 86871620378770)) (node (lf 8781505959783715651750) (lf 138553095848026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416439491) (lf 1603340847750594596)) (node (node (lf 6241624093) (lf 3178821) (lf 6241624093) (lf 6241624093)) (lf 1396149973103820822) (lf 5839167571) (lf 16040960171)) (node (node (lf 55528894275619) (lf 3211631) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429913260) (lf 999917328870719638) (lf 17114718415))) (node (node (node (lf 12013707411) (lf 141304358887647) (lf 12013707411) (lf 12013707411)) (node (lf 11745452195) (lf 109963645616186) (lf 11745452195) (lf 11745452195)) (lf 118211393151171) (lf 52232909938719)) (node (node (lf 119307280507017) (lf 3277083) (lf 119307280507017) (lf 119307280507017)) (node (lf 434227) (lf 139654889193596) (lf 434227) (lf 434227)) (lf 14832738507) (lf 1892455)) (node (node (lf 6375612447) (lf 3178833) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 14430134419) (lf 62129722662957)) (node (node (lf 125906229502117) (lf 3252619) (lf 125906229502117) (lf 125906229502117)) (lf 139650796044462) (lf 1794139) (lf 132507192107185))) (node (node (node (lf 46732801155093) (lf 141304291852528) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 1966192) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 1144036915530023070)) (node (node (lf 32437539397651) (lf 3195179) (lf 32437539397651) (lf 32437539397651)) (lf 33538661834789) (lf 7449731147) (lf 1071984270166999206)) (node (node (lf 14966841503) (lf 3391835) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 121510330785989) (lf 16980484269)) (node (node (lf 96218610196643) (lf 3539325) (lf 96218610196643) (lf 96218610196643)) (lf 13624729795) (lf 120410684874907) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 548899) (lf 203416228479026) (lf 548899) (lf 548899)) (node (lf 126455112851618) (lf 3473791) (lf 126455112851618) (lf 126455112851618)) (lf 1613893) (lf 999919527894007962)) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 117661166649416) (lf 15906250925) (lf 15906250925)) (lf 114912455614601) (lf 193520355475536)) (node (node (lf 10404224882845128286226) (lf 3178801) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608782356) (lf 14027448519) (lf 136904835916005)) (node (node (lf 1297054836638056472) (lf 3342687) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 105015911276715) (lf 119311307415701) (lf 139104396091565))) (node (node (node (lf 630813) (lf 140754200363192) (lf 630813) (lf 630813)) (node (lf 101716705222823) (lf 139648178307096) (lf 101716705222823) (lf 101716705222823)) (lf 125908377182403) (lf 68725718556749)) (node (node (lf 2080579607) (lf 3178765) (lf 2080579607) (lf 2080579607)) (node (lf 91277957943850287122169894) (lf 119861129461846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8560262142083443769480) (lf 1892579)) (node (node (lf 981886983952621714) (lf 3391803) (lf 981886983952621714) (lf 981886983952621714)) (lf 828761849185206420) (lf 7583965261) (lf 136905372803241)) (node (node (lf 12013838499) (lf 3408231) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 12617996332616565440534) (lf 17114734831))) (node (node (node (lf 1812111379) (lf 140754468831420) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034107016) (lf 109963242962996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687883331) (lf 6376087639)) (node (node (lf 18143619768341) (lf 3195157) (lf 18143619768341) (lf 18143619768341)) (node (lf 1369155862660497452) (lf 138553766936676) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 1679437) (lf 130307497681093)) (node (node (lf 10805813397) (lf 3211591) (lf 10805813397) (lf 10805813397)) (lf 3825639465) (lf 5839151171) (lf 16040878251)) (node (node (lf 10773132750418941878306) (lf 3408241) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 4228341807) (lf 119311441666201) (lf 1974385))) (node (node (node (lf 12013756563) (lf 140754603065534) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 126456320278586) (lf 3288703019) (lf 3288703019)) (lf 1035941177416278210) (lf 105785658223678075989245982)) (node (node (lf 119309428007061) (lf 3178789) (lf 119309428007061) (lf 119309428007061)) (lf 417827) (lf 14832738501) (lf 1612349146651181126)) (node (node (lf 6375596055) (lf 3424597) (lf 6375596055) (lf 6375596055)) (lf 136351858360472) (lf 51132995625029) (lf 13429734148748914294828)) (node (node (lf 1026919682631073957) (lf 3473785) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 4765294659) (lf 12765570287955624935450) (lf 141303419363505)))) (node (node (node (node (lf 1597603) (lf 15168323762) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 98966247473176) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 8389369947)) (node (node (lf 117110136283283) (lf 3326211) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 131954818023496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013061) (lf 193520221159456)) (node (node (lf 102815008792731) (lf 3391797) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447603) (lf 14966972619) (lf 132506789404873)) (node (node (lf 10805805208) (lf 3473761) (lf 10805805208) (lf 10805805208)) (lf 855787295844221098) (lf 990910679573217428) (lf 1957999))) (node (node (node (lf 1679517) (lf 2072701) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 109962437656616) (lf 97318121808009) (lf 97318121808009)) (lf 125908377247941) (lf 139103053766869)) (node (node (lf 5838659603) (lf 3293453) (lf 5838659603) (lf 5838659603)) (node (lf 16040468655) (lf 136353804124246) (lf 16040468655) (lf 16040468655)) (lf 1486237360290627659) (lf 1859747)) (node (node (lf 4093878299) (lf 3195197) (lf 4093878299) (lf 4093878299)) (lf 4228325399) (lf 132505178595529) (lf 9150666052579048063144)) (node (node (lf 15235080355) (lf 3539303) (lf 15235080355) (lf 15235080355)) (lf 103916399665309) (lf 122610110881943) (lf 132507192058063))) (node (node (node (lf 3422740499) (lf 2089087) (lf 3422740499) (lf 3422740499)) (node (lf 1342104577880981547) (lf 125356405981236) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 12027736550504854511682) (lf 6376054863)) (node (node (lf 31338296188937) (lf 3211543) (lf 31338296188937) (lf 31338296188937)) (node (lf 132503030849705) (lf 138553901154406) (lf 132503030849705) (lf 132503030849705)) (lf 5436448837) (lf 128108474179749)) (node (node (lf 14832345237) (lf 3408201) (lf 14832345237) (lf 14832345237)) (lf 8120639529) (lf 102157552558725185994768402) (lf 130857723248810)) (node (node (lf 125905424130211) (lf 3506545) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 136903762026649) (lf 1657386792662171696))) (node (node (node (lf 29138736029715) (lf 141304359002361) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 139650460008506) (lf 3288703013) (lf 3288703013)) (lf 1646665) (lf 140202699612367)) (node (node (lf 7969714099905612644488) (lf 3227943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550840499) (lf 1695823) (lf 131407277777123)) (node (node (lf 12819112095) (lf 3359063) (lf 12819112095) (lf 12819112095)) (lf 34638576115739) (lf 1531274456545771588) (lf 16980517101)) (node (node (lf 3154452519) (lf 3219847) (lf 3154452519) (lf 3154452519)) (lf 6644359235) (lf 122610379350219) (lf 141303419347121)))) (node (node (node (node (lf 145138219417609) (lf 25233924152) (lf 145138219417609) (lf 145138219417609)) (node (lf 10920724719606218145828) (lf 116558433779736) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042086981) (lf 51133398294557)) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 117661971955796) (lf 4228259887) (lf 4228259887)) (lf 119310502109321) (lf 6778806307)) (node (node (lf 120409073885339) (lf 3522869) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995733) (lf 16040845519) (lf 128108608430249)) (node (node (lf 3422855203) (lf 3228003) (lf 3422855203) (lf 3422855203)) (lf 855786745484361882) (lf 1761367) (lf 69826572574799))) (node (node (node (lf 647199) (lf 208915598639164) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 125355600674856) (lf 128104447385737) (lf 128104447385737)) (lf 1026937276964839618) (lf 139103053717709)) (node (node (lf 118207768879251) (lf 3244303) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 126458467762266) (lf 12819226791) (lf 12819226791)) (lf 120410282221763) (lf 55531981545509)) (node (node (lf 6241394717) (lf 3350935) (lf 6241394717) (lf 6241394717)) (lf 3422871575) (lf 131955422773448) (lf 9150666052578913616040)) (node (node (lf 29139809902627) (lf 3309933) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 999917878962176150) (lf 17114718439))) (node (node (node (lf 82814444134824463330082835) (lf 210015244501054) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234467) (lf 138550545711156) (lf 11611234467) (lf 11611234467)) (lf 118211393167559) (lf 8523603999)) (node (node (lf 84122774184073) (lf 3162395) (lf 84122774184073) (lf 84122774184073)) (node (lf 131953275027624) (lf 139654083887216) (lf 131953275027624) (lf 131953275027624)) (lf 7315628109) (lf 1044961022799544484)) (node (node (lf 2214846491) (lf 3195211) (lf 2214846491) (lf 2214846491)) (lf 66524279119897) (lf 14295916691) (lf 1941613)) (node (node (lf 99517413531813) (lf 3473779) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 1117012018962530456) (lf 132507192107241))) (node (node (node (lf 46732801122323) (lf 1157564759124410608) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 1785946) (lf 7315234853) (lf 7315234853)) (lf 1477220814650114056) (lf 1144036915530088654)) (node (node (lf 7969822190145161560200) (lf 3457321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550824083) (lf 7449747535) (lf 128108608413863)) (node (node (lf 14966579355) (lf 3490135) (lf 14966579355) (lf 14966579355)) (lf 11584825526706189451290) (lf 1531274456545656852) (lf 15906676941)) (node (node (lf 6912532515) (lf 3441021) (lf 6912532515) (lf 6912532515)) (lf 13624713411) (lf 122610245066955) (lf 9445818464107210014896)))) (node (node (node (node (lf 11275534473) (lf 141303956185273) (lf 11275534473) (lf 11275534473)) (node (lf 97318121824421) (lf 126454038577176) (lf 97318121824421) (lf 97318121824421)) (lf 117111478853827) (lf 8389369941)) (node (node (lf 954862087519248530) (lf 3178761) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468971) (lf 131955623329876) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443769540) (lf 15504023779)) (node (node (lf 120409073868947) (lf 3473719) (lf 120409073868947) (lf 120409073868947)) (lf 101716973625493) (lf 5436465225) (lf 136904835899593)) (node (node (lf 6644129827) (lf 3424613) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 1540282755446358086) (lf 13503521126143398363182))) (node (node (node (lf 1695919) (lf 141304224653533) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 138549740404776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56629748359235) (lf 1135028616763703452)) (node (node (lf 117657945956498) (lf 3358995) (lf 117657945956498) (lf 117657945956498)) (node (lf 1450033) (lf 139652607492186) (lf 1450033) (lf 1450033)) (lf 13893198019) (lf 1603336999258325028)) (node (node (lf 10805813403) (lf 3195205) (lf 10805813403) (lf 10805813403)) (lf 1396146674166186006) (lf 6107603027) (lf 15906660555)) (node (node (lf 29140078370853) (lf 3285391) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429913244) (lf 119311441764553) (lf 17114718383))) (node (node (node (lf 14161191059) (lf 141304358887615) (lf 14161191059) (lf 14161191059)) (node (lf 12550791339) (lf 116560715481146) (lf 12550791339) (lf 12550791339)) (lf 127007486173379) (lf 69825364451407)) (node (node (lf 119309428007063) (lf 3178785) (lf 119309428007063) (lf 119309428007063)) (lf 3959857203) (lf 15906480331) (lf 61029808365639)) (node (node (lf 2080595991) (lf 3342673) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 14698569923) (lf 68727060930637)) (node (node (lf 810742502202319010) (lf 3375481) (lf 810742502202319010) (lf 810742502202319010)) (lf 139650796044446) (lf 52233044189267) (lf 141303419363561))) (node (node (node (lf 46732801187861) (lf 141304157634800) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 2031736) (lf 12684992683) (lf 12684992683)) (lf 119310502125765) (lf 1144036915261587614)) (node (node (lf 50031738724379) (lf 3244331) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834773) (lf 6375989319) (lf 1044962122311188646)) (node (node (lf 8191210140627843104918) (lf 3440987) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 121510330785941) (lf 139104396091621)) (node (node (lf 127004935774371) (lf 3359103) (lf 127004935774371) (lf 127004935774371)) (lf 14161600707) (lf 999920078253867210) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 141841429446674) (lf 1859795) (lf 141841429446674) (lf 141841429446674)) (node (lf 126455515512999) (lf 3506559) (lf 126455515512999) (lf 126455515512999)) (lf 46734143692867) (lf 1810525)) (node (node (lf 117108257235091) (lf 3227907) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 119860189937736) (lf 12684992677) (lf 12684992677)) (lf 128107668906183) (lf 193520355475488)) (node (node (lf 10404368998033204142098) (lf 3211569) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363446580124630417428) (lf 14966989007) (lf 128108608659657)) (node (node (lf 88521357631641) (lf 3375457) (lf 88521357631641) (lf 88521357631641)) (lf 105015911276699) (lf 121510330671253) (lf 139104127590605))) (node (node (node (lf 630829) (lf 140754200232120) (lf 630829) (lf 630829)) (node (lf 101716168335497) (lf 98967321215016) (lf 101716168335497) (lf 101716168335497)) (lf 117111747322053) (lf 68725718556701)) (node (node (lf 47830836387863) (lf 3195149) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702699) (lf 125358687682646) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 15504007363)) (node (node (lf 1286173) (lf 3440955) (lf 1286173) (lf 1286173)) (lf 846776247694688404) (lf 7583965257) (lf 132506789159081)) (node (node (lf 15235063971) (lf 3424615) (lf 15235063971) (lf 15235063971)) (lf 11658617006051033448476) (lf 122610110882003) (lf 16175194319))) (node (node (node (lf 3422724115) (lf 140754468700348) (lf 3422724115) (lf 3422724115)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 6376087631)) (node (node (lf 13745439023113) (lf 3227925) (lf 13745439023113) (lf 13745439023113)) (node (lf 1369155862660481064) (lf 139653278580836) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 5436448843) (lf 125909316706469)) (node (node (lf 12684894365) (lf 3227975) (lf 12684894365) (lf 12684894365)) (lf 3825639449) (lf 5839151123) (lf 16040681643)) (node (node (lf 10773348923201055662114) (lf 3441009) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 4228341791) (lf 136903762043033) (lf 62129856946257))) (node (node (node (lf 14161240211) (lf 140754602934462) (lf 14161240211) (lf 14161240211)) (node (lf 3020251173) (lf 131953878499386) (lf 3020251173) (lf 3020251173)) (lf 1035945575462789314) (lf 122610245099727)) (node (node (lf 101715631349897) (lf 3227941) (lf 101715631349897) (lf 101715631349897)) (lf 417811) (lf 15906480325) (lf 1612349146651181094)) (node (node (lf 6375858207) (lf 3473749) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 51132995624981) (lf 13429788193594314162220)) (node (node (lf 1368103) (lf 3506553) (lf 1368103) (lf 1368103)) (lf 5033730115) (lf 12765561280206010400794) (lf 141303419347177)))) (node (node (node (node (lf 13020446866) (lf 2039929) (lf 13020446866) (lf 13020446866)) (node (lf 22542605918217) (lf 102264782405656) (lf 22542605918217) (lf 22542605918217)) (lf 46734412161093) (lf 6241869853)) (node (node (lf 99516339658901) (lf 3350935) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 128107132035269) (lf 1859683)) (node (node (lf 120407194837147) (lf 3424565) (lf 120407194837147) (lf 120407194837147)) (lf 101716973740197) (lf 16040714443) (lf 132506789404841)) (node (node (lf 1335331) (lf 3490145) (lf 1335331) (lf 1335331)) (lf 855787295844221082) (lf 972894631594852500) (lf 69826572574823))) (node (node (node (lf 1679533) (lf 68726792364093) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 116559507521576) (lf 128104984289445) (lf 128104984289445)) (lf 954875284611965122) (lf 121510733455517)) (node (node (lf 5838725143) (lf 3326221) (lf 5838725143) (lf 5838725143)) (node (lf 11745452199) (lf 138552827412566) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 1876069)) (node (node (lf 6241361947) (lf 3277117) (lf 6241361947) (lf 6241361947)) (lf 3825524759) (lf 132505178579145) (lf 8855486620552901755048)) (node (node (lf 12013887651) (lf 3178861) (lf 12013887651) (lf 12013887651)) (lf 139100906021045) (lf 122609976631495) (lf 132507192058031))) (node (node (node (lf 5570224147) (lf 69826438225983) (lf 5570224147) (lf 5570224147)) (node (lf 102816082665643) (lf 126455917625396) (lf 102816082665643) (lf 102816082665643)) (lf 113812943986883) (lf 8523604055)) (node (node (lf 10330428900450345598996) (lf 3227927) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030833321) (lf 139653412798566) (lf 132503030833321) (lf 132503030833321)) (lf 7315529805) (lf 130307497435301)) (node (node (lf 14832607389) (lf 3424585) (lf 14832607389) (lf 14832607389)) (lf 8120639513) (lf 14430150867) (lf 130857723052202)) (node (node (lf 99517413499043) (lf 3359091) (lf 99517413499043) (lf 99517413499043)) (lf 8523341871) (lf 136903761928345) (lf 13577312605488510795824))) (node (node (node (lf 46730922074131) (lf 141304359002353) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 1638472) (lf 4094042157) (lf 4094042157)) (lf 44535120453701) (lf 140202699612319)) (node (node (lf 7969822190145161576596) (lf 3309863) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148170915) (lf 5436465227) (lf 128108608643271)) (node (node (lf 14966595743) (lf 3408215) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051498) (lf 1531274456545771540) (lf 16175177933)) (node (node (lf 56628003282983) (lf 3375485) (lf 56628003282983) (lf 56628003282983)) (lf 6644392003) (lf 122610379350171) (lf 141303419314385)))) (node (node (node (node (lf 145140366901257) (lf 25233924152) (lf 145140366901257) (lf 145140366901257)) (node (lf 10920724715757726105608) (lf 117657945423896) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11953868503918762827842) (lf 68725718605901)) (node (node (lf 810733705035423890) (lf 3514795) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (lf 128106595131529) (lf 6913024067)) (node (node (lf 102815008776339) (lf 3359031) (lf 102815008776339) (lf 102815008776339)) (lf 99517816152213) (lf 8781650092566125297862) (lf 136905372803301)) (node (node (lf 6644080675) (lf 3309923) (lf 6644080675) (lf 6644080675)) (lf 1548349) (lf 52232641470535) (lf 69826572574767))) (node (node (node (lf 148439304618014) (lf 1711436585126035516) (lf 148439304618014) (lf 148439304618014)) (node (lf 101716705222793) (lf 126455112319016) (lf 101716705222793) (lf 101716705222793)) (lf 1026937276964864197) (lf 139103053717661)) (node (node (lf 118208171548823) (lf 3260687) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 131956025983066) (lf 16040452263) (lf 16040452263)) (lf 13758980291) (lf 59930162274341)) (node (node (lf 4093878293) (lf 3547567) (lf 4093878293) (lf 4093878293)) (lf 4228177943) (lf 131955422757064) (lf 16040960227)) (node (node (lf 55528088969251) (lf 3342701) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 972895731106496662) (lf 16040911055))) (node (node (node (lf 10134659219) (lf 1720444884026638398) (lf 10134659219) (lf 10134659219)) (node (lf 12550774955) (lf 139650057355316) (lf 12550774955) (lf 12550774955)) (lf 127007486189767) (lf 52232909938767)) (node (node (lf 101715094462613) (lf 3195163) (lf 101715094462613) (lf 101715094462613)) (node (lf 131953275011240) (lf 138555109113976) (lf 131953275011240) (lf 131953275011240)) (lf 14027432139) (lf 1062975421309026468)) (node (node (lf 2214846487) (lf 3244363) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 14698602707) (lf 68727060930661)) (node (node (lf 125905692598437) (lf 3506547) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 1117012018962432152) (lf 141303419363565))) (node (node (node (lf 29139004497941) (lf 141304291885304) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 1867876) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154248) (lf 1004422578034032798)) (node (node (lf 1269787) (lf 3522857) (lf 1269787) (lf 1269787)) (lf 837768498751226002) (lf 5302214727) (lf 127008828350631)) (node (node (lf 12819095703) (lf 3539287) (lf 12819095703) (lf 12819095703)) (lf 11584834533905444192282) (lf 119311307530437) (lf 15906676909)) (node (node (lf 6912598055) (lf 3473789) (lf 6912598055) (lf 6912598055)) (lf 14161584323) (lf 122610245066907) (lf 8892402629997261095088)))) (node (node (node (node (lf 13423018121) (lf 141303956054201) (lf 13423018121) (lf 13423018121)) (node (lf 101716168335525) (lf 131951596797976) (lf 101716168335525) (lf 101716168335525)) (lf 125907571876035) (lf 6241820701)) (node (node (lf 954862087519273109) (lf 3211529) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (lf 7969930299079227113608) (lf 1876195)) (node (node (lf 837756402579759250) (lf 3506487) (lf 837756402579759250) (lf 837756402579759250)) (lf 103915996881045) (lf 7583965263) (lf 136904835899561)) (node (node (lf 87650737709102135901454371) (lf 3457381) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860077) (lf 1540282755446358038) (lf 13503584177088541343790))) (node (node (node (lf 13825851550) (lf 141304224653501) (lf 13825851550) (lf 13825851550)) (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47834058006599) (lf 1135028616763637916)) (node (node (lf 117658348617879) (lf 3391763) (lf 117658348617879) (lf 117658348617879)) (node (lf 62125695688745) (lf 126459138850916) (lf 62125695688745) (lf 62125695688745)) (lf 14698537163) (lf 1603340847750348836)) (node (node (lf 10537361557) (lf 3227973) (lf 10537361557) (lf 10537361557)) (lf 1396149973103722518) (lf 5704933443) (lf 15906660523)) (node (node (lf 55528357437477) (lf 3309935) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429847708) (lf 136903762043093) (lf 140203773452495))) (node (node (node (lf 10403111059) (lf 141304358756543) (lf 10403111059) (lf 10403111059)) (node (lf 12550758563) (lf 117660227125306) (lf 12550758563) (lf 12550758563)) (lf 127008023044291) (lf 69825364451359)) (node (node (lf 119307817394325) (lf 3211553) (lf 119307817394325) (lf 119307817394325)) (lf 3557187619) (lf 14027432133) (lf 61029808365607)) (node (node (lf 4228112411) (lf 3277139) (lf 4228112411) (lf 4228112411)) (lf 101716906541208) (lf 14698569875) (lf 68727060930605)) (node (node (lf 1026915284316102818) (lf 3408249) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139650795946142) (lf 51133398278171) (lf 132507192074449))) (node (node (node (lf 10182836931263069331474) (lf 3162371) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 15906218155) (lf 2064508) (lf 15906218155) (lf 15906218155)) (lf 128106595147973) (lf 6376104017)) (node (node (lf 50029859659795) (lf 3260715) (lf 50029859659795) (lf 50029859659795)) (lf 29140480991253) (lf 7449731143) (lf 1071984270166769830)) (node (node (lf 1318945) (lf 3490139) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 117112149942421) (lf 132507057823949)) (node (node (lf 127005338443943) (lf 3383707) (lf 127005338443943) (lf 127005338443943)) (lf 15235342531) (lf 999920078253867162) (lf 811091))))))
set_option maxRecDepth 524288 in
private def p2451806 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x15b2604c557181133ee01b879d1172260c4df4cf993d6254a1dec3f509b210d21ddc3bd00560eea67bc5510bfd33d642388450c6e30aa679c83519e327bc677c89b13fa2bf2676c061017533ae27184df0da133a610086fc99cf1ebc672c2010df5338e5ac84c2998311846604ce189ca10ba66fc00d08be337637c8cdb8dfa1ebc1014cd989ca10d266bc7af0ff5335634e86d499a70d4400980d299a316d424185ba963f18cc58f4c9788ae1be2486cc9712192fb62e08bec999f1c3437d4ccd883e1b52665cb4f1021258e2b88963112233264ef8810998f280c662cc25102125464e5895099872edc4084cc18f5a1be265fc7550da132f63228686997710e43804cb98792314265bcbbf13bd32d6143803099671a3c658c1e70df532be4238cad908a32ae3198b0099530d6c4134ca786b62092652c6a50df1328e30e8855194320c464fcbb313dd32762e3882899371e945af4c9993ea20c264bc9f311e532563278c5119272e3c2ce497193c625c2648c9ff12d92c8e5918850991f2df44cc4c8d8e4a21e2499c8b7137a24ca496c9ed1259322e22186e4991315444064c878d3e2032642c08d023a01a2641c1d90e361a7c3b586d2986713cc61948bb8b0e0c9a447c037111e22ea640c39d06e131fe293868a98fb268c4ff894a98f7150c63cc6450bc531de404874c98eb04743024c7392c627cc4c44c71900615c2341c68308f131be1f984648def1bdc4064c6d85b60c1a635c3af109131a608e839491ef1dfc0184899913223da633c79910a1319662e883498c72f245bc4c618eaa20ca62fc42b0da130ae3c18c2a98bb2bbc4874c5b95de259262cc78f18af1a443724c558d221ba2629c6910f1e1b9a628c64f10a9313e3388c4d8f7e218a625c4590df131263438c4790a231165d98986988713bc2554c41856a00fa449c893131530fe4b48835112e27e2591cb2313f930f6306868698771c2c4114c3988721b9261bc89713ce205261ac6530d1630ce27a8850986324ac1d44c2f93e62432616cbcf10a1266e4f9899a98571e1401848d193222342614c7231045309e2138588984b224c4f048d593d62352611c729177930860bd83de983f21542808852983b181c1cb884698370bb41c748b3806e041c45988d793da235a60cc75716ed305e2608602982b167427f885098271e544284c11875e0e3a607c31f0dad30364f289a90dcd302e216803091eb14ec2b84895912a23d2604c667180f12fc3024c0588421622601c7890061300644d89fd10a12ffe486889111e6085a5fec7ab10c92fee40b8bf9906a2fde4ef8bf593e627c25f9c5bf10512fc62df882697df1c144144bed8a9e16da5f5c5c310452fa619c8be7960e242a5f2c89113492f8e324885497c3190c2da4bdf8cd616ea5eec3391736245a5edcb4d06052f662608604922b226448a4bd7876621225eac7b3007d2f4e4b18bd19122277c40a4bcf976a20525e6c81713be27cc48683069797225c4b44bc98ae2267e4cf89cb12cd2f1e1838bc592d22f0e4c88912978325345dfc9f312c52ef61ac882897772cdc4884bb98f1e20645dbc853176b27745d9c9ff13f92ec62938478975f1b945d6cb7d13b92eae5a78816975327844f189c6974f20241904ba58cd216ea445c88b020d2e8e3068834974311043724b9f8d221af2476c9db11d92e761b789239136248a5cdc89b13ba205a5ccc459170d2e5e3828822972b1dcc4224b938b92208a5c8c4470b3a14043724b8f92e2278c5014b8d88b21bf25c5c8b5128f276c4a34885806e221445946578a86195c223859c910b221447d824a9713181c2f04b878a9e16f42db4b4d902e23fe5a6890c9117236c44588ff04952e1622c87110b861bf440385b69707236c4de88fe97030b741ce830296ff0b6c1a281f1060e1ba44858b7d93fe268a5bdc4e500612de620986bc96ef1a4435d4b75829e18fc26d84e90ea12d6626d8b5896e7153c2df85b496e31b5436984e70f0200c25b7c6d50da6139c2174b6d8a262d825b5c7c116d3144c01f4b6784be1d4a5b2c1fd0e261bf25b1c7a30ea52d8615c803e96bf21c44314b5d89ba180a5adc9a311e327fc4784b5989ba210a5abc80b070217fa5aac3d707aa00fa5a9c7b116a321bc4314b4f93362d364f989de969702bc0568af6969324744d4c9cb13512d1e035856e968b0c0c5a1c1b30dad2d06030880c967f0f5c339886a967b053c1c74b3b871e05ec2ff4b39823a17fa59bc895133d2cd6054833a9667104c2b64b3183e20ce2597c0a900f6167c2b78b2d964625b2595c4e90e952ca6448890d06092c9e352880c964b01d42b74b2391362582590c6d70da21c7c0ee4b0b800e070c5854b1f8c6200c258ec3b316012c6e3a6875305162c6626e8030962f21b44334b1591662c4e01488a7910a229a43fc87f000d2c4635584c10ea12c3e03e8b0d800e2c2e014887f13d62292584c9dd160f27fc48b4b05916227ac4ad4b0393461b92580c77b0ef200c257fc4bf0cda17f257ec3c910a52bee22c85b295f312ec2014af783ea07dc57ac007006e220c4f688b295e722cc01b4af190622bbe44989f495db201440989cf13fe2772575c3f907ea1d2a574c1fd0df92b9e212858e95cb072c1924ae38126163a570cadf15c20d340ec8a2a95c30d0c1908adf8692290a56ec13f0061) (ReplayFast.packedGroup 6 0x3ae615e8eb783ce08ea75ac55710192eb65d688109d573aac3724dbd8e3e20924d1cdbd13453ace3948d8e9d631ca44144eaf897a100a756c543152d3aae3ff85a09d53280c4284ea78f9a3a964198bf513893a8e21486d091ef0e541c6814116351e063c088f6928727ac4a14ea18d761afc34984169d3f0b8c1e483709d3b1544316884719ee3a6e2fe828b02823a665ac80309d2f1a7422b86fc87bb05dc0bd8b7287b70f7401c83da9d2b110c4088d630b4538d64fa898b0c4638d441a4e9387a2198c42a4e9193fa2bf2747c4630a0a144c3fb4e8d8c6e18d40184e8b846608c42534e898c9a1a2c743c4f10b393a16016802f07713a0e4098bad0dd13a0619283210296026273fc4e30a6133f63488cfc9cfb1c946a649d193a2201273dc46f0d0939e60e686d288eb104c009856d178211d273bc5ab1ce7310437f4e619ce621c43d2886516aa398273ac7b307aa2192739c67116a539c616687b30ff539be15a82029cdb29d45388e6b94de39a629e8b329853170c6144e678e2e1b62732c28307713986438886310ca19c43398e611046170c1ec82ab0fea1fec3c185309cc321c443288630ce219cc3918e6107b20aac3b687f89cc7153c2df858c9cc31fa429884e110852eee0e08bbb1b45397e4338e5d82ee16ea70bc00b001a385a72dc1410c0522c64f588b097772eec1814c8f8dca323c35c4d6d900a35b42ce4e5990fa218a4dcc9eb137136766ce896c9caf0b74181499f8ada267c35e4e199c32167272ac41308e62f042b64e538eb61aea728c86d10c5393e43888229c9b1d54418489b91361b9244bc07b112e27e2725c5f1101925964f189650ad9390e3ab8e429c93316c2b64e4793c62592722c38b1019390e2098e418ada2bc657889649c7f1f2c44889c4933b278c4ce4e319c6228125bfc1c116fd38f63a486049c77200c2b74e398eae226c62c4e3793c6253a6eec5bd1bb937561e18dd49c6b04cc3434e3393ea246c19d4921926e24825d7c691175d38c64d486e49c5f0c3c4064e2d8e920e52715c065023d38a63da88629c4f1a443ab8d089c4b1e343a64e23882615d2710c05f071d387e0e083069c3b21bc3d588629c3716743728e19935225ca5cdcb9b1345385e17b880c9c2b31646bf88549c271d5c6874e1183fa1bea707c2ed190d383638286fa939710e42ce49c993962722705c4431c13149c2394e0785da203265bc811196e15b2702c2f11019380e38c8c5e9c0319246d74dff8a9e16ca5e1c69d03b21c2436a496992d22f0c1824dfd8886315a6fdc78f088637e664988508ac3002400685609bef1c243684337866e1baa6fac33b16960ce245ac8b5006d343e68788109be7110c2d04df1888634726f7cbaf102137b65fb88109bd713242554de98e061b424a9c9eb12a612aa4f0c9e313c220626f3c77d1a8937962a186451ab9378e3c687f8988b31143434de186aa20526efc3c905c621546c0833a931f26444c74ddd8a9e2bea6edc7a510d537663038d0e9baf2fdc41d4dd581420cea6e9c80b09822c441c586049ba31d5c35c4dcf8a863572632cc65060537363aa86d29b970dfc3a84dc9873a20d26e3cc91130d226e4d1889b13de20c26e2c1f10679224644889f1106123c6402821711e2273a6e1c8130eae343a5e8cbd113e137063488d2c9b7f2df44f749fd8f9627f46dec9ff138536ee3e1874a9b73024c07a4db7993e20d26dac831193e21426d9cd0f102536c63c78daf998e21426d6cbf513112d9e3568b669b571d544224d55887235526d2c06b1b4936a604683269b4f0d8404983649b4b10142c74da383822dda6d0c7450729367e2e38ca89b3b226c4ee88109b3708343e64d998eaa1ae26cbcb7d12c136562248b8b971600da6c9cd87112620426c8c4590e22170c2524d8f8b8620a26c6c07b060d362e3488d8983e21b9a6c3c5270d09361644d89cf05b620125f2c1f1100a1b9c5f289d096472c8c2b74d8386723606501891b93c6246a6bfca031afb278c4d34d7b869220526bccd01102d35de352874a9aeb110c6b9c5270b3a25b444d89870d0935c64ba8991123d35be07280dd00d135b64b789f313a135ae29d844308261674596856c9ad30d3c40a4893912627826b3c3971069225e44b89691a9535964b6889b130e1a1a597c53b165d358e64889dc9ac314ec6ae4d5f97a6352a6aec0a90b3d356e16d8304986f30dc4ba4d539aa60c126acc53b0ad9355e0d3880c9aab1e343724d539922242a6a8c4390941353e3c688629a9b0d644124d4b8a7615ba6a4cccb0d75351e5a786ba9a8b21bc4224d4390de210a6a0c64f10a134fe29d861d0ade316c41c4d3d85c60cea577caef133934ee29387ca9a73149c3e94d3788861ba269ac4110d7134ce2a2887e9a63181c20285909a5f1d544244d2d83e21ba2695c61f1a5314fc2a08b0c9a4f2c2419d4d258e1621cc4124d23872e0c82690c78d0df1220e4f68882962b2c5401b4d1f8872168268ec0a90b41346e054833c9a3331f42394b038886149c3e589c313fe2c0a68bc2db0675345603b830491eb01ec47a4d138b060c9a688c7150df1229645280289a1f2bc44f04d0d8a76342e03d856e9a13104c35c488185c221fe440887e9a0f110c2ce4d05902201ec680cd0113cd340e4fc8d01979615ba67fc07b060933f620986b9133e)) (q (ReplayFast.packedGroup 6 0x13dc7f484ab0822132c35f4ff9883224ec4a1887f0d32112a7fbc3cb1f953fd62ce846f0d0a3fce4c38bb31efd3fc646788b49fdf25e45004fe78d2a1a4c348856d1a96104c03a8fe69fdb06147f5c88d11c13fa627b8fe788963f9600389489fc7181c4214fe194023dfa7efc2dd177e30bc4bc83071cae1a4c34a807d00ea0e6443f88a51fbb186c7edc4150ad92f963488be49fb312ac7ebc88712ad3f5634889789fa7292c3228a489fa3277c7df4fcf952e191454a4fcd91be06127e5c53d0c121a143438c33115623840c281290262178c2b78e4712f93f2646b8af29f8f18244ef89e7177e25d44bc898f0ade178c2f086930d2a1a1402284ef15e93f164aa84aa9f87150c2cf4c358d0e30d430d8b149f8330947dfc8151f7b0d341a48a269f733ee47ddc6490c9e2a927dccab10c8a2af27dbc2e306713ed6128874e9f67163c1f985b69f63183455c4faf8ce23eb6339803e9f57141c28884a49f53097c47b4fa78a4a147c58a4fa5891a124c3fb4fa38152168a7d0c34f069a282a7cfc17502413e763c080311f3710b436b4f9985660adc0d84f9784021c027cac25f1e2a1d327c9cf150e953e4601e850d1f1f1d4c4c982609f1b1c3437c4f8b8a2214342014f8982f202fa7c3cf7f141d3e16288846a9f073dfc52c4f8182ea047a7b1c69f13b63d8a7bfc3c910a93df6293801308ed37065638a3f1b822b3a7bdc6750a2a19ec01c81790f861bc42db4f798a2a1f0c7bbc0390cf93dd6356867985de203233ac679007619d27b9c7dd0fce1d2a7b8c5531edf1aac4064f6d9ae20cf27b5c17901813da635386f89ecf0bbc40681a706413d96191832905de077a7b1c5510d3e109426085910e96264c301877515b93d860548a189ebf18345524f5d801a06bc26187529eb71aac7acc6ad001d3d5e7aa863f0b113d562c7814d0b113d4e1788f518aaa20324edc62b13b53d3e13c874c9e9b0fd421089f293b3002417889d89e973724418875714993d2637d8701090e1cd27a3c39d0eae278c66fcc5d106527fe34881f112f21ba42ccc599067927ce3a589930f1527b63a689eb8dae26460d1899093c707045c049db8bda18bc4c9803093b302344ebc32506460a1c0ef49d58aa2130425c85ed086216224e9c5c913a31c4441449cf83820c0a4dec69f0aa210944d8c4c10805265e2e489958e3a20a24c9c74b04fe1d4a4c8c27b03b9260e0df8b7692ff1a9c66f4935854e3d1a014c9350051001e49a8006806f260c01b48ab937a22aa446c9bd111922264de8888914726f445148bd93b622f2443c9db110d239e4ed88e6919f276c46748c793b6231a450c9db11411a6e4f6869a92f727b44d8495593da255247dc9ed11f523164f688c491f327ac47c48cb93d6232a471c9e311c525e64f989d0833f27cc0cf405593e601524bac9f312f524964f98924918327fc46048af93fe22ba49bc9ff12f122de49b88b6925324dc49448d3926e234a1f8c99107e1257e4c8897e927326444ba480593b22012481c9d71009238e4e988049183273c40248bf93aa201234dc9930d3522f64ca869a9173265c34d454d92be15321f8c93907e10a9648182a4833f238c0cf4055917e015245bc8c100a922be45e8054806f22e401b48ab916e00da014c8af005122a64548028911b22ac0144007911a001a444c889000d221e4438006922f0d3c48b43d38f1e0f4a647c691191d3a0e3488e829e3b1a7c78e482b86ba20aa74bc7071d2d3b461ae8ed098230bb46084ce78d52339a674c6a919d12d8e3528b6296cb1aa45b24edd8e3a363a4b6c27b1db9245e054881513ba27fc48b896d1a3f0cfc19d81e71006347c37f4f4784f20b4a7a2c14f0c823d0e01783c09e8312fc2fe4f3f897e1d4279ec6670bf93cee23087009e7312fc3a54f378fea14243fe4f3588de1f2a799c1e717b93cc625f86a50f6e1d2a797c4bf0a2d3cb62ab85b29e570d1c59a4f2987e61bf24f8c9f110293c9e1e788529e4b006c07a4f238e82180a487c9e3121d3c860eb86d29e3f26fc3ce4f1d8eea1d2c26c86d093e327c44ef4f1b82860e3a78cc175071d3c5e2a18a949e2b1dbc3b880309e272c044224f1184ae0e32458c8b1006d3aae2218eaa9e1f139436b441b88ee11e41f2841a9e1b188c785c3a510693c2615182a106713c1e1e88f058caa2152781c6a50e013c0603b83a506093bfe09c8304915b00a44c188ac9dfb19642a1859c9df71ffc35c4ef9998a271a77bc60d152d269e4d389e3140635024fec52713fa350277ac9c31a753bce16d80a9068e0cf46b885a29de32fd44b7494f93c6253c23b4ea59d4a1f2a777c0a106793bb638f8828920f1a4454c48839106001a453c2c30052229c4834c7798ee0e3249fc9db127d3bae22c8ca49dd30a5414983389dcf09741c64ee58f1e3502771c06b060924f64f6893c9dc31ca4412482b8e52173c4154edf80b204fc04e4edd8346078a76dc01b01d53b6627a87d29daf146421c84a49dab06ac0d4838c9da71e3421c86f89da3006c2e780f29d9f18344184ecd971e3572765cc9f106527c64f989f110653b262e788289d8f1ed44354daf8c9e36ba499c1f50d321b9a1e9c7910f2600dc49983d2960b14a458280369d8b095c1c84ec384be0e32760c4510b6d3afe176838c9c430bd47104ebd88a216ca75dc66910d5) (ReplayFast.packedGroup 6 0x391c6d58a710a7a182468590a10b8e170c3428a1b1426149c8308717143d4286411909fa0ba427653b870514f136ae5018e471b560d0c1a888270b8e170c50a8a13166714f43048b329b570704501890f1cae0e5c6d58a0114e21ffc7ef509b8c0e426654e8d87150536ae501899d1b561aea847c64301422dca806d00d148542062a58886a01b2a0480688bd1456423c8499080a12f1af457984d3162542563b38029136d423e53b908f2127192453a508fa0ba29fc53e8a7903820b742df908d203630ec413908f1fc142461f2844ca11f0d0c2df854f185e3694183868f00d6398c2c78635086200341f98fb31bfe05e47bd867b0e0200f4101508d8b7e208a842c1c11b4b266c61786bd1b4a0c1a806d00d210a19247fd8abaa11715244bc5089830a1a32843c1ef03d62bd2806d00d210b3fec56d500da01a3fec52a9083947a2b5c840c35320ff2f3c7bf507d8c1641ee2908684a0f337745cc8c4b0a2a05e433d50779f7e29f283ac6d50da241ce14481dca0e333ac298506f902229f2836c399037a0c0a4a1c9431275403645e85bf10461c148068abb14aa28f456d8acd0c9241727fdc7731ff640467468842a01f152c2a4810115e9403680685bf1046153c2c486c9108540367468ffb8f121a7c422828704fa1b5c3a68751084a143c6714d73a08e214245ecfb91ff61abc45e8d7315422aec52a8aaf15b6182416e8f7f1fef14ec5018a071c8e25c480788e29ae71abc7dc8d731fee2b6451f8ab115462af48088a569fef35cc7dc900d152a2ab45188aa5149214f43048353102a277c4ee89e7177e25d45d9898f0ade178c42a807b02023fda806cfb91ae64032835cc730ad940368068a5314964194700500da01a2ae4408906993ba2ecc833500d85ba1abc806906790a241963c69062a01b150c5018a071c8e25c461288e3131e16744088a9f0c124032831c69f0ee61d2c82bc843108a2d648294d739f7235cc5588aa30a76415c8304d739f7235cc54a8aa50c12418438b87050e3a2aac5548a85188f1e3c6238d869ae73ee46b990618d3e1dcc42188450da21394829c14f0c753fd600681a116dd35ce38b871d1fea291c525905314a2291429d86091ae5417e6e38d869feb1c7438287171fea2a5c5438ab7156a413e29d8dfaa0432e3c4284ff58a860b7438e87170d5e3fd4810904f0b3940864b78939177e281c428878f20422a7482dc07b0c1215ba827c54308862a0c54686090f1e21445018a071c8e238c4c7900ca04324e46488a07130e215442883cd07961e3c7e58a9c9feb150c38287171536413c56486091b0e262c72389711fea15b245ecffb1f7222f48108abb155e2b6c2a1905b1efe280c4b88d5d10461734511505d9efe0f241a281f120a9416e38b87050e3a2b4c56690599bf62a42810cfb920422ac455e854320ae1a7c3b986d3108621141438e8ca0af1c5c382871d15aa2b3c54984430b3a32444c38d871fc71dcc7f15021a042290a82acd811f6d414e382871d149e110c52250518e2e1b4a827c7050e3a2a2a810cfb914e6408453a504d820e020446388d8a0970f2419d5021a04228aa821ca0110a14086810868f208541262898462a087150c8248a7b0efa1c5c36890431876160442150438e2e1df4368840514f2410c221859d12e624e44a88a0708e6214428c878d0fe541262a18f7f1406281450389711392263c2ce859f0872410c293843f0886361c3458a790c1e182c0ab90350f1a1f4415f82c11629410e537842b0e3a1dcc36850218a860b742b18d6d12f22304481843912de2624500890b12be167c42a885120421e340d990352086411e53c90458f1e29ea821c77d0e2e410634f86d2a06b1a7438286f89fa31b4c34e8a78917b3fec5218a8114e628ac7dc8fd1117a280c6129034a07b154c2128402917b40f44ba8c2f0d5e29f453a856306a621541e583cd10a21ffc40a89dd13ce32444c7859d0b3e0fb436e84ff204222d40da88bc9fa30b748208a3b1466150c4bc8fd0a0830b7481e8979207f150c53a503d93be40d281dc69d0da13fee7fd8a76a0730afc3e85037879a0f2c58a5035a06629f2818c2dd0a8625e450088551206257c49c88c11216261c8188d6ca0670d4c40a5031a042167a7fdcfb91ff629ca817c0c50d0d3fee7fd8a74a05b1c2c412502b910e23f41254ffb9ff6290a814ca03204f0b8c471502582062c327fdca2b203a409416e8543204e25e45008ffaa04f07047eb8ffb90aa2a027ebc6950d261a442a18a03140226744b889750b3a178c2f081031fae3fea812c60714fe2a040e08c511406243c4238397068a395a811c8c7115140860b183cb10a213fc45588b11192238481185e30d0e03f4810502385ba183c30588a507320c2472b804306a20202810c369030a0d4472b501f809617a280ec3c91501406e3888822a00b25d42f190050bc1406616d8978a02f173c41350158d221ed45325013954e1914559501186a60b7429d8609102a277c4ee89e7177e25e4648900f931e1674806c46f0d09402e5198ab903820d4c40a8fdf13bd3fe620c80071281254e20c8953127511be1f684f10ade15b403a846f099a3fe2804c2e312f1401e16e89789f933f2408250058b3a167c7fe815d12f20414801c2df2003221c46c4fff82ae012c09481049ffb1a4434a8fe89ff7))) (q (q (ReplayFast.packedGroup 6 0x42d420590dd110d278665785db1456278474e86430caa194c3278a7d102a277c57e884f1fbe427c86f4fdf985e266c16e81c121623f7a86fc81513be30bc833892505ba211442183970c0e0dc41b788b321bb150403a8d78881714fc205856ca1ab30944934ff186763c247f880b09d3b278416e8855079a0f2c53e881513be279c617898f20ce41b461a90db030a01ec74e90d50609436e46e88df116242d486bcc330d093a7603d8307036a3a72869c81514f932be5158345195d396e4c48d86995f28ac6578e5b05ba434c321864f109e436c86b89271956211c1cb837101ee17fc2ab8a72a1b70d9c3c6884510863a1431983b9050609f486d878d14f61e3c53c86a50e99436e3fa87f90e4614c4281874ea1a728ac72d90d321ae280c7bf50d98b86406a86bc90f1cae43561cb8cab108d434e1b38845072e395c485904597663e0a72dce5b03823dfc321864f208a427e3b990d5154d41160e081b30f1a0d9c42288430c660ee41418a771fa241143698a7b0d3a1e3c53c50458e2e1fd274ec84510860e5c3038e9c9fa329dc84e871720893a7603d830512262f2c4c78d0b0aea1a1c34290a5030613344524e5b9cb60f348694e5b9d3a190c329864f1cb53a760e08a770ee6070453b81b3213e41747e84caf995e3a7457e4e2380f6388a861c71d10453a7674e8a02995f2bf45158caf0c9e194c32a86431cb7280c4879067140224940de81b505ba176c72d83cb14e62bcc2ab8e9b195621141cb90c30609396e72d8a7321ab32ac2ab8e9a9cb7280c48790671402249448d82dd0bb621141cb830506e201d403d810711b2233c058833a995f28ac4288a03121e41b46578e5b079a2144869c1c114ee1dcc50089251406246c16e8845072e0dc40ae833a995f0f242ed885114062804492890f20ce0b746578397060a0dc403a807b020e236c46a88dd030a281c4c7888d0c361a1a868c5cf2035433e7f68686a19b170c25350cb8f9a1f2c15f8fa6a1932c0484bc6ad04aa1d32841c53b0b3d41a60548a0aa0cf0b741cd807d060922f61b688bd20ce2b6c841820f954228f456b90690c9e194c32a864306a620544ef8c2f2166277458389e512a2249416e9097109e083c1cd90c7860a04ac1b8420f8f1a2abc6178a3d15ae0d4c550820f060e0cec19c8f090086079c0f88af3159a2314589869d1bba1c040408a910872031c863420f8f1a28f456b835306723c240f381f1041e2bcc5668b130d3a37743808a910872431e2908476a12f28f456b8353218a2052834c64f155e194c32a8643147a2b5c2a88353102a277c61790b313ba2c1c4cd82dd158a41a41cd90c50f1a213c84b8acd0d4a0cec19c8f090142079c01b85b51e9226fc3e2879ca18b33bc4ee50738daa1b440d09072a187235c47d824b06ea011408350bd8d3a1dac85e50c18d3e1ddc36b50bf802611e285ec7030da5419e8338a70a1771d6429287caa12f07043488da30f36425a85cc1850d11419e5159067216f0d4c53e506794560d9c833506983822d3472b50678c5a211c421828b0eaa154453e83b90296164420288150ee6277c53b899b201b070435f49e19406278453e48bd86da22f453f4fc795a642ac566498195a61e3c56646298052260431448bd917a29c2459c29d11653a6e42388431d3617fa74ec90f1cb7395c1cb8cae9b57011482648bd86ce13be31688430ee618b442388430516154474e84ef029600c45ac860300b23e02277c28b0aa218b42c685910b92139c218803107ea396a1b6c8bd201a36ac52b8a4714aa292c2778a5306da29347df8a4b0c9241a21b6c6090a7a192440889df13ba25d45d985e310aa04041e5836d1f8d13be5238a4b0c1214f432484ef149a419c17190b6a0cf292c3249066a16f280c5038e4711c6263c2b6868f080a42e441186d10b861df485b50b98e3a1c5c85bca451b0e2942277c2e30c923dfc304853d140628045038e4711c625d44c7856d0d261a542f185e10d0a105408184ef1fb142a634c8af48c2318447ed50a18f461be2504c929141136ae6d58a80a0cb1dcc36b500b83823f7a6d5d00d117a28ac6d5835320ca192432a8653152e2aec8058ab3102a277c4ee89e7177e30bc5d9898f21522bcc45a88b111ba428485990b51a1615b42b7807d1626133484450b58c3e186c58950b386a641b616e906ca1432a5c1a982dd0a7e150444381b5060e395c03e807b0ace0e640c28b130d1a14842928a87156e1c64830506594560d4c538881513ba279c5d9898f10a242848058ab320ca2aea805c353102a277c617899b101e0b740e0900b21630c1c857c7ff0ad21af2850c85507960f341b48fca9b5736ac5508abb15ae19247bf86490c1214f416e8a031402281c72388e312ea263c68585e10bc6288c07e81030202171c62190a09b5736ac856d0931efd42ae3c78afca1530f2c8328852a14f06d40de8d2886d3182429e82dd06a201ec685896112d624dc48a85e306d20c12831c351178f01ec5e38d0a9b57281c4c78a0112ea280c72382dd06ce36ac54f8ab90a7a182432488e31a16178c2f0868f01fa040c08084a918862b0c8318773108a210c3a8814f04fa0acc31d826109ca068c36b4c4387de1a54441800711be25640c28689098e310a6d5d0931b5629d2852c53f0a8221fa851c61b20f536ae503898f1406) (ReplayFast.packedGroup 6 0x194c32a864305ba0f24429837106ee0e5c1cd829d10922bcc4558b1311c20614844868d0a421db45558a8d1f6e37740f88ac891731c1c62548b385ba0c141b8836f00ea058445942138426424c51588bd14e221541b4914f1572187c30d88b8917b29c445e8a7c9bd7255429e8fcb1316262472388e312ea15b42f083e91bd5084e8a582131efd30d63b98848917301ec1a8885507960f3416e8de12166277c5df8c2f060e07040da8c35115a319c85388b89dff0e6c77f42138c0e0b74321864f042628ec5178a310aae17fc07b86530caa0f24429909f1f82249a84fc37706e209a414e8885a16a2bca109c213213e29c2109c64f0ca61954321860705ba084c54f8a9506a642cc819855713be27742ff8925160e03dc1e48afd1f6e3c241bb81e91109452e7bf82dd0caa194c327914b147628bc7de881507922bf486e89df13ba2efc6178b071fe23edc784807b1a162bcc183819119a5452e32986550bb60b748aa8351213e2a7c6f090b307922bf44ef89dd185e24945838d1506763edc78480a303d22bcc46b88fb020e452a84fc5db14fa194c32a8c350796427a8aac64f0ca6195416e8213153e454e1a983c915fa20544ef89dd185e2c1c7f8833b1f6e3c2400080030086013c0f88af3060e25e40e0869a8427176c53e83c90425453e42a83cb079a453c53e5151836a0c1a8a7cde1186a279c4c790d69a2b0b741cd8d14a29b23ec46b82dd038206d41258cd321ce0ddc4b081071182000c34d509f80f60d4416e8de113be30bc84f830688170b745df8c2f164a41b418381b5081530d603d835105ba378485989df177e30bc18381b521d922f642a83cb079a42cc8a6903313ce263c61a421386a622f4109514d86a6205447f9066a1670d4c85950899f4e42228a5c24b06ed45261cf883304d60dba81cc7972071451e1e683cb15e545163b18982a28702841a1904b85c6412a1b6c36d148545060458150a27f21541e583cd106a20c434290d7073e133c58a513d867602842da513b83e22f7289cc4d70a610db61b68a809def187477b488b8d3a317a1b6c88b06da0f248998a74a26f153c2c75135829203d2899c60d0c92372464f88549117222c540513182ce1934579512f8536092a486c1bd20da09c4486821aa25b04e4895cb4d0609222e1b683c9111628aa892c5cd104d4436488895108e5222e1a290c711152e765ce90c785ba0e74863488b8bb60b741ce888b0bb62e7616e839d1b9220cc3108b9d224a4432445c9f513de243c4918bb31cae41b4182837106de214c42a81b5008a0a7432a888aa21b21545018a01121e249472b837106de22940da910d11f200cc1254fdf868a0b741ce8fdf218f3c344fa89ef121e248c8634fdf8bb60b741ce8fdf10aa280c500890f12362fd4492833b1b920dc40ae862122193f7e2ed82dd0c9e44948938a9517ea3f7c50a51299e1a317478051278ca6195416e839d224a27d44f7890f12462ecc182837106de214c03688b2a24b194c32a82dd073a37244198621173a2c4c4568af3136a44944298a031402243c492910d06e1449616e839d053a1e5c1b78765124e243c4f14b9d85ba2e72811d023010141ee310907a84cf064c133824aa247010c2a3859ea2372c4c88d8af2a2431a7c36b511f91be2bcc0c2851d0d1544762df85cd142d446e32990d7186618847f6868aa23310ac36c51178856162288ace5720da444e0da8b0ca223151c025859ea21f10942c4510d85ba41b4182888d008a442e46d81068a9b0004002854ca1672d34859510982b21a1a883c1851d11441616e89f513de243c471892306e20dbc0ce824b004606f4083807506112e76836826b173a242a881c07d06112c962a08b24a20326a445f4c158cc2305287fc4ff0b3943f63308c9318cd102e20590d78ca6435a205c8b108162bca1b6c36d148543ee528878f149d43e642388450f122c7a87bc8b115e642d46698d790ada105420688a500e6220a87ac70d189543ce3488b78a1e3028469e50ef80860cea876c8b115e642d48768cd31af143b603c806f081722942058882a1d71a543498882a1d3193c841436d86da29fa873d0b51a16334e29f854111051a0e48988d1179624444a88b3700f6004c20990e10d06334a872c69d206a117c5b7505583e24154429500b835209827efc5570b8e2f8648c8a01067621540508be093c331448058a00917b20544ef8c2f20da419c4f3898f13ba2ecc0da909f1fbe0f341e5884f18690db645e836d13c22a02861c5cf2185438e29d8ab0a16f23044cc86ba995f041c1b849e1995e278485b8fbd147542de4f08caf216d436e2e284590b6d30d686d81851869084e16e881513be30bc183807b00ea41b483389e7131e27745d989e5112a249442988550caa194c86f8e9d11622bcc44e88dd120a229446b90b5030a041c34683770a4214940cc8017058a084a870c4130ada1ffc5bc50df852e0a8410a48b992f215c41f488b89d3b20544ef8bbf1d39427e40a89dd17662154329865510a6277c6179067124a2efc0da82dd213e24945df81bd036a070416e861b216a429c4568af312f21e6c14e88b907d20dbc1808570a13f437484f853f0ada0fa44bc509f9112221c46d88b5020e0a741bb4fdf902a277c617906713ba2ecc5df885110a6195432983cb1d3b22c445a8af3114a)) (q (ReplayFast.packedGroup 6 0x1d5488f884902aa0e5c1b843ed9406243c833906d12360b74236905d06760ce453c80a103ce2e14539853b13c20fb2488c7950f2e244465d8a6f0a4e441c3454cbb8f1e29e438889cb03ce3eda488caf3115642d4470909e921b29ec7bf86430caa194c32782dd14e2284453985570b8e0f2457e85b50f2e0d1405088b115e62f8419d88dd185e247c8369067131e42d4844440b85ba0d4453d840b140628145038e47121e27244c7906d1a2a29c403d8307036606d40e0915721ce29dc202890d0caa194c5798797057e24445378afb8a4e1f42488c71d21961b62486c07b06a2243c723830722ae070453b8305072e429c68586071869102e1a885db15f6102c42a8c5110a6307c32a87970f1e24344878e3720da34545388a6f116222947d38cba921b249c5388a6f111e2bcc0098527129224344888951217e11dc203844c921b01ec1a882dd20ce41b48a68306911720f42fe440b879a0f2c5388a6f0a4e2434329884f228e222c293807b06a2262c4e387d1058242d4346818308162c4c4a68cba921b149c009835110a21e548a3890d1117243c71b888b1977103c85f490d8a4e262c4e38d87216a0b0448687d295f70f2442a8c5110a6190c3c78a7314f2155c314c5c315f5106e314841b14fd222e1a88d1520da2c4a20dc20f06da106c856856310e6280c4878a7b140e263c50289c912360b7453a8a110c9217341e4834506760ce482e906d0142079c53c888b004229bc2938cbb0382083484e89cb0fa132ee05082dd060e395c0358043073603b4040817f11921a24305888c93971e3435286fa9117192450189710e222e64539854311c61a3c4e586fc90eb19247c1441b86da083c43982dd01860d448568a03121e246c53a8a7b003a106c3ca87970f1e29e41e4835f0d4a0cec4e980a514de21d4579441b94ea192453d83511406243c8368d1505ba281c4c78a05139238dc4458a6f0026149c20d868b20fa11dc3e8854f03022c4c15f8a73087e2bca445ca0106a20b742e4888b0e221c748188a78911729ec50289c9140635f44ce8a0106a20b7465d8755111629e47eb903194ee070434889790a7236927ebc42b0da2128c3478c3899771f2c28c84a7080a10ac65d488b94ea19241a88a03121e158c4458a770382395c1cb86a5109241e43038a731fae40c2697c181162921d6009878f14f21e3432483511a2a41b45898fa720fa262c71b90bf08ee104421c8fd10df118a653f83c90aa2083c16e836d10e618b443a885314062814503890f123627244c78a7b0c5228442e6858d00d60d1419c8307060a08341cb8d2f0f9932ee8068a768c53176c2b182dd06a234548368cbb0b7e17245398a6f0c9e149c6c386290f9532ee1a8862d0aa216340358307060a07041cb8c3514ed21d6316820f0aa20b743c68cbb2192280c4878a110b9a0d142c6806b012221d2864c5510c5a21546288643223a17f467b858d0b1213641fa869b0122021c56e90c9001d459e7c0860299771e34316836d041e21cc16e80c306a229ec3c7835f14f2274c3528a6f0026149c8b38a03123638dc19c8cbb08ed459e42a8c510c86458c53950cb8eaa432a8b2c5c9222d458e731869b19ed42ce85985fc841f0db4107882d10ed45863b586d0a2bf220c8a3515d8dae456e4c88750a2b3264436950a7a14e15942928684a20f055c19d43ed940625c4500853b0b3a3fdc4bc90b507da237c4a291070895455e2ba85710c36429a107c20f14f9453e307914ea20f281c4c78a0312e200d48834e1f8d0e1a140ab81850a4a3faa20dc3510ac6281c4c78a031c6e243c009852720fa42fc34288a9080a181c49f8591083601ac70f420f998e083a09ac5271b0e04d4345462989aa18a28aac6ad1019454e123836ea29f03f42f1514b92ea17a2107c20f1efd32ee0f38cbaa27b05d403450b98d36180a859c1750c05427e7d390b8a123061445588e0a06713443424fcb880a42fa34dc13f00b2025a107c20f14f9084e09f8590841f192410985630d36083c55d469b8d3628aa77fc5270f961f4413882c28d371a6c1aa881513be192410990b30792214c77f8a749e3f004c23b909108f13bfe492864305ba18b467b80f706ee0dc41cb8849053a190c31685510bfa33dc329865515e623ec12584c11602063c584c113001d22f60f8881316123eda43acfcb06091a6e329865504260b741b6869b147a21d41a990330f8a277458383c915fa3c2419c803703e23c7a34dc8bd0c0e193c32986550c920b7477f8fb9146628642a785c106a640cc2c689df13ba0f2457e806b185e2c1c7f8833b06720c1c78480010006013c0f881c115e61a6c4bc4eff8c0e3bfc3218cf701ee15443278fbd1462282c40a85c113be16344928e9f01223f2e1cb8fc19602212277fc3532066277c6178eff124a42cc321860719ee03dc32986550ac60b741e4885306ee0a7457988c511f6092c00081b501020c1a77fc2dd1dfd22f632786530caa192416e88bd22a628ca45ec64f0c860b742a888bd147a288c5578353206617044ee8b07079244f245ec5510c8618b467b85fd01ee193c329865505ba22f47de8a31141620542e089df13ba279c2c68589124a2c1c4c78afd1e123a7c04884d911560e5c1cd8399006223844248785211228e245ec3532066277c4f3898f13ba2c1c49290b30c9e) (ReplayFast.packedGroup 6 0x1adc2ba523183061a32917c1c11a8f351c409522d82f605d41c8522b814205fc07552298826149c57e8e9114061d6c4ce8d7d11c61af44999227a14a23940e24de38d2207c47db8919123a266c44a895113521ae410c84790dce1d5415e85191bc5489607a80f1016e0622911c6930d2a21fa341c1c10d060c1a910c241048a0aa416951998382104c5bc83070ffe46624b4c9690ae9487e2e3921d86ba209a469cced00761192068c8d301a1337e66f8304a43727d44194d538a7601ec6a98d5ca43303d4078816b031135d629d8d74a42f1db43a5521592f225bc6ae52138f6a2192908c71108c545668ac8d86a41f10542068b0ca41b23044f7520b82fe1a1a904c7b71f1d481e2868602a40b05cc1ec520382de0622900c7770eea00c28ffc1f10d2e0cf40568886a3fb0d6c8fdc093064547e639184a68837110c0098d1d083611da8fbc3fd0a0a11aa8fac445088e2bd28f9c3b5076e00c25bdc84510860ed41db8b7aa3e3211442186d3029e32d28f7c4ef0c5a211c42183b1076647b62738030a3d714f482d51e9822a180a8f3caa323cb18746ac51e38c3a15b28f0c3f308d5477e4ce86b8a3bb19347d151db92f22462594cb29123147661c7827d07290f4e16d86911b4607c44cc8b7d160e1b9c19e833902c60f4a8ebc7cb1752204a8dbc1d90da546563478807236e1ae24e2c99b138942864ce890f0d763cd640083029c73465435c4d9b8d2a0b7c4714b0b83762c2a647c6a52141270e1d187631065268e34a82df12f124c63ab86910f1e366c42989a313861b946478e39134a35f4268899b17ea271c5bb88330f9a04ec13988ad121224c41618da307920e9a4e1c78f1b36214c42886910eae270c27e8f35138e27144ce8d7d17ea2ddc35c8c5310620f948ec89450892165c8eb51d989a2064449e8883082e15048ebc33111c53cd63c78d9b10a213f44e188531346059c34887570f96223c4a48f350d722cdc4fb867f10613cd627e83e50c9e11226cdc78f0d221d5c5018a01140a26746be8bf513922ddc35c8c531b3620c441987cd04e61344149813b114d270e3c786910eae270c4288a03140a26744e48f350d71270e3c787571a761e3c3488757138e27144e1899d17ea2ecc5bb86b9106220cc4298273082204ec4d191d5962647324d1c78f0eae0a7c14a8c5313461f328e9c39d0c262f161828bc50add474633887bf10d5473e0b880baa39b13f40b38af2a3970cec14f833ca393151421d85a0a38f01b41708304a38b16342c7814f1815470e390801b09453e3e4048f8ea383109c84f51bf8cba319a8dec7a30df546ee2db851118dd46e62898c6ea36f10142c44de9885a37a28dac53d0bc546ce02b809691ff01ec6f088ff060937e63ca843f1bf146c60cb81c6986f14ec61b859e9b9b06cc6e648d391a625da8d7c7570f95274645689d0a35b185c30c9036a35727bc49b85e0a35324a44fd51a79796240a8d2c53b145d468e23f83f30861467e8cf8af2a3430e5c72b519fa1d623028cec3fb0a16118a8cdcd7d12e246028cccbc50ae1465e2218a82a32b2cdc45f5193879646463cb885298071e1c601518f913a005a8c6c02912b9462e20a8759201922e634e88b8a313204c8c3d04513b9461653c8ddd14e5460e03d8570a303110c8bfc6e50ffe16728bec70b105145ee8b89177114a45e6310875d106145de3119175874220d2697c5271b0e41ec34586231a5d45ce4c58e3520f622928b8c39f22df1d7c419516d92e2391c841916b818a352a6cdcc530eae366c5bb51699c8e25c44c78d4b205e420a8accdad1061455e1cf8832a29b07c47db51338d3207ac37351298b12449e1fa911f89b210c2856d0ad148544762ff869b0b2144164c78688a207228445450e7883611ca864c68502b61a32787c69f1e1e4322865c52509a61f2a864c69f0dae1b4c3ee871915d610ba863c53d0ad942b61078a80a14f10ec7eb509f8a9e16f42c450898d222b3a82ec5c10b193f7e14a8218970b1544316858c833b067412543698b9e265214ec75d0f95083e5158369073a083c16e8b85079244cc7ef861d1b9227bc4918bb306e2215460f885302c20b744f7892306de0a741b889f5121e00dc4558af31202236c882854119a6041c0da91029fbf44cc7ef8a969b571b4c36b871d085d317662e8dc899ff0d4467f4b9d98ba0c125c2c369073a0b742b18b850c9219541e4905d068a431c5ce89f513de243c49183051b560dc283cc54f0aa23ee282ec2dd06a244a43249126970b0f24899885514022fd45c24e318f3211047188c66a06310ac2c74fd78a8a16726f5c60d19773724621cdad0d092e161a28b9c93c322b40e089d1936a1d9220dcc9112950da61b48a2a86db03c4079814503110da6107836d08360da453f490d83ce314a205c53b0b390fb63888c4a86d321cc1f68a7b05ba29c453a86490a7a18241b48a031402281c72388e312ea263c685868f229e17842f18d870952040c0808a6f188629dc3b9871d22b21d421b4c6090c920b7442a8851079a0f2c1b487951bd62bca1f6c40b121a29ec501891b05ba29c450883ed0c86193c53985570b8e16d41e480a1068a0cea1f6c3c9068a0fb2488c5cf13a10fb6503898f140a272450089251406246c48782dd20da419c48883ed14de149c6c3868b0fa21f2c30390b5057e)))) (q (q (q (ReplayFast.packedGroup 6 0x18749b553eb8d2a064435d4ccf8f56333a9f4c79b27cf214c14f93cea7cb070c1378302a7c7147c3ca91d6a7c3101435c53df9bda20d29eec9df0d22266c35c4f2b85b63caa9edc00b012d4f666bf88569df73bec2b653d79b6e214a9eac5cd22f94f4e327853b0c3a4eac2ce53d189aa133c34653cf8d221b9a9e6c64910a14f2e0d98320a79306840ef53c78eb622929e2c0a9140625c484153c38eda21229e0c3fb08c94efe2ad880ca77b21cc9ddc76d10854ee63cb87d0a76f193c59a8d711f454ed63aa8b42a767186430b8b129e9b10947a653b18012047a9d7c855275b058c2cf53ab912225ba9d4c53b196d4e9e3138834a74b1894207856ca74703dc60d53a195ee1ba29cfc70510494e763588418a7370f7c0d48394a73315744064f278f2e3c9a053c0a70cc6167a87fc50121fd30566488bb318292ce62af8b38a72f074c1935395940628047238bf526b215b265fc405197d4e4e62d929aa18f184c86353919016156c04c832689e713cc28087caa71f13042fe538d84c21d4a9c5c3f7101931c6209938291ff0d5447f807b18e14e260c08686a70f0ffc232538587fe11aa9c1c811169e1af29c0c11d07254dfe1ce8304a6fb1d84418537b810e175a8c6d18d0a514de629e8cb6a6d71d5c9b553778c2620c29bacd7d0dc94dce1fc8434a6e3047430149c58a4e104c3e589c50d714dbe30e936d88264dae35c8b3713ee20c29b4c3f908614d9e1a28bbaa6cb0fe497d4fef8a863fbc95b53639daa080a5a0c0631681454616f9150a6c30f3c3cb8856a6bf154c887535d88c61be29adc4050da14d662028cbf10614d5e07980f500ae03029aac0930b194d4e25291e1094d4d4623583ff269f0fec3a5534d8eea108c3a5851308054c2e384930a9d7f0ebc75f45999006166288fcaeb223d4d2e12f8750a6870c94190814b26854d261768321268f0eac1d68030a68b0bbc351832506421b4c36a814b09ce4d0e1458030a683223c4e0533f8c9e21442ce84ff08954cf61ea87bd10d54cee12e838d05721d328c8c29523214ce63898bbca66f20c441a875d074222928bfcb7d192245fa99ac35906b60072999c95f140d4cb62a7932ca6631a8c36b532f8abe19ac08c85fea65b16fc2c4532b89d2053c01850818a924202994c2ed23f54c9e4ba85e1236a215427d815f008a04ac15188ab116a2bcc46d888721d604141748978a64b192440889df13ba279c7008cb712ea2ecc4c78415082646d442a90d70d0a057c1518b04a6470ec44224fc98bd217840af812f1f914c864238843076630aa98fcb01076e211a98ec70f263707fc37d53198ec234d298bd07b0d0a1a1c28e813316294c566ee8b99262705e405d531185de4c3e178800ea61b0bc435282ef001e0bb47c784dd07ea0fec37c870104062f0c985c70f0f15481e2a8920719ed498e16d9262a613149430d92d8a60f187c34351f7894e47dc251530580ba026a981d30106720cec0f880a914394c06554914d14bd4bfe2498ce09faf0f947eb52fd829e050c1c843d3868a0f4a97dc4e708614be632c8850a5ef42ec45252f58c6e3c4a979c5cb01d94bc626c84c2a48b09f492252ef85060b4a976c141023d4bae32492e9998e2152973c27b04c14b962098cb6a5c7050c09052e186920b6c5ed52df8d4a1ed438052dd86460c9c1ac81de9d231e3c2938e90a5b3193c3424b0b882a103458552d58d224b5496992d725b14b6e2d084fd0b3d4b4e5bb898325a54b668438af3042a09c458952d783de437c37352d5837e4b4e0db8b0ca5a306ec16f8306979301ec5e44c5d98ba2e02967c6a50f7248e28ccc86f10c92f262098bc923314b3622192cb8a864b26322859ca58f19ac2da52c588ca16ea961c7a510c94b063098cb6a577150c95d5199838246644008b78a57f102434986bca57b0f0c43552bb8cb2167a95cc89d00294ade32c8854a56b21bc43352b38a8619142cf52b18bfa4abe28a874aa55b1eec336886a82b705640ad8854a5570aac16952a990d61f7443352a785c225e2832c69f20c94a9617392a38a8225e2950c68d09e614a2928d251064d347e48d89711a3d4a7e1d78326a53b184c41a529b8a7a184c2b7529983fe1bfa94bc7a510f944de2e09136a52b1c3c37d529391ce071a948c4fd0dc94a3e12e8752a51b0ae41ef528b84ba0f541ca5289815e0cea889c1bd22254a1e330843f0b394a160bf80eca50705ac06052818e2620a293fc40d110d49f6392835ea4f7209c411871f06bd1a0e03d8682a4f307c42218ef2a4ef1874418527599a62bca939c2030e0149c61e8833b02ca2152806c761201a49be2688830a4db0114082516f874645ba935c3d1014a0cea6b1cd630b4149a631692678aa21642932c64910aa178c1e180f7071d24be1d4888d125d498e3488d6ca4c31894418525f92420cf292ec54315d9495629e9254a2131944884525b815e167a92cc88d125e0e9a92bc66f0bf9495603d91d2a4a723044ee5251872e27c2606c1f1069a30344094f05879a3c12927c35511fd493609d81371a95492e2e285b4a4931e543298850a48f103457a524586fe09826fcc6611bf1490e3228d86a4830e744f8523f8a4e1a3291ecded106548ee1e78f0910a548e612e874ca46f190c7c146b197ea1ac441852358f4643d2358cbbf12f21ac42b65233860e) (ReplayFast.packedGroup 6 0x3e6aab0c80716ce1d3458e828b09ba1e2aaadc86f2ab633d41d88e8caabf1d5c767555d8eaa3b3aaadc86f264155661908da7064d555e4298c1f19f555564928e9eaaa7048401881730762094c1c6555190ca219c159954f8a2a00faaa6c38929e9552e1a183251f7955263d395478f5200faaa2c0872811550e13b9258a5c70e4c1c6817325c5550629d8aecaa7f14fc2a08af6aa7b070c5bb8277060554ee55d92b715b554e63b6874eaa6f18bc3158030aa6b202c2a98555064a072c00755338126051c0a491fb10161632a8ec0932a3954c614381e2aa5f1a84351800eaa5b0a24193552b8cda54a6337803eaa4f201c27384e90b2154960ec91b70daa139c9a155238b623e22a90cb7d160e34b4400833caa3f156c05d551da3f60c94a8dc2872a33053c1df551785160a2419455158a7615bc3439123026203140c2807f118a237aa89c81113ce263c4ee8bb313be2fd4327853b0c3a350478686871a0a435c42a815b05464242a88c711094212742e7801caa1f2c043a6550d8b6616ec2e280baaa170ecc1d8837d00622c7c25c8600aa13143ca83c5570c0a2e942fe92d78286521a78cc057017530c61ea838d056621aa4d0c17b1e311476220851d08ed22661a281f10d22070435e899913422df45838899122a4f3c3748339067a4b5c10a8303060e13fc0b1826f026e22c4618550590121bf47b49503856e080a873d0e70b41540642b94ff9afe4f3a9ecc78f27b2314aa7ec62b0c0553ee3a8874b05660982a7bc74b29ee1d3aa7cc7a51f261d3c43294f78d5a53d61588260a9e718c431994f1a3e63c4a98fd31f108553be0a68322a9db10ac88b86d10daa3d5427494eb851200c2772c9a9140a3b92a74c7ff0c9e37ea89ec809100e05e489e54e78a160fec26148b78e261bea039cb13110601cc07d88b6971b1c545c654e5839a3e62a71c2f529c30bcc00754df8f8221aa992ce010c1214f43c79324a90f05c4a4354dd8d223422a6dc17b299d536638186faa9af104c23954d58e0e1beaa69c1150725534622a85b2a99f05cc2ff54cd83e207d40e245238a46104423954cb80361752936c5e70bc2058493654c9811601a2a63c7b110c553160f393cea98702e400754c193ea391c6ac54bf82ee01a28c6c61d0c9e35ac29d8a031402281c723897117ea263c6ac8d4b0b3a20c441a92d9082a04dc2238763231908de11b801ca97b140c89c54bb81522832a5cc7470c0952de1e482e3068152d6059800ea96742b452054b192622942a57c27905a145b68b68686a95b4fbc52254ab83fa0902a54c97914022162a53cbb3126e215442885e1054613ec67d54a5a4221beaa51c4c108c5528629d8cfca93f0b8c520549d8c8a1a12a4dca7914f629dc5388a7329331a4430e8757292f14eca4ad20d1061524e5338a6314520f4c532549194c60704514548f82ee0f62a46c6050bfa050c08f548b80561902a44ca670eae298aa43c05f023d51a6433946910c538262098e08a90b29445238a4f1c4e2912a41c6910d71520629f81bb161d421e3289086a8ff51f430285fd02861384320547d8a06135c299547b877a18142fe814309ca1902a3cc0b70b6951de0c4818b028a006c078547582960f02a39c6710f76218aa38c53b0886104c29390e71a0d2ca65948b34a8df128c25284df086951b654593ef159151ae1558242a8d305dc5b65467856e00fa9e0c7570f4a2aaa9c8cef7106111be3ff846e9fcf14ec7f3536d84164952341c3510d05474e29e91d2841f0be410744af8d5612ba7fec54f2721354e16d8d528c7b1c147fe46398c7200b431e50058a8640129a6c69126d9495642690aca3a70b748e94f0f8ed63c3a107c84d041d12be257934ca45f0b7492a50e586a648ba6a9c3471aa53ff645c90e49e9b0fe47a64f5d90123d727d9c5531f6537a63bf8de89fd30fac7f443ef87de3ff27c8c5151f214c763d7931c9f2f1aa47cb534b8d5a4d2a0cec26b033940f6350903ca0170abc80553658a164f02362c6c526c949160d79244a5cf068c97351cf80be473a64bcc97007d51963da874ca8c7021c034546183ba1b5aa2fc42b0b2151761e48fb6a8b700240e98e80a8b3118c10186fca8af0fdc2a7842ea8ab263c6c354538c9e110c239917f12955146179880ca89f263ca25544d8a9e2032a25c6490c1a1a12a24cbbf1ab1511e1a48304a88b01b418353b9a3224ee2a21cca70ba551062c88317101950fe20084c2a87b002404b4bff80262ffc6c648858f2622128b4c9f522d227e2a1dc61d15e150e60d986d4a86f158440654358c3a36caa19c39d19bd50c603d8347060950be1a38d8ca85b1c7ca0f542b8ca6319aa14c093284f0d5c19254258c8a1782a11c39d10655086731805716e5507e2e6941d86ba20a2a0dc2f5101950663278fa2a82f06ac10154158406504e0d5880c8b3316646ae54118342080a9fad3f508c5497e92f89aca6df1a449b7540f8a76390aa06c1a303bd30e661c849ea8173e9c3e94d7b873a20cc4fa8c251af550262e5858ca80f01ac194540584be1d32a01c397247950060498326974b155c5d24efb977e266c77d43d38eae0f4a9ffc8b127fb111c8ee4891902222444ef53fb8e52129a9fcc3fd08d54fde3ab8830a7eb003410148918c3a22429f9c2db06794fc616d89f512360cf29f7c41327db)) (q (ReplayFast.packedGroup 6 0x97c217874d0e0e1c643e1569b85e60ad4b46c25903615a2e1eb803eac9359248c15687ab22204a8c1c00d0012460c40386c3086a0ef401691670bf9460e258968b08fe125c24984052d1a1b34383872108521c7438c96872d1e00fc0bd968f007e05cc0bb85b90bfe460c1ed5699a15a3efc534569790aa214cb30878f2cc5460e40585392d1e00fc0b681770786081c0d882550e8e00c4431887d109247cc1cb814b148603b4b238bbf185e5a5c54f918314415a5e16d8fbd060a29e4b4a807b227628bab4ad13b14155a4e5348a5d249e283ab47c2b905621d32b43d6872d1e577c3a55691947e2b6452b8353147e2b3c89d8ad8ad1f1804087803f18820ac40d8880b0bf95a3625883bd2d1200fc15c874aad170034219842f0d461b3401684d92d0f5a1cb44c17b02e61802b43c009007e310408f82b10c06202c0d85685ad0242b45368a6314ca24c45335683827e047ab40d0ad14d559fe0e581b09a6f2ac45678d37152559f6249858c99030b74640567ba8261c02258c4b12cf300f401d83d8acef03c40798145013959d654e853b155559ce52f853b14b959c6249847f0b65593e30e8a98896312c4286934a896312c42a88f40896312c401e803b2c92593c1ef51e390aa280c7238c251022478c54f565995b22b6cb2c8aa2acaf2044565564f8e3219b43d896572c9d544ea898accacdf4e0c562566d85a221dc3fc551395962a6c52795131551560e1ac9582acd70d641905669958a2b3451e8a5511330b6c44c566795b6193c55756658c9e2a9ab31c64f15510f4e51f8ac7159e0f4c52b566195aa193c555565f85aa0a32b2ecac908862a32b2dc2070361479e8f38ab0acb3187465b56578d460bcc75a44b189625932b2ac64f1559593601e803b07bd592e354880cab5321ec4214c4d86420c9c1ab809889630bcc01e800d0cda12c462695a90d461c7436687050e3e20341038551036210bc1c484d90c0156a633680092c92481c2a881152b5217f2258d64b096255a2b25c60106fa2122626c2f32c9a1a8c644964d0d9a1a8c33682f3007a21f462696550e42081c0d883892c961802b2ac00d085e594e26c934aaca30b6c19c564f8d9a1a8c179800d085e136426f86010a2e0e2423386f50361593643e96490cda15442fe964b8a1e218ab24c3bd2695591e48c89df102228847958aacac8b20c4b21c61d14e159061d98030ac7f123426f842ea22f55fc88b563d85da1a6ab1dc11502960e4ab1cc03109723e4ab1bc2ed0e9a1dbc78a94d3a68e534ab1ac17702e20e52b19c17100be0302b18c62f1cc558be441962c97372e6c9e7538f8aba4e3ab16c3c5078e2bcab15c5b70b6a14449c356298eae3522a40cb79164a15d4a40856cac4f0ed43c28844a53f0bb494f459992de24642cc5625a6220c9ab11c59100d644aab10c62d2c3f1dcc421561d8ff21fcc15382790e360b42b0dcd590ada14f455254ab839652aa175c2eb11815866988880cac2f01ac07a561590120c92af2c69d03fa5792b09c69d0df21c043848202ac23156c05c85baac1f1a943da8c4aac1b1a7438481cd16dd32fe4e489510f9632fc239560b8b82580c049858d09ca3a348f9960983aa0ca2b03c89f00295816abf85c126a9580e0499136ac0302d42dd55ff8d3a1c2437d502581fa4092ae0c4592b8157f61de84a0abf73ebc6ee55f990de563aab5c69d2ad51da64db8768abef1a7438394ecabeb0e74a1191a906e157ce08d803eabe316f4a7655ef91aa04128ccc7b3233153462de94d0abdb163c7aa8096abd700fc22d95b8a52b1eac94a55e989821d2a8e9c07b14b2474c53f55e788be003aa1cc4052871579638486fcabc7117c38055e185561fe2aefc51502f62d82aeec55b0ab2003aaedc7b90f6e00faaecc7ad0f5e00faaebc7fb0fe60a1416855d591ce22a2ae9c4c129f55746230803eab9f21f443355cdaafe1632ae5c24304820a0416955c98f7621aaae3c6a92b8b1a9c00755c397ea3b3aae0c7150dfd56fe2828462ab7b074c19255bb804203caadccfaf0ab216eaadbc7a9059a1fdaadac1ab034a08faad9c2ef001d56c629d8d6c9ac714ec6b18810ab5f023c19155ad875e31ac191808f185556ae30985e6ab5300ec25f8120ab4f1fc43f3828cab4b14f43048d78a3db398c996814b23d95686ad085feab47154467b95a18bfa0454acfc4b90061567648d88e30d2e37d2acdc8070ea6264c80555998aba565e2af800eab2b329c65485cf0e5d564e2df8dfe9e230ec47885591869e2842ac7ccf50f06562aac6c5c90e46393aac5c845108618d48f9506b8c12104c835949cab130ddc1b982e905d60e841cf8b0cab0f073436a55858eea1c1481a86fb29ce06a43a9558383960c82ac0c84710861e0e3c191f2a0931bec82486fca7671d5469d51ad83a61b5a32fc9df13ba2fd45d991930cbe46b43ca865d10a146b61e69171235a22c499b465f93ba2ecc8c989df17ea45c442a8c1f0cbe22c457993b3266d55fe2a78a72aafb096c01f557b93ba2ecc5f155798cee21aaabbc349149155d640581cf076a0c9aab9c7010df61c1c23155718f8221927cdd571076a0edc7cd557190160c9cab6857d18062122ab7c39302e60482ab6c80b012a0c9aab5c707192d55a64249567876655961d88030aac7211c42183b318053e6e40380311806) (ReplayFast.packedGroup 6 0x5d0e43d90f8ae835cd4406573f90f62deab9ecb1f076243e2b97c4b119b2338438c87210d9a1b0c1f084e507aa0b54b97973f2e7a17c49a59598ae7f2c7ca85825705195cf61eb83d50c820454b9b573b897e00fab9ac38506f20a32b98c6692e615b1eb638ab0a5ff17b43a585150f8546a62c092fe87c30f841ed4f3f9a82297a1f0c3e10d865a3c36684b109ca181cb97911f1e7e1c5c38f8dab0aa218b4a9b880d05b258641e183bb05aa0a341238a4314b229fcb8a91a8ae5f17b4430874aac8f29a46e48a52a0ef0c8419482f101313cfe258911f1e7e0f84361968f0c0e41dc21585870b0218b4b9796472e695ce67159737980e00fab23c3c307b2523cb23816d01da08e4077573587c21b0cb4784b10c0e0f0c010964706c2523c078572f8962447c83b83e10aa21b0cb0c511f8aba447a83bcf3f07c21b0c36684b109ca338438387212e6a181c1e1840514e25c44b979076ae6b586440585f12e4e1d2c3a886410062217413e8b94ae670d3489d4f3f87c21b0cb4784b10aae203488f97310b0254dc2da817700c23cfc007511f8016130488f573199c24bfc23f8f2cae5f277c4ee8bbf160e3564980572d8c825cae988972692d329a4529839d12d15c1e7238c252e0d25a654f8a6914762884529807b06a20b744b4572995424ea45575727829a053c193572594be02a450757238572218ab90ce2b0c095c76b6790ad2e372974b398cb6ae1306c400756fd94ba2a8c1078a4697a72f4c6ac43e189620f842f696e32df95bfeb5f9382adfb05ec1ec43e187c20f6a869cac315961a44b844f3f84aa00fc3568f3e87c312c4b7e96ff083a161c24b849307c2434c2a8971b0e521c44b8e82b910ba0f64a47882702da05cc076835f0c0a3dd43a1971f9ea6003ab8ed5370c5a18bc2a886070786425c431881d2e3a05dc0b9800f00d2276440482d90e9a091c53f8a4329260e748d4cdc923520dbab8ec18907b203d4b4796e3001e02fc40485f300d15c6e31685510c0e0f0c43e886305720f64a47816d02e603b430287432c8e5c667a997179eea003ab23ca7f14b25c5441a970f17ea591c5295715873a290ab89c069001d5a56348936aa1a712c4b7e848f092e124c1f084e50c0e10143d28aeb086a15442c3862d2a6e425c3d28b5f0e1a1c9c1e190d307b2523c0b6817301da0d94007806913b20b64b4a97119f7a29f2b4aca7914fa204cb4a89dd160e2cd498050d38e4e1c343d283c305620aacb4787f90d1e2024356800f2d5a27641a1914d13ea434c5358acd15ae22f451e50d3906a0e5c19381b314ee1af459b89e521a5453648d8c25102629a451d914d15955bf627296fd086d0f8625884e52346155c1f086692e210f86258971302f617b4b7183e0ae27155c25884e523465c46b8884930b655c462ab84e5086e449c31785812e21578615c95e0adfb154489396fd08615c462dc94870c095c3e408970d93be2fd4b85c83514fd5c265618ad726d62b42b83c811153e356455656ff99b215741de96fd8016447e88f8604ade72a8455793a915ad447e0a18173023d12c6258911f2de61b0cb4796fd084a5a7cb7f96e1001d5c0e3e197030e995bfe2a88cf7070e321ab7ed6f30d865a3c88f84b12dfe05ecb7096fd2e0b107c00756fdadfe05ec88f96f30d865a3cb6996fcae070e1464356f7a68e0c9ab79d6f32d3e447cb7f96f72dc212c4b81841d001d5c0e89395df2df15c06336803eadef5bfcb79969f0aa2447c258803d05720f54b7b96f9224e124c23f95450b1a3c645c3867c87a70f4c56a56ff8962447cb73cb392dcd5bce88f84b1077a5a249b896f32dee5bf6aa796f8adf71c8c38887c2adf31d2c3a788070712180ab7bc2b915d6003ab79c5fd0c02201c1c48750a23f447c361968f09625bcc0bd8f91007d5bd60bd803eade7447c361968f09624e3cb78d6ef001e3d062af8f41007d5bbe0b996ed801e157c2ff56e5ada65b9421756e7a71e003a88fc4b12dce5a7c88f83d8ad9b15442fe85ff224e5a94b3e511f89625b9cb4f8551080a00f415c968f2dc62bac88f868f0972003c249847f0b1a5a9402b8cf7170e5b3433e56eb95862b64b51cad72d462b2ab66c08d0aa2551415582b10786217c42196cd0366078439496e91586294c35e899b2c8d5ba69c18a76adcf0ef4b4496e3007e56642fe8f910a2a4dcc01794f6adcb00bca7d56e385723ed4a7b56e1807e14349b8c55f26e15b7e73185bf00ae16dab6ecad92db75af44094da985e236a2b6cc2dd2be95b5e2dd85b30b8e473ab6ac5370a2d5b26b648a6aada713641fa842eada329943c78a66ad9f29a456c820f14a54c069808a30ad9b023404583bb2d970a3401856c9841e2952b63ca5f041e2922b62d67314be357450756c3a15a29b2b60c8770ff21caab5fd49114815af61a48a56ad77023400756b988fe5ad2b5bd6a50b195ad61f98462ad675abc3fc881b10ed5ac61ab8322ad5f123c26f8530ad5b1fc439381e107760a32939c71324e55aae56f8a7cad5319b4acc85fcad4f110cad856a580b25a0ab51c93115a15926016802f077d460e23f83f3086512c625891832d3e592401f5279959228e45468a1f24f22aaab50c5ab08c55a7e0bd817319ed5a7643c8826ac931ab4b475183896200348c196490d461b345aa969b007e046c0bd86010972))) (q (q (ReplayFast.packedGroup 6 0xc9a1b9ccc71efd06de0db97651a865dec4b4975b0e4e1364bb486032166212432180f7072e55243a78247150229641e48f7f14120dcabbdc8070aa24eec1de8f7292d35dbc23f8493036e5d946a193bb10921f744b484272ee747cc5a7d0ad14b125a6bb28435077a00b401785fd0c0642cc4b441b7880a06dc40385391016154421a8433077a00bc38687270e961d44a7d87a503461e345a796592ed75924193832100d60d0cbb58a6912c62972bb5cafd07924534501574f873a0dd2b9dc5b72cdb015c00749e38d5a55f43a649698e961d3c7c0805f0d5a09842db803d0cf906de4b48405036e139466c85872a6e10c4bad848f0e1a59b44f1878d2e761d0cb0c8b4eae775acc00781190c0a190c0bc978705e201a2b59c6ad04aa1d424f1c8770ff209e414082830e9a202419390ad14fe278c534566d90ee55243fc827905965cea0dbc969036e5d6c393802d005e136421997690c065ddc8598f81001255243a782610b1a00f416696b29b4f043c08c9778836f25a4bb78497092606dcb36878d21660ef43a1858d1b4e5d3c32196192f0d5d3e2ff813f00b2521c0b480f32c32025ab36c1b72ede1c34247849312d259b4213977b0b1959b601c8435005e59b20dbd5492ede1c344b4847f09260b540db84270b1a5ddc25f977f0d5a1d24ba7803f040a00c416582ba836f29fc2028435077a00b42fe86030e963e0432180f71c56521c34786ad008216dcbb981b7293e3e0c5018a0111c65dacb395787a15a29a453697859f7a30b2bc1ca812f033504539577b880a5dec5a7d0ad14d2298cb5f8a651f7a204c5a78b9eaeff1d34abe977d04a200fabbed25700615dee04a808d2ef3370401857778bfa5db4301576fa24e1cc43d18d7692d325a427291a30862123c79787a519b254dcbac866f0bda3ed401f575985aa4aa24f1cfbd1f7e277c4cd8c2f13c6298cb5f8b9f14c9278e53b8a2b13c6290ab7fc5ff15ba01646e0d097001d25a66e0849305aa1e94432896910123dcc3a683bd035e1634b56c05b001d25a616a92a90cde1e944328dc10e4e124c53f847f1e5a125c406868f0d5a5d3c901977706c24d5c4b484270b1a00c4b5296ad0e92180a4b4c405077a1d3c301824701ee5bfc54f861d12d15bfeb88881513be2494a4f97592ede5bfabbbd7732eeb5aec2c65773886a0ef401796490c06077cb528326ae9f00b421a858d24af022c0074dc185aa37043d29127086210ccbb487310e961d3c3019257005a190c3348809048e03dc7c096a5008216342eb96492d6229f440889df13ba30944cd8c2f124a3244ba75771955e2b346838a90ae9f527cbb78adf2e9d5dbe1ba971514fd5d3ea4f8a6314b6297c5358a4114ca5d3ca9e90a703ea21fc8b9549f85b6527a6e0c70d0d4a484c8938f72836f2b1c5368ad9159e28fc55182e303e20d3440b89df13ca27744cd897913522c1c35e853f1b824f3c19c81b7110613fcb16576d82ea5a92941c0f513b24a0c078576b924a5c5474f5769a24e10c427285fcaecf070452a57658c5a3362bacca631586293416e971521ab204486a8374ae9f29a45318a5b14be29942218e8287c32b145488acd15ae2abc22195911d050b561f0954f05a912c66c38a6e85ab0b541f084b109ca5d74bac86c30d9a1c1438f8dab0aa254dcba7974aaeb312c427282d52eba0f841b38607078610148d18435086215443169537091e1ca438882572eb25d2c40486ad2eca17b42f9959307260e5c9a3966907a636dcb4b57658e9e0ae4b7d851518eb31d40075735ae6a564abaec7170e4610c216ac3e12a9e0b52ba6c2b105560a32ba0c60502861902aa7c3f907ea15743a8968f15d60e24302817b2a9d5c061ea9700ae070d2452656dd84ae1d42b51c517007d0b561f084b109ca5c0ca9b974105aa5d6cb5186c30e125d2ab51c4b12e065d0427282d52eb6161c8d483e1080a468c21887150c5a54dc31785512e9a5d2c356868f10125d74b5183df02ee046cb8956a3878600e415c8fb5001e06242f98069017e3c941a197652dba204cb51576593be27744cd8bb32d2e37465638ad51ba22b6abaed5372eba0ae47da85ed1bfd5a8eb518ac2aeb71c6c3938430ae6b199c01f42d5aeb612c4b8195370aa20f84bb286cd08561ccc96782d52e6a321abb2c3e12e065d6c2a8872d2ec71a94bafd4e310195a4652b82db2d215d6e258970307c25d6c36686c32a6e1544baf575b89621394218848f2e825c0ca9b862d0b0e15441f088772bc25d6c1ef817702365d84406975f05e60782bb0c8090d5a5c4abafc257101a1d343f09734aebb0f7c0bb817b0b715d6ea9b974d85da4d1cb7b827b039e5d52ba0c4b12e0618b48d483e109ca0f541eb975b08565d04384871b0a6e21f4ba684672ead5d363348f2d16da218aba0d7032eb61b3436183e107aa12c4a9b85512e8212c4b8183e12eb61b0cba69536aeb712c41f084e5234610c4247975987ae0f54babc03f1e5f19b43dd8f2eaeab0e4cba9c11d001d5ceeb9d874eaea31eec01f574f87aa5d0616a9740ae9b095cb97c7a50e993cb63348f2cadef0bb4b7b570389620f8466c8ce10d861c1c38c972f2e055d2eb4782570e9a1d4425f87c2ae073364b81855f0be25d269a5800eae075a3c97f9703097e1d441c48604ae075a3cb81574782ee00faba2cb1f0762) (ReplayFast.packedGroup 6 0x29f456f8a7b103229cc4f289512fba296c7058a64afbb277c4f28c2f124a254456f97db0606071c47288f9225d5f6e5228e0b149d5f6600f836304755f56249849708563b7c5d8ca4301da29c453e924f14211da63b48bb0af832aa46ae8a1c976306dc36686c305aa4ab45d8874b0bea21aa5d8d7c1007d1da60db8f9d0aae15442af880b0a7221246a186cd0d861abc16a8405007219bc00792ef10d63b1c3c697d5085e1cccb6984c51d0a1d440d48a7d102227944ee89c912a232443b4942706ae01ac5d8823a8ed30be44168a730ed237c650f965d1a391da63b48a83153637c450a4769996e1da4beb85270cfe3574509476992c65e64446876911923574891807eafab00e440586cd0d865f52bebc7d104e21f2a3b4d799196e186c33f80290ed21f2a897c375225e0dc2beac7210852596cbe9c74704aa1804bacc10f00612f06293844323ca2f042394bb192c600445418bb1153934665478acb155a2b4429384431a321baa7cecf9d0cde0b54bac95ceafa329248f28a46aeb319bcbac57cf807e044cbe6d7a100613e767ce97c585aa21f488a54bb9762296a88ac8672f8a21927cec1b70d861e94a5d855115fe278c215871b0d9a0b5440692a91d76190c007804105e200fcbd08a7f1f3a049c53e8fbf13be27745fa8c2f192229cc52c8fbd2e2a27c441a84d5148628ac53790a722295f2e1b080eaaf9356cc1b054bb85aa52ec956803f0f7a278cacc57c795362a546838a82af83202c7cc9598a97706dc57f94bb10fa0b5443297c12f8b1ef4a9557c38c3a2a52be0caff05aa21a4bdfc7bd007d5ef6b699793a11200faa5dc6c30e321e944f196e49b5f1b0c40641b7836e36bcbb28843297621eab49d693148152eebc98daf2976201c2a883bd0ea2157c00782470e965d9421a818f098a21241cb91830aae06dc16a84050cde5e54300872d1d0a03dc10582f914fa5ef486ac2e321a95ef640889df1336298c52e8a67202a5c6c30f93830d721d6cbddd5d503895e664b18139196d494e9298810af2752ec2a88435005e00b41de855f100e36bcbb2874b0ea25a64a7d56ff807e3e5c00754bb9b5e5d940db884310f636bcbb294bb21660ef48938493170a01ac25c8849072e125c8f9866f0bfe5bfc0b481710d361d0c52180f3101a0d0c16c9791a25629f2badc0ad23e95bae4ee9686a97736bcbb281b705aa5bac3958493092e11fcbad8849084e2e1442196cd072e47cc03596a5029621ec1dc92070cd2216c141827d13c6527c53e800f2a8a00fcac882bb1032079c4ef89dd185e2c1cac88305067a52ec524575baeca10d41de802d0bfa180cbbb94870c86554407b866d0cd200fc3de874f1092091c1cb818901da29f440889dd1922277c49296c505c60dd2b75cdaf2eca06dc16a8f312f225e6439a96cd092611fcbc997950cf9478e1b289d69b5f06dc16a84051b5e201c2a8855f19b210d41de802d005e1d2c3a8908929f65a6401d91e30f8619bcae751e38f1a155c2a885390f6a5964b758a6915ae59541e491e2add720444f289dd13922ecc4288dd12cc229fc3ab8e130cfe1f2ab4cc11f2afa145430050d395325d6c55050898e960acc3a84dd195fa298a6d7c1b7080a5a64bcc8daf0c86434cb75881113be2774844899b17663744bdcd7a50f1e3dfc53357a59efe2992844c9df13ba266c5d988511ba32b1c8448dd0aaa3336421a83bd005a00bc30190b3290e3e0400485b71ef219f48cac74f007a0982869d6992f3206dc395849308fe36bc337848f1e5e0b54202955121a65e9440491952a6e5e6ebd0803ea32b10140db96992f321cac2498daf08fe123c79782d52aa2434c213866f0b1a5e6c8ca50d38cde29a4561952b15ae2b2c56890d30f7a1a443ab860713c61ae42c6800f166e02344fb942314a55e960db96992f321cac16a8daf08fe123c79795510cde5e94a9b97b58bda00fcbd3c7bd1f695e960db96992f321cac249847f091e3cbc6d7866f05aa554421397a50b1a465603597a700624654664544783f606c28cac2d5133630bc01f87bd05920944bd082bb04460a34a4f83972f6a5edc8ca944714a95edea238a4ca32b1d5c8ca57b5a88e2942bd3c08b007e1ef44f1800eaf4b5e6c30385872f4e54dabcdc58d011a0254018803f0f7a3702aa8c66f077a00fc3de874f10fa55426d7c1b72d325e64bcd96eb0e5651ec213847f09265eac30385872a6e37fc6d793112f4d36beb7597a515a62abc5668adb0f1e36babd9c1c903615ec65358afd15b55ebe5d98cb8af5b00e43e18da6af5717f425f858d2d9a5bfcbd4c0390f855e9640889df17ea5e92bd3c1d5064e0c941cb83572e1a5a1abd2d7a31e96384c53157a394ce372452857a18f7a09443a6579f8232003abcec75728455e6e0db82d52b9d5e6638a8f310d4a5e4489384312ed21d2ca7e87b902ea00fab4cc1b705aa101439a872d08fe5e44b4c9795af2a3b1ab4cc72d0d4a5a64504971eaf2f1a94b0c57958d4a3cc4909866f10b64b7c3a682af007d5a66b4c9681215a277ca448a632d7e266c35f57938d4a3cc42d9866b007e576c3a6870104a2402abc8c6a51e62336421a83bd005e1d44859957d29f55e3e35c978d95de508abc5c7c103fe1c02bc4c1d506415dfe4988a7aaef70c8c1198326aeb72a744988a9a94130bbcb25496984fa)) (q (ReplayFast.packedGroup 6 0x15443b49777101a1634376910caf3706dc43684ef108621142728cd9163e0a1c3618daaaf1f524c520569583823172886c81b10c9371653f81b705aa3714886979b2d2a101452c8a7914f6290c53b86910eae5e3abcdc87125522f56432866f0cda2f52b4ac5512d2a449c218872f005a1394b2483590ed25ddc191569594fe1014bcd860714f229ecb4a8a76af7b069c4eb579b89265e1e2a8858d2b673dd4b5d5279a4f22942886c1b71b8a1544361880d0e3e1c5c36682d52b660eec88695372cbe5acc17b80650c0a19bc336979aacbf17b443587bd0e8e597a886c1b71b8a154436187170e3e203416a95b30e3a1014bc385512e52163452c8a7f14f6443453c578790364452886d71500d60b645218a73145629bc2218527068a443418255b39ea656ca6e2c1b7080a5e1c66c843508660ef48c184930e461ca4796972d1b8a5ef454c8aa115365a5454e57bdaf7a2b145668a3d155e295434881c10a76267abded70913ea391c6ac8aa715525a5455557b18c3a29fa6e2d649005a1da40178dc5100e5ddc19381a725b93716017880d0abe3714bd6c1df03461d42bc3c405036e1c5c38e86c319c25b4c3668dab005a1da440685570abe3714b9697869783296c5358a6514ba299c5e08a5eaf0f228c4b38e4712a227d4b84971aaed746a454d5731af862abab96d64314fd4ac630e8ad2a35318745664dc5805a59243f0c32706420d6c04c47699016180c8598e2a836f06dc3b487e10c5a338438387210e3237148d4973f2d9d46a63168607080a5cfcb6196592dfa42b45148a650f1e32dc3ff8c0c9b8b1da43f0862d080a5cc453e862d0c0e5dca3f0ca7d0fc206dc6e287690e0e338436687090c0e5e1c384860714fe20444ef8bf51ace4ac26e2c769036e1b346e287190e3633842c38a7d0c0e5daa855cbf52e11371653e87e10ed2181c0db86cd0d86371467087330b0e54dc855881113be27745fa8bb32e1229ac7e38adaa1574c44193942704fa5a1c61289f514061d346b3878d2f6137168d486070d9a101423f842b0e425dccb9696811b8a190c85696c3145229945338a410f1e0d4c6164dc58b720284a4f8fbd1f7e277c4ee8bf517662c1cbd190ab1452371453250ab9b92295c8558a4eaf0f3ef440989df17ea5c24b40572d89ca5cb2bb9ca71275229ca3f0ca7d0ed206dc3f085870c0e1b34be2871b2ed729fc40889df17ea359cb84832706525cae17897c8ae533cb475d851308c95c6e5668aaf15a6382c5485709906a5b2eb8a8a588fc3139430386cd080a1904b9887e115ae2a7c5568d591c8e27d4b9596468fc3181cb8d88112e52277c5df8bf51b925cacbe84769ad9606dc38187692b521f82b72c78d15f9495692a8a58ad9706dc3b487e110865b2c38d887aad97210c42496cb0d861ccc7b984d92ee55b2e38c887aad5f1444232565994ce083c528554780be003a5efc55717bd514e535861d14b9438e5f696589e7b595456c4beda1c62a8a5d8d7b910a11f863f081b70d862fb42a88f9d0ed22ec4b5795468fc306dc3618bed0aa23e74216876917621b34b57871b0e0600e4103855121661c6443b94bb0f1a1f843a38f3d19ee190c33594529e7b046479e800f07760bbc0d85547aa8e21dca5dd61d0e99514ebc18a0312e235f46128811151e2b2c8c08aac97db06dc5d8871b0e061c643b486cd0d861014b69842f2dca1d2c3a8878d0f4e55f40d790b30a72155cb2c976b215a5f94bc34bb1836e1b0c366876929762fb43848f310e0e2ec45a792b1a622556279ecda7021e1d1cb654bb1880a5b4cb7297bd0ea206bc859855714fa2b845d8881297db1da4a5d81b70d9a1b0c2028f3d0e665f842a8842d1f3a514c23292b10cfa3224988970900b6018401f97e317da062ab84c55105ee00fc0d781ab13c60ab414697d900621704b68c0910b194ac623294530aa233dcb52858d256217048e785baa56320349888a7d2fce4ac2a29c55100765c24bd68cf72c32190ca2992b195be5f6a7cec4bf25613cf60db842b080a29f47ce85572da212fc79e56d18ed206dc214840508561c8453e8f9d2e1252ec36686c32fd6190cbf696c3215a5b44bc357eda6220c841938365011e0214018803f04a25ae2bf5c5572ce15fa6abe81b0a55f12fc95757e7902227745d98a812cc659843c79782afcb193c52f5453951e2b2c56c8ad1155a149c3c79452afc742242fc815100620944164828cafc35b4c21796e50e961d44844802d00125a6401d87c2afb720644ee8bb32fab3e0c54054bb877659240db86c3297610bcbcad311191152ee1dd81b70d86101421594bb26223ad2b84c55700765eb433585fead731d34a339708a97729f47cec8111763277c5df88a394e229fc8f28a728ed31da40db8f9d10920e5c4218d430d9a1b0c16a84050bb62bfcbea866f0cd2216cb5c880d13c61d2c3a6979505b21364123893504fa47cc018900b001e049c0a58147008201845d8842f0e66158c10597d9018629ec53e8adf103227944a888a3010244acbed8a48914727944a889df124a230c46488d511460054a5d83752fbf0dbcbeec15f020d2ec6249849708562ec2beac76915fe06dc7ce8849072e350c36186af05aa10142ff8ec70bfa03dc0a084d9290e00c48f982632f4200fc0b48119001e20340c782d92faa1ccc232820b174a) (q (ReplayFast.packedGroup 6 0x16042a88bd50d8610ac21281b72dba4d942d9519b9eb218b4c1b95370b0e181cc21841d0e620fe41fa8aeb16225b743c6827d04f660bc194834306ae466c79e98452d0d60bec178f3d102261164ee8bb32f05610e7ac82d5036e6106a9b825730662024356975323b160de7ac82d50d8660d621281b72e6a60cea9b87512f2717ccc18573584ae54da871c7050e2210da6d7c27d0ea12f568718f590bda13945ea97930cd2199c6d797350e3a1c449b98768ae6b36bcbc986670cd2438c5ea8f590bda139421b86c30e0a1da26d7cf590bde0b54a9b8daf083a60ca6d7cf5921c65e4c2f684e51b5e468c9b49734af2760d4337866d1eb217b4272983730824dccbc958419eb260d4337866d0bda1b0cbc95837b06a3d64c16d5370cde19b4bda4daf9eb254dc16a85ef0bd636bc21281b7305a5fdac1acbd521c63d642729841163e18b4c1b8f7707f260d4c21584197aa438c7ac84e5306a3ddcc209373308710dc38892feb0833d64a9b9837083a60d45ea86430c0e2bac3c6983faf0628045038bf5131e60f45488d8715a560f653b983b906260e63ab8a7ab06f3d642f782d5306560d65ea90e31eb217b436187051ef21d2ac19c1b7306360b4bfb91d897ab438c7ac85ed09ca0b5438b872323464da421b8bd530625cd633590892e692f564388bd4b0633d6487184e50e465d74385864315d61e34bc18a0312e235f45398a6f230229e2c15c2b3055e1c02a2ac159262d438ec1583f9001a3d642f684e5080a2bac58892af21121e34c12803f0cde515487194fb005609f432097070ed260c421b87152e7f181c202971dae7e5c72c18c87b17295c1e7b98844a1c719bc321860704ae2c7c87188512e0e280aa2ad82b1eb217b41fc9089255e00fc3378aeb0f1a2c443218607083a161ca9b862d04ae09f413d9831305e0ca454083431f0630b45038a8f28aa2b42c18d82b1eb217b41fc9089255e00fc337862d162254dc13d827d04ae609420e858715d61e3432186070f4660bc194834323372a047c18c2d14062a3c565919b155960be53f970913ea27bc6128bb31022214456c582d85e6094c1ca582b9eb20b540db94e30bde17ac1ca8daf04ae54dc66c582994d62a445668aaf1542110c32782e32b61608ec118a54b04f17349aa58258cce19ac01f582395222a8451e8ac50d06288a8b3c02d22cd346e68d8a14b043291c0e08a2eaacb212421095649eb33d641fa83f91f39607ebc58734b03b02a49f94d6194e629c46b08a10b03714ec6835819869a28aac0bc2032fe5605628385150ff13e762ae90b31f3a5e4ac09ca5115562a74bf68b2f143d60467728c8ab01f21c473a56fb8f865bec3829126b0130e2c3a84e459c8a1d42bf5d0b3007d3d66bf581b705aa3d64c09980f30226022c07c2d5036e3d64c0997fd05aa06dc7ac980f30274d2c2fc97e6b0235ff4716c8090bf238b2761c2f31d85603e2fc97f7071d6026c0484d9300b60242fc97e72fee0e5412b825d0062052c00798052dc160363b485f93017538c1c758098c06601e1c18750afcf0bccbf3580582f201a2b5cc66f05ea047494596e09eb35fac0db82d50bfa17fcad084bf04ae601412b811b16722d5c1438f592d716016a71838cb0070b443fc5801807e046c1ca576f8e1a1c3cbb757ff87622122bfed371001d5feea0d800eaff30bcc64357f785ea003abfac811175234e2bf9c5110a2a1c02bf8c6a928a1554617986a92aa2080401f57ef84460aeabb3d76714795fb69588a9cafd706dc16a855f001e4d2c40585fb2fcf097c1ca57d18396509abdec42d2ded5eb619380e506415eae30e8e12ae334fa458a568da6e25d22b42d599190d5546b46803e9b8b1e94b1c47698e9642243e141b7880a06dc376910d1b8a20b4bb288490ed23a1421887290e22290c8568f8194c628a444c8a648ed306dc6e2910d2eca210c40d884923e613643b485512eee2e123b4cdc5221a5d940db8849076e47cc26c8769076a210c40e86ed08661ca47c0880d2eee5ef4b0a4f81900e55426e2d10d0dda06dc6e28f810e262d3c3889127086200b427287690e261544b4c85851042592c4eb4f81836e37142a8910d0dda5a14391975d224e00b401784e52d3216fc2fe860321663e0433e8009007a1e9cb8c4f77807a3ddabcdc2e32f355a160db8dc5221a1bb4b429127086200b401784e50aa25a642df85fd0c0642cc7bc8f810cfa00248ca571984c21d3ab4cc5512eee1632b42c1b70e521bb488696851b8a4434b4c860714fe154420297190d1e29dc9b58a7aaf2b24c453156999b8a109c24985510b1a0254018808d08fe443437697ab2d323dd4b9d5699801e3de484b4dc5a21a1bb40db84330e461ca43888dc52d0955463888723211236ec3a594fb0ea2157cb7d803b2d31460e5018f829b8b06dc88684330e221ca43918493086a460c1de8cd90dda371440395510bf937161de8dc4a7db2b1c56d8acf15aa2a8c34893ec9b8b00bc01696492f5a3712886c1b70d861bb488697952fa15f8e6c18afcafc35b0cb6390ad14b628a45328a672fb7110c77281f10f1e1baabe8c71f169d5f261a28304af8b3624513579b86964eda6ddd0891f3a36ea886c1b70e3a1c1438b86c30dda3384bf04dc58ed21f84193855f2eed1bb60db82d52f3637143828711224e10c4219802d09ca) (ReplayFast.packedGroup 6 0x612630e8a82adc35b8459c4f0f9e1e5aa2c06c66d298d5a361c785ef255117ae0db85eb0d3e1b5c957973d300a4484bc98b1f186a0ecc01884b92d195e4e34f82872e965e4c61a58058d3e1c6c3ee974993221d32b9ed73d108558d60eb8b1f2b514e0617a9380a55f31ac0ed8b1ea2431574c2345eb8d3e17ac89092af2c6a5a3cb7a5635a55e1da426085f50bda12e4c02980ca2431a7c2f591210aba157cba484bf0bf6566412f97e70e9a5a3c3e15121836e17ac890869f308e58d4ba49849097212fc12f81d10e9a568401887c32d1e4bf2b1ac2f5023a5a4459c86052e965a3c25c84bf006258d401f5849836e003cc23c4c108061d2cc22c5130ed160fe9a5825f036212fc3a682b70f8560de6508852b06b54dc2c8583188a2100abe5d66d0b1d12d62ae85ff0bfa045425a8030ad23047459c91d9071e1814a9b814f09b619025eac1b70dad17ae0db871b0bd61a7cc1a869f2eae48e401f811b2d225f9c5ea569187865a425eac6d705ab264416a81dc8bd72f5434f871b036e5f2c17686d703b660c44d083ad268e58e425c87df09d617ac40657cb8d3e48e4bab89eb16221d442fc803f02f63d66bf397f707292f5634f87190e3606dc7ac983517a958d60bb97ca97ab1a7cbab9239007e1b5c08d869f036626445888751306e12e40ee8031307e0bccbf3963b2b4658d40b6965f17a960fe4c8983703ba00c4179814f072560de14381d12fee0e4a7acc69f036e3d64c1ac6d703a660ce1769684b0631a7c91c9757007d5f2e0a68068af5b14ec6f94f598d3e48e4bab871b036e1a7c40886d713221d343a8878d176e0f0c01f8f590236202c1ca4f598972264401f811b0bfe3d6497e8640a4731ea491c5783879e22c2bb7c5bb016e1762baed3650b755d5e25f87a70e9551563039537106a1a1c1319454ae7f0e8c41a571d8b12164404985d6a9171e6c4585373a3b254da886c8b1120a0b127acccf707220a1ca9b4f0f8976003a63ec02f29152f565658a9f14762a3c5298a21068a0b6c0f88bfe85ab0a1c1c841b782d22f5416a8ec702d206dc3888f5909ca438c3828bd50862468cac9862d0e16181c575878d307e5984b339783162f28045fa86ed90621b0e3ab8a76836f05a45ea82d51d8e06da127c55d007e046c30241b782d23d64127862d09ca1bb421b87150e1a1b0c0db83f30c6615745ea83f50c0a521c005811f17be5cfa376cf59049e18b40b486c3036e0fcc319855d17aa0fd430294870016047c5ef8607080a1c0c384971c8d873d64127862d163e139436183bd22191b0e7ac824f163e0ec40b487032e85093e0b48bd51eb21394303824f23461b0c0db800b0aba0fd43028143290e047c5ef8aeb2ede1e34a3d841d2f06280c5038c25131e20445478ad11e7a361a361cf5905aa1b0ca9b8b1707ea17cc8ec88090dd92c5e36181691eb254dc35296dc8d8731f4127cf5905aa1b0cc1a824e8ddb095cc19424f82d21c1c376416997aa0b547878169162e4dca0b4c169049e3d6427284370926468c303840526e63cb4bb98a7cae0f2a6c9d48aa8a6e705a412783bd1eb2139421a855d17aa3c3c302863300164dccbab811f00761da40b4824f077a3d6427284351e1e2c7c9b98b1104fa5c1ababc169049e0ef47ac84e51e1e2c7c886d3732db93c3e0b4824f18fb3d6427284350aba2f54a3d424f97aa0b541278c7d162e3c3a68cc1430c09093e127910d083e0fcc1fa83e302d22f547ac860705aa10147879507308621ac3c697572ee62b2c54f8a8f155a346422185270a7635d487397418c9a2d2a787c24f221a002c7ac8c7d0c660fd42ae8bd50c0a047c01d86c30ed205a47ac8c7d049e44343668b1f1e1e2c4413e8844acbf0084be554b9a3e65eb263ec24f221a0fd42ae816917aa3d642729740849f31f412786cd0d863d6416a94b9163e0ec4bae87212cbe5b72baed4b91eb22c7c36181692da65b72babcad1153a59d465b57458a4e2a0aa5ccc7d02d22f547ac84e505aa190408a814f25fa0e3c435880b29711bb65ea8f5909ca5b4c3764c7d8d9a1b0c0b48bd51eb2139463e871d1b565b4c2ae860502865b74018519bacc249e263ec24f1eb25d145ea8f5909ca0b5463e8031022a053c1c7880b05e60bd430290ab8982003a63ecf5902d21394a45424f8d9a05a45ea8f5909ca1c64b69842f0aba0fcc3028143023600c463e83b121f21fbc3ee824f2b4d31f60b48f5909ca1c64b698bd50ddb10bc2ae9740891f07c4517416997aa3d64272860705aa10142a885810c5e161ca9b862d23365d7443392a910d620743c698372346564c24786ed00160fd420e86050e5e521c08f816901de2c4400f827d04f209ec194823b03ce42ac5578a91159a2b146fe8c7d2e3542ae53b8a79279e42ac4d2448f97aa3d64272983723465d7416a95370aa26114247841d3062046c99e9756b08b449c9b48e450c0961060ea8324aebb2f547ac975d0c5e1544c2081b700160fd41fc8605023e00ec3b458419eb20b54a9b984104ae2c42baed19b0e2e1c8c5ea8f5909ca468cac9975d15d61e34bc18a031afa29cc5378a791bfa29dac21c7a515d5466e8cd8f5917aa0b54c21862d2b9d610e16a919b17aa4aa2c17c1fb2f655e4ebc996dca3373d642c0855117aa13948cd982f234616ca127c24f2d4560be8cd8f592a6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x559c9e14bd7a15a298a0dfc76d036e5d0c23687c5037e28bc40889df13ba279c4cd8bb3131e1a444288c670f3614a4303861b0c3e437c4ae90ad04c628a45eb8030837f1db40db81beb0ff13c437241bf837e29c2c3ec5f3072506feba1846d102227745d988510f3620444ef89e7133630bc4c781beae871db425c852f0c6213aa0dfcc670d221db43e285290c0e186c30f90df12ba260c0df8277173e15ac7de830b148514a6343868502b622c44ad8529082a133c35c5641897214bc2755175804e3c44b2050dfa3e62122002c0230bd61cc423687c5000a2a64562964f1022277c4ee89e7184a38d45fa8bb3131e49dc41a885118ce1a1413b879b099e2572002c0230bd61cc423687c5000a28bc51e881113be27944ee89e7184a38d45fa926f13522ecc4c7927727d2319c3b1895c800b008c2f5873108da1f140028aa11022277c4f289dd13ce30944cd926f13522ecc4c78e35228a07bc633895c9103319c81b88548d0345dc81b462794aa5d9c6d1953d173e10344404005869a008c2f5873108da0012138c059064d07ae81b862722e90016348881313ba32444ef8c2d0f322ecc42a974313ce263c5fa8c2514fe49bc00290f6819f4d1c1768027871e0e3408a9878804717ac398987714f228ac1a6881314e227944d481ef0d22277c4cd89e711a222545df846d03d6008c0138983037e09c45cf821b081a194c32a92d51162150444e801700de15bc3408979009a033a14ad0df10a60a5414f8214b0db194c32a8af311622c4c4ad86230a5220d4099868c83d711b40f549b18d5626c20f5c9e5135207bc34889df177e193c329865503d661b445a41ef83de1e6c9e756f395421054b79987b89aa1ae2c3cc25700614a9e588800ea4df2fd44cd876124de520a002c69113be266c8a8914513ca26a45fa81c1274e1af458988a5115210344a28005214a4a9c44358778bd629dac3ac76d30e6095c1d88b112702003c35682f31d865d5c91c839302e600fac39cb1f2b4161c625c84eab0df134c41853a7874a4e9ac36c94700094df6310937c92bb00a4589895d15e614a4c35c15b0d1536662028d9902d1601613d940cae87420c1999540a1ef49dc30e8e35227e550c41a41eb8caa43da002c00503d611243745151882a1d8435c488186a61d9c4d789b5115a01f48a88881060d58d693385cb0d3517ae2f58a80a4ab023493346c1b0d65d0a2f5d8530d821dcc34f86d7300a58d4c2986c10ee61a7c36b98050bd64952ba1c1db163e30d292ad74324aa61ae14387730d3e074c8f984b929f561a658f8848b0b30d0c7e38fa08bd71b043b985eab00b1b04c29877d0bd6601434f86d703b6074c58f94fb186a12e48f958058d82614c3be869f0dae601442190f9050e2c7a360c6c11501450e458917a981b189c31288a493db1a7c2609847271e2606302814324011b063608a7c924f172c57146c193021b044f6985330d211b43908c0d124e2042862c6cb0eea4d0a7e3c08f0651249e4ee8bb31f8e27745d990c52f721404427878d13ba2c1c5d989df124a2fd41719149124e1d5490087771062049cc1a91430f1e1e5c51b8a9b069a18949388b14a28728e4b998ac8924f0b8c4ee8b0713be2494612869f22421b5c3a6874b124e076c0e9824709720e5c1bb9599001e00c407b82f1011201a48a183229b2b1a5c3724c0d94ca299c51498590f1e3034409880113ca27744d48bb3160e3652571c55115c561a64c086c113da614c39981d90d3e430436b8755240260d4c34881113ba2ecc8238afcb0d329ac4488a5cb0cf16ec24385b49b2b2994514878f181a07c4793927110a21a5c19e86eb0b3613f46ca53b5985e2fd4a1193b517012f6e3038e4c930327b43608bdb293e1a7c40883c913ba2ecc42990fb1302277c5fa8c25073a508c3aa8926b0cb0b0c3e8433788860cdc7554bdb8d8229624f6c6c130a61a7c3b589ed30ca2b6c536871b0ed61a7cc298a5705ba0e7436b8ad9147e295c1a981b317b5619636b81db30c927b6c2989ed0ed61a7c36b81db0d8261960e994fb09824532c31ce05001d60d62a880953069618608985fea29b003c712c55f1c0927b6360876b0e3627b456b8a5314d20b741ce869f0792249c51d83452299249e4938a0306de214c1238e2493db1b043b5871b30a627b2c2fc39d05ba0dbac2ec3c9260147fe34c91fe9fbf07bc7ef49ed9f7e27745d989ed30ba29924f6c69f13da2bf2c2ed49f1f7a3efc4ef8c2f13ba2c1c4f289a90d3e28a452081f122760cf41e7985d13db1e344f6585d985a1b9c89986eb239a1a5c441804316860c1ac2cc34d1451614e364816899e70e7467946c18bd61b2c3ba92010d82045417693472e4e2ede1c9874130b11b062f592010eee614c3608bb70e4229f43aa8fbf13ba2eccc2e8a81022a35cc32195a10c02202c2ab87390e8223dc1e19696b0bb3efc4ef8bf50c0e616e4188a7e976f2edc53e5859a6e2180c405855d0726615e12f800eb0ab5684300880b2a271d041c94bb795021d5456f9857102627745d9811530b21ce43a08d730c86568c40995a11016155c47b83c3176e6154a89878f2fd9616630086431ae5615e3038a8130ab204c4ef8bf510622b345488ad30f1e149c8eb58538ed617aac28c08f06c9613ea9b8cf6b09b6124548584b8886341c374853b091d) (ReplayFast.packedGroup 6 0x57d2a40c1f7279d05862098691306218749b787632902522c4fa89ef133a391c6be892302c152062098691140628044ce8e471afa24940b0cb790ada489c29f819103264f3c42785012b12058488553e788261a443298655306218749b793e70ec627d44ce8e4729014f9e34889c3274e2294458879b3126269450093e6b127104c4cd8bbf290162062ba856d00fa34a2c3bc2db17c15e663b89892a917194c32a91770d022294a458852a9bb095cc4a5157b1021812857c5510b11332e3b1915698eb332ca6e4baf8c86001439385eb175e1d543b88f1518ea5e645628891153131d65d78f150ee21d5463a86430bd60014393820b215e5e662a89537309e17f409f912724cd42be093881113be266c5fa90af29ba5dee418942328a542be40889df13ba2ecc4f289a917ea5e64c53883310620e7c32986550c3a1884b8c8a9a975f61dc5d781b718ea190c002872704161f14bbd90af159a2a445508a6b0d2231c440889df13ba266ca6e82752f320be416e81bb1366230485284d5135e1d9abcccaa115222b343488c711022277c4cd94dd04ea27944d48925177e104c53587c50bb6194c32a910b1fba5e6484a510b90061504913819103264f3c427879b06ee0dbc455812d22155dee2a8959faa6e613c2fe84b915ba499a857c81118ea2ebcae9864313be27944ee8bf513522eccbbd90af0c0e514cacf89dd176627944d489df17ea003cb6081530ca645dc30e86211536291c9f488b13153270c45250af906a20c413b90aeaef72ebc63a8643000a5decc54959f8abe17fc2fe81132b3d62a6321964313be2fd439395d3106a0e5c00798a92d82043c2ff85572ee55b0635697572d8162aebcc88acb14f277c5fa8a5b14ba514c532936f314e20d2bbdc00518ea2ebc4ef8bf52ba6190c30398ab106a0bc41cb977b097200c4c56c14d315a5c9abbdc2f10abe181402c977ab15b08cc19154078366501aae9c00d0d56574ac55c9df17ea181c41a8005072e003c0e582ef2e4e62a617781cb1899629e3b089df177e296c52e84130aea04dcaa15773aee629bcc4bc41314e15b9600796c1807e1ea44f14baf8bd629dc5d78a7e9aab1aac26084031aaa3e4a5d7c64318ea5b040db80050e4e2ebc67b96e5312e01649335897a71e0b3c00783bb31355b962a885fd059e00bc0df81d52e3a1e343a392672c062044146831b003e279411d89a9312d2ebe63a96c104c600143038baf1022277c4f289dd17ea26a45d990af906a20c43b086530caa42bc6e483a12e32293a857ca41215e29925d7c60703aa20444ef8bf51ace36a43038551059e00ac0db8727314e1aac26084032eae3e4c21c84690f1a580c53c8baf2d0d5b0663a864314fe20444ee8bb313be2fd463e938f000a0b3c01785eb0e4e5b942af85ff0bfa046425f95492d815b96c539453001e5b9484b58a79ace626c00758a5a14a26bac4dc1c904aa0a32c4bc1e7279e29e24d9cacd15222a8452a8691082631c44088cb70376277c4f285410a7e221c8528bbf1df625444d9889d0aea1d9c03d9896afb31aac260899284e30bc41384c758c8617ac002872718ea1d543b88f152b46045440889df13362fd4b4897b3a9ba2b12b48c755106220cc303839730a953765668a9129ba2a8263ac5eb18ea29daa69c4b9269531d6002872718ea29e432195a33126095ca6986ad05e6425cc4d97b2a9a7190cad19893059e095c01785513142003c08e82f52d224e043028287097e21dc29895e1297e021c10497d8a15f3c34b8c4c75800a1c9c321881113be266c5df8bf513ca26a485789dd1766628463a95a129a6097cacb54d39016201c3a687510f1a17ec42983c3072931d632198a129a6097c12e9597314a190425c8c74b14b053408a8605097e003ca5fc2f52d2252fc01f54d38c866284c5294d30c81629608a814f072653869c094e0b147531425c8750b1431aac26097572472093ac4fc031268e053419454efa9de00c2c4ec1150c095b0629896c0a9a712e43a787510f4e1ea4af988070c09531617694d3006142be63e9893271e2ce4a628a8b15362b348d48a4f082615b441a8575060242baa62c257001e1ab417990972f661e34a62589b8f1a079c56f8b9ab133201c2f896dcb12f00542678478b12b0a349c081c9001d624e1d582cf04ae62460ea828c976f0bb49a38bb6b11f0b6c47155e99f52003c35595e8b11b155c08e82f52d2230241ca988b8cd6622612e803e9f531ab41798fa8b10f056c344588585ea5a42c41c799088e1b92002c00514f92bbe8a2876315dd62069a59752b0631d848a88aef95de49daad1d5372b455e167bf8a62a01b1aac2609830800b17ac53b85eb0e620014c36900d0c5a1db40db884921be499c0a5803107622d3ab41ca4121ca28a2b3ed5370aa260d404a967ca01b29e42f587c50e620014c369683145611b4c408fbf2f0a277c4ee89e70f321e6c4cd8bf51766263c5218a7f1e1a40344e1895cb10320444ef89dd13362fd45d98c6710aa0f0c53f80cf24de45143408a58b0fb181ca9b883504ae0e5c63b5683ad0629e2c36c76f097214bc213862b09d55a0e515881113ca26a40f789df1336279c4c78bf50bd61cc423687c514fe4514937986c837f33dc9c7925524ce369cb414023aa6e095cc3e874e800b29e401185eb0e6200140df8a76a787)) (q (ReplayFast.packedGroup 6 0x1f7c00786ab2c7131d658f85ed0bde26ca3b3c727195e1d9c40889dd17661db40db885110aa1e341e18c7522ea12e427587ef108531d6404874d06fe2122425d56710951d9e3b68b1f0c5a17b42f7881113ba2ecc4d9876714f126ce1d882572dba20241c94881915605a400287270bd626cc4408abf15122a6440889dd17663244c0d8aa70aae61d4bc248818e4e26cc4408c74998f0bfc4b14c75902227745d988510f1a21541e18c75195f461c4084c75a71e2ce44bdcfa9001d220653c881113ba2ecc4408767963e098c303882d0f8a21546338a6f14b2451c53888c512f61d9a455c8ab14f92ebe007805f0b750c063488853140628044ce8e471afa249435e85750ada4f3c02488030a7e442c0c88889060201f446d8cae915717ac0b4800514ee190c45589b38eda06dc2a8862d19ee17f4424938f1086499c25c87dd15ba369c1d896a491571c9c3b681b7175e598c348881113be1db439389b31156201c29c8843109225e43ee8f730e9a12e413e90df00620ecc3278bb794be0b7452449b58c9e2a12455c8110d2227745d989e51352190c3b6882d0f8a17f44558a6f0972214c37293cf1bfa437c538829f149231c48e681c3118a25ec4da49b38e4e26ca440cb1f0eda62644404baf8c861db42ab8baf0c5a33dc2fe858924ce12e42e090df0d352ebe53c8691102227944d489df133627745d98a6f1156214c37293cf02ce0a7c53884fd082631c4684819104ea2bcc66990b5196d22ae4088a6f0d22277c4cd882d0f8a14043cd865514e231c468482751156223c57990b5119226dc3b349b5a16a1d9a4d9c81114de1a444f289a913ba2ecc30389b310a61b949e78167053e13f4538841318e232dc0c89274936714043cd8655163e098c303882d0f8a22ac4478af3119226dc53887678d2220444f289df1336279c4c78951177e104c6388d09196e15d43b3854119a6009429093d1037611e4065807e91031db4c50987307620b3ca6e46818886181ca9b82631efe280c5008a0712e235f45fa898f2302168c41a86870f36055c98b416982d229f20f5cfa90aa257a400787711e2a1304a9b91e882d317ac53b8cc702d22ebc7c14169998e22040f58baf02d22b34348881113be27944cd89a91b321a042a8885110aa1e341e18fa9001e047417a9885311a47641c78f772a6e5b840bc94c907811a062a884c11aaa0454317860282d3220434081eb0aa22ebc2f580050e4e214442a878d078620444ef89e513ce30945fa89a9131e26d40b48bb714f221443c6885507862fd44da8fa905461a4463389b3138645cc45881631d2a29ca4d9c3c30aa226cc524811d05ea4dc474a91d909720284a648030976f21443c6885507862fd44da8fa9311a003c35584c1271e4a3cc1249b5aa6e1dc4c3e49b38aa2003ca2a84c123d23552440c1eb000a0bb4bcc88812a6e1dbc25c934b26e23dc4007495d88863e8a0b4c169224e47a478a4881af322202340cbaf000a1c9c548895d0e4e296c5458cc5131627d45018ccb18ce21548bb86810c4244fa4aec0050e4e2a4454581eb175e1f144d98a451022277c4ee8bf524de2ecc4e18f0d18ce21443cd8811112625724d9c5510e4e0bb4bcc953711021dbc25c81b726964dc4b8e800f0d563ad2440d537019e53140188389306a2edc0b441eb94fa2ebc2f580050e4e082c3e290a321ee26d40f5837386e6298a0f5d0f70d2207ac5488aa118ea29ac52a8c7104ea0b7440881bb1366277c26a8979314a1d9a0f5c691110238c40f58a5d148e204416e839d13be27745fa8c2f124a49bc5d98dc9199621548a3903711f604e40978309037644ba0f5c6911c62104c638881113be27744cd8bbf17ea49bc5d98d0910aa1d8c98381eb1481220652d8a83148a20444ef89dd17ea49bc5d98ccb274e220287bca8b157e2a6c5668a4f1022277c4f289dd13362efc5fa89511766270c9d3885110aa0a8c87b88a513721e7427f84f529ad43de98c87ff274926d639389b515122b1454c881113be27745fa8bb31922214442a878d07863ea4c0d8aa7311a003c35584c113263e4c3a58753022a0974c129690936b1c9c10587c50d2243dc5488aa118ea29542098c71038606ec4d984d50ece26bc4da90a5315543de34887270f8a20444ef89e513ba279c612899b13522ecc4c793e918ce57d45388bb324de2fd45df899b0d22104c6388d0904ea4c1c87b55f5abea2a0a983d3a70376229485288c105fe15c2851cbaf0bd6001439387c5260e5c1c5668ac515222a8463a8a6b0d2238c4638881104ea27744f38bb3131e21548a3897b21461d9ab83d307175e17ac00287272e0e62545458a9b14ca20444ef89dd13ce2fd45d9898f1996214442a82a3079a46a4c53d31710695c1e17c872715122a6440889df13ba279c6128bf51766263c85190f6a60f17ac00287272e0e2a44550881113ce263c4ee8bb3158a31d4566869118e209d45d787c51c6221443cd90a30ece26bc4da88b1115a056c9835707800a5e645d785eb0e4e629cc4a8a8b1536104c40889dd1766214442a878d07863ea4067802d2c721aac00791a9311a5c1ac53c2f9153220444ef89dd13ce30945fa8bb3131e21541e180cf098a43dac4acbaf14e20be440889df13ba279c6128bf524de2ecc4c790f6abeb61342944baf975e29f2ac4c3c30eaa) (ReplayFast.packedGroup 6 0x5dcc553535785da4d5c0a798aca6af31f43d28dc50c82201c35684b90e9e097486483d72086457ec06803e845f31f41ab822f2ba6457c0a6814f02920ca40e5823501ea03ac2e89203816a003a8afcc7d2ba637141df88090d5a493cb58422f85da08bc0a6814f2d6108be176835718fa1e946e28641100e1ab435584b909c21d3c117924f284d08be11782350ff2410c9548ebb0cde480c2e89356a1f731f400287a50e4e43ec8af93e3029a053c9b0874d281a55361b28328a7c731f4002864127c6515625c94f8a2bf1c9c63e8005034e457c9f1802d06ca627a9f1c7ef0e4e007463e81b7000a1e946e28641100e1ab435584b90e9e410c9548ebb1f0a4a8e2ea849ea1f71c9c00290fb254522f652c88bd14554a8e63e95d30f4a4a8c0a6814f1eca4d843a6940d2e560c9a9b0c8090d5a077cb9352a398fa574c6e283bf10121ab40ef8327249f021400750fb800a1c9c63e81a721f6457e176972718fa1e94320852f1cea600a87dc72718fa069c17680050f4a5c9c6e28641100e1ab425c874f04ba410c864d2ad2a524aa2821c85f2a9a1812819c669001e02d4c335007812230e244fc6911022277c4cd889e9fcb26a44e48793279e0a4c3e64e1f8eb2387c4524e9d9a2a229270fd2d1060e429435b85709a0b387c8414cef8f261f1c8648af29957095cb4992a6800b00145404aed80ea2c2a468c7593101227e05382e1254517aebbb9266800b17ac0028a7689333f942244005800a29f2053c691014d0f96580863301a72c7442340a796ee2c2c35c40558a76410a002d70700aa293c24c8a1d06aa204c4ee8b071766277c6178bbf000a2b242f5872b28aa034c655875527c6227c54d8551014e214432196630bfe16f41f240a7a8aa015400280d30bd61cac2369707093232ac5278a1d06aa204c4ef8bbf185e27745d98b0715921d549f1889f15361544580812719221e5c46887ff0d26029c55485bd0b1a052cc4c40a7a67e029c5c548d1949e28741aa93e31026279c4c789df1336351c6cc86b90386427c93396630d3633dc903867d02a63e9c8198b14913f1dec5808355159201ec968889f14ca2c7408a98550c860b6c9b0926b249e363413990ec87cb1a6c2c640558bd60014396872b08da5154b8380d30eaa082c2ed8b01024e234457688110f1e277c4f2899b139226a45bb94830f9a1f2c8658c5918a606ec0e182930a3e00a445483e51f4e25044a488870caa105c224807500a92bb600285eb0e561cb410594552e0e126406987551602049c46886911956287c6f089df13ca27746a4899b13522ecc64881bb1b32520c576855124ce427c34d814b2cc22aac67b92070c063f5cc41867d0e8248b453390072d2e151c8af4aed95da2c74c4c48d18d22294487d88111a92277c4f2899b139226a43e690bb18a609b49f597ba81a717ac002872d04161cac2369455093233bcb838a4f143a0d5440989df177e30bc4f388d101a656a244fc35505ba3c148c98d152492493c6c682731d39034e50e83550c0e18b458f8a9b04c601ec68292d10aea334c8528415113e229400c818301a52bb65288a1f153a299c6f0835500f60b744ef8aed06e644ac5df853f0a8206ec0e1839b110e2c2c454861b0ae933be002945519de56a2c57ca4106aa283ab49c257270133be002970728aa18b443d989514f61e3c24c88452d0e527c1cb89dd19de5a4ac52d5911735625631895671089215e15781a9041104265a58c5280ab105416d86910a76410c4cd8b7703862c2c44680ad00aa236c874810912e2057c5018856a087401c8215409888a2d2a75cc551195b172c2c44499893229f25d6c63110851266a2a98a5315e2eb43aa8b1d093229e261cc551281112662f580050e561cb4c4a88110f1e006c4f28cad139226a424c87cd18a630e475c4bad800a21ec5d6884328a93cfe1438283047530e63c7801b0686204c4ef89e513ba266c4d48bb318722bf42e28f3eb15f001453d58ab8972559ac52cbad28aa0014c4cc87b108d62560d9987d94f261963488d48995b1e3c4ef89e5133627244d487cb0a3230e6348878f1b3230e25d6d4550bd60014395872d163e619465683b105062eb41a1881313ba2ecc8239874975b006c11d8a7b14f2079c5d68c52995b0014a2a887b195961d657e8a5885931dec49a82c92a1e1d4428787c2b0cb0014a2a887b163e18cc1438f129e47045479194c4a0ef075483b57dda71e00b486f83b706420c9c1148089027e003c30086ad0e8206c2bc2c8492d62023c5805707a8aa001443d94f3a9e64c7ab48c9932b455156a2a8a80abeb545ca9b55e9a4ee2a8aa6ec0371f4e2424c3254d785fe1af268bc3491a2d532612f81b0a8ab00142f593c394ee29e4bbf8a7ea60f2ecc6b951cd828a051c1914ebd9d7a4c428c3ca9d12622a828c0caab12622aba8a3c2dd073a2e0418281bb04ce012489797dd30bd442e3fc91390e9d43de2e5935485d7229485282eb10fd42c63b794d2834f077c0d381a3314500160028a80a1473c54b60503784ba4e026aac2f3072534ae15387f89a130ac41c74caf85ba2302455c06b1a952206490833e8fbf18b49dd47679e2a1ea47da4373933630bc858897882d30b740dd98931a5625e2002ca7d115605a400285eb11021d9c1b9876d036e31d49e1802d005e12e4c3893712696))) (q (q (ReplayFast.packedGroup 6 0x29fa425c02317f21cc40db80051a3621bcba18b1f1095346e0118bf9000a1e946ed9357022a457c68d866d1e1e00148af8d1b0cde19b43d2885f31124d863a688090729457eb6083d72fcd376e00287a51e8a376c87dd80d1e1f2d544324ddb800a1e946ed802d0972534c6e2874f100e2024821968c9bb7001401881151bb64aa468d83d72d81376e42f85ed004e20247b94d1b800a4aa45aa84bf2b3218125fcc0050f4a1fa45fc886f301a218c432866f1a3617b46a14d1badc600fa5fcc0050fd21e9484b81e107762fe4c06886310ca19bcba6803e97f3001463e87e907761e9484b81e12b4e0944a9589b1a71e5bc495447e9800a15ae3d282570e9a1d3c25f8b5502cb38b49544023800a1e940b2855100461f9c78a87710ede18bc2ea967d1e461b1489384310ea6003468d402382ca06dc01188110ad6175601598348ad71c9c0db8551000a15ac01784b90c564d5c2f5456b8aa21e9401897990ad65c7433481be8ad70b3c0ea97990f4a425c4ee8b070aa243ec303856b072e09f45888b1b0e9e003c40485ed0be602340348ddb284e02841e1959117f234f4535456b83aa425c1468251041215ac19382f121563e3a2b5c093011a007c007823b07c30c447b8402382ca1cc4c3680232cfa00c2011c00502ca1cc40db986d0f4a008c2ea83e110c660342b545d5b0da15443d2859115fe49540df97770cde1304b7243e1800a1e9484b81b707c24ab4954856b8cde5ed21f0c731124e001442f911f001e0d944ec4023a12e0bb406793472d26008c1ea83d71e1e00fa0b2c00521f61e940b287e7195620444ee8c9113be2fd44cd876f0ee23c543f4875507c21c9c2e8856b136229bcbd98833072e175400682ef03961ab42338f2f10ca218c3378c412fd117568af8cab14e6219443194f50c8619bc9b080a10baa062c0a885f902261d4c9f1c6ab001d17561ab85d501e14d8674a90831535457e044915f232f1574007515f811242acbbb49b18ee23c543f387a527c62194431980d0cde17b43a9957d29e9175611a83288ad70bb408a80cf251610d61eb915e87c3001487d87a502ca1f9c655881113be2fd43b787711e2a1fa43aa873107c215ac4d8800d086a29fc4198397232e00742ea849f1f0a218a8cbc2ef011e0c9c35682ef281a1d4c43185f5101926c6655881103be26c400e85d5232e157426097770c060504aa65197886a003c24f855f15fe11aa4d8c9b10d5613043a98d1ba9ea21922b5d0fb0c0e05340a7856b1ec932ae33488629363023c4ee8c91001e157c178811300d217fc05080b50c86346a2b5c3431026277c5fa985a87c31dbc3b88f1505da0eb4a62940d268661441934271a8aa00c2117c55d13610596117800521f61e946558165005a00acae982712eae0f8439384651022277464891970bb23cb481982ef03965b043378da70bfe14e4538881113be29cc5df91a900d60c9c1cb970f0ad6228a8d4cd4b0ae26134209964f158940ce00780892065465e01595d3011e40cc17797d0a0672c24007959905e217fc03486430cd2028453990830b46465c54d43e1800a1e94138874d1956059401595d3281a40cc1f0800905de0d9474043e1801e0bc41f0503382ca00ac00287a504e21d34a068cab2ba608bc047903305de5b04337954b255243b61e19360a067023c5849599001e17fc17886430cd201a4050881113ba324468dca73210629c2138ccab02ca00acae9822f000a1e9440388090d5a2bfc1388727001e022408985ff0c0601a433786690e9200fc166910b10be0aec11195a9017d09c6138800f07c302248f142718056077c3988005011e40cc4eb8327001e0d0c0a088110bfe01a44ef89e513ba190c05089a9160e324453990830b3e2a6454d8a2f100627fa0b2ccab045e06dc0028165006212e4c3887ef29f1059600290fb04e220444ee8c91160e277c5fa8cab045e1e9484b95150d1e201c35596f915fe1c9c0ea82cf270e176479681652552190c337803f04a20aec14681e72b225b141cb83e1106a5cc430e82e31a3505961319109007e0a3cba6839714e22044ac889dd192227944d489df177e5c3c8d4984d2e62110cbd68c8b3036187437481650a02288c0fa90ecaa2b1e9484b9514adf31cc400e80050f4a32ac0db86ab2df20f0c7d09360adf3001495488651d763e143f792a2a21319bcb774271995608bc00290fb221209c46e28031077e201c40484b92eee5ac2138c7a5212e0754ad497570e9a1d2cbd0827d04e156a61ab86ab249e5852884ca71000a1e940db822f0e625904018909719564424a8ad7570e9a1d2cbd0827d04f609c6260800f0abe09c401f866f0bfd442600290fb0e6220444f3898f13ba32444ef8bbf05f2201c40486ab2066003c04289d7068629cc9b08a7f0786187495491090c8654548415361917a29e2655c22f000a1e941768cab005a00ac08a80cf298a4a2c1eb96f904be5b848554cab845e00149ab979919554d5e0db87a5006212e4c3896f90fde2192655c22f036e00143d287312c8200c49a39097195508be002822f21f721bca79422f94e231f400290fb0e6208bc9ab95d326c2053cad482ef315956a60a7800f05e262b29f1c14f101262b29b0cc7d2ba620444ef8bbf0c0e1e946e28641100e202435684b929ee4aa475d85ef001e3e24034806b1a96) (ReplayFast.packedGroup 6 0x2b34562869108da277c4f289dd133627244d48b071b3242ec9e786e508723cb45578447088a2d2c0fb8071078e37d468b834f14aa249c5114071958a01c4458875b1276105ca414f2d8b7a3cb2b78c62710c60012b72c0232dca59be40896432cdd5b9600280230c4e219c43182b90f7600fc0b98cf70c0e5b36b378810a813111ca0456c58572155c1388b6d2a1200fab3fcb1b04fa0efab37c9df17ea60f2a6ec07327ef1d6c6a4826d0f9948ce03d9232a6e7155c2ff817130cd2cae09b856e91cb0bbcb3f48af95922afcbb593f6838b59d480440fb89722caa038caaf102227944d48ac50d221b942228447139242ec9e789dd05c624cc0fb8b4b15ee5374458854701f6239449d88af082e01c40e2966ea67b34547d34dc594d62a849b98aae8c4f008c43e416595422abc6868a54804729f401180050c4e37140b2933c9b8b1df46e2533d8046189c002869f0f4a1dac99e98a10e9a27ac12f803f2d1b0f5c00794bb8abe6212819cb3f007d3716437973c93d71a7cbab4627800a008c38c89eb0ad71a7c3d2876b0ad6189ca5d49eb800a5a3401187190e36614c3f387dd0cd219bc336869f0e9a1d2c4f184c10bea17b4b62881113ba00fc64882511b8a40cc4f556c5ae3a27aab46c0052d1a4aa2b48c1db2a6e5c72b46c02330a65a0c0025301a6020d3451856838f4a1dacad3567d8c0e5c22b20c61d148d56a667b926702e65a92ad3c69f2d1e55363a692e70dad1e1658f878526450596a9581650fce39d20b2c25d0f660f5491c81650e9d07aea9587b307aa07acb5c82f526ad4dd69ba89f49a3312fca068d1915fd552e25f9690aa2b0ac4a9c85ed2775392e4378e4aa9f31ecc432536785c60e749b354558a8e194457b540d9e2a5d5a011c02314f94dce29d82e311810bae348861d106a27d44ce915113de248c723841316f24dbc2b685750ec6200c29f837106de04ac0c982eaa6c30b8c4bc85450a8e2d2c57b86511d294d5e2f79372866b1ba419a88c0a3532a0c5428a450a7632ba8afca6514be296cb398d06a28f2a6c54a8dfd150521a601d803d0f620f6443450fb8aae19a4655980d25521ecc138803ea1db151c44142718cd205dc0b9860530ce5d72011c00504e21f9c0118e750f4a54ac4314edf87aa25ea011c2710eda1d540118ede9f3b3e74864c7ef14fd3e765318a650d225a0a76fc81114fe1fc64ef8bf514b21fbeb8a88328fd35b34398c551086b17fcb52859084e310d43f787df0fd2001401184350fde1fc4c16866f0cda15ac3d281b70e621c9c01f96c103c20eec47d8551001e3b7c87682709dbf0eec3d2974d10c91cc639885310ff2376e166803e8fe3001472587ef886a06dc01180050f4a21bc3f787e907763b7c3988ddb0cda19bc42f96c1305a23ecc38803f001e1fc4018808b24cd1fc63f890c904a25fba6edc7e90fde10d42a881b7000a1e946ed938f0bfe61c47ce4ddb8c0e1fa401180051022277c4378dda9dbf001443780230fd20eec21a81b70e4e3b7c336866f2d820784c1688fb007e61b42a8800f219200c4876c1130116162c0a885cb0315432612895a69dbf10d4c3687e90aa206dc00287a51dbe4e3c2ff8f9d9b4e5a949334edf800a21bc01187e90e4e51523f4c4350aa200143f495372b425ae447d8aff0cde5b92313ce4b0cda14c22b5c02d005e09c221ac0050f4a15ac21a86270e4e392c336866f007e0b343fc910b0a62094401682709c971e94431456b886a189c3938023000a21bc40889df13ba2fd46488a6f0ad64aa4321866914e626c471ed6432e1126c6566981b154123ee35584c11f3915ae01186270e4e001440889df185e2efc21a886f07761fbc0db87a510be15acc38938f11f65b0435690970076369c0b681771b8a11942ff815115be527c5d2853900d629cc8d48aa1148e2974b8a830491f7001442f80230c4e1c9c21a886f0fe215ac9c787ef036e61c41e1881113ba2c1c1dd91091362003c01e9599056211942ff8adf293e3b7c0899487006206245d2828d14e6174411a80ed11f52fe65c08a4291f72cd4508456b878620444ee8b070f4a31f4725911f001e53dca7a855f097217cc3a680311012053403480a115be527c19d4435800a1e942b5886f086a21a463a8d42886b21bc21a456b804600143d2856b21f510d61ea84348ad71e942b588fb1c7a4d5c08a8bf926c138f63d28f4518ee2fe612e90c891f70f541eb885f2d82628447d96e1001d23ee7a2800f0abe0bd4406884b900e047471e93808c4f008c0028bf90c4e2c7c6a146278046212c7de80050f4a189c87688648c4f00140118731109650347df89df17ea2fe40db96410062574c49287a50f8a1fc4313800f2d821ab4337874d2552091c1e18a7f293e5c24a29971506dd189e0938fbf13ba2c1c4f289a913be2fd47de884d0082157c0898aff0c0617fc337866910be00fc53986270e92203416c8a7f29f25c22313cfbd1f7e277c539828f13ca26a4617899b0bb61d3415d868f03ce457ca298a790dce1ba427f879f088a26ec46b88fb11060ba48a38ac5154228f4b798626a28f514c4928c2f17ea593cb8a883312f255043b19147148d53e6b278a790d2255044ff8a2e9c971ab43a6874b035e392aa2ac60722bd503630380231f7e277c5fa884b1a35457e7df8f0f93be376e5fa8d1bae12)) (q (ReplayFast.packedGroup 6 0x1a44c18841327ce624c5bc899f1c6226244d28a01133a200c34381ef10aa38d4341815921215cf62ab8f7528f616ecb6b822f25ae17fcb3684b918fa19040a78f64ae5745dc6659707a91644fab76c05f0e2e29da4d3c9a71915378e00983c90696378ab20c64f1ad558d600580baa99f0f2452e54978b664d9496b5373917e26a46458a6e975b1e1c5d65101a20234b296bc5fd25ae1812976c73b03614a9e0d9834518b9017e02f8a7ca5472c7c2f8877b2d6548ce9c7979f0bfd2bb603e8aeca263409c4fa50d58c3a525a80ac78903a21b5a79cc1db0dad36365388a431b1a2842607cc0f109112ee60188490dae0a1c1dc42398c5a1cc2038c03b001612ec08f860480bf01c4011805f0e5a1dcc34f98530dae1b044c887511f7a06cc11c85f1186a3efc1cb89df185e527c626c303148508e6038802300be1cb43b9869f30a61b5c36089910ea212e411c88bd986a17fc1438141006108e6038802300be1cb4002869f0ee63ce4c2986d70d8226443a687bd1f7e00fc0a989dd192227944d4878d16223ef4399862d163e074444f800f008229cc52c8a79145629c445e8d89078a14ec898405f80e2017cc2987730d3e5b9436b8b1f2ba607640e68c3507720504b76405f800a017c3de87bb00e208e4403880b0aba15442ab855f1022277c4f289a91baa48cc80a800f03965f745808c4d21be0e5c25c86010ea203dc12390d4a02b1e345318a6514ba405401f8a5f001e4f3c3728153031e07dc95291f4a4670014038805f0f761ef411c8dd50abe15744058539100e2b7c01f800f24662124a678b00a467527c40889df185e1e341cb8e852fa625e49a88f35036606c40f38a77173629e26eac55f0aba2c7c2f8877b126b5acc007423980be008c3958071047217fc2fe874309721ce440681b71092437c16c806525da4dcc56f8dd52c6a42ba11cc00500be1ef43dd80230e5601c43168b1f0ef606dc11c83b503aa3dd41048a59113e48cc1a195910642006c178823b126a4a9a919c2e31ba9227ec33889f22a702e401f423980e218b4002805f047237d4a4f8adf1ba92e0e5c18106847301c458f877b0c5a181c002805f0f7a1eec3c680230e562104a4f8adf14b208e440989e51392277c6178bbf036e619c01f80b70172227cc4d82bd14f629dc5388a43142248cc3e6489fa01a003a02fc00500e2590402f8807101615742af886b11ca227c8a98b01001e072cbee5153a1be12e43a5489f91ca155c40889df124a0f0c403949f15be4a8c8a987551602049c44f515390921d341cb9152ade31344c3d489f94ee227c53c5351949a1a44527489f94e2227c52148e5900e2c7c2f8899280bf0014038964100461cac02f800500e2008c395881113ba2c1cb20949f15be239411c92a29bab29c453b8a791baa29ca951ca6314ca297452f8dd58d225502472d49f1ba908e653b8a7914e2290c539869105ba550202fc05f047217fc9c78aff0bfa12e486f8b010e7a1d040878113001e00fc0fd88e4847353cc0028b1f0c6220f442081d5036e425cb78803b0a664d44117800f05e20c9c190808504724a8ab78c1d510d65d341ec405fa9e659c480698671d763dd4a47800f05e2017c75a85ff0c0a1cf458f884103aa5d326ead8671baa3aeab20c5510c5a17fc3f4938f0bfa043c25c8b011b4d54361458326aa131814b59979e9e731eec79c54cf8e72043c300513b8a2654224d8c4512a1901c6b78878d299e2b3403889b10e4228f440889e5135244cc4ee8b07000a1eec3de803f02a629acc299707155e0b8c1a681f122760cf437583c52eb5533ea67807113621c84b7880050f7a1eec34f98531022277c5fa803f2df21b5c9738b112e52157c00781d31f7a5c24a2993b52c815ca64069619034a003c0ee811918fa17fab87d38f18fa2602b83c69f0aae4034c33880d007e05c405c800f0c0a069439c86d6a99f01c44d887212de200143de87bb0d3e1e34c29959f299e2abc5668a6b007e28f40a982e303e20d3440c89e513ba26a45838c911b120cf47db87ff015a0f1489854cf800a01c4c2996f100461eec3de803f2e0e154434f96191022277c5fa94ceae0f15444c0877721825bce13d8b10ab3f154480685bd30ce51342c78f55262200fc05b8061012d26c6002807130a6008c399959f04165bc43de87bb2dca5bcc4d89853000a1eec3de80230e66567cb7296f308d208bc40889df17ea1a7c01f96f90dae07640e6800f0abe0464b3e85feadf31d5490087391062043c3038600a99f21f4b8488670c0e533ab79c0050aae00fc138898108ca5dbcb94498189824e3c4c095d2ab3f1544acf96e583ae4302898c6970d32220c8fa91310b3926c65488acd155e110c5698527154220446b189e513ba02bc05480ad12a226a4648971b08ee26c420380150c9a2bdc44e86e90d3221faaa6c69f2a995b164f197cf001d537634f803d097e189c3a9874b04c206bc3ba800d0a6e3cbc75a84669e5b18bca9b9201218209ec3a64627897e264a20bd2012b4d01c63138023000a5b945698acd158a29ac3488071154220444f289dd13d227244d48c91082e1e3485d93cf0dca0b8c49981f71bea2abc29d8447088a2d2c841865129ba2bca6fad6c510cd105e40889dd0d2232ac6e24071adca29ac0118ad30e5a082c39580052de21e3440882e30ac6) (q (ReplayFast.packedGroup 6 0x5bb45e082710e5229fc6e8ca771b7f290cbc78a7b0eae1fbc4fa899d1b4628aa138c55704e2017a5e0c2eb174e2f0453f8a7700be1ca4bc7949f14f61d5c6df87570d221ca486a8a4926ce28c26dfca5d148e4d9c5174bc1974e36fc53b82eb174e389c6e88a5d1782296a6e8cdd114e1389e55594c1153937463ab86910fde27d44f7899d1c4e46a2197c4431ba2280c6fc832eaf4b155c2ff85fd26ca5b5abcdc3451e8d5e56b2c8ad4aee70ad4104576f95a61e3c56d576b95821e3c563574d80765ea2b76cba72ceb29fc53d974314ed4656356855725ae16ec9c3851323295216a428a4c82cb05945114f6789d21e2a6dfcac5110a2a82188c75726cd0bae02f82eb0aa20c44c298f671b7e0baca9b831130a653760ed90c09ecf2e9c18882eb30a617547b346798d4619e27b3d85324022d826dfc5892b52206c43341ad85de3d9c40681ad1e7d0c4618882eb00be0d643948551174e36fc8939769036e17f4210878b0b0e545a6dfc05f0e5250641ac85510baa36fcb8b925505e20234c2095369b7f08bc038846886230bac02f8ba70e5e0c442a88f751b7e06dc213841d0f160a2c1448e919b52003a6dfc5511eea17242c4858f0c0e0234007911f045e21ac21c878d14fe29dc62b8dbf30750c461758ba70e5e154418881b7084e10743c5828b051236a4b8b4311974e017c39785c90aa2163c0468f75001e3dc4188969c85d70bac53f488183e22202175c2eb0d3e3a442ab93edae1e5862748ce91174e0bac9f687bb0f7a1e3402f98530e3e29ec38e8a7129ba29ba9f6c05f10c620749f654dd88d208bc34f85270c3a38fc3aa86d703a653729b9ca73088614ec6ba93730c9a1a5c2d08b4b0dd55376007803f0abe5ca29f6c69f00be1c74c29886b29ba569c23490c5045e202cb0c5229993e49da748c05f05d61c7c38e9853174e27b47488ad3155e2a4451e97db15b527b634f855713da58628a6c2ef28b53a461758ba71502017c38e89ad0f1e614c5b08755229a3a444fe8a5ea29b26d4c248db49d231d547484b618d3e1b5c89081d3229926b65338aab2cea2a341e48c9485d75bb41758aa1135a017c3948a9104162b143488ba715a62d8456d878f14d60be41719228935b0bac5628ba715a65bb45b08adb0f1e29ac2ab805f0e5e28f42e198670b66028421c8c57135a2484bb542ebadda2d841758a7696c3155c02f93ed0e5209c6a4b881b10ce218c138947316c14fb62ab805f174e1cbc2e198670b663af42289469101a2074356889facda275a175c05f113e0d64394820b174e522cb7685db292e171c175893127da2a8c631c41315250bae34882f915aa2a7454697ed143e104c9a683c905c660c40b082eb0ec621541cb83a11406281c63188a51c8e246c4c790a50aea1a1c0fa80c50681227e5d396ed05af1cbc2ab805f0b8616cc22884551d7a619cb388f75101a4b5c44f82052cda1d0c3a483db05760b5cacec28105060c9a197c9711afa56742d0832f0dd55d0e4988a80a917522c5364885955e14ec3488ad31522104c221852728e25c6c72a864d0ca225344a5899b16fa2de435c8dfd04ea2212b76d6ed14fd2f062098bc0ae571d5c9b754c1951a5fb420994c130755bb652c8ba72dd9409e348853b204d5bb6171949aa9175e545334d7f9afe2a245608a992c9e59946ba8aa69aff21348c0918712624ac454696611ad52e9e02f87230e2e1c940108c9b174e299451b8acf1afe5064b3190ad25065e941e482e3143a280c1a5891b260535fe5d3805f193635fc532805f0e4a42b26bfcba7159a017c39287170e4635fc54d805f0e462a2c64d8acf0e2e2afc2099663155247944b08bb32f492e9e02f8c9b1502017c39287170e462e9c5358a91291650645578443158a1a44bb98a3ca9172e9c02f8717158a1a443918a6b19361c9485698291aff525c41083be974f017c64d87230e2e2e9ca0c8a770e4a1c5c39186912916297c5148a5b0886193c6bf8f82a9170084856928314e629bc515844307925e6c508528381260d6c2e69282a83316fca4b4da59b4a2692440cd1d01520d2c4408976a80f24e448153198826378a631c41318c60b64460899912c22de4a03857098c7104c191832100d606cc63151a58342003a5d3c05f0e465bb45d391a5263132562218c94a633297c52e8a5b28a659028d2c7230f8a46945418a85136a46347bf51a58d221c94a459419234a27d448d89712f6a28c41a5985ca34b1c9434891a512de5eca8d2c7250d2245dc665899b20124c648d2974d2e865dbc50186552e6225c4c2554198d2226944d589a913362fd449c898f140a4c64b95973108865062a45c6910e4a522c4fa89ef13f226744b88d7d1766263c98c8f052f6a28c454a81ef228a0f2488d83a105d5522e3488725291625bc4d297b394025eccb9897b58c9e612abd9d177199620c43b0974ca9171a44392899b20124c648d2948b2e62110cbb9ccb91aff35fc696548ba2ee332ca45976ea34b4694518576fae9a281c4c78a0312365d0c32a868702ae5dae0f894b6ae9b3c14ba18cb914615d0e34881ef1a5a5cf62208b14a91745dc4d589a9131e2814782888d11c20614a458686974f017c38b8c9b0e4a1c8ca4b8821169e0efe2ab8f752e7a4d9430285fd028631f478a83bf03be2e9ca7d54978aae525c2da499f95de) (ReplayFast.packedGroup 6 0x246448f891b17ea263c50191772e0d09c653c83bf04e2004441485c32f493ade02c813f01310efe1df8a789aaf171ca0e43bf80220efc4148607170609c400883bf1052155c2d98c7d2a324cd4a4b8ebd08a233648fc84e10c820534b938d5725b90efe1388c7d1d6e5464303881f0b86171c1df8a5d14d6298c52d936f0eaa46549158a40a32b574c2ab8f75001e0bc4191880d2cda5d748ca43bf84e2171c2e18607077e29dc9158a42877f2a0453b8a7f1d6e31f4a8c8271103e170c5388557077e082c0b04b4785b2200c5a3832282c31a4417c85db14de4dbc0b087551efe3dd4ae98a03001e267417893cb16f10efe75b881f0b860efa98cc26d16ed09c63e2827114b1365e3e28d96a54f290c16e914714fd2e0e2ed8a5914e20d0c53b8691170548ae5388a7f2e1227d47238e2394de388c5085147ae1227d447191318a7629ca83bcd6b15213ade0088a790c0e1f144128d971852208c2e385db14b20d0c75b835914ee1a445388b83950229fc1e4949f2e125c544fa89ef121e238c5d989230a823c14429836f06e2290c5fc879b04ce419c5c14eb794e22a0453b8a6f14564c645084d9794b209c453c42eb8d22104c77242d78d2214ec898427194e229fc54083c914e631448c68a7680bf13a427087fc8023017c17580110aa213bc316881b0b1a33dc2c4813f160206da008c2eb00be0b5c008827110da587a138c05f00220b5c175886d21f2614c75b401185d6017c16b8e5110da219c15c878d00221ca4392827107b205cc5ad860714f2365c53b8a7120c729bc8318a729b2f2aac5468a9d1582104c6fe8d971ab1418e29d8e558886149c72a4011a0ee0bac02f82d71ca221b443382b9228e1cbc6fa949f07b205cc5ad86070022290c2e78a7714e629c45158a11038214ec831401185d6017c16b886d10ce394415c83d902e600445adc86d1ca2210c39c86008023017c17582d710da209c1a19077228e39443978df510ce59e43c68631223e14cc2359765093e00445218b5b14f146a6a8488070ea12d6e53b8a2b0d2207c40e0821716b63622410c821093d451e1758e4b05ad41de175805f05ae3a6e43694f285af0bac02f82d70e3a614c7138557292e206c87c8e9b1d6f2c7c14390c09c4f1c5c38f871d2fc21c5c5a1d8530ee62d8216bc2d705d6017c5a18e270e521c94bd294970c0e2c7c410881b0b8e29ec53b8a791502451c5384e2785ae2d3a5a1c2d700be2d0c394872514f2527c75b907714c62a245638a99154e0f24713507797fe2a0275bcac9153a2b04348907696870b5c02f8eb70e462d0c86a4eb79d6e29e28a3c01f14de1e3c3488413138a1d544228f3f03ce314c4d28bbf0aea290c03d8a10a1ab42b4532507795565984b2e95b09dcb469c2b64eb780be0bac397887305ae2f5c75b860727753adeb6190ad14be2974b208a5a85af0bac02f8eb705ae1ca41ac8ee52056299454d8acf157e2a2c55496630792104c293853b18a2280c5038e471c6e25c44c7857108f25f04874868b00d60044915502b84162e9a16bc2d714f13ade02f82eb0f06299c5648ac105ae1a443948ee51d6e2a325d3d02b05f22e9c5448ac72cca2a648278aa6974f2a043c7907714be2e9c52d50778f1e1a4457e8a0312e235f48a386e50dce41dc4da8a852812420a83bc99d08262de435c827503220b8c91388e2a0571e0c5338ac1151a1a4475b4ee580be0d6439482eb2f4a525c3188633163e171c8f990769d6f1e0c54e81c5155625bcb30981a9c4f14ec64a4dbf8c9e51c267fd87121bd2ffe3c78a6f14e62e9e7728dfc85af017c175878305ae2d0e52c8a29950229dc5398a2b208e0f2432781f12a011e0e4399627163e5602197c783108d0bae53c8a7f00be0cbc51482eb30a62d0c2a8871f0d3e20345218bc11036219c52c8ba714552f062a885890b1e54dc02d90c103a20bda5d3d5a90c0e54dc95390c0968729fc5d3805f065e1c7451482eb293e1c7c53d8a4314b20e74138805f14e218746e489f513f2243c4b88d7d131e29bc293868d02fe28ac67f8a1100422d0c40e881b01ea01acbe44b4390c61e349b94a2980be0cbc38e8bc12832017c197871f05d65a04175949f00be2f04197871f0e3a614c5d396c3215a52ccbca96fd0d3e1e3c5148a5b28a6525c1a281f10a4e171c71f8a0f0eaa2d0c5ff4bc180be0cbc38f871d05d62e9cbf0432f85d62e9c02f8bc10aa20cbc2df8b732b265bb4138949f0e5259c4a6884510b12163cb368a432a6e01ac3568a7f2b3e5e3cbd08755286634de1a28a2a865f29fc53b8ba705d6017c19787291b7d1a0648d8f2a865f29fc53b868100be0cbc5d3872f05d629cc52c949f0eae1a443f789f513ee35f44718fe50a8a151c69b8dfd14dd34de4fa899d183227bc491878d10c621ac40e83c31a6e617c0dd81c3205534de4fa899d183206cc4fb89c91afa38dc3ab8691148a149c69c844308ee0af437480111d6d1a065d38a7a865f2e9c1978ad3158a2a4456d8aaf08863b9462c432f85d6527c5d3948b17821a045608a89158e2a9cbb583c91dca0cbc3ff8c8a8d03527c34886810eae24c452b8ab11526508c22189f512e235f44718c8b1a6e15142a3879116962bdc32885a28d032b5452896610d020e747bf8cf7140203dcaaa468195562b5454696610d012f061758ba700be))))) (q (q (q (ReplayFast.packedGroup 6 0x29cc5388a43165228425a4ce4b01cd27b65d6877d23e109c65a486ea81cf3744073855704e23fac4f6881f292e3af464349ed9fd6039c00888230b864b149b380e70aae27b4138536790c6219ca3987bd26cd4b1607382710022208c2e192a71fd7039c13880112982155c34f970f101a2dbc9628feaaa03218c433980d0f664d9aa60cdd10686039c2ab82710022170c41185b50b66028422894c110f24b5c34f880d05b2018400781a50da61d5439c886b078629fc719ca591c661fbaa60c0e70aae170c2d9845104e20044a59c5570b6a1a7c3b5880d0da601847f5c1a5001d27b6b8797a519c227b26e8cfeb01ce09c42ab8dd0a58b155c032806118124b127f5c0e704e200444128edd29663fac43c54b381ce09c476e855700221a7cb87880d16de069417b806500c230242328ba49a67151c699534583a64d12a4dc61d177e2fd44bc8d4b22f61a5c34c806f10fd225e44b8dc8965301ec1a38b28a2bf14ec30e864f272a5ee46a04feb9fd61a7c3b586d10da617c6b69915a81cf29fc53c80e70be2457ca4d8a5d28a6297c5368a5b14ce193c6ba549b802209c42f88a710d3e4fba8afd15f01ce09c400892a78d3e1dac36886d32da6076c0e994faa2bf17c4a4d887901ce457c856801114e24fb4953549b81ce17c413880112935457ea298a5f14da5c2432789f512e2457aa4dca59215a3fae34f876b0da21b4cb6981d7039a53ea2f8ca5914e2039c64d85f1018629cc30e8a7b14de110c6ba852705c61934328949b131627d4346883122ee45c40c2875d1fd5526e29d8e4712e235f44718d4b0b421a5c34c80431696220c375879315e517c600885f101ce174c5de8c9b14e229ec5398a1114de28ac29d8527083517c652c8a7101ce09c400885f10186326c34f8a730c3a5c244fa8e4713f2263c4fb91e5080a1b44900812714f629bc6c384430a4e1934328868d197e1e4c84845f194e2039c13885d30be249eaa45c1d316dd5216368947fada6516e8449409a5ce1d429f6c35d1049039e138801101ce29c49f6945314da297c327967328123e0a9f7c61d14e62a0429d939519714fb6008827101ce4fb453893ef150218741e48a732d2e14eca04c69f27294fbe34f876b0da21b4c20f81d32b2e37426c7c5cf1b1d4fb607393ef215a4fb443c882b14e24a9e508861d2e124a9c4fa87ff1c8e342c52153efa8a6297c53697090c9e411682289eea7db09c400889fa9c93173ca0e49fb94e21874953869f0ed61ffc36884051c9125961ad836881cf296464d82710022259453889fb132a0d0c9f693cb266a17c41ae80e101ce290c9f788070a72187462e94391c933924b8453ef948600449f6869f101a5c3ca4f971507760044a0493ef01ee38ac089814305ee2bfc01f81a50f7a1b4cac4886aa7df00442ff86050c0e12fcb84846b13ea1274723840527dd5026b87869f00225ca436986d50eaa48042028833021e05444fa86071c8e4fbe6ac8a72a7db51fc4038ceb0a66142498253cb894a129c8f08513260b59e443549fb84e229c44b285cf103e17c46e8880b0abe1574a2d800e92531a8436845f1802227ec40385390abe157405e85f10786284443592ad0f7a00fc00789290da6480439c810f0c0205240be4929a93e06cc0e68a430c3a34dc5e345f1ae2a27ec982855f100e24a4a4f83bb06de0dc412380f70be221ac95687bd007e527c494971506e203dc05e801102fa06340a486010e721b442028a730c3a479462d97088be3201c42e87530e9a17c4900914782a205b40c549fb93f60f0c435914727964ab4bdf53cb8022043c08c869f2e1e4804007880d26e706943695147878621ac2ff860509b6190428781490d3e1ef4406803f02fa018405e49fb9252527cb8a837101ee451a494c92913f64bb630e9708a28f17fc303970913ea391c5218a731a1a2842813c35d06d125961388011104a219c43190c305721a7c53883d902da05cc4b28359040e3744405855f0aba003c0e992ed0da5374634f93ec92cb1a7c1a183bb06be2fe429c855f0aba4c1400781cd0da61b5490096f9080a05444fa860712c92fe634f85ff0c0a181c39c97090da627d40d9890f17f1363e1ad8828979310e428c849c97070d445e4488188862202442c347142115a654c8a47153a3d1c517427184e229fa17fcacd0b8e173c442427194f229dc348827105fe15a453893350022363c2ab947b28fe43345c14d8f94e2187452c8a71307627d48138a728ad329dc53c8a590d2229c413880110ad2363c5c1ca7b27de29ba2b4c2e304e2526a17fc27105fe2e0c53b8a790ad229c25c1c27105fe29e41ae8dd08ad30d0c521861d14b2527c34897151b922e0c4fa875711c6337c2b4936a85ff29e417f801104e2363ca4b85c714e229dc30e914713ea5e8cb958a6ea28f18744ce8e471c46521217fca7904e20bfc400949a85ff09c4538861d2e1227d4723899d228e200c9b98a6714c6290460c82ff0add4dce16e8a42a28f18748a34271993609c29b3c5570b8600fc0b981772eba1812138c271245759d453c51f9a7de1ffc72151878eae365e16e834728652e0ea4f8a51143e5e8c1ce834700f62e721dfd187153109c653c8a7f1b2e09c41df91f914e218745c151f98aae0d6cbd285ff0b86473c2da51958792187453b8a2b0d222bbc0f898311f6e) (ReplayFast.packedGroup 6 0x29fc16b83f0addb36b46c356df888629ba16bca430c3a29ccb6f835b06d229dc16b983aadbf14ec4818a10a0b30364521864320b20fc490ac35b1d931c8c7645029a0523dfa1f8ca7305c60fc282cca1114e614ec481c2e32429015602a8a7c8937044c0a843f18a76240c49c981b14dd01561f88055093629e25ffc7ff15b64164569449b94b2126c53949fb8ee612b447ad2e70e99126eb6f82f9093642b434889fb11ea3f8c5ff96b98e3e39225ffcac717fe2b0247ac2f9215a2a0453b871f11e927ee53886910c865ae453f449badbe1a4417c89fb13da126c5eb49fb85f242b439282f914ee27ec53f56df8cde19b4b6f886d0d221a3c01f8a770ee61ef4b478864adbf29c43218a5914e629fc34896b98ffe0be430e9709197627d4723897108de1672a8ac897142151c6337866d0d221a3ca3847fb8ff639fe73f87f4a9f31a4453b5471807e29dca8a8da280ab015453c5019a03225ba8cccd0d144944c66ae8a249b4721c4a7c405594b246645388da300a93f8e2e7801b0e523eac33e817902de3b4202aca8114f61e3c02a4da387e2466453891310c8619b433796b914e629fc53d803f10da368c8618a6f1fc635d26d1ca7728e229bc2e7882b104e28ac1a181c103e21ef443283c31f6e246448e899b112a26a46d182150f924f3ab5cc3f1226229c43218a7f14e621b45088c1d9aa6307459756a186ba36f28ccd19914b15a5e34f95158ed65a3a8ccd13123320be4b4b8a7ea3330fc489888710cde19b453f803f0f6654548cc49ed90e61c5c4f68822ad2f42b424dc72509354fb6439872527d95a4639185cf1c9d59ee59280a6aceb002c00682f689c7138c299513194b229c48988b28ace315142228d6cac8301f430f856eac7f3f74b068b13216a587e03e856eac1b1d6c0e18b76a64f14f49935337a2e24cdab05c84d2d2d554e004955293671dec4d955458d565512a83c3572a0d56ae29e95aaa3db362c8f64ffbac423fea655c7b519561a949098c4f10c619cc01f82b10ea65a3c26e8c4129ce1c0270fc75b1c3d22ce28088b280e7334c039560590165ce2791cf23006156f62a89690a97f0474a5f506b8a7641aaac2c6a92b09554eaa98122ab6343dc52150fd888e43f2ad6c50f2df5567e354967aaac3097cab0558985da56b2a90c1f12a414db617c936c83e71a640f94f2d8d3e3cb268cc66d1a3121a64378868ab0761647de555582f65bbaaa2c8072ec15426006960caa0f153cb055505801a5412a4ec609293953f63349506a8670b74a1950619ff6418275ec80b1d79401e31790068ecf00ac3b34edf8f7a3b7aa72d6b9167140362ae900ca9ab1554b6f547f85ba5d3a88fd11f271d518e0bd9700a6cf0bbcac151ed851647b2995c5552a894bc62a794d0a41b1a74a6a51a98b2a5812857c6a329c9413e2aa9462a0831544a7e4f958d5a3e5280ac6a320293fae31690ae9e6f0be4b554de98a225a826e8c2ef2b7936fe34e8de89b1f0fd49784d8b85164caa5d3cb13114a2bcc0f9887e96530b7430e920d1b9127ae29d8d0b0d0a1a343288184935b432c20c44ad8ee641021f8c0d914f907ce3c981f30dcd0c063c88af2846f24e41f8859d0c9a12b2108c69124a506463b589ea81cf011489740d994b2039c59480111ba20364a0989ad03225e9458f823726ce407453897a50c0e29e453b878f15fa281c4c78a051392280c6be8e37133a098c2ab85db0d223fac62c84130a4e2de46c3844108f21f4432a8211060108de6e88a7a8323155c2e185b510524b5c99a947d077a129a06cc0d914b105a63c78691138a1d643ad8853140628044ce816916f103666e880e700222ca44d680d926ce29ec7248a772f4a42b43038b1f0416098c53c949f0f1e1a4457e8a03133a391c6be88e318a629c4537841316f21ae40c887593102489a06cc5570b8616d42d9882910464b5c228947d09722e9c1de90cd01b20d7c8e782371d1617fc58f8841107a626c146800f0e92018475a4ba78d3e1dcc6d58eb500c2069417b49ad94f237440738b2926ce363c0088e492a1226b46df878f15fa280c6be8ba71b1629da6dfca5d14be296c6df8a62935b26b45644bff9e6e2ffc54c9665209e2a22724c69f0ee61b44a3f86d29b1f00447248d8f26ce2ca46e88a7b14b24074831969715362aa4b318a030a7625c4be0506394e229cc3c78afd140625c48318a109c934d9c59480e71ba20044aaa8e4911eb296482387730d3e1b442028a7115fa280c5398e4712e246a447a8a109c9339245a75555a6ce2ca46e89509aa1229da02aca730c9e0152a84d49f14b24074538969714e6280c29d88e329831a4453c54138d3e1dcc36086d2a6cf2ca454052c5900e15745b751a9941a418e05490e89fd7316421c85b30b8629ba79bcaa917fe2a9a72acaa315aa2b1c5588acf17da39545494dd181ce004424dc87327762d6c6e8887327761db44228b1f0f062d6c14187f50f521ff4143882510460d7c24d823f04124a8c356941293db21cc87c877d13da210c3508b1f050e0a0c733963f0ff937462e7882296b718c43198b1f185621141418b498ffa3cdc2984b2981ce21b4a7980e7002221b44118b4926ce394443382b907860f640b98b5b0c0e18c43198b1f223e3c4c580839704fa46a43a191f11652173c53d8a7114f2418c53b4b29a93e)) (q (ReplayFast.packedGroup 6 0x157c0348f89297d02ce04280b300d139563d4825d2c6d0bfe9cc800e834f069c084880f00aa189c74d977e834f189c407805502120bb40d3868f100e1aac3568d3f10f2003c1df811d05fe565453f8d7f0c3a3954791884b18363ddc4d083de9e4704741769347063612e40348f890c09395629d88072c2a4d2403584b91a9618144b08643176632446b991309aff60140ef828727010bfe1df83591dc2209c2e982ff0c3a39546bf946d157d34fe1d78d3f2d26003a69fcb1f18d61de479141a78c4e203c02a810905da421c004825f255e21e40d3983f036234fc10382b5056e23da69fc3bf0eaa203c02a82ed2cd60d641cb83251d0201ac69f8ca8877f0efc54d4d3f9a7e0bfe17f8ac4834f203c02a81090c4e421c957825f0366072c0e781a7298a1d547b384dd16ce1e347bc860102364a34761839714fe20cc4fa89ef133a2ecc6a08acf16ee2b1a957c25f00120bb41d78ebf26ce0e4c08a8b010fc25d2c0d35087901e01548438108a38712e49a34b5d8f163d9c5ae5157823a157c17695a1297618141bd84b929dd43e62ae84c11b76611c84492ff28f5421e1769043901a4e64acb4ea38cde5a324f6c77f1d45189e4f6880f00aa04244f586269fa31a7c17681d329913aae01581db16e127b64078055021227ac176869f13da1c5c0c88ea90ed648e436981d303b63aac06793470062553c1ef89a1001e157c04494be9d5712e421184e52ff927b6084880f00aa0bb44f696849b2b0d6c5ad4d6f8d3e1dd425c90890ed236ec97f84af22ad343638f83592a492d6e176934726920c8c0ed808f006127b634f82ed03a6097cc1f87770eea53124f5c69f0ee64abc4e6c6d7036e1b4a084c10914e5228e58f82572dba5d2c10dc5f30721042653c880f00aa042410d88a314e229fc52186270f1a14ec3578a810c9e1e6c8238fd10d3e1dac0c88ea924721d2c3a6915f007e10144b78153293647942ce804112c21b748fa82df1181237634284f526821e7a451c78d13da1a7c3b988a30e961d34b69825704be2c8210dc109101e015410d8a0311ba350454086278d3e24ec5aa866d0f76189c25f886316ce1d4cacc904292774a2c9569761007d23762948d411501228e3b9869f0a521c7425686d1083e10a4bc9956730d122765ad9320843729c4084880f00aa391c48d89711afa290c29d821b1502193c8748d070b3a10e444e8a2b22660b6c1a280af03e202b419c83cf23e92276537871d014202a4508889d0b9e27b48e184051145086e0de8a430a5229fc451861d080a34345928a11043628ac6b7913314f621fc46e893b139a110cc0d86eb0c9a421a4e6cb25037a14ecb2086af21f226b429289cd131e27aa10dc1bd204e29bc221981b04363aaa44ec35d0036173c76891c3094a51dc214803b0a65086eba086ea837b11146ca4017913a229400b81bd04353df62218f7cadf71d5471f50f98d5e24cc7fc4ea98e2e28a26b7c7171c9e21c4c0688251d52201c40486a10d46003c08e8d6e9d531b54368907513221e045aa82f3022a0e525d6c3d710cd14a643690f9175a559a084ca7714e629e4b7d8a7b14e214a454090470c9e1a4429d8e1b088a111c0848ea8af9f187cbe4c1830d0d04264b88d7d021243a2bdcc4431c1158fe4cd8bbf2c7d14a6294880f00aa5ea643683e587ca62544214529adf6203c02a8529149e293452a8a5112625dfc52b4529adf65ea42948a7eaf6b00fcbd9c3d72ec15ea6b7d880f00aa5dfe8c0976596aa5d84ba7c03f25175d3c17a811d25155d8608d97e72ebb00e4337824f2d195d6e2e7941d8e525072127c4c1049d5d3e3de825d1dbe1aacb9cc4c10ea5460633692ad097e1eec5b395992d52181463e8f6721a70e243a745299502434c53b8a79126214a48c0572b98fa3d9ab7dc80f00aa5bec3c2c8730f0a4c82b94c2f513424764a3a8068adf7290c53f8a7314e25bec5408a7714f21f14294570f90aa21441e1878d1f5114a630e918d18a2193c6b5853b21fa1a4416d88e311820f3c4c589990a514e663559398ae0f2bb41815701b11e27d2b7dc80f00aa54a6c078871301a54a464d56f9897e6274a0656ef8072046c2ff860509b63d143208393029a52fca4dc4c130ad51c68c08aa6a7df02bcbad43bf877e2a8a9acd6d30ed14586bbf8a76a2bf18745df8bf526b24792831c1f10a760d2c054949b12320cf282cc1d9268a389a815c7730d82504cc2986d69edb2c7c2ff4e27848a09041548208968f17b458f883d2f4d0cbe1978d4280ab015453e4a298d3e458216bd3951efd07160f8834b01523db202aca7914b20714348805505ae2d1c5218e27145229da713c6910ffe1a3c5388a7314ee40745408a7f192a457c38e8a6e968f0b5c5218e9b01b2190c53988010ffe53e45388a7f14f618746ba8a6f12ca28446ae949b12dd0b5e16b8a430f0629c43488a770e2e1a3c9f78a7e85af51c406c41c594f2296402a8a71168e290c16b81c51453389ca0941c5838a01545389059168e28a20e2c05514e241645a38a4305ae07141ac80d91eee389c0ec9345041208f497782d306420a1440491b6838b015406c8a7120b22d1c52182d70c8607148158fe320c62a020e2cad51ae607145004b4785ae21b45a34ee186b23b825a3d4f314850b5e06c90590c860b5a1f8cbbf17ea25e46b38b4685af) (ReplayFast.packedGroup 6 0x48e472298250c09027e3f28242813b2a040b48b43013a0074084809f01b219ac33386430aae2ec45a78a03140a281c4ce89c9131e29ec53c878f195229641e48a7712624f6470a8a7f0872083453785c30b6e2d8405d8f1919da00244eb881d29e5083685d86910a4e2bec6c38b792fae0a4c30f820d114d2d0e54081690212027c5a78a7b1686170c38e8d8c96c3129425184df0a652d0e04f80d90c862ec40b48a6f140a27245a78a790f1e2d0c6c698531a761d545b04b43813e05a406c8643176229e43c78a6f021228144e48b4f0cce155c2d58d3b0eaa3dd434f935916853636411941310f12d0e34f822f30c5027654081090b8e05a404f80d90c8602745a7835b105229ec5d88a031afa267453c85571eea2d0a654d4cf1532123c9ec4b438aae29dc62c86912161027604f80d9013a05a4084871d12ca430c43c86670d3e1dcc2568eb50ed206940ee85ed1d3502765408169013e03643218109013a1cbc5a18bd786b632725a1cbb1140629bc4ce8a7117ae104c85690d52d7e2e7a04ec1090b8e0274654835b10f22d0c414409d813e05a406c8643176229bc503898f00420424bca8a711b0e5ec46c386070b8e02743b98e49103a210a04ec5271b0e181c345817f01ea03cc05a809d121b052c61a4169813e036432181090aae05a42e1872914f62a045d88a03123635f44868a771b1a0d0c414490d813e04240b485c3184622bc540872901b2190c76e927b0686243443c4d8d94f2316421c85b7014227168258a58921b2ec425681b3293e280c4878d8c915f1ca46ab4169813e03643218109138a3d6c00f8dcd21f22714084809f01b2190c7ad801f1b9a0efc43c85571ae6280c500899d1c8e35f45fa8a6f14ee05a47ba8359104e20942d5890d115e2b32486c4130d222de46cc81b3045e003c1788321064a59240a5806b006215d479f890d2561373643c871f206e36f4540834314fe35cc5018a010d3e243c5fa97091486514c5c08dcd2c893d6e43c85c72d4232a47ad90f9959e2b5456d9743158d40de38f835920b1271604f96b901b2082c3219037150229c453c8a7b05f21e3c53b869114b229bc7bf83c92052271450193d90eb626740fa922716f105a653b8a7b14f229640b48a6ea16310e42db80b5001e3664117503795023d6e52c8a7114f229ec5378a7702d3290c1e481689d370a1c61a43f989460fe4a374c3f83ae1b625aec6d11092108cab347a78c662c7c6018f2087a7155c2d985b507f6473c302409f8212155c04f82ed1eea321c40693991a7e003cc46811d0a563024335803f251a09749c09347075612e45ae874e813f29c43d38367021230fc416861d013e3a6c35586ad001e0f4c7ad884b1e8a2ce27adc11d1812190c3358f5b007e0e5c81b5087850e07922d6c28903c9027e61f882d10f204247168c3f105a04242ab8e9b10121aac356800f023a30249c390870b8e42c433585ad007e01a412e963b013d42c608497a51e8a212a843c11d181218742ab85b30c8619ac01f825d27020e5c5408f5b9b6e35ca74dcc3f0f4e04242ab8e9b28a23d6a83bc2ad04853d6e2ab97fa9d3720b487c87552e564e3c3218e9b15010f0614583c09e470a2c5ae4e9ba4ee4c1c4f74e5589ce10da61fc10914fe30fc1f288091eb6047463a8c090726622c4254c3f987e0f92716c5c31b771ca44114c759082559c25c9370987f155c40688a38aae0bcc17a800f0982228c580883d23d1228e47d8c751ba51e9e5388dbb114621e40848557190e0bd4179869f0f4e30fc93d835f0b862094c298a810c3a29ec53c878f001e29bc89085272df530fe2ab8c8705ea0bcc34f90c30b8e0084411800f30a613042019121187e48040a48115029a18142d880ec8f4f36ec45188790212155c64382f505e65a8493d85c3150229e430e88a30d3e1e9c2ab8a7b0f1e003c53784c10a4e30fc71f86410eaa045460487689b77228c53f4c3f8d3e36ec61f860291471e9c34f87732ace228c4244d8384365b726b7cd8310a52e765ce88349a83469c6854cd9958e5dac6a0480f897e566430147a78f4e203a61fc1152401203eacc8d6e8f4f1dd4a694627aeba00fa1f8c1d92cd504260848a7285ff391c471856d05ce0b9493f41a790e239f2084c80f00aa04240d383f12a520bfa1f8c2ed0d5a097c72a96370f4e00fc08d839321624d1a17fc109101e0154176908705fe14ac7bb81a7101e015408482ed0c4e1e0c84383f105fe3364aa4852b0c8604741ef803f2dc247641c785070c0e362c16883970ff21fdc5388723103a3c8c4eb806b187e352a66cc52b05da26840bd913d072e38b403592af26e114ae08e88071096470c30243f1a10e201c08481a7101e0154176979905fe04741f88f7704ba181425c94c487e3203c02a810905da189c0d38783210e0bfc08e83590e4a1aac74d954907be00fcb7080cf29760e3c3038cd91b1614ac3218f85072e1fdc53883f12c2a01ac8ab43f1900e1a3c18f822d00d21284050853b210625bc1f88f23959a41dc5624e9b901e015408482ed034e1e0c84382ff023a0d6439288292f32201c01d80b31e463a6c2e9966b1c4e4d24035852f092a0e5c3b79871255f181c53891579a96391c4fa970a9ef304741ef803f2dc20e3c6c597569e4704742af82ed007602cc74d831f270226848ab4e9b823a))) (q (q (ReplayFast.packedGroup 6 0x29525aec825104600340048b5d21860d7c5b281fd039a122411f52c59c0e5bba951d2a32b320364382821b019e4b1408e8389001e4e3cb958b10a58b0364382821b019e18142ff84db09825cac320968f029a52fc00752a38436033c8bac0d916da046c294800f0abe45d25b6c16118822db437d51759c0e17fc3028f4509b61304320800f029a0bd44bdcd09297d086e06c86a5019e036410d82f32c960bcca8592a304be21241c981151601086e31391970c4e20341c385ff0c66086a313c55f2835033e06787852976036438586a50c4e1eb437c845d12f5189e06c870b0c4e0bcc3d19174a56306340be46278f0a189c06c527b87f6003a313d4bb0c4e3c5400781152b322f6257cc45d15f12d5e354800e819f036406788090d4e1aa4007811d29762ce48ec8b1e819f2d5c06780d924f63cc46c1972aa4f72d5c93d80d8a55f0b6c526527b96721edc9c7897a96af033c5ab927b2e560364313c627254f4b3c01f527b96ae52ec06c8627271e003c93d8fa8a4ff118cb7f927b8f7200fa91cc4532a0945d637d8201035260025abc0d90d4a2d5c6c1c6312ace2c7c3198b0104ae360a857ca7114e62a045218a110c9e354a6e9c8290912090a5abcb57101645d43bc84b91092601c3004b57901a61cc5ab8dcd8ef6212210dc00f1602374a0b0c6fd28ce1be2067c0d90d3a033c2ab97f9101a0bd400795e709823732067c0d90e0a1a7410d8879019e00ec01e84b50f4e05842f8c7b7192d058606c8705104a2e5c2e985f106b65a847a29362819f0364382821b10f22094a5d869d2386430c857835f019e48e42148160a473033c214877519d661c2857c21b10f20364a5d91c31dc242bc7a294bb1d86003c913c453083e08ba857d4bb0c4e4e3c01f90af001d470e06c8705104a2e5c34e85d306b65a845ae800d0aba41d4406842323852d7634e846316ba2dba3d3c50f0a161be22f8cb390bfa15748d292c4896b1bec28986fc84370364382869d096a1e9c4f583e50ee612b42f888411322086c3a847a78d3a1e9c2f8c773186a1b442149566896b0364382869d096a27ac2f851c3885e5ad4a824b5da34a1bf22f8c773095a17c436844b581b21c1434e95090f4e2ce400784b50f122d728cac44324c53d6e7ad8a22a2c3538468450af85e642bc7d44c6985ea31a21bed34706fa362c26e86009d973b2c42a51578512078a89ec0a9142143e60069074a1e71a7c12b92010ea12c667608b190da1435601784dd164142c6a388aa89ef30b6ca184f5b943a287c4988a1a9e7f458453c4ec18daa0a2436846278a52046ca5d97e7001d14a601c803b049d04261ae8eec81b3042404e866901b221c487d9501104503662948109013a19a406c97a92302042404e866901b25ea4bb245298212027433480d90aae14a4bfc928b0c4e155c64392ad070e302274dc03b2eb9363656a8757158d0fe65278a5714aa52c4526420d805a00ac3c5416994aa0b6c52a942f1445058627486d0813b05a406c8643013a0424106878302c20fe46c64d999b023e0a6c6cd990e4600845408a6f14f236342e3835b1f06281c4c78a031c8e29fc538861d14ee1a1c209817f2c2e15d26cccbd714f22a046c6ca7114fe29645088a2b069646521fcc5570e2e1a7c3b592a7101a1b4c2e1830f1329058604e820d0f0604240b480d90c86155c3928bbd0a560d642e18a8114e2007c82c8f8314de280c4ce8f751c4e07540d983f914f23e0c5008bf50416187452c8a77106a0e5c0b043f9959a43cc562420d82d20364321820d07f114ae3928d5687f32a0453f8f8314022fd471e420d821205a406c866b0cce027443993bb163e17b43b3803e82d302740b487230212170c2ab8829041a0bb499a835b101a1a7c1fc845508a2155c176880d1686003c08e852b0cd6548c01f80690636342668483928fcb16d42d980b508a254bca28800e841b04240b485c3013a1c8c414820d06be1e142ab87e51686366432186670cd6391400782f5023a02d440685b700d21a3c21c806b1b1a2b3c51f8a5716fe2b1a6c6cd8d14fd391635584c1304a1ea49474d998aae51ec2da900d24050f4e3fe87f3055a0b420b4c10907a6155c176809d0f0a05a45a193991b32199c3358a7f14e229e45378a77001e00fc9b7954904ba1d549c091c30e9d0f4e1e98a80970729bc5088a2b14ee290c341c2db0d05267e5508a23304629545628a3d1522200c5c143d3813a1e140848169041a0d9c1e98a710c3a29e45378a2b14ee290c0e0899e87a72a845628a91082659a2106ca8102120274392820d0b862ef42ab8d57168630a44398a7f07a6190c333866b113a3636c4682f5023a00fc1e182b1072621541cb8a0117ea590c41a489d801e02ec76043d387a6003c59c8f450aae16d41e9800f0172623417a884b1ef20ac49c0420d95020274392889d021208341ac8d571b1937362ab96d70c09363600f855705da20347ba93991b19366617693990aae3dd4406852b001d3636007988d023a14ac604866b188200fc5bcc2cd04850836106809d14f229c408487251aae227453f861d16f2280c7238a771c46290a5bcca6f14ee290c783934d1c464f9c3b18e4710aa319cbc1917296870bcc8aa489d90e62272106c109013a155c10687e59d52321c20f94e2841b027408481698aae1a7c754876b2da6) (ReplayFast.packedGroup 6 0x29e453d8a59142229cc53f8a6f0a4e110c7d1896f12e625c44a8898b1efa11cc23b868b145610140669037276a290a481c55114f229ec52c8a1114e629fc53b82e30d221d5c6978a6f0b92240c51584ef2e2a290c3f7888519be24ee4fa806b133a4f842c749038d22240c2a382e32ce202a40f8834b0b320cf44189177123218844cd92d28b3327d45fa89710b323e8a430d1270c0515ae2a885c922ca10aca76862b270a14cc24e44ef8b92308a0aec93b02ba36ec2b5855109de376c430886710c600443c687bd10460f640b986050bfe29fc3a1862f0b022c6453d8a5914de29dcb8a85270eae3a92430c66d0cde38cc0ae931b0cde062c2778ddb077636ec00f855110c20f646fa82b105561a7c40689db0e9a1d4c97792010bf2016c0a84df589de05746dd8a7f0c8637d42b58a7914f629645088a7314de29dc34887571a5d405e52c94331485376e6fa815d1dc20d646a688271b7a0044336866f08d2376c719d7bf10c905760ae893b87ca24ec45d946310c522ee3dd8b5482bb445445d9363002215ac2778a4314fe527c2b185db0786218480b85c91726209ca498a7b06860d7c0618a770eae5b64a198e33025601140ae904ca6c7208c412934d8b9a0d7a80bc551202e1734411872f30a63cb42c4501789de290c53f855106be209439798531e5a1644ad3806b0eaa29645088a2b069650ca45dcdf5222a22ec9a69335202e00726fad08d0cd237d443148bb8aa23dd4277856b2cf24d342e48823002219bc43083d9056222ec2c4858d1e9a5aea45dd5370c5617b44ed85330e9e20249c2849f1b160a2445d534dacf21544234934d26b31a7c4dec9bd2c314d362b585510e5e208c6ed8863223e1ef4bb483d9291e56a4b0c81730b0655126edc5511eea19bc43083d90562376c87d9307a24e4d043a750fb845e49540074ddbaa6e17b44ed85830e9e2024144950c8ad76034ac687a5193619bc2b587251bb61fea2b5d5292b1a15ac3d2886521f660342a8930705620aac88587711e2a54dc9a085d50b121734a4f8a7929f24bfa9a0d1270d8a1d4a98dc5cd243943ee87d908ca60f2d7c432866f07b14bfe53c8a1114e629bc92f8a2aa5df1c7c81b95b505ed36ee2e48dba97271c745c94d2f88862c0c7d187930f2225bc4b88bf5131645c46974c078cda301a962d25f08861ffc68e525f888607c41a580a924be34b2951c7b9263549fe2318160a3cf2dbc83a81dd005e10ba8e1c7a707f60582631c0d918c606da8cbc55d098252328acc7b90ea501c630285fd028601c21bec0d904b20df433783d71d8d3f8e006803f08c61f047cb4f2386b624426dbc1ff20e90df612c837d0cda5d3a3c2c7c1001e114c7b4437d84b203646348db70f0a3c8c1be803e9e8b47340c44f2381b21c143528db701b20964634803f04b203643df9599001e2be4728947a9b6f036412c8c690abe0474b9b4c6987aa537a3c2c785007e0df406c478584b20364352800f0f0a2db4a6f803e8f0b1efc22e86f884b3036435282588ddb36dc42846278eae456221bc4e5086d0ab6c02839284b3033c06c82590e1617dc1568ce7007e046c79142ad81b2033c12c870b0bee1e14acc8e070f46323c4f984392c720454156866b18d2003c260874b0eaa2a045388a7f27a629ca156cb6d055a00fa2fbc5110a2a1be212cc0cf01b249fc313800d05e6592c75a85f704b1189e31391970dda189c93f80cf1e8a046c0bd800f1b06305a7a2c80d019e0f94451867c98c7139c87146eda4fe033c06c86ed101615742ab85f718c6096612c8f2382f65f9a12cc03f04b20e545b682b90e22118c7cb4c63ab321bb606c97f101b2381c93f80cf0dda1c14631803f023631a400784c121665cac3a581b70de208ba631d2cf0f7209743a985f909823c8c8b046eda4fe033c06c88790dda203417a800f18c619ac91391c298c719f4af381608ddb49fc06780d90dda19f40b08b6d311a579a376ce07019e046c0bd8c69001e1304859972b1e8a1d2c1c7878d01b2130485986070cd6190c53886ed0872114c539853b0b3a29dc4b78971177e280c2b6885118c51bb606c86ed2a0931a60bc817b2e511bb63358643098208bc85984050c0e139421b8fe3302629fc37689f513de391c5d9885123cd0ab63dc825d0ea631a485542a9855a0aa437d42b3855e0acc37d527f819e036401e97f30a22145437c8713282a00f401d880b2b3217dc9cd5199949a2a9c7958a1aa2eb2ac452b8f2b14493d0e0e08a2c96bb2a8c8cc8ab093e7095c3b8874c8b5b003c26089f2819f036435280ce843700b47a140cf96ba0bcc10d878501b21c2c06783c30f46097c7ca837d0df61d3408a81fd0eaa1dac1c985ad072e155c857ca8114fe3b2c3278a7296bb086c067878501b21c2c8ba95992df10df625f87b716cd086e067964d0435094e12983928437036435280d916ba1c44382871325460bcc00680090436033c12f85ad0aae49fc08d83932ac21bcc0d8828703ca0df4c5145ad85e6036470392c5007e55442d692ce96bb033c95182f3043603645b692c501b22db408d803905e60f0c12f839325de2d74b448d8b0ea12d761cb887901b220941a188230aae0034a3e84b9268e2d74ab083bd0f1a4bfc23185cf215d4bfe37e8b6503ce544454088531406246c19c8801255e0b6c5288a47295a)) (q (ReplayFast.packedGroup 6 0x58844218847160205040a58603224e49a24eac62d008619a412786430aa22754b8e840514f213d453749d5a2ce18b43348643049e010c74a84b925de175c7f58b8513aa1a7c61a91e102963a92977c24f0c8619a442d91671d2a12e4260862d14f24bbc20291270d3e30d43b991e10da60e5c0d984f525c22912977d269010e024458097789d2b29bc31685512eee49a42028a7909eb29cc027c81113ba32444f289a912a2110c74a90a71a0e11cc8bf804f015e1ffc27a93a0a2cf4a2ca95503383aa08fa816c2cf03aa09127b1c02101d5074635181d10da53a96601803110920a1c3694da5914e34e268cd3dd10212dae1ab95249477293c1ce8acc849f093c3348ec716d6447c6d28a3b1d4a1c0cb418581296528ee1278da50d4a154468c86691c963b1c5b5911f0f6a010cbb48f630c0e18bca9b862b1e2a14c43a6909704f2003c3fb8f530e1e5c447878ac315ae28ec534969514a53c3e78788109ec756a47634da5849e2dac3348da50b5a3a9676386a50aa22bfc2ff95a902e647845b64da5849e19a47638b6b223e1544bb48da496d71ed4352866918d2552c819458b958a29548728a3c849f1ed4352858b16d6093c3178f2d0b5a5034b5a8ea4849f093c5b58ec7223e1ed4352855115fe56a42318ea5a3c21be25b5c551164e1ed4352866d0cde276c5b58f6308c65bfc8f0805b24cd162e3da86a5049e15442c58ec710c6447cbb48da51a32118c96f86f918820ad438787e702e61d34c2782550405369676395a90b5b1ed443180431d49162e3da86a5049e010c336866f2a56276c2d6931d1fc6162c6d24fe38f6a1a947f184c108c64b7c62082af24261f9c3a64fe38d4a45647b982b1242516b6336866f1fc61a943da89db2a56093c021855125de118c816800b0982459c2d652efb03e0582816c46307e640b47f552d790c6010c43e51e18d9206da88ac7c11cb1162e010855100161a9c8e18f692eee180c1f9858b023e58ccb8e83610bae04f407550ab90de1f7a5b5c66d0cde3f8c34e8b6b084a369283bcac315ae28ec534979b14a541365698d93152140b62a88de907e60fecbbb92689efb4dec2c44ea58c5a21f274dc69d084a5fe4bfd4e338a621fda5b5c66f0cda010c34e8ec10daa0584ade81dd2a562dac68fc1ff2bfd010e0218e9b1a3e19a46ee4d1f9d3617240218711104621b42a895f713a60d0cac68e330d4a1ed459386f90df6114c22b81ab001e016c7a980610b1e163424089db1d8e0f0c620816d01da29ec53f86c314b229cc50887ef0152347c4fa4e9b80861b6c2a88e9b0cd22dccac9846108be51a443688711c661a943da8b271d8e4c441ee8c4116da22dc53f8a7b14b24274751ca2b2f36290a74dc0430aa21a943da8e331d4619b43378e9b007e5ad4c15903526821d32751c7b50d4a3b1c3df911f08c64b7c37c959f056a49ca74dce330086154459387b50d4a19b433789db1fc61644bbb805b215538ce021824f8aa22c9c5a1928b05ea106c007952b049d3696336866f24fd34be17696f7075609ec1c94c079a7629ba5fcc3fb1ed11efe3df9304978321c48164b038f562d7a4a6d1e116c1252e2a885890b1e276c04393e282bb47d405491dd15ee4fca021c04302ba21b4066c5511686033220dc551083524ee4ce8c18883719b43dd84bf2a9618143559752819b3a6c9458551019a00fc355866d0f76552a188c189028a05242c641b58d220b6c69681c11b4903369458ea3001e00fc08e8c0680870574438886d019a004420d85cd120620a41ae8a4314fe010c5b9941901ae44dc21583108087106c06680110b9a20a41ae815d10e221b44818a4314fe0d0ca4f855106222fe453c8a7b14b229cc5158a6f2e2a110c293869f101a2f042028473129a252c5fa8c2f16fa54848bd8303060a34b402181b50d2e21fa188d78f14f629e453b83111455106e066801102ba21c44368551083616fc5b99419239e4b5c2ff8607163229fca3e85bf10520d0c53c8a7b14ee1a443ab936b080a163c253806b266a405a20dc15d10da29fc066801102ba21c42a8841b0b9220a41a18bf9160629dc2778a7914f62964348875714861fbc49d943297f3172406680110aa22c6634f94ec96071724066801102ba21c42a8801d279651f42fe862b0a661a06b3c92ac88370334008815d10e2154400f8a7b14b229bc17185270d0229dc20d90371c66290c43588850d3e4ab43de8bf9101a37d401f441b94de29cc5088a7914564bfc3ff841a8d0305744388a7b14f229bc52c82e314e6284400f80cd0d221d5c97f8d2f16061944326878d0f2622c4435917b07862c644fa8681148538ce7198173309e075c34f87770da538ceb3c855107b231042b582ab103e08fc0eb984f2a6e5ada6fac69f021e0464900937305ed26f634f85512cf211a44de4ddb8016003417b8f7099bf00fca339076963300442a883590ad600e40b995cb309e06b4104456bacf20f64620946a819b0574438886d0c8619a4336866f10b603342e6890314fe29ec52c8a431632507451583451e8e15ac53b4b1994b2154453785271976181c2c4858d2d320fd40438091224e2c64007456b8e3a15aa58cd20113c52b8e043858e920717342a8935501260d6cafa85cd06b62b8c0db8828819b057442d86690c8621c4436855112061a7c4ed9165003e) (q (ReplayFast.packedGroup 6 0x172c021890d0cde19b46db869f101a016c00789e30eaa3b0440889df1e9330bc7484db78cd21fbc8b3855124ce01ac00a85890b96010c48686431b6e2b445298a6915862b5c8c38a209b6f20444ef8bf521da013a3f7c0150aa236dc3f792552e2d1fbea9591670cde1fba760ca5314d22b5c6cb8a209d23527c56f8a4314b24dfc53f4db78016130474847ef8f6a1a9400a80430aa216249338b271b6e5ddc02d84c1001e1fbc0d58f48921b19bc3368669002a010c2a8862d1fd649a42e591672eee130425c8ec1121a175458090de921b477434f890d097547760358643223b29f453c90ed902227746488b0713be30bc56f8a7714b2290c9688a7314223e8c2238f2b1aba1114876962c9d832c9c3da805b001e00fcb7f848719c932fe383869d1d8132b62a88cad197d41c60e99330a09b1a744064a3b947629926dbc70719aa48340d087070d3a48346db956a9efb06047d34f0f85da4d5a672d5c719c93a46ae387309c67437c8f9952c92d30fec7c244d189a2133434247ef8e2a07fc3c286a90df5013e0278acc8e63114c201472d9d0a212227ac72d003a128200ac043002a29f2127c7572db10746ad1928b08364dc4bda404f9592293c532979d157d005627a824f008600543d2802303a21cc4027869f0ed606445148eab1e3a610cb62984e8e63154401d88f50c5e54dc3158f15212e14c43fb827905060a045888e90809f074400a804f0f4a13d4398862f2a6e3c543f78071a12e154401e84bf00e2003c3a78f8f011a4b9c4b441d1802a1e9427a81d110d523d69c785fd0bfe12e40878f151b4d074600a87a5049e010c011804f11ea074427a8e4b0aa205cc2ff8c8b8c0e3c3a47ac69f0ed6064483886d30e9a1fdc97382cd132107460e88015009e154440889df17ea1fbcb3e8afe8fdf0054027824f0086008c01f87a509ea1fbc43547318aa24e3cbb487308fdf154488f82ab2ed256a4317862b1e2a38ca167c76b11ea1b4a11cc5510c0a613c89c8771059e1fda0e8c4f5002a392c53f404f89ea1e9420d8b5510d5005627a824f0aa24d8c0e8937300220054a4b804f047200ec88e86072a6e160429196cc8a3b384c53b404f89ea093c00885511eea013c53f423989ea093c00885511eea013c021803f10fa51ca027c5510c5a48cc11c401583a2010c27a9373049e00449b187ef002a00fc0a984690aa220444ef899b1efa013c546851d26b22a22473c0a9069e472c9ff451d8eae520c8268e12809f154428e869f009e1014ade86d4809f1abc40889e512a2277c5fa88e71556299cb2e804f22ee11cc33f8521106a20c41cf89d091cf20444f2895113ba2c1c4e489df17ea239c293917b08e6110c22088b10f260f143e593010eaa46da473ce0b14bd228608c86048a3b20444f2895113ba32444d489df11422aac533965d1582315434882e326c207c40fa89790a3a477469992b8914320444f3898f13ca26a44a889c913be2fd4450852722f6239c55387570f963f943c888b091cf149c2218473080a5c743038d870c9a22c43c981f70dd5228640889e5135225444e489df13360be452f92ef2912298c221864d1a723f945bb8c55116a09b447394cc8a471a7c7604015808613d40e89373049e00449bd87ef26c61544566803f15222abc56981530a4e110c40889e513ce25444d48c8b131e5c6c23b878d0f221e4c20288b511625c7445086072a6e3cb43468263158a1a442918d2d114a060c00a537b8aa218b4a09938f2ed25c7220dc7bb097e2d9c20d511da71e17fc2328171174932fe2a8911c8527149cbeb8afb0d222e6c85d86e505265cf2645c9a915222abc5698443191637f4293868f197e2b12797d4231b921d54303874b271e17fc25c8da68fdf13d4127855115fe12fc038862b08ce14dc79741d1a6e64dec27a824f008621f49cd87bb27420744433911f02ee11945ef41d194de093c27a9373273629e440889e51352277c5fa93a10f1a00442a893b514b21fbcb8487550c0e4e3c2fe85ff0972043c08c8031001e074453b8dfd27814ed69b9937b14fd4e869b1975127374dcc9bd804310fa13d4431537b849e13d400885510c5a17fc2fe82390972043c919803116021ab442481d1072e449c40682d915be588c5215373a6c613d4ad1937126e61eecbda537389ea568c96b93718c5a1decbff536f90622b329b1c043049e13d494580110f7a00e472c82398aa218b411c938f2ed210b445e84aca6831a5cb3852ef94be299c22185271b2611cc826c607080a5c7227ac04309ea29f26e0d12708621d3c26f8dc09efb093c53c49d58eaa26f653c881113be266ca418a7689eb13d433689bd0f4a093c02180231efa42ac334866f0aa25c74ba789d49efb18bca9b862b0bda3c542988e958e9e09e43fb49d5902211a41178a7f0fe21d54b6089d5001d370615387f693ab15447be9266937b010c53e864314de26f43038d9314f526f633480431b821544b8e89d522ce19b433780430cd221f401f824f0f7a3d3443289bd0562449c97d874e9b832754321916714de20444ef8bf509ea3704303904d1b265e8a27ac669049e29e45378643080a13d26e0c0430cd215446e085d70b11370612786690cda19bc4ea91671d2a12e4bdf881108d208bc9338a7f010e02443f880310eaa370274ac5510bd527562a8862d13aa) (ReplayFast.packedGroup 6 0x51e479547ef95a22b0c56b87570fdd09062138f4b04c600440a9842b080a154440889df13ca27744cd8bf5185e27244d48b071922013c753878d1e5a079c74e88e70482181c0e484950b190906a4f978f03e228c4505894b147107260e482409e5b527c9e792b91e5a2b02120c36304813d2ebac984e9e5700442158427080a15442e59007129a00c400d90771f7e277c4f2899b17ea26a40278ea70f1a3cac0358c390c0e3cbe97786912f8a1af40e096bf2ece3d2c51c4f2b9f7e277c617949f1e56461c5264f2b9f7e27944d489df13363ef4a4f86912f8a1af489596bf073a5d9a753c6ad212e1d54a418a4d14c63cbc5624db7823e010c12781bfa02e00fa08fc043002a0354215824f13aa109c20e84050aa220b431685ff023e046c087800f002200c458086ad1092527c1cb8283050e20340d581bf06c608f4b888a431f0229f4689c81113be30bc72b8a77038228aa0dfc5510c5a30e4ad8806b1e6e5e4208fc551049e18b42ff80d513aa0054213842b080a010c08f8141037d32b6a418a78823f00c49b8811e93ab0054213841d085615442d68ec70d4a1ed457f969f16da468cb7f47ef94a629a45618ad715965e34a41424f8086005406a841d02ba19bc33697bf049d06fe53b8a7910921d540df424f883a10ac2028a7d001e27544f141bf9a3229f20aec66f0cda1ed4b7f952b001e11fc67240d5802a010c2a887ef037e181ca9b862b0c5a16b406a892702ba002c178808d0b1e16f412780110a4613344868cad0f7601c2656c53308d613d2486c1d51b520e5cb86906e899b362ca96424f8aa24a2c20d94be82bb035400a855102ba4034b8b415d802a035449387ef037e16b4316862b2a6e181c021855102ba004493485230a66093c01f8153099a1e34486849d0b0632b2486c439121a2b445618ad71596226e3ab86911135243640889df13ca27745fa89a9160e32444864cad8a4608bc25084f5001e075435682ef04aa0c9411381b0921b151448686e51062200434894891b6e2b02486cabf15921d5c9b74545958a315c56644cdaa6e18bcbec800f08d61ab417781cf04aa127458d8d12849f00e48cb846b21da13d20aec62d019903563f781bf22ce16b43169537002a154406a917b0022148c0ae94d10b7a454c2da415d802a1fbc0df85ad01aa002c2a884cd0c5a459c8bd80110a8a093c0ae45458aa2160c34d8605097e51f4486424f80861fbc0df85ad0aa2005406a84cd0c5a459c8bd80412a6e098c303878d0f764d8401f815325ee294c56b8acb155a2884b238445088e27d41a380a915ee4cc20aec0430fde06fc2d68551002a0354266862d22ce45ec020862f0c0e527c1278153195a2b445298a6915862b5c5658aad1442591c1ce86910eae27d44fb89ef068e23047f2891b12e242842a281bb02b932b695e8cac849f45ec0218551017e581403480f710d60f0c6568ad114a629a4561824f15ad32b6a4f881113be27745fa8b07195a5e8c7a58a4114be3cac5074cad955e288c52a8355166913362e58ae281ab1fbc0df85ad2a6e47740088523037e18ac2a887ef01aa57b400a85bd23ba49a429980430b5a459c316953704c6181c01f8153195a1e349b0843909ea082c97b8ad114a629a45618ad715962884b23839d0d221d5c4fa89f7068e4dac71f8ea71fca243c68a84cd114d4bde40889df13ca27745fa8c2f13922c1c648804f11cf527c74e97a3106a3d2c5208a5f141e298c47383a525ed3a76a4f8ad3158a29ac5578a2314aa239c85d83551d394d869ac881115862b5c56596470d224dd29acc9df13ca2fd44d4804f0dca1a44977cac114c63d2c5624cad808606fc303862d0fde47742a892690b5a18ac29980112a6e0054bec846b001e13d484b81c9050a32b40f392ef14a62b5c5568a212c8e0d1c05493f0a663246c9f952ef9022277c4ee8bf5160e4ae4bd18f4b1482297c50798af30394ae65578a2314aa0d54c0e51dd8fde06fc8b3862d22f503563f781bf22ce16b4316862b2a6e005402185510b96163c8bd8011163249a429991dd28f20352934c03b097e52328eec01100d614cc9a9849d003610e423593850982264c3c691dd20ef41dc56851dda93e20444ef89e517ea30bc4d4804f0dca315c9a8918794c62b141ce97b6a2f7106cbda51678c5a430602190178f7a3962656c3630479035600880150aa2172c2c7849d094e021c06a91970b6a11aa0dfc7ef002a010c2a88aff271e17f42ff84b928fa32b487b85d524aa427c01890172be656a40078ec70d5a0bbc0e78255002211ac860965b036212840f38227268606fc3c68a7714fa629453c501780724a2c08f4cad8fde32b400a4f2d94c636de50d8aa71297239c8bd490d88d612723f7c66d0cde459c3f7862b0a66243401f8015124e17b44a595370cda19a43de97a713b6362c14486a50d564e146d49186929754dc317869f1e5a480486087bd281124363f7894b008624343f785ed0bde54dc8b386690aa254ac3de97a713b61d5440486ab0d5a003c7c4806900d629fcb559016929700542e5952b0f7a276c356894a8fdf459c33480150aa21fbc6db90f70baa49549339777098212e4a3e8969006253748c3c015008613d4a9590ed801e094435682ef305d36de6db952a9d831c84ac34db78f7a459c2a892672eee130403580150b12))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x33617188110a76277c4ee897919221a6420593ef210502ce0df80b3019907263b98bd50959033600a8643251619a402a881113ba32441478a59019a29cc53c853b21060b8c05680af23ea1a6446040cd802a190c334928b00aa033440840b3816629f40e484390d4a4c743348643037e03340e8d8191029072635287bd0cde19b43348c8f1f1a3f8a059c0150cd2190c059887d24260ad496f843920de033453840b394fa20440df8a7b13ba3244334864303920ad496f843901650726334921314e62d1c4f3898f13ba32444ef8c2f0d4a1ef4945828f0cde19b43219083081610e47cb92df2f165664157950f0e9a1d4c093802b0ee620fc26085f927922034b7f958300b60bc40a8817f0d1629645158a43015e41b47d341bf802a29c20aec157018a4242066c9dd192202ce2058a7280e3316c8f240699022279c4c789dd1922357405780ad15e6231449e807f12c6134420c404f888a02bc0568ba723ea1d6c0dc8d4880871c5494c4023ae8a2a7200ac15d2a6e013c3d2862f1e2a425cbec8071002a61b42a880430046003c6d382f1011a01a40bb886a80870574a9b804f0f4a18bc78a90972fb203340388043002a15440e88023001e29f405985bd017216d2059c86b078605b4a478adf01665a1c0df8189942202a453940b38b96021c0594023808600540278023019a05743d295370c5e3c5401f852d097e3a520aec55115fe0334038804f0f4a23d401f40cd80e2010c00a804f004661b43d290ab0aa200e494580cd0c0e18bca9b8f150312093cbec876704a20b2cb60868f10121a7c2f987f7001e21ac1e181c902ba023403480bf124e54742028a7f068629f440a89df13362fd453b86bd0366359c6d4415d87760a340d9815d03c107262de85b30b6a11ecbe5415d82ba172c043904f1e4a02841a181bf102a294c5348c5d15ad06fea4f8d2682bb29f405f968700d2277c0358f48819b07ac00a80cd0086013c2a880710bfe4e3c3d2802301aa4a2c215840500725a94c36855104821634b4381bf13be044c4cd800f14ee5b043aa8cac81ab00e401e8ec70d4a2db2066d28b0072154421a8071aa56013c06a855100e2005487b80430cd2013c011986d0f4a3dd40ae841d001e0bc4046858d037e044c06641bf9e2a00c41658fa482bb15447ba928b0cd200542c8925521f65ddc3c2896880e3013ca95807101ab54dc2f6876680e3013c00a8043004661b43d2807106c2401c02787a5002a61b4021802300e20d8485581bf0776072420e842b0cde062c1b1823d02ba003cb60875514ee29e434880d51ce20b340fd84910485035606a8a7c86c33c5401882cb0fe9093e78a97cc80e301c40f5c04314f901c63378015009e072420e8241031642ac0df83bb03d6217c215804300461e94127823d02ba003c3568070849f005402781c9215606fc1dd842b080a61b478a803104a25e84146868f03665ba2120d32b200e428c00741ebb0da1fb416596c10062003c803818b0479072602781c92a6e17b43b3952a839354ac02781bf0cd2190c00a986d008615440e481eb1e2a00c4bd086a50d3e1644035911c80e30d8c1dd881113be2fd46178e9100d605442fc875321120abc3aa80711f3908f6089914083d707240df86690c86010c00a804f00461e942a88a290b2201acbbb808b0982003c672911c83933ae400a41bf83d6013a08fc3d710d5046623d87f680471c3401140d5ad0e1fc42c540cd9f1201a2059c0ef25e6006c1b04071847a25b415d404f802a010c2a880d50856109c02781c90482047c178808d037e0334008824f083601c401d81191e9617fc05980690c0e160405c894d121a0072038c03f1e821eec03895368837005406a8427009e047c0e481bf2181093e127878a837f00242a8862d246606fa0e4c04f002a035421385510cd219b4337811f05e2023401f87bd03924cac7c480690bf2044c0188fb5049f0a2c1448da8839354dc2f684cd1f6906fe04680150c5a437c8f9932b0316126c580411f802a035420e804f0aa25c5a027c1c9023e00540218551049e013ca6885bd0b6a02e40df404f8836010c06a81c90482101400a842b049e047c06687ef0022109c2a884930f1a1eec01f815302323d2c2ff82630c0e16044a6804f00364bda027cfbf13be27944cd8bf513523cbc0274493849e072496b441b8086093c0e4901684830054213842b0aa216b476386a50f6a2bfcb4f8240849f072408f8009002a035421584050086154431685ff2466539499587e900ca01645938b85092a093a120cc4116da468c38041c981aa101400a842b0cda047c337803f2516090402181c90fde29ec4de8a770eae29fa0e4c66d0cde00fc3de80150aa21a9459389db00b607242c642418cda047c337803f0f7a4a2c00480d5002a010c316932b048229f4a4f842b0c5a101456f9687137a277c3aa8c2f109206dc1cb824f14861254182806b1709093e1b18a7d105a2b7c4de875510920e5ca988e271486344c7c04241802a15443528b2700b62e140e4c47d09261be208fc24f023e154420d9268823f010c00a80d50856093c4ea8427083a10142a8811f1b6e5ecc00780110d5a3d2c01587ef11ce025c12085bd0b663964a26858d087212043c681ab0c0e07249ac8fbe91cf154400a80d5083a36dc007811f2f66093c4ea80430b96) (ReplayFast.packedGroup 6 0xfc43183c3223e523c0b6887d14e229cc29d81bd191e1bec23181e7086a29fc53b8a590c3a0b8c48b86b11422246419c8343303207f49278eda886b527c56f8bdc837b1a943da870d0e1e1f9c231874d25be047e0d4820280e702cc07d8073019b1eec982407394e602cc07d8015023e1ed400880730d3e1dcc81584ad0da2527c56f81b3080a20544ef8bbf185e29c46ac8607186a0e5c62640738166392c08f87b501f606fc3c6881113be2efc29d89dd192227944d489c913d208dc52c82e314f629e453b80cd126606f49e781f716961a447ee8af327ee01ca08fc0fb009e02cc21a911f037e121c008846b023e1a7c4fd411f802a02cc725881113ca254407d8011009e0f64902811f078629ec53c8a7714b25ee41718a6f2e66126c515448781f6013c35284870ee627ec8f0954c890f06fc0598435009e03ec1ec9205023e12e40b6948f223e0f0c352815314ee296440889df13ba2efc5838c9109163edc2438cb089172b7cac8981923e6586440588e52f09121e171853b1f6e0cec59a81e7015a2844380843908c6121c245840b0e2a03b43268a2b00d607a40f692470ae1047eb4488e50c0903ee0598015023e5d943dd84bf16ce5664b54860518fa045408e8031001e1aac07d44f190d64a5c43343e58f76218c25f8b672b325aa4c39883d04ae1d3a08fc04f0166047c3dd8b55007e14a408d97e707ca003c59c8c751096360a08fc0b3009e047c4358863007e12fc5b395992d52181441e90d28927376440a4243915222944438243015a472a20dc10706e90d8e35489d6851b076436c424f83b20d5c19040cd888e0332121c8b110fe02b496d40cd8c9a102a055c9a30831013e0598015009e03641be94df0f820ac45af8e5110c602ac2ab86a501aa5a3c3a9870510365cac26e878b0b6a17fc0159486815702cc01c8015009e03643e0837d29be0ad4146803d01aa484496f404f809e29f2034c00b1361013e40889dd160e277c5fa80b3251601a43de80ab009e29cc2ab8ebb078606fc431824300220aac01c803d14b229fc93b87552d825b8c3fb80cd2272334405080b52b2234f2121c6a501aa1f9cb4740ab81661ef40348e58814f1a74a6c40698166106c53d8363016600f494587bd00d215ac75d83c3056a0aac0df82b110c6155c05380cd049e124cb7184b90156155c0598011102227745838a7905c65ccc51584f115be0cec0508ba5048616d2278d1f321be624458f40ab802a4e1ca4b85d9016a2e92053c0b30f7a3aec15883c30aae00442788039007a1ab44f1950f0eaa049c4068f7505b229e456f881313be277458389e51392266c1478a7714860cecb9994832c1a029c20a88a70156502a1b1d28b14b1090e2e28489048608fc1b181d5163e437a2b5c04f14e5126e1de947d06c2532c24e44938e7a222a127c7bd10d6218c158824f2d1d033601c9197001d01a6059841b0f7a013c00a94df0d4a0ad415887010e9a10e43b98a7308b229ec40889e512a229c402aca6f1c1229da027c0150b2a01a4027928b00a9013e0348015009e02cc24d80110ad629c40668a7f1022277c5df91e50ed61a7c9ad40cd802a02cc0278069093629c42b580110b161a7c2cd853b0d5e16541478ad3102227944ee89c9192208dc066864d15e6371432686970d32220c05697ad1ac61b74249459ba2be33222c5cacd0d3e457c4ef96568ad7126c02781bf14fe14ec40889df0c3a29dc52c82e30d61126e05983d509361ecc435449b809e02cc1ea95ce85972dc40eb8030846f194492d4069809e1654059911529be0ad401c803d0d4a03546678fe2809f02cc165928b002213c4059841b14f600542ca82cb037e14ec9458055016620444ee8c9113be2efc58389e5135225444f38011051e00e42ed87bd14f2296453b86912f723f741718b9114de15ac17c886b07865ccc515804f0ca2223c4ac806906760d0c24d959080d31944348853b0b3602b4374823715ed013e034861f009d15ae171853b14862b7cb1f8af32c5a4a22278c039007a1ef434f87731e3a278cbd095d32d8a56647b6449b803615aa11bc40d046d124e328888f15e625044d693a90cfe5f5c85a4435816621aa20dc7b316a10d86a3e95fc859716541478039007a02cc42686db29be31a43e08e1d056a0ac40df853b051a078453b8a7d14f620444ef89e513ba2efc4e48c911fba4b7c21c84630b3a1944326803715e626fc3d086a501aa1d34a8787150eaa049c51587cd05822c4a146c00b0d4e0904380424faa1e20f4c3042418aba0feca4641e18d3a55ca027c53b1022364c4ef89e513ba279c65b8bbf135232444c78fd709a2352c841840b1aba448c34380af088e04c4848804f03e63fe2027c0ad088e11140578af7102227944d489df177e14ec3488fdd009e1e4c9e740b3aa5619a45398241002a190c336866f25161ef405980d90d4a07846d181bf14b21b6c29d8a7b0c3a0b8c1278439081625bc358909d22be29da127d03502c229dc388940f14dd0906059801501b20784909886d14fd08f640d95ba83d71a9438992a283c3005406c86a50f7a19bc3368669056a0ac45b692df0ea61c44a51415d8c3a277c4ee89e7184a2efc648898f1c6a352c20590830d0a1a1c278815c819b2b340668a6a80d320444ee8c910816111429d89e513522e44841804f00d1)) (q (ReplayFast.packedGroup 6 0x252e30797c8927b3bdc55d86091541249e9118764922f362cac5490d8e26209247ad1fd012621048f984270b25239e0bc867691cb114c20f84a091bb202440584028cef19dc008867c918b2114274863a800b0044002484b9142212c2b748a18a7a14ec552488b90222b5a425cef70c122aea3f8d0b115611fbe1aa82e128891fb634e87070da11fa60e987e78aa6155400747e18baa025401691ef23e6207c19147c1a85a00843dfc09506b61734a9980f48f0b0d74940476785da0c8c9a4809529d5078634e8705096a078239ec69f0ee6392439e85130de21f0c9b290888e7b1a7c3a5874d07f64d94b6987090dae068c4c895e70ab65862372cf83193e5c22340c80b221d19be2df932d224e5a62336c1ab1016202425a86fb0f721ce4bf5466990b621740be466580221d4c0d78f8f29ea00f401c95788ca316cc2db86710ce60184007803f0f7a3d72326c7bb0f6a119231ec69f24021b5c0ed81d329f6136c01845ad960233fa2cdc62d0c9229822b5d6f32ba515a60ac91068a471dc47a787f489eb076c36944358e1246da1f2c1d716e10afe15f88b0816713cc74387ca80e71d74930404f83a6273200ac97919660ce2008c0150166013c00880d906fa01cc76387b50d4a447c21a9205291e0f942ab863d2c3217fc2da81b30c0e171c53f8a591486221462e43e5802a004406c86a50f6a10d438286fb00e6013c1f28203035206843a68cd50eaa10145388a7314fe50ec8f2448b8c3a390453843e5802a004406c87b5086a40d41be80b31d8e447c1f28463009e0f6435287050df601ccbad81fd14e2003caaa95991c0a181c5398a7f14b254545214435802202cc00a80d90f6a218c3528ec7160601cc1be804f240a523c21a85570bfe16d4245881b0df510d600a801106fa013c05980d91d8e1ed40398b0307b2481488f86a5086a1c4437d848b2d1217fc88484b91016157c0fe81a903421d343c5802b05161f841be8a7b14fe29647518a76893715a452e448b98fa5cac805874c886b005400880b301b21ed4431837d1d8e447c352804f07ca523c1ec846302da4b7c37c8713103620749399417004203cc00481a114e23a045c143e5802a0df43df80d885431c4c6a64211ae4e1f820c8c3fb08c501ce00a801101b202cc3da8e50802329f405980730022064410841bf95422a747098a98832306fc00880b305421eec0c88e58877b1a7438186f8854306fc0088073002a1eec25f8c09255a46045b38115023a0e240078f151621084689d96791d7506fe00880730166013c60492ad07ca4812008c1bf0d3e02cc02780730aae00fc00897b309e2447c0b985ff2c32322a0dfc2110166013c0398557007e0044bd984f1223e05dc5d2843908ca162c53c968713ca26a40df878d29f21b920dfc011009e00fcbd98a5900e602cc2ab804f007e004427881772f66447c1088ba508ca162c00a968702e617fc4ef8bf50c0a12e4320814d024e06fc53c8c7d0542063c5fa8a7f14ee49dc171869112f21d8c3b08d28854305cc0bb9545223e155ca7a874d2c321d5486442118166013c0398557007e0044bd980151d8e1ed435283c3223e05dc0b681731cb243d42da86050bfe176425c8641029a586421a965f03ce4a52008c0b3009e01cc2ab803f0422122c00883bd223e05dca6d8ba50b6a2c7c232847d0a4601cc027803f077a122c0bb8ba508720a843c6856a854301cc0598557009e00fc1de81770422447c2458ba508ca162cb4389e51352392ca6d8b1f04c610e430381530b2a21342ed81bf0936586434782a10dca13d2150c0b3009e01cc2ab803f077a122ca6d8b1f0ef6425c0df8211223e05dc5d284650b16564430381730bb621342ca81531c9610e4131849b2c3255140358d790a7e1a3c00780412d0e279c4c789e5135213d437482a10b3623742808af68b3701cc0598557009e00fc1de81770422447c2458ba508ca162cb4394db0c0e054c7259591163e06fc0b985db109a165421c826309365864aa2806b1af213d434789e513521ba43c8953e89eb122c53c449bab225a1c4f3898f13be30bc53d8a790ad61e443c98a59111e261433286851f4e419c52143bd8166013c0398211091600442ab803f002a3aec433849b077a1a7c256902b1c921b4475a858b083e10a40d288bd001e37d431980b925610ef624580b31c96005403985571d76219c24d878d009e084401f81530b5a5844a7e8bdf0b661304a3e83bd014202dc0b8800f0b361764ac896870bfe527c27a89df13ca277458f8841185e27245838263313629ec52c82bd0fa229e419e81f714224cf452145ad891601cc75d878d087215aa2cdc5572c323dd43a188a1001d162e05b924a8ad729e4a7c8dee89371ce4445405592a20152245c0b3009e01cc1088e4b0aae00fc00a8ec70f6a1a94655911f02ee536c5d28631107a10e422c842f2c32569c56f881513ca0b3e4a88a7100ab015453d42118aae61cc3bd825707624e04588968b1d86003a039c07314f903ee5df8c2f2e0e15b2039c07301f61a020ded171181a4cda039c1bd0d3e005403980fb016629cc53882110022166c53f421181f601cc0de869f009e02cc3da886310fa1c0c16741bd802a03ec0de8210890f1e4ca40421194e629e4538853b14ee29641718210837b005403980fb009e02cc76387b50d4a) (ReplayFast.packedGroup 6 0x29fc538927715ea27d24f4c639157a054407b8aff14e51dfe34e870b077a27a451c4241966a1c2c4e28b470b46174c40f887110e6002c34e8bc30da228e401087550f021dfc3eb808f1b2a029c10180391eee0304075817f048224f47dc86871312261c5fa8bb31f0657a456d4b5191423ab25a3c41f08a62f0c51c45a3966a21c44e2869d0e163aac6df84250aa600c43688f55012a175454087d70b7e207c2e685911f7240d46c584390ece168c7c14b35938a1a743858d4d104a28e41f983fd1c5e33522d1ca0312e229cc2ce85a30a863d8257fca750cb2150c2ce896f12ea178c53f861314e12af656d8abd15462ac45f68a250c264eac68e4af5923625c45058a0f14be59cc68e4a0ba03a3eda4e2c69d0e16003c1788d0d141627144118a3915fe172457a4affab7e118c571820309692bd6385869d001e0bc468689c51472208c6538a0b0ba611f47544ae38552335a51cc69d15c52716505869d0e16003c1788d0d1d5628e43c080310da210a426f89c50f5a1ebca2c4ae399b60ef251cc8730e161a740078f5305e220342af8639141621c4033806300ba14e46868a3915ea062c0a883ad15c52bd61ad8f231e8a3d8a571c93d1f721a745388a8114fe4e547c14a398d3a003c1788d0d0072080c34e870b2379282e34e800f0ab638124f4ce7d0fae46da4e2c6fb0fee0aa410149b18e4a2ef2489c35926ce1bdeb5d832287ff27ec637803b1e3108e6a198a58835b4764a3a838e817327d44be8f7f0c1a150c2f185e1012f20c441a84cb025a550a02dc0970c862dcc05080b92e12181c731806b138a2f9c02d40b987fe27d204bc5bf0a9e02e4035858d0c0e1b9202bc5bf0a9e015c2c6858f09ca10c400583f31f6602ec0bc85b280af16fc2a781ad0c86564c5b980572bda025c1f9802d086106b60138a7f035a243c4fa8913131e242c5838bb3185e2a0434d85bf10520d0c2a78a4330ee0f3c53b89c314de0b6c93886f7314d06b601385bf10520d0c846806b035a1a6c43c801f1502290c53f8a1114ee0b6c9688307060a3c040d982730dee26c44c58989130e2fd45d9883110aa21443b086b307861e3445488e30472420453a42398a9e2d0c6048239311a391400749b194de009c53f907b0d0e22940c089b1079e4c5a37bc54f0ded26c62df88290686153c42a8a0312360cec19c80a10146079c5b985b7244621fc11f851111c60b342a4803f10c319ac53a46f78c0e1834996822790c229d20d6ca8101733e0c501890f14fe016ea4f8a43060a0e7452c40278b7e282c43681ad1052355c5de8027044e02e437b86350c5a1a942df854f101a26c42fb867b02f216dc22f84310b1e016caf649b18b7e153cac98b7308be018421895ec926b19246c346f7817206b46ab8a0b10da16fc4148027044e007c5de89b10a9e4cb47319127147224d44ea83f308c210c4016802f012e508402d867b00720b4c37b823e93ab153c2db85b302f2275249ac21f126a10c49b48f28926b00b401780970012078a05cc1ad1416009c05c869d085a109449a8e63095a075c0e6977c926b3a3441e8f208b3707342564027835a355c01380b9085627ec2cd8e631147276c78c459b9d1a075c25640b9835a282c9968e8d107a30fa013c5bf035a2ef46ab8a0b10da26c42a78027265a163c7f595ed0c6a3a3434d80090016015cb9d8b730872539c32189b30b35009e0d68d570b7e2ef450589b101720b245c3845510da2dcc21c80270cf605d41ee8427083a228cab3980a91472dcc32182c9170e10e42cd40278c860b24213886d0b7e2e14335869b004e166e5408bb1140635f42cd8a6714c63164532459ba03a29e453b8e1514f5009e4519567004e34241ef40b98b7e06b45de8d5701722e14316916302f23c6205cc1ad1aae16fc5de8829059210741a18a0b1362153c49a9593090202e401586371cc659b478c803905a656d48aa40b98592109c49a959329ce4bc48e7841d10da00c44f494210172018401f859b108234241ed49e98b7e153c00780970b1a20f4b59459ba5e2028443694210172018401f883d23b22a047da878d138a246c5018d7315fa166a49ac0a110da16fc2a7864302f23c6405d867b0b1a00f442083df1c422a045d8872d94060ffe48d89c4859316fc4f489ac835b282c38f87290e2606b4a83854f05923a349968e630122021c01884e70842003c5a1872c859321b42df854f07fe16dc2d980b5016e00ac58082c9036e3faa164c02b16023e7c33d850d13660b221ffc02f26ca468c4c2932d107a24d4b5996dd07fe003a129c2f304a524d601791a3265a20f49b282c99bb624d20d6c71314162074394886d136216fc2a78ae3265a26b47f58e8d108220f4bc48809035a2dcc2db8f7b26ca1d2a0d6cae3265a3a3438985bf0e5226b4505881d10825e2440481d50a9e007c0d68f5510da26c4676803904120b2411d4ae38e261ca438f89e993d227ea51ccb850c5a42e24fdc5bf0a9e27ea505c5bf0a9e36ec846882726361c7c3898359135a27a44fdd1bb16e527a62df854f13aa276e01d817918de564a4eacf190176163400589bd8c6a10c24d8c72510e642324d6c54f0b1e57b402b800b16e65abc2db4227a62a2e646ee805701722e1433d8fab0a2a089cae049858b9a155457149698eb24f1a220c1a1209110f621e844115e9))) (q (q (ReplayFast.packedGroup 6 0x1e3ca7489a684830c4c120864316062a021b1c531005e0b42120c31315020d8c0088871048232ac55242418e16090414083630e5a1eac4388ecf0eaa1fd464d86a5242617dc15496f48e5b21c400889f51c8e29cc614908d1cda29da1b1c363013e0d6c508436386260a043858a81002221c43d580a906c629d4959868512de14645fa955d0fe50d8e4c5897116e23e8a189c82d013e0d64426897f06260d8c36d86430c9e46121b1c84d013e1cb41ac882d12fe0c4c2e4933506b60d0c140870b0fc620d41cb8b911406246c35287a30df6079c1b18abd067d0d8e2e48c3b013e4cd41ac82410e160d8c1768009011a15545a8858f0b1a4b7427286c5805618fa1b1c2ed0d4a1bec1b18453234a0c9c04a86c4972321544288f8307861e3417686a51f522ce67b8971e8fc727d44fc8971131e284453992d91dae3e8a396c09f06b220b4426897f0626172461d933506b60d0c385854f1b22377422c8b99262a14b43f186ff02f25354620867b1e1e2ce2189c70b0502027c1ac882d109a25fc189872d17aa2e4467386a9001a0bb44268e070a9e41e482481a917ba00ec23186f90f1a2bfc1cb86ec97bb06a417683df1daa0e541d6812097ab15541974b91813e0d64416884d12fe003c2a9832f06252d5e6f28a1a96a335fc6d44313813e0d64416884d12fe0d0c189855116732d4459c8a5896a30a0438588310eaa323c35287a3269e5e5a59cc84d157a27bc5fa8bb318a20b8c4268abd14e616fc5f04313813e1c2c1a19093109a1a943d186fb1f06079c501891b1416296204fcbc1013e0c4c2ead09315010c4e2ea85570e160c4a2eacbc108ea027e04f8a7117822a041408d2514fe0be42ea8961177e391c5d9898913ea244e71a8685106220d42678277227e49622eac5d514e61c2c120828122fa349404f8a7f0b862ce42ba891300d628045fa8835072e0c8c17782f12bce323a59cca7713a7104c53749138ada14f47c1837d14e9175638582410502027c2ea8f23191e10e45378a7714e2102c2098783a89225ba362cc8f0f463e5493d8f928bab349404f8bc10b2a0be45408d610baa29d44b8837d2305027e8be85bf1782027c23aca730c9e2a0204fcd25178229fc540870b05022f04692917d104a4f542df8a7313a6007c23a82f90d8a1a1c342878314022fd441a88310266133c04f83672a851e0e17c8f830baa29d4396c551065d1b161408989130e2fd45d98f8305da20d41cb8f71122511d68be85bf27aa34945e082f908ea2a0453a8a731f7217562a18a7f14222e446ae4475a2fa1c2c12084750f4615444ec85d51412003a2eac5510b7e00343538f690df60fcc22e85d50d8a19dc64482ed2e411b1601c820288eb09044ec917d0b7e274c38587a317f22d5c3d3935c865f1a94703430d9ebe2aba140c70b05020d645de8d25061a16fc49e85570627323c22f9796861b0a041ac8d2514fe0a043858bbd061a1734b21430d85020d64692830d065e0c4c1be893c8627181c53f860d14ea154459c8312865f0a041ac8d252e5a1c2c73e8359034e13bc00f809f94222a045398a590c9e02a465c8a03123625c404f94b6861b1c2c14081a706b2349473e86431f1229fc5088a8114e618740548a7109de007ca55830d157a3e0c52c8a0305c6246c4b88341013f3e8c0f38439013e1bfa186c6750aa20bb440686a7190a003a140c60708ea0a0453f801116a10a06303847514fe181c19782810c1a0c321b1c6f90fc61292186c70b14ea15442c4830d2f2e1a9c5ee430d8aa22822140c607065e11d4186828114fe2a043068da90b7e17345088a2b14e629d41a580a90c9e1544189872d1f050c4e176880d2c965712140c32f0b7e1724385860704820a0400686a70aa633741f9944085031a9482493c903420a041448e8f19b90c3619785c90b7e0904385830d103e1b1418f8313050e275c1b193c9001a4122362c6a50e16181c197830d103e09044ec86c5062a15e440646c5864a585440582ef0b2233741f9800e861b0cbc2e482410e16209418d830d17aa1e0c97d86c5001a2f761f98cdc8f071e0c017959d16912f56197860708ea499c5d2ca7f16a3183453a478387a6137c5a4936905520b4223ac8732b010cbe303832f277a25fa197c607002221c4197893c817302e44bf82410f0611d24bfc0b912fe24f412084758e162f5c5088a77145629c453a853d191e10e422c847514dd25fe38580b912fe155cbcb40b9974a2d441be8241055a3ee417c8a7f142229dc5408a7114e629d47918a6f082647944b08e47176602e25d2cb5106fa09041568fb905f2030c53f8a8114e629d46b08b9192e2280c05c42ad85da21cc99083af108a30acb93814305592d463858a7316a22dc621c8c8e96a329c455e8a810c9e31445c7840a968f19642054b3597da00444504aff87260e340b9928c95eb0f0c1c68abc91432d444508a94957b407452c433f9f6e5c9419f4a399ec22a924f4ca9108262b12120c24103a642f2245c48b13d23adc51c86430c023eea51cc77f10a127a6b7b8a7130ea28045fa927714fd27164198a7e8eff280c2d1c9711ac1122e2028adb15462fb42454241938a1dfc22f89c50efe0fcc5e18b350d3a1c2c36887d7014e080c01c81e70f021d5466a887310e210e42d1824122fa0d0c1ad8319063a3ddc0c589e9019e) (ReplayFast.packedGroup 6 0xb8c52f4d6383ce35ba6a4c6491e0e350e6729316971f4adc5c792ba9927196464992b69a7f06ec00092d1060604dc8114d299502349e0088a7484c729cc32782631797168c4c5426394e2182453d8a730a762844327949d2f9e1a1c0c08bcb13f2281c4288ce519fe1e3482387c71f4e1c449bb82630df61be453f8439081625bc5df89751a16178452184a9010a339e805875297972844539864f14e218243438bcb127245ac95d4b6b86ae006c39081d916d64d1482c8cd505e25c122f5d5370bd5339642882a310a92b763908c5e93b3149c3068e3e929b1a7c3b988430da213948f847e1a9f2238a2bed67910ca145443344e79d1a15f4aba43f1824a09fe0c5815084b3139c2c44085810a1f8204cc4131425021612c86db013209fc439886d010a0bb41d783f113b2007456e8ce51a12306c61a87730d3e321c005805d0646207440f83df0da200ec4a68ce099cb0bb404c8067190d2b7617680990ab6321a12cc09905da09642ad8c870fc10966539827f10da09647dc8099010a0ebc3f08a8113b229d453c869d1c0a019c60d83c30efe4ada4ecc09904fe0bb41d78555011a36a419181db103e3a342c647e18fc209fa12cc0990016002413f886d04b2154469f409984fe1f8404c877318d524a62c4858d09ce2b7204cc27f10da021417683af107a339c97180990423095c74640998422068c13d800f013205344ec83230d4220749c586d08133003c04c803106464b74272881d125109fe1d7884719ca09fc0088ce78c5a0962672c3af108e335c17680091e262766015814d25b909fe1d78845108e13a466b82ed25c609fc7468031042205340d192dc810b0bb41d7835b26520c84191837d011e0214608827b0062276442284e9108d276617683af06b60c8c042832126520df40478c110346003c13d803110da30346728fb9160212dc355874b0f1a21445018e4705da0ebc1ad8323011e4ca41be808518220c840d1827b10da339c01c8b01001e1aac0188c6b09ca00ec43984b70e961f0c693881b0da2181c67288a11f7201ac4ec4d27a5022fbcc024ce785da048468483df18353396176835b0646021400782ed0ab23dba608c2ed075e349a606c86d15012c8e293906a93b3276454b8d4b15492766503898f140225d45018e4705da0ebc1ad8323011e01ac19088730bc603dc1c9980504f65e1401884e509c21a1459185cf13b12c8e2b7802293b3006c9fd47e190e621b417683af150229ec3f0835b26520c8c1be8a7100d629d430486490a7a33946c38a6f1e46411c59147e190e629ec4368a81075e284467387e114ea1924606860718d630444ec881f160200b401580952dee077c731858d2e1e29cc29c8ecc93b30bb41d7832106462764c0280951a4f55bc75f4c11875e0d643bc87668fc30ebc4368a8110e629ec673862d18d60bb460887e1160130463168c6b170a02545804c0d875e21b4540887314f6284467382ed0c92349c6088a0112ea178c69480f714e634246068c1a982321b4540887305da215467f83c3101a5c3c60880671a7b154c0074d29940625c46f24d2790da2a0432483af10e629ec67382ed0a721ffc2a18a73004e203400e8a2b19fe280c5038d7d131e12c45398d2514f2411c6c44d258b7e11643888ddd1a273eac5b04cff90a21a948234ce794ee0bb41be8a7114ea1824324853d19b629bc67386850a3233fc4b08bb3126e499267fc56d0ade10140358323266a207440f84a699cf14f43048ce585da26244c38cdd92ea2ecc9324cdb8c1231ce6c38c731cd1335e1d78b9499a341241fe86fc999f1b2c7e34cc9860e0c0c09b8277125d32ce268856c9963319c3cc84fd0dd5327e40187ff1b12213cb9943778ee61a7c8ae433793ba2c1c0f8834d13ca26a43738801067a0ce40b186970dd644cc6488895066e02a405691f510fe463c7ef4269850a0b4a125c3771d3e09a41254c8d8a6a61c2645d0d721221a1a374c6090a7a2f1a32bc6570a86341c2218df30cb61ba2644ce190dd5321695d8659204131f62a186591bf531d64c58e4723d531be0f8834505b602a49628d7127e531763be8d42989b00ac12b950e987f30fc413409f86b2027a61fcc8d105130361ee83de97f3163c2728e6295c711642dc46e9815a2d2c37586e90f2642a23d7caa30c3a2b6a1b1c7fb06c6575a2d8c6f9100e5804ae3444d95c60aa43d78e7e854316c40bc81608503182429e8d9f21b20a8436d859505022a245638a1b146a149c32480131b0e262c4c48e3712ea42fc23b85e1081e101c27b844d1f8a25125f6c0790add0a06304853d1b3e2fb420982810ada28945df86491cb52fb686c8a6e926b15bc206932710a10a06304853d0826149c2b68967177e25444c490bf126a28fa05cc28101712f9e2df835b0f7e024c9124bdd8d3a40d45ead5030df92e460ec86cf003a129a5a8c4e5064e5c9c2c3863a936f375c40849279b16053c355892692ff362c0a786ab0dae249e27283f51b5e00c23f1c553084a16446c586d68e5b2fd45df853d253a20c42b68277026e134c452888d005223244a089b70e5a1f8c03f82fd124e25e23f1c003008e4e72396cbbf0a7a15b426984130ec913e600180452b5646d427c84aa8d03153c7a98679101a381c00784250c7a1a021ffc5bf0aae4cb42c689fb07fe3c643358dfe8627)) (q (ReplayFast.packedGroup 6 0xc424682871ccd2d462e1871108b218a428a8e2093db1c644f648939022224c63f4099813228520e4c7730d3e41940e48b5097ab2f5437c4f7d8d0e3df434248c5918a211a7c4ca491fa6193c0088a569ec33d847c441ab83563ae26bac6451ae9344e34e835903b210d412282851a2540867d495dc999f333c9004d91811e44d2689c1d924412d866898b610b6616e401d951e8a13170c38e8d9108b222e42848b60a02f0034351948a988f1924623500da8b61e9c6c750078ac219e27f1c3b71805353638f8d4c9fbf210c829884499af1a8c0ee4b5196a22122044c2f101120c9a5bdccd70ee64c7c5ca8b7b029e18f27ecc089001d3f1e3c484f49f8b1a7483a882506be43445ee91e708ba5ad27dfc5612ff13ece28a86769f5b57747034f9f9f3e0224088914718353e7e1ad95ae9f3b1a7c3b59050892b1c7c82c8eed0daa125400f4f898d3e1dcc5ca8843029e00c4143897f1b553e0634f875128b62644ab380ab18693dbe35287051c9212b43b980852ace1b4442496d30156456a7b6c7131aad3d863bc884316b213941bb4f5fa2c234240d797f6970300343549048887727e44c78a2515262b542938551068e289471b891b121e29b41ce82dd05f22e0418291c700d61644202847908e6032c21d843f0d16165c4719175032e58ba7a7c5c916313d2e34f86d10da6516c4c88f499b1e143c3a642f58d3e2d0c643907505ea10940074f459052209c39188789bc312d437e90492d6a43e25aec00d0012469437986d2965b2cb452b48ffabba413235bcde113be30bc5df807b06aa1d6c35b896311fe200c5ae46b780f60d5496886b70fde0c2c09d920e9e831e44c3f87ca9e771a4434a81f89e630bb41c94f2f86ba08fc00f8489092a2372796c2e323b63eda795c8071e531d3428787509e4b1edc79d4f13900e15642ab84dd8e9a1d4c26e84c29e1f16742d086451ec13bde272858e9db7559c439863526413b5e2e6835b012603c2768d05f259931662e7801b0e5259dc768800b28ee00ec2358b6083371a4420684151afa14f4629878f18b2238c428819b140225d48da85e100a213dc7ec45d585ea4efa24cca8d15222a244988a8a81570df431c80850156290a131ceb3003d02ae1be863904c621cc53a8a7b06fa181c31c826310e602ac538849910da2a04849853d0baa33fe6858a108bab25845df8bb31312361c53788511ae633fc3c683ec893329c4055837d0c72098c43688730c0e0d7445785c71dda4a042ea837d150229d42ca84991ae53b565648a8b18e62afa24cca031c8e12645468e691581126629e8a0112ea1784503898f140635f46c38a8915161a4462c89a311c613dc1f582e1093102ae1be863904c621b40428607015629c47dc8cfc81570df431c80850156290a74ec393071a05cc1ef4dbd94e629ec64bca6f1aea29e24b5c78f25f102ae538837d14ea0df430382630c7221cc43688a11f7202ac4b7898914e6167c34380a102fe3b442588a7a815729cc4ba8bbf05b60d9c1be860704c618e443688a11f72210441e80851ab22c94b208405150225e48da85e10d1e03dc25484c90e965b746aa878d1642321453b80af082602aa131ca7106fa18e40428e9d04c625ac64b860706fa18e40428cfd94e6290c5978a10992f0df431c93ed04c525ae538921f148629d450891eb12d624547bc83970eda211260eca7714de29d466d8a7a84c729c474e837d0c0e098c60e921f114220ac90f835d14de36f464b84132c3625845df8c91131233f46838ab524862b2267ecd871555325e5538ac11aea2afa60ec26314e23a741be8639010a181c60e8e2d192e290c67e8ecd8a7a29d267ecd0b12d624547bc8397108a1d5475d8a8d159233f45ca8ac09d77342c5df89890961325e50f8a191426361c4c58e471cd2286c38f9060983b29c474e837d0c72021460e8a1098eb266c5df967a983b307453942638e262434411835d18ea174c64b82629d731584b254c978e261ed471481eb0d4a484c0bd8c96815725d44bc91b507d2041446c893f0156221a60ecc1d1485098e1be8a8104c629d263ac37d0c7224341ae8a711d3a02143038e2d14ea29ec5378a43142231d46c34ead989e2d54753cc4f10ce55c47d64dc795062a5c54a88a12486371c6834ea3a8e62d5274ec6431d3a218c74fc8bb10cd3a765408e9586fa424a748c2db1a813a3e3248db49d030b6ca174e7f8caa450a068c0d12105212e4b88e471142212cbe34e71a7264dda736c20729912f662ae8bd89aab097c6aa4e5d8f360f2c4294e598c1a392e8d58ece9c8b1a5c8454cdfab9600e466f4e418aaa154c00788071c7f10ac7604e2f82d6054215dc03f040255f43dc82ba9c4316dc15085b298171b4c36881db1815387ec0b803e9c3b17dc0b04df58e1237d270cc6a50f6a339c96f4e158d4a00f43db938c9bb31a9426e94e71bb138262dd85b508b21762702c17b1cb937ee352803f238648226fac69d2a49324e2a18c929be7277c4ee8bf5176620c4a9d8aae9bb31ce437c4dc58b2616442a785d69b6f2f447674daf821e180a5aec13b1c3d2cb659a8ab116ba2cb48984da9953e184c55c4c09981212fc33385570bfa050c3db86a51e62264ca068b011ecd369e35291bc9b4700445524d838d4a3e4a6bfc6710ce61164021803e9ae35ddcb1e86029acf) (ReplayFast.packedGroup 6 0x4d2a31ecf5b144912365088a4306a228aa20bc20f141d08ce2a78557100e14e4aee8233082e3a8c2a7848d0aae18f41bb8a7114f253e4a4f8a2e9707208c93e882694c319c4a63463d8aae153c40385392bba08cc20b863c933f27d468d463d8a9e155c49e85390c7a27d4a398a7f16aa5c2220bc86d10ba24f420b89f514fe5c2412f8e4d0e99105e436863c813315bc2b6807b080a026420b8a1a8d0736b494e463d9486156e723893d097733fc5384233846619c4ae44233891a153c2ab855b0ab2577429c880708ca08cc433886b10da12ec2dc91cf2fce16be49c85a794e2284452191d314e912ee438886d003e207c40d87bd0976337c8d281a9048a09a41698751005e130a25dc93d14e228445218a2b17060d4416d8b6f03662f1a119d5dd1016201c2d38673007e12ec4328823104e3e64119835e897719cc42d849babba55f4789448f8f765efa246c48d1d4e4744763855b0ab216bc339885b2dfd1236aee88071956217424681fd116d1236655885d091e155c2a7886d127a217c438855b06be2fbc4cf848d16aa0f5c23080bb0b711236341970913ea391c5218939091a126c9178a10891f201c40d85a90df10dde11881b50d3e1dcc1878705091e036431e8f6110da206c530873d2bba15642ad83772da641944c88f2b0e9a130c3e1802d09b600e415c81212fce12ea1bbc5592bba1dcc1bb934b28ae33847428c3494c31dcc34f936506ee46e43a5473d8b6616dc0bc8f7b0cf614343a5463d891e0c3c0da808516f621b440e881b0e7a4534aee8c870b6616dc1789312891f0c3c3828773036a16fc2a78ffb190e21b4247932d135a3d54042863c891f1c1434f842513f6018400781af01761d443a680392b590c3e3b98231095a123c44e85bf0a9e20a4643830f034a5ab4a718b851e95227634f87730da212b472496d3010a456a247c69f0ee61b44256842508460fd472480851f0108c6013871f1aae123c11886a10b36007c81b8773095a1b4421183f51f01166e2ac800d0016170c22885b30b6e05e444e42318e3e166c01382311c9128be5088a4314ea47ac29e91a6927322145214231891e009c0da80d90e3e355c75985c30d3e1dcc25686d10462516c21494e716c1098e38f8d57206e0d6413148f1836612b22cdc69f0b3522666068e2c8b371c7c2ea859b001d1f7e50e8ab520b6293a247c0270d3a123c2ea87df001e5424439c1fd17191f7e2478085004e1c7c055869d001a156422f8f6916a21a747b78773084633ac86a84ea891f1a7438f8027091e40d45b295dd16a23922247c0270e3e1164724448d94c2297450791eb14810f4e17895e717a90b2671e8a7e855b484c714817b0afa19da0dac2ad059206d4539422b8cb229d20dac7df14ea0ab41e9872504561c8c01081b505924a0c44c42ad855a29c2164c1b50a9e3f4a0dac1b507a61c2c43982c9055a563c54d41b5859221ccac782c9010a0ab40da83d30e461c941158a99150628bc50a8a5d091e1a441a582e324be3cb454a8e61173d0b2615681b507a61c8c38587251bc60b2467a8a83145e2a6c50a8a473042123c348835100260b6c47842c9855a1f7c1e987230e1608ac7ef8a9b059224e42468ecd159d3f7ea4f8de3055a06d41e987230e4a1a448118a83145e28545239821091e0d447ef502387a61c2c391822b0592378c348949f0e4a4bfa7efc01311e1378e15683d30e461c2c392822b149a28d45448abf1532286c1648c6f154d11c61758a44855b11c473083d30e4a08ac6f182ad1272190c9548b5307ae388276dc8451d0a3f7a766c9390c86326a6f1c4711cc221cc76d48998c8a24e2238c3d30e4629bc3ef8a7515023b3443984711132104c04283d30e161c945158a7914b2378c5084ecd88e2226404283d30e1621cc6cf8a79150229cc52c82e30d221964b534899845629da238c3d30e161f7c53a893908e21924567447187a61c94115882d14ee28ac521841303e20d142388a0b113106d63ef8ecd036a29c27b1cab50a7a2a6a519ca870a7a2a0a2cbcab30a7a2a620dac5390fbe0f4c391872500421c2c1158f630b9a3f4c53992830a8624e45598a3314962ad42cb834503693f4e2e683d3045621cc6cf88271272190c5b98dff01ae16342c7863523453d8e43983d30e461c2c11587250fbe34b4539958f059127562d985b713aa05e478c858e9a5b200c3ff8543150e28cc50c925f15692e7ea678aa2927308ac53b83d30e1629e41e987250e4624e47308a6f105a2e7c5218a2b03e20d145058a59113233d4c4b4b9f94860f4c392872314de11c648e89a9112a24644cd8691145607c469681c1068a085c2388b9e92730f4c3918a6f045629dc53983d30e1629e41e987250fbe24e422186911a5a28cc51389ab8a86465249cd03f135624e468347df87a61c2c43987df01b13b6e2be8e210f4a399a67ac8731db633d2341cab3150e28cc5258a190d062a5a733c86502f6218a710c03f0cee1ecc5af4b4982f621921e9c76d07a51ff67b185d2891b2aa432c8ab489071f8453c43d390e6210c422814f10460f4c01882830ffa2d242e484831fbe0044647809c87a721cc0a7802f0c6a13841e980ab1cfa0ee2115c8730e2e1df42468825108621140a78283006213942708e6704560f4a246c77d0e2e21cc3fe88231086211402f814f1692)))) (q (q (q (ReplayFast.packedGroup 6 0xaa434f87770e0a2b44900812703d600fc087833f02ca174ca8485571d6a19ac16c89810c0a17fc5b7800f0e72181c0a481b300c222dc0be81e7078603245508a55144605a41a38be8819320c44fa890f01922a8c5128e8114ad032641889f9131e27bc49189f7139227d448d8339068203245068a0f143e284c1488a1481930d1c0648a51247e29120b2c76b0ee600441ff833f019e1d5415485c302ca29fc0f381e0867f21e45cb41e183c229b43d78aa3144a295c44b8ab083c3078430e97310c9e124a0f0c83113ea246c0f08f890c9e297c50b83c9068e0cfa0f0c83113f2263c4f78bb313ea124c407916d1f0d0596008877307fe1a7c3bb80cf0e0a2b443aa82a903d600fc9139201021e078437e878d0e7211f47609599216618143038643165a21445018a011c8e2fd44188164857701ec6cb42a988760ffc3b9876b019e22441548011057628ee43c90d085770044b6742a9912210ec00880cf2d9e22441ff87730ed6033c3bb869f0e0a28ec5688b6d007e0acc1549159057613048f34ad1897e1edc67384b4947729ec0088c0d2d865a04b63864f215a5bf4a298a5b22be396a448c43b07fe1dcc3b58755112228ec53f4acba402043c6d785ff0e7237a481a4a8f897e385251dc77300221dac5478a3b15b12a3e3b980110ed62a3c51d8a9e951f1d543b980cf0ed65dec4fc898f13de248c5d989f713921dd43bb930b01864804093869f15962b445348291151e3dfc00886431e7a155c2c587cfa54617c2148c61d0a4e361c34686550ca642443cb83cb0f9e0a44c2f4acb8ee600443b58a3b90f22432448ca5114aa294c5238c092eb649dc30e8f892dda291221dc7730eaa10ec52a8891148d10ee3b98a7f019e1d5421d8a5d069250d221dc7551af50ffe3b980cf07fe29fc3aa96cb24790ffe00887730ed6033c3aa83ff15a62b545688a6714a20274a11820f13de1c7c67a8bb32cc22ec21ffc0110ee6033c3bb920107fe10ec00885512a6e02445f38c390b9a17045478ad915960c4c55643ff87fe00443b980cf0877036454f8ad715b229a45658a530f1e187467943ff80221dcc3b580cf0eee1d54a9b8b9f0aa245941ff8011087629945668acf1476598c623443b8aa245940088bd914da2b6c5588a57284610ec4fa4bd98aa245940088bff17b2305a5ffc78f2cce2abc5488bff3021305e5368a5b0626297a5ecc78f0aa2459457e8a01140a2fd44e494231a7629125cfcad715b229a45658a530f1e33c4a114adf9f7a5b2c4f84417882e28322f5c551098210942f5455f95ae294c56c855f14d1124e52e8a4715462e7c249480f94922ac452f855f8792124e1ce8eca819f033c2af837c819f29f42af897b00223e04067864324021d545388adf09263b2c41989f5184a5b6a249c0110c861d542498ca32d79124e08a83971aaa00443aa8bd902f6124c407867d007e155c60b8f5e97b30e5c3aa8391071e1d0440584930c052b7e9008f8112f604543aa83c317b20e5c1c8838f0e82202c301860715be36ca5ecc97b0eaa48f22afd201022a1ddc2af497b8ee629fa2afc5512a6e180c260811da9c6321a067cf812402045400887770ee61d54c2780cf023a5f9c6aa83c3072e053c2ff855714fe157c56c96bd102a1ebc6eb455f9d963cf456f89f0823b480408a8bd929c61ddc3b996e7023a003c6c5814d0abe25ea7c0d201022a1dd49a38d5530650476b739599097e18140a1811d006212bc0074c118a7630522f8c5f1007d02360a68e8d0c5a023413d8c108acb1ffc41885650d712ade2ca8645156e598270cc6a5132638627bdd5e52c253b5e34386071f8105764ee815d176633926dccf09116932d6099813b0d0d2f9e048862f0b192ade0088ab682d7024c1ad85cd00421efc6dc8ed702d63dec5f380c125060bc421691fb196a0c927bdced706b617346dc816b130a580c0604f6f8b9a20a27b2d1271ec93a3e3068e8e9ecb3d3497d874a8e7b18fc26d84e90e96611439e4f5b85b61a441a29084996307c44798919134a280410a927103de32c48864f4b80723a72777cd8116613b3675d83b1163a404275dd2f5108d3a9e1db8f64806b00cc01a879c9d4717343168b8501223f02730c2db038242da156c6a50f6a484c71482ad1cce0f5470f86770a1a2d9a653cb972d421c1434e90c30b9a329c7e28ff51bc139364368caa9c7b21b44114e2d8e22436c5a88d63816a571a625c71108b2312c37e878d1ac5378e0bd8b6c9813171c08480d9181a30240f5803e99eb009c67a4dad8126486268dc5c91e8933fe2df89b099eb21e48464c4787923b2a60ed5d90dfd1e162e68784981b155c2e380b7258d2d465a88c4a87a70bbc1e94ae586b22b925f7c45f1ed1271e0a58287063e0ee2486c35d12191e26ab18e8d0f124c8a4c6c9c71392246c777898c971b153c5378a710f8a155c2a7886d171a29d45408a790c12311a15ac2b5040d26364b3898d0ade1a340359284971b21e45c6889d8e0a22725c6ca71171a2a025e3c7171c9d16a6aee8b650b524a02517ca43145e08cc2a7855715022f1c5388b8d971a29d25e3c5390aae153c1198a2f06ee2a0449e8a712126284475d8a7a971b192460e4a2f8466153caee85570a7206d45408a7f212606d4521893d14ea12ec0da893d12c2391c49b89f50bc25c24b2284a90eaa) (ReplayFast.packedGroup 6 0x3bd20d8c0910b9a03b2074cacd157628f45578a91088607c42a18c8881b75f042cf8d070152284a04ecb9300420ad404e920102c2018c04587730eaa29fc06d96cb14e620cc69683fe81b71a7c5aa87bb10c614342888b670ea640f400783851ea10276900869f0122173441186cb0d923d544c285931016154c0078d8b028605240d88d5501da096ca47408992e229cc6838a7880c7018c176809d0eee480434f808906b240dc0ec84951dda409c6a6871f04c603a406d80e3065250b436a81412da619940b2c7bd0f7619a401f408980c60bbc178800f1016022c90087730eaa022404a84250b1e16442e685c90b7e181c53f8a731a5a105a044c08b0ee61dac044896500420594249ca73127a122e5388a750c8a36f20b2c35b2402023c2e38c9d01ea051c66740898ee6022c03182ef05e2003c17682d9013a1dd43b58755003a02241488a7b0876059420f90cc887729ec38e8165927a29d453c8a7f142229c45158a6f0a7a591429389d9002652544fa86dd129d0336508834b145502265388a7b14e628ac52c8a7914fe418c5084063813a022c90087750ee61d5434f8d0d101a14e4031801d01124d1c0b280cd0e3a122caee8b39087618e449e88631f3e003c1fb83fd23ee128440f8519064601ac2e9855f0925174e5578aa5152a340c767455f8c8a29d2249cbcb0d09122e34f81d31fa23ea4b4d820688771dd49a389a10e3a1a7c406808b24021dccaee8b390cee18e428885071f3e5c1425040cd811202743ba934702ca1a7c406853901161dcc3aa80cd1d8621acaee8b390c8624f453f8a6f14f229cc9d58d06819b03343ba876b013a022429b934702ca1a7c4068d0d011648043b982b507ae0f5442f8fd1007e2ce431c8f9f001e0ff42008516819b02740448775268e0594031869f101a14e4686886507860ad47e895dd01990d46035884b193105963de87bb0e7600fc1eb838c8113018c34f8d0d013a022438e90c5103a1dd4045869f101a15f4a1f87730eaa059421d886510c61d4c0bd957c8113018c34f880d0a72022c90087730eaa022421d81d3202e55b42a7839714fe0d4490d443b901a14e4aee8b39127a29fc20bc83107ff27d41a8c97114de29cc53c84431e1d059634f808b0ee61dac3aa878d0f7a1cec1038351167224f453d8a7f106205944fb435183a606c2066ca7914e62844515888114dd022634f8d0d00c6007404e880d0a72022c90087750ee61dac3aa8291019a59e41a885c30b92401c538893d01121b3c9fc84a086a300743aa9353094e5134202893d05760cfe2b68a70857724f472389f530b503363b58775013a0334148869f1a1a018c00e880d011648043b9875505760d4440f8fab067d0d464118b9310ca170c5388639127a3ecc803817502de022418c831d02a1022636a8405083e586c0078e47011227d41cb89c4867f207c42d93530ce6126a15dc69f1a1a018c00e809d101a219cae4886b103e1ef439d93531722081c154c1b12bb9033634f8d0d00c6007404e880d0eea1dac9a18829268a1b3caee8b390ba60a4425083fd08d63e1406642918a66141c06640638d3e02744068d0d011648043b9876b0eaa023c53d835b12ca43148e68829193a1f043fe893d00c629fc0608f6b106205dc4fb886b13921e3460341e18cb229ca064d37714e1027634f80c90eea4d1c0f08fad011648043b9876b0eaa0a4415483c3013a3d4c69e409d94fe027454042a994fe3ee433a82ed0eaa306c1c68111021a09743a0873b001e00fc7b883fd127a145c418851918850a4670780c883c30bb434f825f03a63b0cb4d8e9c8193032490087730ed62a043aa8abd10f22e4c53c81612c1629ec502878f02cb272460341618b7e153c84686c91ea903263b9808b0ed61d5455e8a8114fe24f48239836813b582c49e8ca081171ddc00880cf011605840648165013903263bb80cf011605840b2869f1c4a1c1406480110ee61dac90087750eaa21e465388230ba6489c00782ef03a65c9c66a847d206a1e3439c848a82cb1a7c0b2416192f629f40088a81019e058452c41658aa217acb0c41618ed629ec40883c913be27745fa8bb323263dfc60f8e7e8193155c34f80c90982260422f9825022760ac8ac40c98d3e3ad433c930e81171dcc045816114fd022e34f83ff019215443bb80cf0bd654dc00892010e0a45944068ad10cda0bdc089808b309e1634b188acb0cf905863b980c90aa21ddc067953700221dac90081270eaa05840488be7187217040b2820b03c20aa414896bd2aee2044bd789dc85532b64b2a855e8523205492089dd14ae5ebc52441e194ce29a45368a4114b6297c1a488110c9e27f44f889e51b261e5c1d189c902d318846d2416595be5b3a0b0c011019e1dac90081270eaa0584b6196cf215a59647d08a41102627c44ef89dd07462fd45d988311e0e49247938621162905863bb80c92a6e15441ff87750ee64c2c0b0866d209905863bb80cf019217aca9b855107fe480434f8a8f001e044c045984f0b22163421585d71bd24cbc0b040c98ee6033c3aa843b0552032456b8a6914a62a7c15d8a2081931a7c3aa87730022033c15483ff0e0a0324b40816514da2a8c5128a3f14ae0d4403d943282cb42b4b7e841728a6290493b807b13ea391c487857528723a02064c7550ee6033c008876b07fe)) (q (ReplayFast.packedGroup 6 0x2fd4312986f17a519b693797188cd719540ad86868cd319549c44665977e1cb494d465185c201d418343738ffe200c1b9464d82f2576a085c10b2e2517ae43688648bab1f9c40645d38a4e2b4a2d3d0671165166600886508aff24c48c6457b900247fa06dc59501b515de3488f408abf00346fd455b8f5237022aac0112241128630e89b6893b4c4444f413d8ab204f224ac7b51c31124e4058d708903004454040698ab201a220bd5dd2e750ffe2a88be687e30bbc57242f78f46360a05cc09f0171045e2ae8af882231ed46bb400f8222003a085c10b001d026e08b800e8107020c0074087810e003a032c065001d019e033800e80c30184007405d80ba003a02cc059001d0106020800e8017002c04d41238016048a090c00b024104960058124817b002c05e40098012048205dc00901750a462dc85b70ce619c424d423983a657720a3cef91a75018e3aa876b0ee6022c031809d018208e4538893d05220aec41889f51c8e0bdc813814685ef22847c48d0b142e3e24685864514310aee55d8645155d0a4649e985b13ea25c424990271ac108e63b98a7f013a1c7c6ab87550ee6022c03180c114e2290c53a853d1d9e156c4fa40c1813a1c7c031808b0eea1dac34f816f018208e46ab85bf135a10944fd8cf5289a234c3284239813a50b411c425b9de23b3a11cc09d02de022c3b9876b14f629cc53a85430c8a036c4b8898b14de068e921860d14fd030604e816f0e3e018c045877724021dcc3b587550d3e14e42a785550aa650b400781cd0daa10142bb857f0af63bb41a181a314f603045668a9114462abc29384430152439a060ca43003e14e406083bb2d960fc4419803913ea0b4c48d8971047e079c9f98a39046728446f28a72818303043dd8b67095229d4306841683470274a16854f0a7205bc045876b150229cc1158d73140625c406d416f8e3e39047a740f580d64a6a076c7df1535027604e8a810ee61d543b5808b14fe29ec53c8a750f1e3a3a05ac87917250276031808b0eea1dcc3aa869f013a24f407a81a3293e08cc414834314e20aec5218a7f2d9631940d986d5080a356453980b50daa2dbca2b8e16816b068c07a823300c620a41af8773148629fcb6587550116027449e816f068629c415d869f293e31940d986d5080a356453989f9131e08e403583bb0c7248043ba841f052200f401c87bd0986126c3a9880d04b60ac432882f710d6120405a8643241603b2148c2071f5e0a4443583d9240a0aa60b6815085231eec39d803f0b16202c1544233834603d43b9808b013a018c90081270ed61d54a4f8290834703d43b9808b013a018c90081270ed61d5434f81a30d9608cc1ff82d905230a44245ca75087714f45384291927a0a4453f8a7b0e3a10ec53c43ff901a15641ff443b804229d45218a71145629bc767834503e2149c4fa9495131a1f4c72386990d2e0b049d28b2516190a4653f893d14ea290c7678c5b097508ce0d1809d01161dcc3b5893d0e3a051a0d1c0f5013a018c04587730eaa1a7c0d1823305221b54202841f07fe29d4538807194fe29cc0388ece882f29fc53986451c950ffe40685d52bba3b7c736429181161ddc900876b0d9e07747df80c10f7611545b3947d09390306004800d1dbe00fc5aa80c084671a7c0d1880d0a721dac03180f5105229ec1a187730116027449e87750eaa08cc004800d1f7e3b7c53a829129ce19345b3429194f229fc5218a2b14de3ebc76782db13b216e44f794950dba0284a904233a3ce0fdc83a41a38ed6018c07a8a7b0ee6022c04e893d0eaa1a7c40582f329c641d41f98405083e105c09e8a7904663f3c0d18af12c3508ce49e8dbd1b8d04f67d785b281eb1dcc045809d00c61a7c09e82910b8e08cc4068a7914e20ffc40d841701ea538c21d8ced2bd510ee34f8233101a1dcc045893d24021d541798b3f07ae043483a878d0e76101453f8391072e20ec4fa8e471afa15b451587ff1b11105e04587750d3e00f43de8f5d23ce41d4b3a83f5251d0ffe045809d0ed6018c09e82910b8e0d7c34f8233101a0b643b9875508762092178cfaf175a00fa148c13d013a022c3b9876b0925068e5668abb155e35d45484147891629ca09ec09d0b86173c38e8773011624f403187550d3e29cc07a8fbf20ea10145388d591c8e29d44fa8ecf14fd03d624685a681d3341c54340c1821a5f9a04ec063011648043ba876b0d3e027438e89970b9210ac7a7835f20ea1b542a785530122068c2c98d8b02863554148849d29ce11ac2898752813b022c90087750d3e0274a26854f0b7e3d544fd842500c2003c32881af29ce19343a9409d94e61dcc900808b00c6027407485cd012200843aa813d036203d40509633103a03041dd814702a227d43038a7f02df5b2c41b40c1ac660bd42aa8553001e03040bb97e6828f25c49598a74827b1dcc900808b00c603a42e680910eaa05240a3813d0b2616342128555001e355453f96cb106627d44b88a6f14f24b3453a40e981d229ca0b0cb41017903a65378a79148628446378a2a813b018c04592010ee61dac3aa8b9302c2008404e886710ca190c3c687bb0e761ce47d9846911ce05d40b7903d01d206c493c83ff1eb20bc21ffcaa513b22a12178c2f1151629145098a5b145a0e741a281f10b3220ca178c2f113b22ad2178c44322fe) (ReplayFast.packedGroup 6 0x56640a7814b1b5e1304b8945fb810e163a2b5c00d0d5a143a10fc69f139a15ac10f85f58aa2004440681a52d5a2e142c78879036e208a10fc5bf0bea1a7c41d89cd28b612fc2b584630b9a296425c85510022087c45e8a81041e290c0ed81d30bf522f60e681d70bf700c4584984e843f1a7c4e6945b097e15ac0088f7725ce1d343e18705273e1bf4b0c821f06bd17d634f883b0b9a007c52c89cd28b612e425f8551002221e440f881b0c5a1b0445e880d1d4a21247bb82d9034a4914015874d03ba1e3466f81e7150224e455e97e28be35664ba9860331562cea100c04f150221e410090d9278508060278a8104021c449e14201809e2a049e18a7b04023ee449e804f150229fc16b8a7f1f7224f454086a51c0e2b442f8878d162e21422f8c6a5199e1be437d845300ce080c684825d075a2c6a16bd0453079080643c804f01b20df43888f23199e43641ed82d70f1a1a9482186fb101a05840d482012b361d342f884b90bf617d43c5817d00560632115ca730456358251dcfbb10a10b5e540837d30ea280c4b882d68ae720c472589ef126e178c3ab883113de2ecc4fa8e4710a22154672879502be2bcc4aa8573099210342554573a6d615cc02290ea8a131c7423ac09d08e9013e0278a3b15e21c745408a4306be083c52c837d08ea018c43c939e88eb1a7c67942d788ea3582027c71d15e228ec00e8a810d3e348466788790a12208c412804f0c720b5c52c8e071f7e2f74229847d1a52019c36886d524020c64684838f02a205b42f842d794fe0b5c538404f8d3e022c027904285af24f47dc88a105ad34a634f831d1fb248043694d218d3e027438e86d30da2076c0e98d29085200c420f964d1a424d1c0078c1a9a4328ec6904d2981b2363c3b44d2194b22a04686c0cd1a0f2af45158a79208e415251dc71d0d3e28ec791809d01b21b4c3688429083e3654287945b1a074b9c01e8d8e94772bc451d869f0e3a027406c8cf38da61b444c88429083e143a578c71d19e62bc467fc69f095a1dcc4c886d11e921d425e4cd59080a1a145e4840a97d71c745f54af195e233ce38e808528260214678c71d19cd042ea61810a99cf1a7c256877319af516c3688d8f0852107c01e92e70a1d24ee49d955e999f48e4988449f89c2127a49dc93b13e9328e212811c9943154c2c6858901222c04ab247e381261f8a574c54f0b7e564c2db817915d132767ad89a49933021c2c64c8982e60022637c2ed1672097c58d8d548a1f1d343a8850f098531a638e842b17e6038489b4c658ada10145fb4c5b807a00e433b8c688f071e0c2054c4f9ca2378c2f54c47950a2abc54a8e43154d310e2a18a72987314447284b6d8df211842da886b02ee2db2529c54f0b7e398c529858e983338f44368e510bd6399c6278e76982f258464892ba98270b043af8d38981f513c4fc4c0d81524aea3dfc35b0b9a1efc6d64c09aede2b325ffc50d0ea52fde382903a97d31a9475a931107a6130422f8c6311b92f9e3d1874c97b33f64b894b3b967634242ff86030a1a00fa59dc11b16752f4e34d81ac979716fc382871d13591f8e3e581db238a163c191842526211f2e19287e306510a5e3e587d304da0a5c4534bad8c8a193c6944b9f8a86494a073c0810002039a36cc42b0e3a172425384a30a0a1b625cbc7950cba30b25c9ca112dbe3e8a3f1c8090fc64c425a6cb93076b3a341da8b4c972719f45c98c03012a0edc2c886cf084a58925c9cb971726303c41bc6a3106d2e5e33e8591172710b486f4b4d8c6e3a3460181db169a0c9c40493111723109436b4b4d9d1a076c31b8c030b0e1b5c80a883686172d341854b418c8a40bc9594b2d8c1a5cfa28dc6470c16146c3424787805e1e1ca304af990c621941ea8fae95e342b41be8a588ddf1bbc22f961895d33c64b1a84310b1d2b960a5839086031e4c1804adf85725d1a568c2ef1d712b2e5bd8f60957737c45554aa587e641d250cca1900f62a5a547c6130cc929a67d792f10b1600fa533c3571b59294e272936885e321c4c078a6105e1015e3928cff0a56015a520c2db038232c44bc85391eb528fe198897886d7191430689df13ba279c5fa8c91131e20d413b89750a86167c65a868712f2178c0ab804d114a0dacaf74a398c323c2a512c5192895288629e841325812856aec8e7293fb360465c49c5936e16dc2d980b71ac638724dbc80715d257724d8ccc51c69198e33193ae931b1c3429687f282e326340b88008931b551c0b88120930b22944b481c30d7d26066338799252125ee384800492d720445fb93a6929f0d2416d927085f71a444cd8bf512f2306417d8832922f1e14791816a920710e4469c6a51a4122de2e693da861f0c3c6f048b38b92406a44fc1a103b9225e3828e4891231c442ab8b508cc319846094881966220046c4484b8c1235d241dc71d18bd1b6621584e30a66317c36c802f19ad20de35096ba901f18343228d6525991ff675d8917263d016e2df81b50a5626c449c805a83371924304853d12d6280c723819b0ad91fa6322861322d2557a3efd45b13991f062e683ff06ba3a8c3168feb170a5a6458089c7077206dc14184ad048a006c89347af92060362370c8010dc20cf2396c6911cc10dce0dd837313451b2e5d98e928d93170c611801d0e2211645b0467d8fd23e6a33cc81513be))) (q (q (ReplayFast.packedGroup 6 0x2640f386f9087200445398ba50c8a37942ef896f12e2290c5fa898b2672027c53d8d872abe29bc53b84891a25177e3228ef287771be461c8c4e81331a943da86f9002230645f783ed2bba3ebcae88ec716da2cfc902816d07ba171c52c82bf2c3218e449e893914fe0b64b5697151486267c1dd8151173a29c472380990a7a28622b3c6251fb5006688180188a470f0cb2844f58b7a10ac7208f5488fb201c668441b876a1644216842523e658921fec72103b20c844048ccd26210f3641b86d48797003c018439da852072c3f34375883a16221aac76b17cd0d1e25683471f8e1dcc368945b19ce1364b698e8d21bd0d1e4f586c0861f25343b984ad0d4a06d4436834719fe26441878b110bea013c44e43478d4a1dcc36884ad010a504c806430f8ee612b435289910e9a1ee4a0886a50ee61b4437e847d061d0a9e3a687f50a460a9c1684309883a163a161c6a508be1c042d9864d0b6d0afe40695dd07fa118c28589931c290a6e5529504852f464416140b38f9a02cc15f426b8d3e13d20dec6a524690676950868683271a7c0458af118bd04e66c289dc81f309b414b82c3120a33e445884ab01f2192c2f2412f898242cc2af41078982538a073c44301520d1c5838c9127e634748e4895d27fa5152024c48d00922a02029c43d18a901260978049124a2fd41ce9423106a09d426a86230792617c0c989e117ea508c1ce883509aa012413a88a905ba358c6c1897900922fd4a118275073a20d426a88ad1202223446d892505ba44bc02981070066057c6e04049985e0b741ce8309025e2fd4a11883509aa04e402486af13a230bc1ce8e5706922fd42ad82dd124a452424683c915b1012661782dd073a0c245fa88350272395c0738567009235945fa839d106a508c26a848d124a0b7446188c911aa22344e1826b22922b1c1ba83cd0bbe041a073cc2f05ba0e741848bf5106a04e4a1184d51cae156c4bc80e706aa01b456192233151039e16e8c2f073a0c2472b855b05f2039cb818ac281cf2fd41ce88350272508c26a892505ba270c4d1888d115a236c464890101ce44bc309841a825f156c4928c2f17ea0e7416e9423106a45bc26a819d0ac604bc2ed8619037a395c184888d115a232448080e706aa3ec20dec12f124a2fd41ce848d22de20d4a1184d50c3222b4480829b0bbe23a416e82f912f206f469d412f891a0be409781bd841642b2097c1bd07962fd4a118757073a20d48b78925025d06f61b382f917ea156c24694230eaa1d5c1ce8835033a158c26a916f124a30bc16e8ab915865b3c34f897b0da606cc72b83090272223445688c9120235c20cecbf50ab623f42468a9f037a23e446a93a715b236a41ce88352846249461782dd26da3204184856700ea106c4bc819d06e123f66d48bf5091a508c3ab916f073a20d449283cb1aea2a8c9b6812f990204bca3f829b03264a4c47e4c8197ea508c3ab839d106a13548b7892505ba22344568d6311b623a44808979038e0a6c0298c809aeb0f2c5fa94230eae0e7441a84d522de249461782dd274e06f445688d511f223a414d841b060a0d4c0e380011903064cbef441b97ea4e9c1ce88352846249416e856700ea25e4083815f19010f2e5fa839d091a20d4a1184d522de249461782dd05f2395c18483550272223445688db11922404073856700ea25e464096bd033b0f2c1e6819d08353206c2f8c811aea06726d4cbf5073a156c2468835284613548b78925185e0b742ed929d0c3236a4551888d115a22a4464890126da360c72b830906aa039a6c1cbf5073a20d430c942309aa249416e8d831b793706133985e85370e7416e837128fe0a6c1334dbd9ac625e26d7ca9d1b5b1d5c54c4da58d222a9a6cbc69f2e5d360e2ef9081032651fa246c01117ea0e74416848c9ac709d4aea8d3a843f358c10f84809aef17dc6f1455b843e2fd41ce882d090212365d2883484e32cc40f8827085930be4246421f843e0b241ce82dd0d5e2fd441a942309aa3c343e289250ab50b265fa839d106a508c26a8f0d043e1f1449282dd0592156e4e883c922910b265fa839d174629d45fa9423073a20d43038755043e0b2461782dd06ce154447d8d77061201ac2c88e630b1a06dc2e48431224e156cbb4802d005e2d1482090b30a2a4ec413093069aef2fd4a11839d106a181c1648551138613547868ba3124a0b740dd86b3115a223448088db225e03dc2ff8643079240a4c2f80531aed35ee1a38dde843f2fd410f979d14f535de1338d758066041a10fcbf5105a508c3aa839d106a0b241b38a77043e2e926b8c34701cd35961a3808085932fd441682f906ce0b226b1cbf5105a24f46e44d3d905216341a18ee297cf1a945f34d3b8d6646c24a1c3e90bc2102c26483ef09ee10644a1844a9a5b20444ef8bbf164a32dcb20920e9a5317247584d21aa6e4d5c8ec91cf16e50f96a9b862f07c933cea71839285fb0bf471d451f8a3e191c3424ce190164e5caee449f8fce16f4b01909f0b1e3d5400e96bb0062114424f4cdfa4065c4a5d4cbf5274d2e166f68ece968b42cc33b85fc962f20445d487d295e31c1c00242e98d2a0ba446049278b1a163c493843092ff1dcc5ca894d20ca210c4bf872119c123465df88d11df5273640482d91689034e0698842925f07041a9892f1ca609bc9118016917b) (ReplayFast.packedGroup 6 0x18d4746862d04aa15aa1a9c35317991c9e403858c8a5f1c9c29784a69b231e3462b4a6780360d5c6c88a669b472abc5538aab0fe2557c6d14bcd83822f326f6c3c3132d378e12b92dc9777070416d834506062eec61787631961377e3118b149baf1e545794bc99c8e25c45e448a3a65a228c7314dd18a9e16fc9968f550c7d3726a7f88529b533ba44534bcb87f636a239ec69f0a9e1c14703811d26be109439e814d226e2f2a6e0c69f0e3e015406086d30da2073421294e30ba936f611881b50db2013a6dcc69f0e0a35de7148d77242536a622d876896df3fec5b74da591ba538a6c2c03d007219da6c1c5611ee935d60a683b706450cd64018b7d19220cd2220c69d08821b4a1a5c34b16610a8687a8ddd17321c343d682a093f7190c3008fb89147228c4fd4d7197163c7a6b2cf7f211e412a282c0291281128e21584a3094e14149c291f729d9276e4ed89fa86c721c45af83630a0e575a6a4c2ed16ce4d1c96e47e38b9a0d6c3f14c7998f212aa4cbc78d0f1e17ac54048f589de17240da9595061223d2070c42b132e459438e91f70b2639040704c69a45a19ea36cc027036a1b64634801c9a77024c746884119f134763f3859089cf139c3f34d138ce24bc267fc54f20b91b1601786c48fbf022c3ef4cf986ae58223f1c0930fc637443f34ce7807a00e493f4b57907a5b445804ab7956e2aaa25ac03d101a505c25a4ab396ae2aca668c677007e5c8c43349cb83ce272a666c5930b1e3a3480a87e698d331a436c4c8b81260d5ca9a90f699031a9c398439d90160e7263cc95515e51f2e049835703b21f2a627cc4f0fcd316634f874a81c3038400e4c4f83fa2e02623c1d926720d645e185850f9530e604a88371e7200c260cc807235a1f9a60bc1d90e424462608c69f28b61b5a45ec09102a11fd60bc8cec8e87172c2c945298d421a8c92740cf9c82517a002c0050aa214a426086ab216654dc12b96dd051648b2002c11b117a33dc31694e3309e0044608887704ae3d2c1418d8b0aa21814067880d0d4a1d0c00287f52455304608d88bd19ee18b4c27801129c6476412b8f4b072e0f0c3038a8107ba29fc41a89ef17662b0c42a48bda9c615440bd817926ae22f485940cf8aa2033c08e48bd82360e3c8ec84b92fce22f401840cf819e2c44b9a88fa9677530cb8945a18bd21794840860f115115ee2a88b3a869b20044ee8b07069a0cdc2bd8db8866b0cd42d04bc9931e2f220cbca751aba25c453c8197012d2f063068a79032e290a509c54301524acc4b880968103158c2e485cd0102284a196cf5b1231065e16d8543015237945e08c8512de1a443c78bf512ea23f2040c60d010225bc4b88bf51316280c41a8b2d1a91020616d860d1782150c8539287256608dc0408a01140e2fd44c78f0d165a41f48674081815a0b6c6288ce513c20cb445a890f118e221c0cb8f35060e0e9404049e1931627825e0c5431fde25e447183d112de26245008de513c12ad6014862481d32a047dc8d73140625c44508a730b3e02844718a07131e29ec5e097c70b3a03a430492430a3e29145018e471fce3fda074c0e915692f065e0804f298229da5e0c35d18b1292e524854314952bc60da882d15921a445784b6fa0c21c7c5654907920e2a6a5b6cda5155110f6105843d24f115ce2b98abe84db09b4886443d8f1e10f204bc97d13ea280c2f185e11efe025a578cac1036a2b1251bd33b1d3924c651b893114692b665548ab5143a02a4642443d83e22144501891b12e235f437389330dd61ffc40080db150a285c1a58d6f24d61b841e780a308792b0e5d68a729573280c552cd7d12e225746fe8a1a952f281c4c78d8714f52a1e9a584db0ad508a63fc95e105a1088e988870117de505c114822306512a0e3a9850d09b928668108e068f9f1c5435287ce8a031a9c35494c284974c44190417182e216da025c92505c62bf47bf83c9209648ec93885011fe200dc0258901049527ae2e285b293c3339471a8c8a938b0034a7d499fa49a550a2b9c6130a7a1d5c2b94309a622202c2e58093061125ee38a84590b8a27124b6c86510c65a3c7d749118b7a40c247ec60d1d9e20d444ec5e10bc609dc265812d13a11e0e40386a30d4217ea199cc91210602b45d98c1110aa3394199919e8dab182454a46c187ae0e3412b838f1d86026c35580110d821b543038e8d1d862034aee881113be25d429c838f01ee1e0c54b8c7915291e0e761880d2bba0e3c07b881113be25d453a8a730c8a46d236ac10d1f811b061eb838f021a2c04422886d14f9193612f82570136043425b80308c4f2c940568c168c4b256425545f594760df4c3a409f92da455c3a640558e261ed435283bb002229fc02a8a7481331b541f98b6e80ab1c4c35280110f6a07ac37d81fd0132027c3c283bb127a0d744888bc114f6015478e86f929ce04443aa8a73109a2cd421c883113ea25c49644055909a2cd4008893d0d4a1ed437c84390bea311c0088055152e2a0c54c86450c4d01564268b350d4a1ed437c843900221894809864d1ab201544b3464d8826191454346258b3a25bc4b88bf51316361c543955f151117d649e8aaf05762a844f48782813f1c4c35287b5077629fc008809f14e9177e1e18ec689132fd44ba85e109523b3c3aa8110813f284438986a50f6a0eec0f586fb03fa)) (q (ReplayFast.packedGroup 6 0x29ec53b893b14f1019e30e8a7b14ee47e453740518d3e018ca428b0e809f158c027805100ce29d4045c0d90d3a022a033c61d1502019c5008bf51062192429e89750bc2132c41a82770bc604b4503898f00a21abc09583e70052250404b84188257019c5018e47218d019e54086490a7a014430e8067025615b42028ea91ae62a02095c05100ce14f430e812b0eaa3192095ca810c92339442888550a7a18747678e5913de13ec49b85e302be2bcc46b8f7f0ade0276022812b0209019e54086490a7a18744b08e47126e27d40338830812f361c47e40678eaa178425488510f1a3162028c04f14de29dc30e91f91502158c027809714ea0df455e805110aa2b0cc3a861d00ce27bc49189f5121e296406c8a7b0e1602e4b6590ad1486169c6ab8884812f0144540861d0a7a192453b8a6f1cd225845df8e47126e26244fa85e30d0e20c441a815504ee350a028c61d14022fd4033805114e9019e2b1883501b20df4b6580b93079014630e8a8114022fd441a883104ee281c4c789751406391c29e86490bc2178c265812d1cd62a246c389d0809f2a042b1821f01b229d4324809700ce013c7bf8a7314f215fc53b404f80ce065c10f804f0f8a2a042b180d914ea192429e846d0c3a296404e89f513de27e45d98937131e214442a8ce514ee17842f18a7909f6057c3488af311c6235c0288105004a04a43778688813b019c0cb821f009e158c06c8a750a7a4a7404e87c5150229dc53c8201242a290a04ec563043e036453a8a81253a0e5c03380970c9238941648a4310aa5c3c17683c315ea0e3c12b8eb725b9019e04b8197043e013c39187c51502158c06c8a750c92187413a87ab1486019c1648f8310a22154176878d07863aa404e869f04d623dc7d2825d05a10b262b1877e80cf158c3918a8101b229d4324899500ce2f2453940679f062154b8782ed07863aa47ce8c87083e0c64033838e84eb013c391856301b2259423a4097832e087c02787230ac6036404b827517ae11d213ac0971dba065c1af821f009e1f14540856301b229d4324827514b23e0c55e8a7905c6280c5088a2b12360d2a13ac6af0c9214f430e82ed04ea28045fa89751062227494e4275ae1e5774643409794ee087c53c8197043e09d4540856301b229d4324853d0c3a1a4416482f9142228ac04b8aef1c8e159c2b782ff00f222a2164c691043e158c06c8a751426290a13ac04f0e461f14540856301b229d45eb8a7914ee1a4429e8a4304025c0494e42018d220e8c51582db068a07044bc8cb0809f2a042b180d914ea1924416861d009e08041fc82db04ea030c53d8931068a15cc3c781f11b6a1bb44288d6f0ebe1d741d28a07079e0f447f68fa7220909d641682db0c9214f430e863d059201ec6858d410dd239c45ce8961177e1acc13a83a5176626243ef8ac08d6306a426e421f8e22065c54085630c3a087c027869d01721ac45618a730dca14ec8af837d272a25bc53a88511da62d1a358c69d0e222fac22c88b917ba1bf43eb8b5c843f1c44416821f08b2323c5fe421f8e221b6c0cb846d150220b42b1861d1586087c16b820106fa29cc53b8a7b14ea2284aaf875713ea396452193d31ce2366c03a8fe8843f2a042b1861d017229cc53b86e50a760df453a893516e22d1a0cbc6b1032e5d6c71241978ac6087c1be8a750a7a1ac40cb8891177a280c53c8a770d22623a5dec8911502158c10f837d14ea192435881971ae629dc53c86910a56284e29e861d1d222842448c82d037a2ff210fc6b11502158c52c821f1402284cbea864914ea0364352889094271ac45408563043e28045618f7e8d63065c2b18a812eb6284c06c837d0d4a29644488ac30d6202e452146b18c3a349429d8bbd1f0e286c17186b1140134965558aa71efe1d5c9144bbda78a3dfa509ca43150229d4324975b0e5218745de85c31422284c5394197a04e34943e287ab1502158c30e8a11148602e406c826311422b0c0cb8a728f571abc54085630c3a38943d58a750a7a192425d89611c8e24dc4fa88fc9c4b0be464ec61d19393496813882d0c3a21e45f58ee1193b2b0c67e47df99ca3df2284c0110a110abe02a82ae81170df404587df2da62fda622c649188a3dfa61dc14503192ff643c90d8926b25bc4b88bbf140624d46ac4bc994062f245034b5181360e3a582d12324451bbe6198b0481771bbc2a78dff0b6e05e405d49fd93fa412a581c691193a362239ed64d09b90cb616d832d166115562a7880d29c6109438285bf0e7a022c2aa47ab8e3a155c06c869d16a103862e480e0893b130c3a742af80221a943da86fb0df2115c22984dd023f0abc08f404388b221c4ac995fb1a4a216c021801c86c71eac5818d8506c502ee05d963509392856438870b0f5630ec5298b5f14c219cc2d58a1494a721c45fe49db93b6294c35586ad010d276e7128f6513b6123a712c0111ba24cb401784db1ece1d2c84487bb1f5e00fc05b8b729c33361443545598d4215647034e178d420fd43684e1585de4e5a6fed067114937ee34f87050f6a035481a8e0d1e3a539c3a5958504052c3e34f80630da5218e03a8b0e8af7219c43183d70f623342083c5510c5a3f0408a91e9020e15ea545c527151537c6a7384650a261d2a22dc45b1d5d094e31a8e8d0c5a559caa982528f0710ac3c18e02979b) (q (ReplayFast.packedGroup 6 0x13c0088a750212058c561853d0c3a0d6c2e78369307a29cc4fa89f91c8e25c44c7822884ff03540b18ac304fe29ea0e2c1c5143a1fa455f41c585c6526450d8a35038a2aca0d3c16314f6069c56180d504ff187464b8a7284534acc2b78687014201ac0bf80ee834f08a40b18109009e0bb4561801114ea14f430e85631b0609fc0d382af056615bc2b6806b080a0c8c96e8327266a00bc12b82890e9e51f4a73882106c10ace0b1804f002229d44b08e47192227d410f955f14f509fe2b1804f002204246c18229105a0bb406a8ac30c72259438e80630d3e321c78e82af04d61d2c0188e17287e0174007803b04fd08a6084804f05da035456180110ac6360c3de87bb007e0f5c11489650e3a018c34f8c87055e1b4460d83f7013508a602787bd0f7600fc1eb8563002204246c182ed1586069c15789a1071a08a46f142af8ac618741cb88350b4627d2114cc3b1d6e05f405e966c834f158c02780110212360c17681630b9e29ec1ad941d13ae01ac084804f06ce2b0c17c801114ea14f430e85630ade391c4fa8e3527224a74039954282f71a1453985191aa2102a0b1c109009e21c40d3816318520abc2bd822902f64b0a157c04f10e2058c6148c9b0f4a09d6438857d16923882114c8711cea15ec3918e211f6614b4aeb4163809e21c4084856302c608a45e38717288508a60b18ac3009e042443880d5002218742b1882d19361e94432817b1c42143411487550ee23c543b782751b063e441a88d4884eb1ab43558fd91a9259e2114cc9b0a0e143443887a510ca069c3a7981504f208a20b1c04f0212069c43880d5002229d41788d9f14b2326c3d280cd1f5e21941e19697145629e429e81f129f23cb2084ca4305a209d402780110ac620b40848bc705e2171c2d7410985660b4413a804f002229d415782ff0186171c53d81091a6e0b6c29e861d066a5c247868b2d106201cc5378a2b0eaa2c4c293869f11be058c2b6856f080a101c43186d7031e1a644c895dd22021d34baf84390f7a04f20b1c1f105b625845df8b0713122cc49f9868d02c6061219ac2db0a7a18744fa89f71c8e238c4e486970d3229bc51593a51826218c2b742ff855e0b44027801114ea24e416d833505fe27d219ac5630a7a1874786883114de29ec50884bb0eaa1d74293869f1a821ba44b381b31ac625447e586d6855f0b4413a80d5009e004453a853d0c3a3b741a182af06be082c16d82ff13ea3c344188a111a821ba453d875d1ac50bfe027801114ea14f430e85631c8e12ea168c0d514f20b4417f8a770d220b6c027801114ea14f430e983929290bfe1688275009e004453a853d0c3a0cd416d82fe866b21c40088a750d1e326c3d286431f5e2be44b6886505625b2c3aa8753107212a48d542ff809e004453a853d0c3a3504460896105fe39a453b42ff86c62842168c27501aa013c0088a750a7a18745279351149a0b24528887105e230a4a4f8470859314f430e955f0eae24ec4fa89f7292a4dac0ca8d7d13923f94173840d082a001c441857712b22bcc32584ab1cb109d606a804f002229d429e861d105a2b0c64e80c304ea0b443e284190592293c9a88a4d2abe1d5ca4c89f513ee27bc72c897105fe3f9419a84f7046e22d2164c53d0c3a0b244fa89ef13f2391c4b88937131e15bc8f28b25256617842f18d870d0e3f5c237815711c62ca4801809c88df102c59283ef02550b26aaf8abf10960b2220cca491b462db4b8042d194e6327453d827501aa2b0c027861d05a2106453c8d6b14ed106653c8871002229d429e8a6f105628ac53b81ab868a06aa168ca4f149a5a446b58a4484eb29cc13a82b381aa29e213ac2b3193a030c561804f002229d413a804f05a229ec1b1d69114dd0b4635780c3009e004453a82c98a7a18741648bbf17ea25d45d4856d22de01cc2f083e70a0a1062164c53d0c3a25bc4c482c90ade391c4fa8e3522de3412164c61d131225bc03e8d050746065a159cc9d01860354027801114ea293c13a8a45055f5d6c2844275a59a212c547896e843f2acc55341ab85b64d043489263038225e445f880511823b9422388f312de269459b891512c2105411b86512c824b5206ac27501aa1c2c388806681ab087c2b180d5009e00443da86a5056606ac37d4275843e035402780110ac61c1434e87b51b7237ec42f82b281ab035410fc055009d06a638990d90b8611644db85b310b635fa06ac04f043e00741578a1504ea013c3da821f003a0abc352856303522fbc37c8de901aa3b1a0d4c2c908be1184027821f0d4a0044414835f07a61ed426e8b270df606a4aee42c98d4a013c3da86f8855f1c4486c85c308b221c45b0421f809e0abc10f42b38022386437d8203282e50da10fc21f009e0acc5298a7a85671f1413a804f043e004402a87b50d4a3b1c37c86fb0bee0b245f78faf05662a0a164ce1927e9087e027821f055f1c4415741ab835639ba10fc04f00aa0b24027821f10be21742b180d580221a9406a86f90df639bca0b964b0ac206a42308f128593013c10f887104eb1c14033421f809e38a448690d1009e087c3858e4f0b8e0d8a10fd0d1009e087c7568ca700cd087e0bd9679195619da100c61d0d06361a0cbc53d0c3a4a744fa89ef13f2391c49b898f0ada178428f84d11b0e05561f389528257102c237949c812f) (ReplayFast.packedGroup 6 0x538c394882310f205bc5a180e12ee659341ee803f2a920b3412e80e70e5254c48f6823f0fee121424884170b1d030617c804f105a29c404b80570b9256343918a81018229cc2a781592eb6166c02d80f90c0e2e9484f858d22c62d0c20b9257304a11ec78a95b682b3013c53880570b92025c0608a730a9e563405a40f985f2013c53885c905b6153c416958d1a360d0c540835f0b36016ca718b4301c20f0cb2683dd17c200fc5fa825d106a0e5c073d7551a1231a4aa385b481c3153c5e9858d0b1e3484272863f02862cf2060c04f14e2015c2e480972b1a29e45408bad018229644168d1b06860be416d80e714560d7c070970f0fce02d2070c595009e29c42e48a791406280448d8d7d17ea27fc53b80e117b61e0a073c2db175a5d6c50880a92682039c501891b12e249ac9f98d5d27fa151c57b40e7809e29c4bad8a11175a319c67288511e0e22c40b78a7701ce2fd4786937d3151039e054891912de4fcc3718fa281832a041b3855b14023e0a02bc0c1150229bc53c804f14e2015c2df8a7308862b0c2e68a1112ba284453c82f912ee25c44908a0318ce214449c82db24e23bcc9a086df15ee151c6b640c1809e29c402b85bf14e62b0c2e68a6f012e29e417c801110e229d496680e712de29dc246871714b220946e0835e80af29bc04b804f14e2015c51580c110e2209c1a18bc714ee29e464d87a50c8621941e180e70a9e0cb2073ca79002229d44d58a728183015c5158a6f012e1f1453c882d1502030453a8ba50c92039c5398543259a203c64a896f12e625c40ac8bf512ea26a44c58b2d106a23f40f7931681cf015c0278a710a9e02d2060c057009e29c42a880b594f22a041078a591456025c3e2804f14e20be40608a7717760e8c05a40c18e2e0bd205ac3450d22290202bca6f012e013c5388a7905f21c94727941f1502284449c82db016a29d42a880570c0e188431188a3158629cc22180e712ba3bcc9db890b12e207dc1e88d3d14060e8c6338b1480af013c53880970e4a393c05a8a750aa229e402b80c10d3e0f942c4405785b629bc0278a710e4a507c5088a8105f224e453b80570d222b0c53989a70886039c3cd93b713de261c1e889c3314d03060278a710aa2025c54082f9084a0304561811d0dc9030621285511502047402d40b5809e29c404b87251c9e2a04a0f8a1105f218343248bc10dca29cc02b854f194626b204bca79105a29ec05a8a81002229d45d280c114ee025caaf86910eae4dac0e181bb038227d44fb89ef080a28ac4878971139224dc0c88a6f0a4e276469c841108121e4c3c880f8832329d44168ba5009e29c4694975b0686284416d8f011bca525453990811ba2131445440c194f220b453d80b51502004453a8ba50182013c53885c90b7e29bc5618ed114e5030641680b5150200445d28a7514f629e40278a7103222b0c5398ed114de1a7c060883a8323071405a8a81037206420e2c343068a3bb451541b9809e29c40d3c42d084a10ac2a7801101821a7c4068df10b3106460278a710a9e0b6c008882d174a0be42c4858f0d3e3744362806b09d22c845ce97f92d9502d653d882d009e29c453c884d278621e405a8a6f062629cc846871f041e296434f855482c7097c761821b0ad50556573811c82131e9c0c840d58e9a52bc3fc4067813e1d2c134824480a3081410382b5056e3ea2027c04f02c629ea027c1a702c6042406a81b9009e098c033404f834e013c0dc81550c86058c08480d50ac620b403380630d3e071402882012bba203498882390b7616cc2e3881b1cbe33b211cd36507e63042100c69f001a074c1778f751b5600b4b248ffd06b60c820e2c69f1f5a097c7e8874d056e081a0dcc1550c86069c08480d5009e004453a85c31d7a29e40dc8a770e3a1a7c58782391019065e255926c82ab071406181a70402170c0848c23003a013c0aa816301aa004453a8a79037229dc2ac871d16c211545aa819705da158c1c78eb719c20472100c1c5018604240aa82ed009e069c0b1801114ea158c53780670402321c1cb95dd19c209c675b8d54838b0714508422989524d2a0e2c10902aa0bb402781a701aa004453a8a79037229dc4b28d950ab229bc016811d040257741cb8ec304be32241c941b98d220b220aaca5902c6042417c804f002229d429e861d0ac608a406181c51b0e1a1428f852504e24e4472c89f513de267472389370ade15b42f1914f07ce040c03f815511862324911887f111a06e435d42718c3a361c084835b0eae29bc1b48a76845329640b180d5009e004453a853d0c3a07146c386850a3e149411489f513de391c49b856d0bc2055429e861d13de24dc2f089f51c8e15b41f3914f156a14f430e89ef126e178c08185e113ea391c2b683e70c4a1abc30e853d13de24dc2f089f51c8e15b41f380070372025a114c5250a3229640d381630212035430e8a79106245dcc1e917114de1f1c589826305c6170c38e962d003a033451584a5087209c20e2c53d131626247238bf512ea15b4418983d0bc210143aa84a91821069e5398229009e004453a80d502c6069c53d8a59038a09fc53b87e905c6526450e427f82120d6413f804f002229d40b18ac314f61abc1fe8197872e065a0e2c22904fe013c0088a7501aa058c0d38a7b14b2071438e80630d3e335c587422984fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc14968830704e622a444380ad0146285a177c6791ee20e1435580e114ea29fc17787530ea21e342fb875507ae2a0451d95c314010bbe33c8f71070a1aac3f3810701c229d41e184b707ea12f45aa82ef1ead1ace02b8a4285df2a0453f83670b9a2b0c1778ecf0eaa1d343068a430f1a29cc59681288cf31f9c08383c329c65d7c33c874907261b1c35983970fce5d7c35281b51d9a1adcab38841150213642f8960b0b2224e4501806b1486243c6ad46c7a9c61f9cbaf86790e920e4c3598ecd2ace210426c932c8cf31f9cbaf86a5020e19e434486b790da3b3233cc6790fce5d7ca71964d0d6626cc74686b7007e05dcaa2925716023f041bd874e8d6f0ac46848b1d0e9d1ace3f3975f0d4a041c344ca7f0d07030452146798fce5d7c35294e301c20f0c3c687450bee0e4c1eb974d072e2a040da8a7f14ea18349eb46778fce19ac05f85cd1dee17c2335c5bf17f1041e0708a75010a29fc1e18107100e14e43f3854f1aaa0e5c1d68c6f0f1a17dc1eb8a8110a628045fa89750c9a4d2c2548ac30c1a1782326cc6114fd041e1768f711686381c70795b32e2605dc08385f70c9a095c1bd92dc8c9b3cc43a79527268d17de247928c820f1d24798934709b613642c840e1802200141ef80e105623cc49a384b9208103862a88b43000a00441e1964d07be4a342fb8cf70c061304baf85f10d4a15445a18107000a004433b88a30b7e03822fbc011150215445a1810714fe181ca9b97d92ebe3d7c35283971b1620d47da89ef0bda2ecc42a8ac30b7e2dcc2d9920326ca0386070835f1a35058e1e081628be31f9c2e68c98825319242a192f9140e257c2f085e3131e3214343868502523ffc26388d5114907962d390871b9a07922d3c6ad0401168e9a387668b3727d44b892bb14e505ee0bd8a7287771a943da83ba8aff2aac5538a950daa31cc542457b9e3623122bbd567163a2d643a545738d561cfc00783928ab72284be3417b8c124be45018a071c8e25c44c78d59080a05ea2acc589116e16422aacc0714f5151e74682b688231044ae6441b8b22106c21686cf21bd14ce7d482ed11ee1dac1ba874b0796306a296c76b0d3e1d3470185298e9652f4b0e45258d5a5012204d1f505c21022025cf1d0e361e1a023c04721dd000660f82e3009600047f84509906e1b1cbde45058ffe1ad44b143d99cce36141ec450381265ac227dc849072e588a27bc6a117210846766883d042113ce4248211842231da0e2c7a510de071443244e385c2221a01ac655006a2142268c0491fc1090e0dd8d330485129e7838af2894b1a947998f2489431b9c37586970891124e20986911022149c6388d1913be27940e081c30376254446884790d6e42d4b03449180d2480a1d3c3a30ebe128214ec79119dd0676292829c804b09dc495895b135e0e9c0128137026606743b2448d8d5a1aac3a4850d0a162ebc798419d8aea104c0ce4243846e36cc4f8862304e6090a242d5dd04be3caa129c63704a511ee580883f2ad911d63b98bcd03a6437c216906488e33b0cbf3817502820022221c81513be30bc5fa89c3038222943f792232c51106609f929e86eb4d1c21686d703a60c7c68e42b78fce0dd415b40e78e42039a20bc7e706ea0ad2208cca1010d10262a38978880f61e428743fd85b648ea1e5c25d04ae193401f84b3097a0f2a1f2c00f071d0f563f38c0505690f3634889810cd90d8e2e58a6719150d860ec81b916d50d4643e9212866b4fac1728338864304dc92c431d9112238217fc699110d0bc64ee8c9113ca272487f84f31d0e475a166c0af0676059c61b42c9902a277460a86791629080617994c8832721cc22c95dd0b75033e10087070d3a317c16892010ee610ac5e182cd29da172c2e495f10eaa064c06742018e0e1a7462f876b059a10ac398873905e1033e1649257019e080408e8abc83271c1c34e8c5f0ed60b34a7685c903260b441648b270f6a376468f82f1023a3e3a178c2d10e0e10ac66a845305e2088437f42018c0e18bc7dc8df3040220c4177c9f513de246c5d9885522e90b4638382ef199e0b42178c2cd08561c1c34e8c5f11ca1cc428184e285df1c1c34e842b19aa41d40d282d18d3a2034166c42b197e1c1c66a869d18be39041668551113e2644906878d05a20bc4666859309d218fc3da82ee85e339042158cbf0e0e3354166889f0d3a1bf42e497110b9610e453e85510a7255fc40a89dd19223c3a177c80b0eaa181c6c5814320f242b41c98a6d1b6a29aa168c5791c8210ac65f870719aa0b3444f920d1d2e1a7462f82d1094e0074048920085a333ac3ec8532859b10ac3f381d319a90b263518e3e856f1f9c2c4858d084e5df215ac7e72ee90ace00288fb29c65d4c1ca92073111041e766862d020e538c2f842af984a05644f042898cfa106c2c288370dad09fea26886b0e9a0e142a7874d0e96569c0d79365084a01842dd42698d4a35da131c6070c1a5e1c53a423f97e6153c2df89ad0b1e0c741e641138926044a083c62d020e20fc47d42398e4a507a102c98b13ea280c489420195ae35a4511411389821a949c792671f220fcc089803e83df605443441c587ae0f5401f87b10eda2d4c286874f06f621120dcc5292c2906463de8fae82df0b6c8e5415993ce263c4ee8bb30cd503e62de911681cf075c88c40e18b36) (ReplayFast.packedGroup 6 0x19c3a58aeb096e0fec25e8031007e3d542e6816109e6027c33a817d029205142c8409f94fe219440d8f690d05019e070805307160dfca71880901463ea4177825d0fce027c01f806707e602d42f58211160219d42c881ad028a05840be40b580a6538c03383f301c2097404f803f07160bb440480a31f520bbc12b87e7030e16442c485c90b9a11a40b093db187605f4016867514a6219402a80b50f15061e02994e300ce0fcc070825d013e00fc1c582ed1012028c7d482ef04ae1f9c27480bf006217242e6814908d205840be867514a6219402a8f67016b206c14d406781c2097404f803f0e821d54029838b06fe538c176880901463ea417782570fce40f446e841d084200c40338a7f1eca061c2c08149016a05845c1817d10e219d205ac7e70472080c0108701036205e443580b51485061e11d8187117908ee53a816104762e0c2c68871028a096e33a817c84771614561815102fe3b3c4fc821b931e30f2033c05329c603843a0903d04ae23742108031083a101412e809f007e1d541c5837f05da20240518fa905de1f9c0da85eb1d9a08444fd8a810cea06b40b0801f02fa05142c6881f1036019ca828a771ae6280c4ce89710d72520c3ff97c0835b1734650409f813e014ca7182ed01c2095c0518fa90fce06b422783f308ba164474686b314fd06b6070874100a6538c40480a31f520bbc81e88dd083a10840d6882d1eca086c438886484372a0453a87550cea145c7678519181d06b653f81b50bd619d4b6a409f81c21d04029838b06fe538c176880901463ea41778a7504ba095c3f3806b043606d42f58ecd04221dcc580877905a627ec33a8a81013e02440d688dd0a2e107429b41ad8872113c1f9845d003e162442b8d73103e280c11d89711dfa06b210dc0e10e82014ca7182ed1012028c7d482ef0fce29fc10d8f4d1f163694435845d1502018c79f421b94fe1d544048a751f26024412d821b14e5096e46e8585170621c43f586750a2d086e21c851110d62a0412d8efc835b29245548aa714622db45bf40bf8b123d5c27484db0e95014e0518fa901c2095c3f38f710baa321c188838f06f2014c15a8589056e4da410d80a31f52175435283791ee217c4070825700a60adc45184670fce1634b369257190e16249b484df06221d24177825d0bd619d40c6851702fa00fa029c0a31f520de418880e10baa1a943a4868f05de29d42df8053036a02142f58a8113f635cc5218a0305b6310c471405381463ea47b883110fce014c0d69712810302a40408a0c80a716fc56180a31f5203841778a750baa1a942e48f7106f217c434780410fce321c05080bf02f2054c4358a8114e6150c2cf83c1171e25cc1728331079e29e44d48a7700a629ba1bcc0a306220e3c1cb8fa90fce3dc407082ef14ea095c303814f1d1a00c453f8379072a5c4c33580a111ce21ac540859b10690f062a194070b3d0e5607080a31f52095c74683110fce3dc40d6437981463ea407082571d1a0c441c7814f00621f9c7b8803b06f206b6ad981ac86f31f9c33b9712862303840518fa90baa1a9434787e7190e3dc41778a7504ae003c02c838300624b74335837909ca2b0c2c785c90b9a0c421bcc0a31f52175435287e71ee201640708257001e00c43358c8707064b7434782ef14ea17c439385c915860c465398a430a86406406d42ef84ba095c00295a32a6e00fc28692072ffa0e2c9cc40e181463ea4070810710125ce4a7141079ee25d4c1ca40e181463ea4070810702e73dc402c8394820f041c07080a31f521f9c40482ed29c61d4c1fa85890b9a4f6c34d8ae4820f038405192fd02e6041c580863e820f3ea463b874d268e559c40486ab00b206b2070c10701c205ce27484db0e9d0386051810725fa0382083c0a31f521f9c2c685910b92328c98340e181463ea43f3803101c25d7ca8789f31e9a18fc2c840e1814600c47d487e710121a7c788863f05dd028e0518387071205cc7b880e10fce5d4c02c85d5001e321c2fb82ef020e1adc58086352c9a1272083c0a3071203843f383871ee201642ea8c8702e617dc177800f2ea6041c31f84b32a4e1d3a177c7270b221724983410781460e241c38f7101c21f9cba98059001e05cc2fb810714fe17543528c8716aa079679f8a80820f3c543a781070986363c26d8590820f59342868b5e81c3028c1c48b430aa20e1c7b886ad191200b428781730bee1374541964d19361adc17740a38786038408380a316861ab412f8d550a9e04a4188856b26961494b478f2b005e136426b878d16aa086c54081b51f724aac3e1885917ee280c48d837903ca079c52182db1a6e0ce21bccb430a9e00345b281fd0e26118c6e985a70b923a2a188c0a31aaa2c743aa83971686153c12f86ad001a041c07083c3078242bc5aa87bb1506326c177c20d00c637046fd412984be362c54340a381c219e47b886ab070a028c1ee85f70ea60fec25e959316aa19ea051c6791ee20e141bc86ab0fce041c0708a7507860bbc76686b71f722a0442a8a0112ea0c440518607107a1b543a840a38d6e2a0442a8a0112ea280c48d890f1ee20b6435583e306ce3f0461a8151117a01ac49c80a314860c1418382730daa1d4c3c6812914e51b5625486c798861782188c16d062217340c540a3824e054445e806b1272466419d8a430c16)) (q (ReplayFast.packedGroup 6 0x154453a80a30fce5f9c76180f7072e11c429c80530f1a026c4338a8110a228045fa89750c9a08a42f4409b814600143f38ec300ce29fc561855114ea5f9c07b8141072e154c29c805301361d5478a920110f21ed4060883313de24dc13185e2818329fc4058579103e0c9441981b313ea267453c8b7714ed026e05180050fce3b0c1d5806714fe2b0c2a88a752fce0504004803b01ee04a42a9880b0a72201c9a58375095217a44be8971013617242e68579103e206c23183f1064a4f2437e80db14e5026e05180050fce5f9c07b855114ea14e40338ac3269612a42f4895f13f225f44b88ec30282002401d8d8f100e04a41ba803900a6164c18d8093063e20a410087dd0de6081c6118abb2abe087a040d7e71d8605040b1400580ce014c3c680a31686035c00294e32ebe003cba9809b0e8a123c1c680810c0e0e5c5408fb9018218d43768a7e8183559c31f408180a62d0c06b80050136123c54095492ebe1a9408e8081010a4f0a040cb43000a17c406b80592ebe1c9c2e4801f00ce5d4c029809b091e3ee42c8840514ea2a0405194e30e8a0e343529549023a1e34a9880811d9a207c40d8a3b15b2389c501843d233638dc5188e0b145902065408a7f01021fc2002c0d701463dc4355838b000a1d441fa80c125fa084a060c0d71ee20e2c35580050ea20fd425b84a91686062417680f70ab229d403380530f1a181c31f86b715023ee42f2933310a1001605180d71ee20e2c00292fd160213a43aa806700a61e3453f8607158618fc6da8480800b3dc417680d7000a16442c4813f116d00163aa80d71ee20bb45a18421083a10941f9915701c22c0478a8031050a041c2c6800505da035c07b806700a629fc5618879002229d43da8ecf13de24dc30685e30182292a002cf7105da4f6c03380530f1a028c411921d0e5e1edc3dc803f000a2b0c0a241079ee20bb406b8b4300ce014c3c680a30b9a2b0c0838145000a3eccb73414594fe29d409081751d9e219c4f78c011501041e00f8a7f103e206c1228a432a0a025a070c0530e721d5406b80670f1a47a4086848f2a922a047dc8851140a27242aa40d79686014c05181871ee20bb406b873b0e720e441458d8b163a0384210842500621e2c0f1814b16c61ea43eb87db0faa163410488251e5e4d32070c5910b12052c45b40d78146014c0c38f711686035c08380e10b1e16440a285cd029105160a28ecc81c310840708030829317240c4806715861aac0b08f7105da014c3c680a30c0e160431f86c5164212dc8448da50a2611a43da8a8102aa05fc62441079686028c0298187031229d406b8f7105da0b6435583e300ce1e349ed85cd029229fc5618107035a095c3a38031098a10846d28589164210e430381b10f4a1ed453d80c1149a226c52741b188721e34540854314fe21445018a011b6a1bb44b888e312ea09dc53b85a50bc61a54056812d161906b635583910ea22dd41fa858883130bbc58841499d9a32840a2c8411d8a3a32083c06714e5035e0518053030e1aac5a1806701ae052c0a68091028a0e44159884902c209743a38149080a1074212810682e7062419e410794fe29d40aa860d020d0556561878d150219d40be9549007e1edc4288ad90fe22ae424c41498146014c0c38f7100ce36947aa85130b9211a401f87b504b5035e0518053030e035c1fa874725fa164206bc0a300a6061c7b882ed01ae1adc088868881af019c0518053030e1aac06b85cd02c22d0c3a882ef14ea3dc41bf90890f1a2a0433a8fb9029221240a88a7f02fe214410d8a068103020464241498b0205246d2817d16d1035e5a180a300a6061c355875105de422401580670f1a3d542c68155080a10743038e8d02922b0c06b8107150219d40be9549007e1edc4288a970931041e53f8a750f1a041a06bca7f14ea019c029878d0142035c083c1110f4a29ec08389f5133a041c4fb89f91392263c0b991af0eae520c5454173954e490c5444107aabe29da06bc78d15023214539406780a6028c2a78b4300ce035c083800f030d041e2a785bf1eaa00b4355841d084a0fd41f98ae9211216dc2d983ff027a02dc28a867a81af019c2a78b4300a6028c06b80310cd6041c0b98187a9c63684baf41738a9e2d0c03380d7006219ac029878d1ee21aac21084b705da369422d8b2121124f6c21c845f007e02dc5b9864303222a044288a031afa05c653b8c5714f1041e02c8f710d5612dcc0440d780ce153c5a185bf0146095c06b85891cc605cc070c80929c60fd4b6e40d78146153c2df8067016a0ec412b802f01ae4764a718b110c7d035e051854f0b7e019c05a83b104ae00bc5a18381020e18fa05ac257071a0e4440494e32dba2c441fd817080cf153c5a185bf00a6028c39b80b50e761ce48f685d51c0e5d7c1c8806700622c0478a920114fe035c0708da50b1e114422f869b13b603041fc40e18b7e153c1f985b30bde1b1206bc5bf0a9e162473183f30d3616dc2d980d703225a72033c02b25fa24a2029c0a31f521f9c070825704ba0bbc53a80531012538c03385bf013e1d5405a80311eaa107421283f30b6e16cc5748179012233fc746840514fe3d942958ecf1c3e29e44fa8a770d22477a05ac4e904b1027e3a58aeb096e3d54018406781c2014c1c5837f29c60bb440480a31f520bbc12e82570fce) (ReplayFast.packedGroup 6 0x2062df854f0cd6163c21883f315d1019e653835f273d014e38286a51c1a3c7408f94e70ea5002e3aa84a91c9500160058a7f009e0014538400b800a0df403380e91502028c02995dd001602140da808101fe03b442480ab020e280c503898f021a2034baf82d9027e4b3c060413f86fa06d40428a7b091629e46c388e314de1a44094cdbd14ed04363478a4305b6122c47140ed8102001403380e91502028c02995dd001602140da80ed021a5d7c352813f025235ca09fd5dd240604fa094c129140504fe2e388af2c5504a6723837d091612ec521410daace1aac25b8dcb101903b6ab383b1072e020403380e91502014caee800b010a06d40ee810701da04742119064820f57746b988510d4a4b3c3c6975f0406578a07fc081000a0df403380e91502002c04281b516de034c42280ab072e03b46b988510d4a1e342bb40ed9406243c5218a2b14ee0b6c1a289ce81d321b406bcaf91176064443340818c86035c0408a8081af001474a40c18406117c161881b17a9028e002837d013629d2033c00506fa29d4033809b8c1229c2033c0a3000a0df4450800b010a06d453a806701562124069956710da2a0406085f51ae61e34352809b0e950306503898f14f629c467e8d872eb629ba04dc713095212dc25985e112ea28042fa88d314e233f4bad846280cf002c002837d00ce026c4368a7920ae044204dc00506fa29d454080c105b6019c05188a10016014c1b38a7114e629e451586270d4a4b3c06b896f14022d1c2fa84390f1a026a06bc99b177e25d44bc8d592c82178420283e909922fdc8898a7721c224d480240c1810a290a033c0a3000a0df404280671485028e002837d0c863ee4040ce5110da3a7a033c1b505b60204436806714e1020636d8a751502028c7228a011ae5019e4508b6f14ee29cc0d58a2a8017001400580d301561dcc0da808500a62c7458080e10c0e050c06b837d00ce15ec684880d0a7257741c9873b01020ab45aa84ed1ca2190c53d81270eaa29d453c80e907c629dc060869105ce238c45f8e3912fa3f942f185e101fe132463c40e9800a06d4042800b01a6181c0298b1d16020384033880d2bba1dcc055814301ae0df42bd8d090a720e4c39d8081055a39443218a79024e1d5453a8041018329dc34880c1133a238ca418b7705b60b94c108a271306483a060c97d0bc2030406dc2db1485030634888c11c7226641f384c916ee4b4cc108b0b144d02061be83c314ea2a047dc964d10aa030450080810136290c16d8a791c8a028a040d4a508d5019e580800b01a6050c3b98b1d036a202c040873b07220ae445d80db01d200ec28a851300cd03a639d873929c600141be87c318d2043206dc00506fa29d40408b010016034c0a18b1d0e760e4445d8a8107861ce43c694e307c60b64303805301c2049c3bc8773010a06d41b388a114f63ee406d885914062804503891b12e2263c52180e921a2041c2bf8439192503a64ba85e314e646646c391112009036e1be8085036a028a040d4e307c60b64580800b000a014c58e80e1010a06d41be808101b6028c4328e51070a2ffc5aa40db8102538c0298b1d000a002c06980ab1602050c06b80e10ee602140da837d0e020fec3a9825d070a17ac0604081a9c6014c58e80050016034c0558b010286035c0708af92bc6020206bc11f1cde0e42040c1b5000a1dcc1be82d901ad002e0298b1d160203843b9800501d2538c0058081007a036a005c0e929c60f8c16c800506fa21b43b98b1d010a06d439c873b01da31a400580d7021b202c22f86291caa2372005c00506fa06d4042886d01d2538c1f180ed0e761ce43c682d914ea2a0441e8053163a2c0407087790ee63ee405185f50f72280c01f8971021a0e440b681510016041c21c84531dfa15fa083c8dd1caa438cbad8bd481db0b64405803b0a2a144c3db8067014503a64368b1d01d21cec57f40e980a62c7458080e1101a57744368773010a06d4002837d010200f4b2680c107c903864048572810320f45808773163a014c002808104ba00fc08680db29c65d7c1c7805d0551036e4368085036a0df406095dd101a0b6406b845f0135035e53a8a810c9235cc5018a7114ea14f424140c187c62a0453a8fb90182028c16d92af148e2924527819b14a1030604d843908a615fc77e82cf12e5028e7dc88a1150203a46b989391406391c48d897101da29cc0b9859f21fa2d2a040c00506fa29d44368a81107a1dcc5808b1d00a602140da84dd18d21d4c254840107f6203416c8081072203dc08696d7007e22847dc828f0bd225f44ba897111c6280453d85f510aa29dc3ca83d114e229cc57990e9015a43aa040c2d906fa0e1c040803902da38140a8800b01d2026e93986f881030b64620870100ce03a40c5800b02a1019e2d985bb0b8e33b2029c00506fa0034356825f00a62c745808ec31aaa050c08680d310da17dc39e4053800a0df412f8a75150e210c4368a810c9200141be8a7504be2a1c421886d15024d2c2548b431e5614942b085390d5a02140da970f140225d453d85e901ee5f9cb4795df15be1f0c0298a2f0b862b8a029c5c71eda16e422c8b8c800b028c029878d00ce001429c855114ea1f9c76197e7028203dc04086b716022a0483c934b147612a48a58a008103028c00287e70aa202040338ac3000a))) (q (q (ReplayFast.packedGroup 6 0xfc469d87e7304d023e540803b0f5e29d4324975b06b629fc61f804f0b8e17342ad408586b6021453f804f011e3b240b58a70811f00ec43c9594810b001455e803b010a2964540835b036a051453d960b01b2280c5038a7511423ee4723898f205202ec5b686091b0e2e3c6a5868714de0284035817f0b9e03ba042c00514b22a041ad803b17ae367c2e3816110f22af453d872f028a0b8c06c8a750c923e0c500892512ea023c58080bb0c1214f42f0902909521a3c3b4874b0ea2145475e8084817732a454d4085848e6014691836e8077001401d808501761e34352816d0e2603ac382835b1b3e245c4368be9157a2a0453a86491f06280449280f32a1e023e015808f1d4d03ce0028a5905c6091c08f980506de578c1cb824a81d700ec04280bb02da1c4c3c686a507da0ddc08b80f301d621b401d8085017605b43c686a507da0ddc08b871301e62fa453a800514b22a043248a710c123fcc258416d8f1a1a941f6800511a62fbc37d846126223ad435882be8177021401d81b5017608c4382869d17ae0f4c364819b202e23fa097c5a10c16179205dc03b036a02ec53d41178a9e16fc0da86c9141202044ea845f2d7503ce01d81b514f502ee042803b000a296405d80f31b3e3c8c7b6886d15022bf45008a05140e25d44e4898f180e2fa453a8a710c12192429e8d87236a40a48a78a890206488c4b440f3810a00ec0da86c9003e02ec0028a590d4a03cc1ac87130b5201540f5880d1502572c9888afd03ce117c2af8a03140e246c4c78a71296e02842dd8bdf0c8629d4089c609096103ce042803b036a1b2405d8be914ea03ac4368a810c9229c45378cdb14ed03ae0428be914ea32ac1408a708177021401d81b5004e16fc2a789170d920624352880d13aa1bd41e9403b807629cc07987050e2605b40758a7f01762a0443c8d9f019a044c08b983d0c0e2fa438280050cdd045e0028a5913ea27bc48d8bb31aca2fa2089ca81000a29d4306864905ad02ee07580f30e26008453f804f01761efc53840bb81e602ec40e8caa817703cc38980b90a9e16fc38280ba81e729fc02780f306b22fcc53840f38172153c35283d3164d03c653f804f10f2423453840eb9e4602140b986c8810b29cc01dc085007602e60838a7e8077001401d87050d3a0d1a01dc1b514f60214538808501d61c442ca80b9007629d44508bad0c1229dc0789335104a21b45408935045503c601d8a750e22165404288a101e20eec54040f18c121c445d68595126a05ec481859c81d7165404280b9007629d45d68a710c1212c44c58e4712e2586c4e98ab28173165405c8ca7036a29ec791803b14ea021453b8a6f164629c205cc35b1e4600ec53a886d150202142ca8005157a2e3c0508bad036a29ec52c8f7f140e263c079817f01e228044ba8c9308722284814868f07b619d40758ad101722032078c713047903ae0bf847d0df21edca33817d01ee026c2f140b986b6001498880b926721c4c0f586fd0abe03c4075817d0442048c1db832881e71a2c34386092e8903c604780df024605f205ccf2306b600845ea881b01e203cc047831502fe3b5a01dc085002202e40d38a7b1502001452c8bad0b2a3dfc5008bf5007629fc43c804f2c8a329c6d6403b975a0044540800514b23dfc503898f140a272450189711c8e02142ca81a71e4602e408994f3112e045c29c95991baa15742ce859f086610e40508b65004204bc40d836d01e200ec04785350b5904beacc8b651baa202c3528a7b1e4620a423e8ce911a61be4a088c070f6e52e43aa8c8c822f1a94a7985951e46004405c8a09101a4c442608117035607ac0978607163e210484c88ab19f106ae2ca8bd5096a10e45a2840b2135045e26086a518c608bc08b86f1168a264c58f41a780222a045d6800514b23dfc50189710b2a02145d68d6082272a040028a5906860d6c89e89fc810b05cc0428011150215440028917175a29643528a09101a3dfc9888a07131e29ec08986070c5a361c43c88b314dd044e26085512166044a042c91714ea05cc0d38c470e0a0b441878a7b14de068c042898a834f29d4002891714b2069c3fe886d150232e40428a02834f29d448b8a7f0c1a0696c1e89f5010b25c4042419b8e0a1a7433e83b5101a106c9888317084a33520c4c54f0b7e1a94161961882e706d40b6c24114fd058eac68a15002505860da80130b863d120aac0270b7e30fa097c005025d05260028b4e828b05ac3f18f2311e904fe4368b6e821b001476d4107809e29c2009c1b514fe013c5388a790b2a03b400940ff800a29641719303209641a45394013800a296400980ff0199004e0028a591502004c07fc16b2159004e451860714221f140028a5907920b8c5378a2b03e20d2c0098d6f123a247c3cd8799112a263c10b82190cd209b2076ca7300c70044002854f0b7e03a4031802701da228c36280ff01023d9c0a685870c7e26b426d8f752b661aaca7d40ff8b7e1c7c0d3823e81db009ca1689da80c700142a785bf01da1a7c03181a7289a3d542c786d7034a1a046ed96ac81db16fc2a780e90e5e38f45f989db01020d7c1f095b281d3001464d88710f4a09d4a39852d10ca153c2df8faf05620aac983910b1eaa3c52060c5c90e3a128a055c69d0882378467382028147435c67d40439c5a010a042cde51421) (ReplayFast.packedGroup 6 0x149c56180071486001452c8a7f174a32ea009c0130046009c00e8007002229d453d8043009e033c382869d00ce3784436907314fe109430680ab0eaa570c4c4805394de490c539404f8086001452c801d000e009c53d8a43145629dc1a28f47009e29fa021ca79000e1b6c3448005002229d40038027293e21b4021857d19a2399c3c68a73145629dc2a18be48047014c0118a7880a7041c53f8013004e013e43682ac8047004c0088a75004e007436d8023008629cc5388bad011d010e008813e804f001c0028a59004e013c85640278086009c11880b8809f010c013804f0db60364083813f14fd010e0028027009e1b6c06c8a750086001ca4f8a710916026c040404f94f2013c0098027010a32aa027c0270086001c0028a590e2601540278a7f04623db449c8a7714e2290c5378a11082601ec02989611216388c2b88f7925a2186c85283991bf9014e540800514b22ecc5838afd1396282a027c107004f00740138a79009e1c4c02a8cf4809f009c53c801d14f6001c521800514b228ac1a280130022013c53f8f4714ee42743528dfb0f6a19cc0298e1c809f004c0138e4d14f1009e0218007148616540028a590db603b402b8a7f004e42b2021c05b009e02242a78043116502260448a2b000e290c1a2801d14f6013c2a785c314f2025c53f86d914ee0cb46f68b02809f022402d8011000e290c538848b1456013c53f886d21b22fac0868a7914ee1d543964089803a016c4268899000e29fc0d480971485016e003800514b242b402d801d0e5233d202dc005000e296485688af0112036402d81290b5d0226003800514b22a0485688af12722af4a4f86a51895016e00e8005000e29ec5408abd293e036453a864914f229c43c786910a7a52a2023c78514f100ee0028a59002229d44368deb14fd007601d870b003a21c4134401d800a296400390ad036a29fc0278a71150200140da8a7f00b6007201dc1b5004729fc0038682803b001c0028a591586134452140138292001e0098a710076004c06c8a750112008c00380b9003a011c77080d9017229d4023853d036a001452c82e3011602ec3218d4f14f229dc5f28a2a817729e4047c53d0c12001452c82e30fc225f44c585e10bc61a1453d851f098e040453b8691117e3b944d4840d090e31e2045c00514b20b8c53a8a81157a192442a8a790fc2280a023c53d0c12001452c82e310da2a0455e86492052311442a8af11406281c723891b131e15bc2b68a0b209615a428f8047018a0fa457b8a1c811300ec00980d90046001c05c801d14ea001452c834314e20334304853d1d663b844368a811f7240a453b8b6d126a1a44be04023800a2964171803b0026036453a80230c1214f40408007003e004c01d80d901720ddc81b8acb10da3ee4044408194f229bc1758a768047004c538401d800a33c2009c03b0026001c277801d004603040408007002613bc0668023007600140da87fd10da2a0455e808f2c15020653f8081002229d4ac6860d034a29ca040cac30111008e00985c909de001c01d800514b2153c04080cd00c6008c0b18a81157a022c9cc8f75056a56cca9b858f0ee256740748a03123602ec53c40e98e46001452c8f8315fa190c3c681192b2502ee1718b311455022e0028abd1502296417180cd14ea192453c8f831dde28aa040c5c90e3a2c62011c007002617240118063a6223af422887f5170d008e00985c90a9e3dd420b8f712b66163c01180630d8a133400881b701e1018e002951925b9008e0028a59000e004c27780cd00761ff4436808a8027001c01d8013036a008c013854f06ee3dd4397808117e60f84b5d402380261ff443681b5000e008c0028a81003e00ec81b8abd14de582c5018a7b14f21e3c5618aa514e5008e0028a5900261ff44368a81036a001c01d8d0c8027004c01180e914fe004453a860d158600ec53c8a6f14f63b4407640238026008c01d8a810176353473e93c28027008c0028a5900762fc41a1835900c6004c045cd071501008e003803b004621e404580eb02aa004a075ca7300462a0401d8ac3000e03ac5018971172629e2075c0051f0502ee561803b000e02265408005157a0334044408f9b0203fa045ca81000a00ec1a1835900262af456180899b3203fa011c03b002229d4438806314de29ec5398ac30346150c044898a800f00141ad800700461efc7b785cd01261f8c892886d0116008411a83f106521f9cb2489268117024c2e6835b1ede1efc0028309092e47ec192951b0b25008e003835b0076008c76483692eb65654042c86d0171008e0028007002200ec05c81b510da29ec6cf8b6f263e22843038023010a2eb48098a8516da104c6b38ee4810b001c05c886d263e181c6cf801111422dbc01d81b514f6001452c8a7514f215fc7688a890d22021470d8447088a402417189a507822d2c9e74085800e21b40da8d9f14f600143c6899707b2353a011ca9b1f9e371a003c0070fc602e400387e314e2001401d8a81000e25943f1808b036a29ec53a86491762281c4c78112800f001452c8a81007602143d7975b14ea19247c18a031402281450389711afa25d44e4898f011e06d453d80bb01d640a42a4854b0a7a28cc2cb8f6300461e3c24389331c625f5c85d900f000e189409740eb920e18246c38ed50d222a2205dc0932636)) (q (ReplayFast.packedGroup 6 0x20446c9889313be27744f386230c422fd45d9898f22de33940ad911a81e317f453a40ef8c0229d2076c60514e900ee901803a800b0014b5540eb800a3712074c00523c503660028e0881a3001427840cd800a5c72060c0052ab102fe00283648177001443d40b9800a21da055c00510f902a600285d6813f00145564097800a1762047c005153d022e0028732811300143954085800a1cd2040c1cb288d01c64ef836b2b8500ce22a89ea8043042437c40119f5e217c773400b800a00440058a7c80231db46a2886f277600843b681c50f4a00440a783b9050609f40f7950f0d56338ca9c40218eda21bc0e287a52c4e211498f91f310ca136ca7b400b804200443e28a7714fe2e94005803314f20014348801114ea213479b82db17f636cc40983a507461d844ef89e513ba2294454897913522c1c4dc908103ea24cc62a84ff1e121e7a019c005001600cc038864315863b1c79b83c316aa0b6c2524071800a1a940058011174a29fc019836714ea01c440185430a9629cc91a8a6f10224f7c4ef89dd13ce30941d283a312ea570c583898f22e61d543438f3711aa04442b4810509521792038c011174a29fc53a88110912277a005c011174a29fc0108a7700660d9c3d28a7514860bb40408a790d4a02145618a730a86002c59c8a7100e21d543b08111095217844be895f1c8e27e44cf883480e329cc53f95c300e225bc20992cb14de10e47c6400b96ce002c29240858d4a48d4537881113be2efc7348a710a9e0cba040c01114fe2e940408d0e803300648d44081802229d41b38a7f174a020452182ed0eaa1d843b185252bba4f7c408839724b2277c4f289e7026e04cc4d8899b177e26a44c786430c8e192c94d868d10d629c428c8b551ee22ce468980412b66123453783270a2e06cc21c92bf15ee3152040cac31022277c6128bf52b8638d4040883481071d841b540818ec2550a019c7c5004200cc53c8011174a296453f8a751022277c5fa9709174629fc1cf86a500222e940108a770f4a29d44ef89dd17ea3b3c3aa876102221d3425482e300ce14e43ff8b27141201749888bef08be578c387982b0405019e4ba82e90bce25e43499024806729dc3488a59002229d442682e324a629dc3488a5905c601742ca8ba514fe15242a582e327be20441d0839f13be27944ee8bf513522c1c7678761114a2c4c46589b910fe07d44998c5509fe1e7cb1680331e120d041a780b080bb2e7c539405791f221fc13392be80ab0014ac88a7c8043019c02e80c3038a015412e87a50ed6149402d80570d3e1d2c254801114ea1f1401083d706f60e14570803f097a5d7c29c87e7127a20544ef89750bc20aec3328fce80430014033805d00aa1e943b585250d3e1d2c1e58057010228a436b87190e36008416a8c1b06324d1c1d6831f09b6486429985d081031e943b5869f0e9600446c7850d2b91017600287a50ed6019c292869f13e6015c02e8e030fce175c04f811c80bb1e9434f876b0e96019c0e280550a4a0f2c12e80110c72020443583d706f60e1401f818b190e12f4259805d02a2101a040c067038a004449e884d00ae2cd402d869f0f4a1dac3a584a914ea190c2f08cc512f901e69668a7280cf1a7c3d2876b0e96015400880670e321b4c6818a2880cf1e9434f876b0e96015c03394bd00b612a402a961d10de2b0c0088a751022277c4ee897519221b1c0088a75061a150c306977080af016c34f87a50ed61d2c2548055002225b4437807900ae00f401c82b11b1e126c43586430102170405f4081802229d449e881113be25d424585e080af1e943b580550d3e1d2c02b80111f5e21ac0408d8f2d0502063d2886b0ed6015434f874b2cf2015e59f852504ba00fcaee8faf00ad01e63b587a50d3e25b4437874b00aa004403c886b2d2e02041eb852507120dec1c2803f03165774a2684bd0a1612cc2dd8639080e3c640a840818f4a01e443596970ed61a7c3a5805525ce1b4c36b90bd0e3209fcb6940798ed61e9434f896d10de016c3a5801114ea190c3388d8f00f21c64514407989521f1440889df13ce2fd44ba898f14fe1abc30693df1062179413b812d0d0a29bc29089d080cf0ef4381810880b7001453e4057897a142c90185ba80ab1dac6cb404f93ba32447e14047a9c62d42021c74d07961d2a01dc0832e25009e002835080470014445401d8ada15bc03c920e8033580c27285032852541c9a3951a802700145409047198629f2003c5cb094500160028a59000e009c009820b148629cc561804312722844054801d14de00645388dbb1af62a040088a7510da4acc53f804912dd00660548d53165e01ec30d839907360064068401d803a29ec293846d004e29cc0218a110152001c5618a43000a29646bd8a81002229d401d8023256625cc4b8857d1392262c66884b11cce181c3c693b31085010e0138a73003a29ec0038a430026001452c8043150232e4500804914fe5d6c537804f14e21f040238c7d14e9013e0138a73000a29640218a811972281c4c7801d14f6004c0038a4314025d6c537852715861a2c09a8925140625c455e80c3293e14ec98482371bf23fb4848839904920dba021c01306ba010c537882b1a520212021c01114ea009c5398013000e008c436890d26365a840868a7914e2026c53b87552941008e013801d14f6) (q (ReplayFast.packedGroup 6 0x1a4424388b11b12241477f41a9857a09e43a6878d14de27944e48afb14f5062e4048ced091e57ac128950e82e34c4440487b508be543c12881a8817b02a405e858f02ca2baa090c05b009e03841da808d103227944d48e8d0ef62f342c196bb0d56062c125843907f6117c3a5878d02e102360708e8d0ffa18d431b81eb00b6013c05d808d01260a3c1768f1104ae05547a5964d024208bc1b6408d81c21ff405d83b503d6016c027808d051f2af4120c81513ba2ecc5f18a8080a7014c53d418b80b6013c07095f91032279c4c7860714f62b0c25840e9864e073c0744109876a18d474681090315075657b8e8281d303a4193418b85da5bdc074c1d501d104963228649156103861c580e10716349c61a88490eda1d543fe805b009e46a440c89dd1922049406687e708f60e740d081b3010a11f4c3e8150824b30d4424875500b6013c1c591a91032277c4cd89dd1922349c2028125195a05465448aa7259a2afa092cc3510924bec1f9912704821252070cd271f8202544248c35070e03841c280eb0d560fcca26828f2b7200e40c5812502a10e2e42487fd0eda02ea1c2c0a907090e2655e8be2813f024c04f438790923f0497d809501d50e16075858d07ee4bea1c0c3270646072c05f413dac061704893843107e65e9c09e402182221ed4010428fa39e38bc67640e1875e0bb463586c11f821dec3bc85a30316025405f81512dee072c3f380e1001e24a42c8944d083a02a2046c76d179a1ff44208e8d05da5e64060808d01d109068d480932bf20bb4147850304824f240428b8103bd0dde7d795b9291e21aa144c77302d611d41d791f3138e0a241ea436daa9254e2195cac314e636747e1409f884e1d0a027c05b00aa0da4a838ac306860ddc04f837d150229cc1b6804f1a4d027e04f805506d2541c561834306ee0d8c0618b4d14ee2a045398a6f06da296469395f9015e02b419589df13ce01742a18a7b12ea263c875914f1f9a31fa04fc05506d2541c1a1837706fa0d0c02a837706d2541c04f8a5919720dfe5da836c86fb21341bdcabd06f32b0c9744377875e4ca21b6c81100b50da6c0c805a86cb1a443c88ba086c3059c9d6435f8c9230b2185c6d703660c2a1aec6731f5e344c2de97a70322278c2a3435b883a32020eec1dd01e10a3638d828c86b31a74383845917a90d4640486ad0d561bda1a6c1b70ea105d611480f102ea38aa1a5c115068a3e5410f434795ee22d4a5b88cf01610d160df86ab0e9507de1e7879b03ee37221a0c6a91c210c3e230830e865b06dc3b4431f90121aac10f839282330b440db94fb045203c40ba811886371a746fb431984ba1ef43a641cd839a07f42d343178f2e375a18acf271e0e375c42843119e4e3c1c428879521210c3e28385b085a31a943db82d0861b0bbc3a542f38e9627cc177c1b70061046601f957d02310bae29e88110c123402173c527028e204458b87971c26277c311862117ea229c137883285af183470942af93ba2ecc324860d055d0b560db80f085a71e3c4088def24a636c44f2853f0a76150427e8655135207ca168c1dd0e950b3e08a82288597150c97c8ce50cc64cfc87f8b8a858f32d413b88a8800f1c84067801b000d08ee10f82228287580c21293110a9e1704b01935509ca08ecb93814303a600ea161c323064e076405f42bfaac621140f1956685771a8c73c42b98d42109436842b78d3a1c2479042b5843e5c4a159c21f04510ac62a785bd0856427c8388f55076a127c017823a855b57742da858b09210aae0d8904c840b192410241c590c2071401f42a98c3e2fb214dc0f12eda08a214bc5cb184d0a3e1d782ed28010a2e037920e8407047c96f400d823e080c3a68753001a1de4286822e850b55fc14241f3889225144a4888303e6223a142cd13021a16f45a18b552ace151c3bd84f28503149c63f85dd0d1909d6aee848516aa3b0a136c6d10dae1c844c8426b815a220a134d4b5007d099e4ee869719222df432b4263a246250a12dc0af069909660ff8c1c825719140954253852e0b1a125c54f13a9092616f8d3e8347117c0d1415d8c9e0572031c5bd00c509060178e3280871494021416b8cfa05aa11fcd1f1ef508f601590f28477176c31f42398bb619ea11ac5db0c75048e2ed81228013176c00441218bb60482092c5db024908c62ed8560845f176c261422b8bb619d2114c60314e9088e2ff8a7484435e7c53a421faea629d210dcb0914e908662f68a74842f18ac53a42138c5e29d2103c63314e908062f98a7483df17e453a410f821e29d208ac11514e9046e08d8a7483d718b453a41e38c6229d20eec4bf14e907163338a74837f130453a41b7897229d20dad59914e906c62ab8a74835b154453a41ab8d4e003422f8bd48257182409541a99012088a07dc0fb1789069e2e287e4834b0d241fe41a38d562f2a0cdc61309f10626405859882f700f422640638612018a047c1bf011d05ce980809e8077577401d416d8e360b2a0b5c3b50835058e3f385fa82c31aa45ae4155805e34ba019c671006503e62ca80f882931aac22d41458a9e313a09fc69f068d04ce35395e2825f153c53441298f5a263208ec6a51e4904663529158822f153c488411386ae0d82086c635238104261798252820f1ddc13541058d5221ca080c00b150103fe34e843481e7) (ReplayFast.packedGroup 6 0x2e2404f4091803e001440a89dd192200ac69385430152167421c805318b6349c04887b50d4a4b7c688800c8153007c00280530056556c5218d270c862adc322864b0c8e2a9c2368d2701222aa45b6881513ca26a44ef82db1c8a494c2a581f303a902465938ec729c60d6c25e8b5480a7014c02d408d8eb234d2029c01f000a00acaad881313ce263c4ee8c9113be290c6938a7714e629bc5618a7b0a864acc8538c7f026a268c027c15714e6048c06180ad063a0612015ca810056007c027805b20f200148c4404f80b6007c0028bcf005621d4027801f000a00ac5e79236809f013c02981eb0b7a1634015801f04465a942c5869a80a7007c002881500560232026c1bf06b500ae540802b20f20d9c027846d003e016c0d687e7031e14e4002957f102a277c4ee89751766324460a8ce510aa21443318efd1f862bcc45a80031106251c026844b0dba25e2015ca8100b6007c0028bcf010e19240278091021a559c2de801f17c621441e1878d0422014c01540918122021a001c00307d63f22048c01f000a20544ee8bb317c64f341518c9113be290c53b8a730a863bf41b089a3182a00dc4df8ecd01761f143ce86910811014e2e582970b1a559c0488052810f07ac76680bb0eda21240a59566809f007c02780a91502016c04381ac81532a0402d804f0fce41e400f8005102a27745d9970e809f2a0402d804f0152007c043c0050c924622027c05b003e02a404381eb009e190c09740a99502016c76680bb0eda02a40438595003e001407185c10c923b344098c2d13ba1e345d9852510aa10441e188410421038e00f80051d9a02ec3b687c5015220b440a89dd1766038c42a88512e1e0f0c3c684f3072e559c42084c5030601040028a4314ee284440a89e7131e277c4cd894b05b64b84b1181c3080a229484a92230d7100f601e823881c71924054c087003e07ac0278861038a07ac766825d01760db43b681b72ad1013e027822301e2170434d912701d5021e540805b010e049400f8005102a27745d98388810f07ac0928103003e4eec3b688491d0a03f41dc8e6504fa0a1c02b85910b120a6c05481bf01c6039404386ad16361f741228b4e824b0494540805b03d63a341d8801f000a2f3c9e68be30f1a0f0c10841258206007c3b688492ace0ecc02d814b0456001440a89dd192205ac5498ab1024a4b342a18acf0f460bdc29281832262449c043859082d7001440a89dd1766052c5f193cd07861e347d4818329c605ac2c685910152449c26f930705ee09741c184672e26145c134416b9f52021c0b541838d5612dc3a5416b815230ec34d93db236616240be912709be4c1c17b825d08ce5a8a0a5c1b7045205061a5811b2a91040e00f8a810176040c0a081eb1d1a18dc75d827d00b600145e793cd17c61e34427950f0d4a2ec20a0c10301763aec4218b01029605042c8912713f6016c540812f957a4ba2081c0bb1d9903f60a5814101d3089c2c8409f9d9a0a5c5ab956880af449c9b48750809f06b489480f0805700ac2c695cd0fce1964b87402b8d3600ac0a583b1287a151a015cfc11aaa00ac2a3401f80b6013c00f91f30c6a015c04f80e92bf246a440c89e7131e27746488b0713ca27244ef89751a4e030c26283af14b229cc5378a7b1586150c9658527229e31fc1718569087e42447f68f092fad03a600f91f30c6a016c02b91a9075e013c05eca81103202364ee8bb315863e0a031cad5256e2aaa02bc01f23e6016c02780631a4e015c086812280af007c8f9877900c657e4693863505120ebc1cb805b009e20644ee89e71922263c02b83c314ee284453d8a6f14b208cc17183c70a9e3dd41ea808d14f21a4492980bd03060a0205ec527103227944d489c913be266c26280bd05260c043e4931916250236352808d022102f62628b170fa21d6c3c68b1310d60c042d58a79092a1a94046c4b72e3d015e40c89dd160e27944e489df124a266c69384c514f629dc5378a590a4e3edc171836f06e2066414c810301fa015c452896904ca1f4a031c01f075e016c0318a81157a55ecb434063803e47cc1d78abd0c6a016c0d681b701e2190c9748a80803f016c027801f0ffa018c04985cb06120c9c0468d27017a181c746863509ce20f40e7858f083a03a4019812f045e5e9a074cd271032277c4ee89751922038653992b301425c4c07b8c7a817b018c049816b003e0c2419381b30b96016c02788490b261d5420280e0811b018c00f83090a06024c0b58327300a016c027808d071609040f54063817a0ed474681eb003e016c027818b01d2018c091c819024627720c6ca0f1bca297a0c5c0bd0ffa20f45e681eb003e016cb5d86ab027a05c6031944c827b5bac091cc910465048617686c1091e3132084c22f0ea502f67e0809510921d5461a801f00b6013c05e8591080a107498883270366038653b8bab0d7d02f640583810fcd02361e18ebf157902262a18be30cb20f0c9d185e280a7014c05d884680a730ac424401f80b6013c07083b5011a57e4746877b0c6a007c09e881913ce263c0f5860700a5007e090804f01c2016c1da808d2bf220644f3898f13ca26a44e48637031a007c746877b179a1ff427381eb0c0e042407488092622048c05e81710112062c01c8153041206a481980bf14f60ca413d8a790e9a1e34537851f14ee))))) (q (q (q (ReplayFast.packedGroup 6 0x5405d8a81001a29c453d8a77208e29e499280c51486124c40889e51352314c4ee8bb30d22214c19882d2802b02ec540800d0d4a00545bd894d0e0e1c2485680370f1a380405a8a58806f1dcc3a6874b13225b4c8324015902227745d986a501762a0400a8e0115fa296402b81b1006e1ee43db803f038a046c02e80ed03c61ce43a381bf2ace538c51b4057902227745d99780802b00345388a7b14ee20444f3898f13ba2c1c5d989df177e1a9405d8a810f1a032c02b8a4301a6001400a40d3801a29c47bf8a59006e182405691eb06221a1a01bcc4d009e081c069401585b61e5c3ca878d0c86192432a884f03620c5c01b83731a2e23bc66980a1002a436c06c405781762a0402b88750189032e540800d14e229dc40889dd158629cc063c53b0d960cca062d31f040e078ca7840b5aac60afc1038c02815b14f430a961e815349c491d95568097527c00289dd17662c1cc3a8c1f14e2012c539409f88b23c0a048c1b709d5023635282ed075e381c02b95dd04be2bfa043c78d06890196988907111fd018629d833280bb1ee43db803f023603bc0db87392ad1015e7038a192bba593412f8f1280a714f4308404f96020c3200ac33912f2005479d820b0109012e1668f0919f500b60da823a801b003402d401f8e120c6c0a28e9a801b003400f8005148600b421588130ee61a7c8328add04da06cc515874d0f1a277c61780cf14f20cdc6368a7300d6045a016c01f001a00140168d27148629bc40a89dd1922013c53c92cd2afe012c52c869f010e29cc643877300a629ec29389e7131e2c1c4f2895113be30bc6ed8057186a13ec1cb8405060a11e4239806b19fe284406580c705021b8465740578d3e3fec3b985270c0e2f346c9868d00c20194321817f02ca09fa029c77d00ad013e00f802d14860014537881513ce263c4ee8b0713ca25444ef8c2f184a349c00686db0d3a014c53d87730f6a00843a6804f0b2a153c826824714b2527c6ed808d00ba28ac0488ee9078a3c240f682a48123149c1cb839b1092181c6c9851f0d1a192c6b89090811b1a7438482b70da63a340d991a11091014e34e886f0efa014a043ca431a4e0b6416e944d14ca296c9668bb680bb1a7c6178925139a10b402e40218d3e1ed43a6811100424674384820280ef142cb09405d9a4e1ed4088874d045e091c28685df06dd015e2a7886f18ba379c5308e8d0c6a0a1c141853109ee1fe423287b31f5e00fc70292b480a736fc38191f0809f1a7c3b98525189a1f9c746804e8097556c521804f0096022c17a404f8d3e1dcc42483972ace10b42c8806b0615012e34f87731a4e3a3431a8257047a5b947948425045d011e18d9748805b007c540802d000a20544ee8bb310ea00b452c8a81003e290c002881513be30bc10782dd001a07ac023877d0e3621241cb88f10605011e00680bb1ff500b6006878901761df4540801f000a20444ee8bb3005a0d7c5f1878d07863ea4279869f2ace10b4025402d835a021a015c2df09c5003602d8a77001a007c00280470056290c6938563293e29e4348881300ba277c4f289dd13ce266c6178e4512f226a4583898f2a7a002c6ed8a7b005a121c5378281011a0d942b48077116a0924840402d8a9e349c08685bd1a2600b411785470ef60d74bd385b5298600fa016cd131a4e043411785bd0a9e1ab440681af03121d4c21c8d90801b29dc015800b003e00140238a431a4e527c6ed800d0a721ffc2a585430a922c9c02b96ad00c229645398a7b1732204c0168a6f13be27944ee89e71422149c4cd8c2f12a22c1c4c78d15011a0a0402781c31ca5013e452887f03764b4435e80c5019610148e5833b08ee16448ea86071cf5003600f80470056376ca4f86a500161b6c0028a431a4e2134006854f289a015c02096ad00c22e6440989df13ba279c4cd8c2f160e263c0168a5914f628445378caf1a2a488c87589691376051c78487a10a36147c6988984805b44dc4de8cfe801b007c023802b1bb6002c36d80051486349c40a89df13ba279c4ba8c91131e003402b804114b229cc5618a7b195e0ba496592b3229e1a4c875804f128a3a2463f844a801b007c6ed86a50f6a002c69387e72afe4b2c21c849500a64b7c6888f97023e0034a878ec7005a59e41174057964e1a943da8d27035e567ca878753005a142c117404780b629dc01580472afe007c002881513ba324469392cb003e011c3f3802b100e14e4abf854f000a20544ef897500ae556c4f289a9031e349c53d8a7901220caa02bc25f1a4e1ed4a878b67076612a46aa80f70c8a17a2029d2df0f6a07f404286f8808f016c01580530b2a015c08685bd1a26559c5aa8ecd050a2d0c42d848f0b661144023405794ee00acaad801f000a204c4ef899b013e279c4c789e51352014c5218d2714de29ec53c85270d220d94b068057011a284424380a916262bcc325818118fd02a6307923080af17042ca8ecd16862d5c2088e8d0c6e18d44208257016a015c5aa814902c501de2a58691116a2e9c840807725a1027e0158053003e0014aad881313ba2c1c5218b270f6a538c22f8bef026602140f381ff27e60284adc405380b6014c5394091890e4fba029ca770056024400f8005102a277c02980a91a4e277464892b30a861674693854312ea11b406d89790d225f0405685cb07de) (ReplayFast.packedGroup 6 0x6fc0d18402808f06b40264045a9c6114c6884011802215c200bca5115920b6c7ea4011930a01d4911400d8a7a3c5a000c05b0002002c00680110002290c002881513be2efc6938a710a7a026c2b6840513ce263c53d851f097643748f5804514f227746488b07185e005c357882d05b61dcc83281b30606012c02e8a59195e391409586991106011a02ec81513be349c29e869f06320d9c1cb8bbf2c8247ac4f3898f13ba324458386af00ba29cc02382751f5e24b40d383a914de09dc13797f480bb0b6c0959540808b00340008d270022001440a89df177e017429e809b0ada1014022404b8c9615a43434047919a2bcc058816e808b005c34e801100021dcc3da804720c900ce14881910b71005e02d80110002003441680051486349c00b803314ed010672282ff12f100ce40a89df177e29c4056853d185e2774029809b14f256942b682db0d2231d45768caf1991005e693843b1486349c5388005102a277c5df80ad13ca2254019809b14ee47acad28b33097643742b682db00a6268c537840d01f6218c43f897b04de005c5154033902a279c4c789dd1922277c4ba8bbf0066010404d8ac314e62ccc23785e08083279c4c789dd1922277c5df812b154d00e64318505060d00ce09c88148023016c00080110d5e349c006800b0ee61a7c01b805d0a7a0104025813f1022277c4f28975139218241758cb700d610140198c1120ca577425481d9190e29ec04582d9262211b41f183fb0bc2179c4bc8643008a01a401c83770f1a432c7fc869914f101060008d2700ba14f40088773008220444ef89750c1232dc2028c110952509453940418002349c02e853d00221dcc34f82f906ce0ebc1768c6b063204843608ae10392181c247803f102a074c6bc874b097a12cc4ef804100d612a401889750586049c061807f11862354936404b875e09d470340378d3e1ed408880ff0e9a047c96f920d07f65b4c032919c806738547f19070802329dc00880010016349c006808d14e214f49728a7b14b229bc1718811196e0bac92989df13ca277420a86910d6a25d444a8c9114f21ed4019960f08b2027c38a849503ce0da451584a9042a0b0403340338a7a2b0c1318a72802329dc00083af05da1b04247800b1a4e017429e808d25ca29ec5378811196e0bac4ef89dd00d6266c5df8b07253e0c8c0d98343013a2be4008804b186221ac53c803f07861a44c3284551ca61d5413a85bb00660284508833b05ca00da04ec2ed075e0174000800b1a4e29ec175806b06460d0c046881113ce263c28f929f13ba32444f289a90a7a4b945378123158629cc04e80c30d0e08dc53c8131090e424204ec3af00020bb43608d27001a1a9459387cf024208c40ef408d80ba00043048d2680bb0034538404b875e0bb4360848f15f20044618803f164e012c580827480970bb41d78b27023a57740d084191aa900de154828a802b1824324853d13be27744f38159177e25d45d994a7131e02d42b685e119ca46fc1f38c788003016c5408037000a000400a87c5001a29c404d8a430a7a192486e881505b641fc4ef89dd02b225e402e94a70d321a5c800403780b62a0401b8001001a012c538809b14b214f404e83af05da277c66e89dc8097000480e92ea806f000400a800d009600dc02d901d009f4bac540404b80b62a0400287c50c9220544ee8a7114ee14f4992860902b2529a01bc05b14b22a0417680150eda31ac000800d006e0d0c6ba823509b60bdc0254037802a1db46358607075e00040068037011a012e5388a77264a29e201bc815179e277c53989750111000602d800d002a0004027804b0d3e1db40028a59215a1c6c15d8e49095a1b440da89ed03ae107c0b6821b006e190c83f8a80814f1e8c053404b8d3e1db45bd813f0e323dcc0db96d321be537402540018002016a027c0150eda013c00a876d0282559c6aa81b501760314610825d063e5a3a062d5670722095c025884881771db40a09567006e03b412b81bf19e5013e0f181b702964d2c0da4037806e088c025c20700610006540800d009e001440a89dd17662c1c000804b157a527c5388a771486296453c8691067232bc782942b2a7d012e000800d009e001440a89dd176600545388a77148629e416d804b079e0f44348881513ba2ecc4ef942b06e649d4929404b8eda214c42a878d0c860d14292802d040e078c01882f32ace095c18f4001801a013c002881513ba2ecc00a87c50db602ec55e98751f06012c32185950362296432a8000817700543b687a30d4a1d2c0db834502824b3c29282f329c6559c1c78c21040e00b2027c015001a013c05d8a71157a29dc52c8a7910221a4417181f725d2494c4ee86530c9e195429f8541160e54fc1a3834f28b902ee3b68141075e31ac798820703c661e2027c0150eda1e8c35282d1242e0d143a681b7262247cc86f82070432080402782f304aa09ec12883db064e00fc927966d187605f205ac61b1965017629e8bbf00b9027600a877d102a5a1c1a1800506d256245ad84e5051901764ba856f013a46d202bd53f147d00064ef89dd17662c1c82580010142030c06c4015802a016a01bc1e305a9005605d8a81001a00543b98b7b172a210c002814f006e1e34521835f016a29641dc820f050e25fa01bc77310862e540a7869f0e9a1d2c13e8e98802b)) (q (ReplayFast.packedGroup 6 0xe944548b13127e013405482e7028e110c18b865501e5013640989df13362fd49be8011035a158c23680471d425d8ca48403d8a4e1954c3540038056290c00180399026277c5fa8a3922de204c4f3898f13ba2ecc4ef804316261834324835f2b860c5c3e39886800700040158a4300222b14409835f172e19244ef89e513ba1e343cb8c2f12ea25445d98b07192200e410580031522364c449860f0c16056c4588969013d000e00086db08da01345578cb9000500e600086a512ea19243e286db215a28f4b64970f007a2a446c985d31126183c0ad9091007235c201ec0010db611b40018aaf1bba2e640bc803d1c3d000e5f186490a86000c96540438eba185c6d940398cb2429c2a192f9256e268c1b092bb04d60c5a015c07d14ee00ac53d403585a24a9a015c001006a00e452180110e1e02ec05c8043015a1a943d1806d0eaa3c54109802b02f60232015c81513be29bc5fa937d005629ca036c06d0fe502b65218045902a277c0248a58808706b4056881513be27740248bb301b21a943d1804500861d5478a89f104260b3c08a83972a25010e02387a30d4a06b409482f300861494109822324ae239cb8940d9afca3e0a01aca7714f6000452186db017202ec06a88131b66277c4f289dd13ce27c43108623185e22545d9898f074628ac45281c1052a43944dc9223006a1fbc88d40d58eaa1a943d1874d0e960a9c38694bd1a560352063c213011902b638782a11bba11645cc850104b20712054cf431d4100ae40a89df17ea20cc418813b138627746488b07185e266c45288a90c9e429c01582430d762c141834039807201f60808ad48073205400080bb0072277c4f38bf5131e29ec38780b91d9e1d543d18a250fe501b6a5e874a80af2aac029cc911766150c32c92f9182a198c6728cfa8007000c1654039948600e45638053000236dc562405380022b14352875515821e8c3a584a91026277c5fa8a3913ce263c4ee8bb312ea1b6c306864906be2cb45f185e519ca27440af851b19f500e654080391b6e02ea01cca4301761b6c40989dd160e2ecc51581a50ec6204c4ef8bf514721d844568909058a22a458989dd160e2ecc4f2889503820854970894f03d220bc57990810cba529a011cdc30eae204c4ef8bf5106604ec5cb86170072370c30b881313ba2ecc7938b0713ca27244ef89750eae09cc1378d470f9a1ffc400869324e2008c45a895521d623b42558f3b06720cf4427901e8073204c4ee8b071766277c4cd8b1324b223ac17183c928ba48ec19a81f8804b0f2405440118022016a011caf3062e30cc8d7401180020094008802315420efc693860d011d008e00080250022008c562964f149a2b0455f8811074e25ac4ef8bbf17ea2c9441a807305fa22a40208d27000a00e2020c53d008100e60008ac113ce263c56289df17ea20c4589829d128a27745d989e5135227245638cd902b22ee49248b15053e464457d84a08047009401180050071008e000802501b2004401189df13ce263c002800115a6014c6938056802300445238349000200445508a99148e009454e8dc310261884306862313be27746938bf517662c1c55189c324922c4c0d284a6802329dc0028011004a00e601c80d88023001400080250046279c4c789df15a603640298d270021014e1b98975185e2efc4cd853d0c12569405680530a3e437465b8d2d15da10347298f35110e0e6446c8957032d0046000802501b2008c4ef837313ba2ecc6178bbf15a62a0492480c705b63c1c7938af319a63f74b20801112f227a4036807c818f000401180c713b903660008a552f56294202bc0011026277c4ee8bb313ca26a46048adb159a2e6c429854510a21a440b384fd00ad01f6000846d15a62b6c511881305b625ec4ef89e513ba230451e9767041e266c61788951e6a462c1a9865100fa24ba012c05b14e2001400080250f8a0364562964f149a2a2440a89df13ba279c5df8bf517522ecc583898f106a20c400583a313a22b1c20793d102b2435c2ba807b034a424206cc02501b202ec01cc81513be2efc6178bf50071031e00080c715b50366000800b14aa295c522861d102a50d420992e513be27744f381590ec61d845fd8803177e2ecc583898f0aea435c09b8b1324762bca012c00514e229dc40a89df185e2fd45df8025007202ee0008a7e8073270c06c80390175036640a89df1002200c06c40398ffe1a5401c40c7acce031c55740398d26159c01c402580022954a1a88150002295430e800b14ae279c4c789dd1766435c4ef8bf5106a27944d48bbf149a1d8c0ac87c502ba29240de8a4f27d219b44589177004903664cd8bbf17ea0dcc4bc89c3274e0b8490794d70ae1034e1d2912d17f5032e08a8f15028103163488981129e19b205dc81713be0dcc40889df17ea270c4cd896b22a22294852925305c2483c6639382816302c440840b5902a27746488bb30cc60b22058ca8f13bd00b607881bf005902865078c0d14bd00464cd8bbf12f23f74b20801080db43ac589806d03860c1a033c6a500ce1c5422c88611c39027e29382db028e2c5c78493e5114d027617186911cba494c952853f068d02360d881c500b901d62a78b2680d3286c6f28aa680cf06c408286a503261f3c8e794c300cb06fc076405d83ba088c08d803e809b1c54775404b8362) (ReplayFast.packedGroup 6 0x1d5413b8c17056220544ee89e7160e32444c7818d22ee00cc3ae851f1626010c2a18645259631ec1b585e12f820fac34c9024808758b40b94033956e2aac6e78a1e803f02ec0018027000e01bc02480330116204c4ef89dd17ea324453c8043202e59143aa869f020e53ec36884d9003d010e0018d27000201e45374033804e02a402480071a4e01ec53c881313be27744f38bf512ea32444c796450eaa29ec3068ba3008600cc5398ac318f601c416391110d2e0bfa019c0030d3e17144b68191091e0ab405b81d320e200cc23f86d280f7000c21580930b9640c42c987e71832362c70a407781622a72024c027000e349c022c81313be2fd4024403993be2fd4022803880df000c01380071a4e0d5c40989df177e2fd402481d90f9606e4b2287550dae10148638a7080931834c1e403980722a22022c9dd1922277c5fa92cd01f500e6aaf8a8c804f002c003c0bb000e2af400940079502001c01380ab1026277c4ee8bf517665914c3a87550f1a00e434f85290e99010664180028073001c01380ab102627745d998750f1a277c5fa96450eaa1c6401c869f054d00e60018c83000d009e5408abd0156001c40989dd17660114429402183b2022a00fd6d3138a10ba007c005001d001e53b8a8114f202ec52c800710250076002929d06424a6a008c53d0c264a6c174806f0039003e3068204800f277c4f289dd17ea26a45d98ccb00f5001617c800380b6290c05d800f14f6001c00280030d3a204c4ef8bf500922964008801f013600e44188a810eaa044418c87b5004e149403b8b5480230014007881313be012452c8a7b17ea45bc4ee8c91160e27944e482db01a6000c00380cf003e010c01488a5138200e4540810d14e6150c05280111456000c00380cf102627746488b0713ca272436d80210eaa02cc1788f090f41007e002800f1026277c53d8bf513ba2c1c5d98d2702062a02003c05b000a007c5218d27001e02ec53c8a7b10260b6c02189df01a62fd48b788a9000e010453840078176001440989df003e290c0248a59021a007c52180bb001e29ec0028a791026277c5fa916f13ba2c1c4f289a9185e0b6c0698d271c8a010c00186af14e6150c05780e714de28ac05180071421043600780f98152035a00fc05b0176003c5408005148629ec40989df13ba2fd45d9916f1ae63c3432a8f2701f1004642686db0416007c3aa801082073c9c4a7916f1e1a03e69248af322f22c4a073c1f113be277419b8979160e1e4412d833c815f49741338816814b196c0578fc281470b6c45688a9162623a404f81c70fde221a04fc1f512660cf405283008083184c86e8040801f0014007407b97ea45dc78283cc801f002c007406d83fe2de2032c15d14e5005630689e7131e27745d9864910a233940ac80a2801f016c540800f00ca29c405d881502061abca1a8a4313be2fd430e8835072e09dc5d4815d14e6279c4c789df177e1f1400a89d1019606c426784d31aaa1a142ba864300d601ec0768a11037e538c66f4065902a277c5fa8a4300ca4bb405d4065813e012452e400f80b62a0400790ad0206296440a89dd176602ac03287e720f25c3a032c52d0f1a214442986430c920f0c0658065030d017e1098030801f2a04007881513ba2ecc05581032f0201163c6852c801f290c05d810301560114073805f085a1094a71854f0e361a7c3b5806d02da0aecaa4800f24ae2cea073c71b1451017e38d842b0b7a03e427a878101ce4464018852f045a017a082c213042e00c2081c00300b500060008142804f000401340fd8002083207dc0011b4503de000922a81e700047b240ef800218f2075c0010fe1023e000808e81a3000406840e580025462071c001077d036e000967e81b30004bf640c58002592205cc001261902b60008f4c8157000405c40a9800202aa04fc001154101f60008640807b00043c54017a56632f47ff8c7a800729dc0008003007a349c00b8acd0c1a370c0058ac8802f000453f8003013e00f45218d271026277c5fa8a390d22266c015804913ba2c1c4f289a900fa22a44568901002e200c84081bb03ea24cc19c819f0546093204fc00b007b000c53c8a811486000401e8a7e80fb1d843108db2809b085c3b7814a807b204c4f289a913ba2ecc4ef869113362fd40158b0705b6034c0624017802e1d5c17d402b8ec620cc13986ba800729dc0018d270056204c4ef8bf52abe000401587c50006290c0268001102627746488b070f8a349c55792cb087200f2026c0ab195500f600092df03ce148c013402b8006002c53d400380062a02008c0111b521f32008c8ad137e3c244538ed90f41000e0158a430022000c05d803d0416013440989df13ca27745fa804913922ecc8b78f0d14c6492403e8a890a4e4ee404f81691b650136521802b017600f410587571b86204c31089df13ca27743118bf513922ecc8b788ad1626242412987d30cfe0c5201ec0bb000600ac5218011041e204c4ef89e513ba279c5fa89c91766263c8b7804d146a298c786924900fa2a242939039013e20c4310803d1629027e3aa875d013d01f640989dd1766277c5fa804729c601f467288552e1e0f0c10f838f072e2fec41986210eaa027e58a8153006901f63218ddd2cc90136521802b0176204c4ef8bf522de266c10780030022158c3ab937d1066))) (q (q (ReplayFast.packedGroup 6 0x1447e88b38805f000c01781b51c1d007605d8a81006e0074c0c80c3055e204a01cc003012606b42e590f70b1e084c10b841d00625bdc0e7821f02a900de05d803700721f1401fc0c3016229c201cc00306ae001c17691fb072e18349ef4037817600ce540801d800e0074017c003019600ba00ec003102227745d9800701960bb40da801d1e62342460d83c318420f7c42980ed02ee1e343a481bf0e820084179402f84be355435693470ede0d3200ec003000e0e5c9a393df0ede181c0a54011977e2fd400e4007800e015400398190176000c01787cb03b229c400180111a4e184c003834327be20441cb89df06522efc07a402f817600cc53d802f14ed00ce0058010805f004416b8d26804f20444ee8c9102a2009c16b8ac8804f00e44084019970a349a008c0073032001c02a8003150202ec013801100320764089869d0e1203fc04c8755047e1e34c3a80a5140100665408abd06f2204405d801914f6009c53b87570022277c4ee8bf5176660f4064806900850046540837d00222a02013cabd0032004a00dc34f01dd00665408abd003202ac1be801b000e606402a80270f1a330a013c0030e1e2fbc1a09311249e009c06296b0804f1c3c013803f0fe5009e18785308037000c00398190e1e02ec02a834312f60d8c00d8ac300da52ac8168f8304c228045fa96450eaa2f9a012c00309c2137c066402197b2000a00ccabd150200641bd8a808033165405d80110032000c0038c83303100665388007069e296453c8a771022187497489df13ba05643298bb3160e0272008c003000e0154c0c80110b82580c98883f31bfe190c1bf8f828023006400140078176004400380251a4e008440a89df17ea03243aa803680432f4401080251d9e349a010c003000e0094008869d00421d5407f8032804b2a040128815004e00bc53d4027804e02bc0018011000e1d5440a89dd17662a0455e98750f1a0d149888c51055629ca013c027157a013a017c65f14b1009e00181ad00222af454080270eaa480404a82130b221094367931124a1009e0018007035a004434e802101fe00bc1688027102610944ee931117660aac4298f8308c61e34321874d023e1bfc36680c100b209f40728222804b001c0128010806f00dc001403382221ed43a68047023e467496f4027800606b4a6e8c3900be1642012c70300660d5480580a68023004402280268023002c540800b004e004440989dd0f8a2af400386db17662c1c95b802514bd004601380211026277c5fa806300f227745df87c514ee332c5388011151d01e652d8a5d1442298a031c0271026277c5fa80070042018c3d18ecf0eaa011a031c00300161e8c352870f1982369c1a08bef01561fec98896bb044a0874192403f80061dc478a87a30d4a1c3c98e8cc106822fbc05c803f2bba3f6408540478006153c3528a090e9a5c7c08f8132804f00840038d27004e204c4ef89dd17ea2eccc1e8607008e01a403c806314b101e60018d270d4a06b454098750f1a03cc066406981fa181c050800303621a94504880d2e3e06fc0ba40639502204c4ef8bf5307a27745d9899b00c629ec4199171232604ec53b8a7114e6159405a4063b07229da023c0270042204c4ef8bf5307a181c4ee8bb3000e010c53b80791a4e06b4017800315025e04066878d015a10c2021ca7700f2000c0d88d270d4a2824540971f010e61d2013c0070086204c4ef8bf5004e011a02cc003068a4c443a581b70e9a018c01880db04aa01641934063868a043c4f1821a808f349c05580d52c89009e0038d27004e02f2021c0071a4e0f6c05e80030e1e1e8c35281b1194a2fbc98e83412ba24c440e294c3044216d40be971301be30ea012c2e30049009e00181b10f461a947ba971f02662fbc0df870f023e2d8a010c0070042009c0018d270e0e1a743da81071e3a483437c900b08ae114c0844027800e00840678043008e003440a89df17ea026c41887550fda101401340478086001c01087070d3a116445c86fd008e01a41ac404780061164383869d178626dc20f96188087000c00380210e0e041c0678abd008e205466789dd160e010c001800700421c1c34e87ed0da610a420f81d3006206d47ec821b2e2643c452c40478006001c01080cf01fe010e3aa80ae8043010c69380210089010e0218a770eae028a021c0af00062af401080430166011c04985cb1026277c4ee8bf5176660f430395cd256e2a02023cabd00425a1c4ee8bb300c6011c54040b38006001c3528170815f20544ef80a597ea5912051c02114f5028653b8079ac8a01be3ab80d880af015c56a406982c21d546db40499d9e1d5c034404793ba324432f80a08087000c00386a5035a011cb0c402f835a1a940178217023100ce001869d1d55009e40a89df177e0cfa010c00b017a06f4003401f951e2a72003c0bb0006001c69380490c1a008440a89df17ea59143aa869f003e076436b840526f229c200fc049004e001c693801f004220544ef8bf50d3e59143aa89dd160e27944d48a79015228ac019896d0f1a064444083c301a100ce30688151422279c4c789dd192229cc5388b411abd00860018049004e001c693860d0066204c6d989e70eaa263c34f8a7b09622b0ca2693110572008427b4033809220544ef8003000e349c306801f004e2fd44ba8ecf1746) (ReplayFast.packedGroup 6 0x277c4cd8bf51f42006c6d988330c2e186453b800706ce28ac53c91450155006e53b98390016000e07b80190f8a001c000800f1f42204c4ee801b003e00a400780011f42204c4ef89dd176625d4003860d1b662fec539839700062b1c3488082803f01a40d6804d0196025400f80c08037001c00d860d001e000405f8fa1000e01a46d98bfb0eaa0e5c086933b1d3a007ec02809c8037153c034804d0196025468480c1011a095c02f400f8036349c008800f14e1006e000801f0036204c4ef8bf5001e038c93b8f3f1b19007e0078019806629c4008c81113be2fd430988310a7a184c003836710224f7c65b89df04ee134c008400f803e0064007820b001629dc000968713be266c02a89dd13ca26a45fa94c11a4e36cc30c8617160e000435d802b01722c4c0ca88c10a86285c555809f1551007e07b80190076009200cc00f003229dc0078001003e006c6d9881313be153c2b1860d17ea20cc1cb8607000e16541058069011a00fc684825d0d1e2bfc3a9808103de00b201fcbf5106604ec4cd86bb00565bc405c888d0a9a06544bc401f801e0004003801f00aa36da007c6c3001e349c0058ac915821d84348803f155601c4408403f800e002c07c400f80020154007403b902200d64ee8c91006300045408a11181a29ca014caa900a62b3a007c029102630940078a80805329ec012c1ad000e000403480a7009a032c04a8031071e01fc1099146803f06b403480a7009a032c04a80311a12031a000c0010175007603486a50f6a14942ea4001804a2e14000801d0eaa02f4c0c881313be25d45fa801f004a18345fd827714e200fc29e80730051007600e801f004a1834061851d00ed0096000800700d2009401a803b106227d461281d1008a037a01dc007000201a401282ab1a4e2a0400f8755017a013a01ac035003e001c0348025247a0e5c57080ae806b007c003800100d2009415597c3003a03646938a810eaa13543af80bd03a200d44ee815317663c9c3308dde804b00946878d271502007cb27803b2f8620444ee864f17663a4c0308a708077001c000803983620392012c01d1a4e2a04003801f000201a43aa80170d4a4b3c08d8023004a06c40468861016e436c21b80ed009606dc04a807d1aaa00ea012c01f003a023c0328810804701bcb27401f803e01e4000800700d2008c9ef839701aa1f9c82640238c1a008a00fc023003e606440989df17ea3b3c0038001003e008c03487550d4a4b3c30693df072e0424c0294651d39008e03c8001000e06b4011869d00721644012842d0d9e028201cc2170426028402c8030804b06b403c80690b1a164407784250126035406e82b48047007400f9819000e00e440989df17ea349c0d68079000201a40428023004a046c00b923d10620e5c30381090b2260148938e9d1b0a03c2012c0b1020a06b4074402380f233fc89b81ab042e10c200fc001000e01a406780ff072e025402193df0c0e183400b81b7023608a200bc7550069003603481ad1019000600e80c30002008c012860d001a005cc0c81d11b6e277c5fa8975003e20d43ae875f14e200a60618d79026e00a44548959118e066c0314017802e008c0524017804a000440889df13ba279c5fa89751922263c00b4025804600046938a81004a013e0e8802780ca29c2012cd270112001c0348045009e040c06980f3072e02cc91e81b50eaa594c36b4023800200740038023303220544ee8025004e007403d808b102a277464889df12ea2fd403c800700d2183476788350eaa0e5c15c80d50fce0382013c007003a00040119819102a277401289e7131e32444ef897517ea005e00e800706ce183407d8ecf18f6005c41a86450a8604b446d82770bc2132c44640259766349c01c8a811ae600dc53d8a79136a0c4c075402380f2000400e800700d2036c02180a301a2033c05a80470eaa02540138025036e085c04884210565000605498190002008c306800706ce20546db8a7117f6277c29e8277177e15bc2b6813709a602aa011c007004602a40d88051015a606400e8d271502000440989df13ca27745df89c913522ecc6b98643005a181c9ef8db304ee29c400e93df000e0d9c8238a2b14f229ec0ce8c9f165602aa054c001004602960038069008a040c02780e701a60e5c07980a5247a1d5436b96d308464d2c06440018046007400380db00f201ec0008cff226e606404582130c0e041c6d987550189022600e81e480470074054800701ae079200ec00b00390016002802280070224001410d86a2000a085c2c3000500060008002810302040014109a802000a083c5090005040e127800281ff140c00140f38372000a077c3750005039e089800281cb0cbc00140df9bea000a06dc7cb0005035670a800281a72d6c00140d186c6000a067c39d0005033663780028193493c00140c59816000a060cf31000502f607f800281730014bdd40b5a852000a059ce07000502c60aa8002815b3f4400140ab800a4962053d79900050296a13800281475ac400140a1adee000a04ec0c10005026e8a680028133545c0014095a68e000a049d1fb0005021e60d800280ff025400140798126000a036c323000501a6176800280c7001403f405983b6000a027c1d90005011e0e58002808b0d5c00140438006001c17694030a0500de00182ed0d3e)) (q (ReplayFast.packedGroup 4 0x1c020803714e1000e05d800b2cde001400380030016349c03486a5003a1ed42ea80fd1f5203341eb80088017002c002c005002a000400c800f000a000400180191022277464889df17ea00540038069002202fc00b923d10620e5c00d81b504e201b200dc6070002007c0038001044601740788eb7259e06dc04c803c802f00140008015003202fc7d08003000e01a43aa8017259e046c0118bfb072e3a744d08d5504ae06d4016806d01da05341774011800600e40034005902200144ee8c910062001c00180110032000440889df17ea00144ee8c91036a006c4188607005a007e3218d608037001c0018011036a000400a801900aa01a400b811b00462fec1cb89a1071e00b40768177036e06fc010807c80231a94034804703fa5322002c00100aa082c00a800300321b6c00d801115462a640028a9c8037000c3528007000220444ef8bf500d2019c00d923d10620e5c303808d0f7207fc12e80811a1204cc10f401b8362000c000800700d2005c0118097023621849ef85b5072e05dc1c740198032001c034800300ea005400186db000220444ef89dd17ea324402480568033000c00386a50019005600c801b00061f1436d800102020054b43401b800e009400f400f9f42204c4ef8bf51d9e00446d740038006349c00780011022) (q (ReplayFast.packedGroup 3 0x277c5fa80091a4e0e5c94e8a708013001c03480030d3e51340028d27000204f2002c0bb000a000402a40059502000c40980050016002401a400b8012009c003869d00190026003800100d223fc03a81cd017e026a002ca81000a204c4ee8bb30006001c0348009190e002c0f08d72801701a40da80ad04be01440fd800b012a3a72004c009000a204c4ee8bb30c9235ca004c005102627745d98003000e06c46b98643001e00241e18012801f1a7c0db8775065a4d2c07684af043d002e34f87750699002604a8069010e0e3408a9878800b0014000881313be2fd45df8003000e01a4017929d072e03d408540058006) (ReplayFast.packedGroup 1 0xb602ec0048007000a349c001800100d25a1c4ef8bbf0016042c035929b14e1002e00280012d0e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2451806 : (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) p2451806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h32 h44 h48 h52 h53 h58 h59 h61 h64 h91 h96 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u117 := (R (R (R Z4097 u32 32) u53 53) u96 96)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2927 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,Z3882,Z937,Z937⟩,(R u65 Z1684 65),(R Z2326 u125 125)⟩,⟨⟨(R Z443 u2 2),Z3318,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1095 70),(R (R Z4101 u32 32) u96 96),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1829,(R u48 Z2439 48)⟩,⟨⟨Z596,Z3524,Z596,Z596⟩,Z1286,(R u7 Z1978 7),(R Z2646 u123 123)⟩,⟨⟨(R u48 Z746 48),Z3749,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1460,Z2154,Z2792⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3098,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z980,Z4029,Z980,Z980⟩,Z1724,(R u48 Z2343 48)⟩,⟨⟨Z474,Z3353,Z474,Z474⟩,⟨(R u7 Z1129 7),Z4121,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1848,(R u121 Z2522 121)⟩,⟨⟨(R Z628 u69 69),Z3579,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1317 u122 122),(R u48 Z2022 48),Z2689⟩,⟨⟨(R u65 Z821 65),Z3783,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R (R Z2194 u44 44) u59 59),(R Z2832 u53 53)⟩⟩,⟨⟨⟨Z368,Z3200,Z368,Z368⟩,⟨Z1001,Z4049,Z1001,Z1001⟩,Z1752,(R Z2381 u112 112)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3410,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1176,Z4149,Z1176,Z1176⟩,(R u117 Z1895 117),Z2568⟩,⟨⟨(R u70 Z667 70),Z3641,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2074 57),(R u117 Z2736 117)⟩,⟨⟨Z860,Z3825,Z860,Z860⟩,(R Z1533 u96 96),Z2253,Z2850⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3257,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1051 u69 69),Z4081,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1789,Z2399⟩,⟨⟨Z567,Z3472,Z567,Z567⟩,(R u57 Z1226 57),(R u70 Z1946 70),Z2610⟩,⟨⟨(R u7 Z701 7),Z3707,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1423 u91 91) u96 96),Z2112,Z2770⟩,⟨⟨(R Z895 u66 66),Z3860,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1586 u91 91),(R Z2297 u61 61),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2943 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z950 u67 67) u91 91),Z3886,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1696,(R u48 Z2330 48)⟩,⟨⟨Z453,Z3323,Z453,Z453⟩,⟨(R u70 Z1102 70),Z4106,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1834,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R Z604 u5 5),Z3550,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1294 u58 58),(R u71 Z1994 71),Z2677⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z3759,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1468,(R Z2164 u122 122),Z2797⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z3102 u122 122) u123 123),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z986,Z4034,Z986,Z986⟩,Z1731,Z2354⟩,⟨⟨(R u27 Z484 27),Z3375,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1142 71),Z4126,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z635 6),Z3596,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1321 u122 122),(R Z2034 u8 8),Z2693⟩,⟨⟨(R u65 Z830 65),Z3789,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1505 u32 32),Z2198,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z3209 u122 122) u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1006,Z4053,Z1006,Z1006⟩,(R Z1768 u3 3),(R u48 Z2385 48)⟩,⟨⟨Z533,Z3417,Z533,Z533⟩,⟨Z1190,Z4154,Z1190,Z1190⟩,(R u6 Z1912 6),Z2579⟩,⟨⟨(R u70 Z674 70),Z3651,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u27 Z1379 27),(R u57 Z2081 57),(R u117 Z2745 117)⟩,⟨⟨Z872,Z3829,Z872,Z872⟩,(R u27 Z1547 27),Z2263,Z2863⟩⟩,⟨⟨⟨Z417,(R Z3261 u125 125),Z417,Z417⟩,⟨(R u6 Z1065 6),Z4087,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1797 u67 67),Z2420⟩,⟨⟨Z571,Z3495,Z571,Z571⟩,(R u57 Z1234 57),(R u70 Z1951 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z714 71),Z3713,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1431,Z2126,(R Z2778 u53 53)⟩,⟨⟨(R u27 Z900 27),Z3864,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1650 1),(R Z2302 u61 61),Z2897⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z141,Z141⟩,⟨Z963,(R (R Z4019 u32 32) u96 96),Z963,Z963⟩,Z1705,Z2334⟩,⟨⟨Z460,Z3331,Z460,Z460⟩,⟨(R u7 Z1113 7),Z4111,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1838,(R u57 Z2490 57)⟩,⟨⟨Z612,Z3568,Z612,Z612⟩,Z1298,(R u71 Z2002 71),Z2681⟩,⟨⟨(R u1 Z795 1),Z3763,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),(R Z2168 u122 122),Z2812⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z991,Z4038,Z991,Z991⟩,(R Z1742 u66 66),Z2363⟩,⟨⟨(R Z496 u3 3),Z3382,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1150 71),Z4131,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,Z2547⟩,⟨⟨(R u6 Z644 6),Z3603,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1333 27),(R (R Z2059 u72 72) u112 112),Z2697⟩,⟨⟨Z840,Z3811,Z840,Z840⟩,Z1516,Z2214,Z2840⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u117 Z1034 117),Z4059,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1774,(R u48 Z2389 48)⟩,⟨⟨(R Z551 u44 44),Z3437,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1210 u72 72) u96 96),Z4162,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u6 Z1923 6),(R Z2588 u122 122)⟩,⟨⟨Z682,Z3656,Z682,Z682⟩,Z1389,(R u121 Z2096 121),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z878,Z3835,Z878,Z878⟩,(R u27 Z1553 27),(R Z2270 u112 112),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z427,Z3295,Z427,Z427⟩,⟨(R u6 Z1073 6),(R (R Z4091 u32 32) u96 96),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1803,Z2425⟩,⟨⟨Z577,Z3508,Z577,Z577⟩,(R u121 Z1252 121),(R u7 Z1965 7),Z2626⟩,⟨⟨(R u71 Z723 71),Z3719,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1451 u61 61),(R (R Z2141 u44 44) u58 58),(R u117 Z2783 117)⟩,⟨⟨(R u27 Z907 27),Z3874,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1661,Z2307,Z2903⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z976 u52 52),Z4023,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1716 u2 2),Z2339⟩,⟨⟨(R Z469 u66 66),Z3339,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1122 7),Z4116,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1842,(R u57 Z2503 57)⟩,⟨⟨Z619,Z3574,Z619,Z619⟩,Z1306,Z2011,Z2685⟩,⟨⟨(R u1 Z804 1),Z3775,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,Z2185,Z2823⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3183 u58 58) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z997,Z4044,Z997,Z997⟩,Z1746,(R Z2376 u112 112)⟩,⟨⟨Z513,Z3388,Z513,Z513⟩,⟨(R u71 Z1156 71),Z4137,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u117 Z1886 117),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z651 6),Z3629,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u27 Z1344 27) u59 59),Z2064,(R u117 Z2729 117)⟩,⟨⟨Z852,Z3818,Z852,Z852⟩,(R Z1528 u96 96),(R Z2221 u123 123),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z3237 u59 59) u61 61),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,(R (R Z4077 u32 32) u96 96),Z1041,Z1041⟩,Z1780,Z2394⟩,⟨⟨Z561,Z3445,Z561,Z561⟩,⟨Z1216,Z4166,Z1216,Z1216⟩,(R u70 Z1938 70),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3670,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R u121 Z2104 121),Z2765⟩,⟨⟨Z886,Z3841,Z886,Z886⟩,(R (R Z1581 u91 91) u96 96),(R Z2275 u112 112),Z2888⟩⟩,⟨⟨⟨Z434,(R (R Z3314 u96 96) u112 112),Z434,Z434⟩,⟨(R u70 Z1086 70),(R (R Z4096 u32 32) u96 96),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1825 u44 44) u52 52),(R Z2431 u112 112)⟩,⟨⟨Z584,Z3517,Z584,Z584⟩,Z1269,(R u7 Z1973 7),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3733,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1455,Z2147,(R u117 Z2787 117)⟩,⟨⟨(R Z921 u3 3),Z3878,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u65 Z1676 65),Z2317,Z2909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2928 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z945 u67 67) u91 91),Z3883,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1687,(R Z2327 u125 125)⟩,⟨⟨Z448,Z3319,Z448,Z448⟩,⟨(R u70 Z1097 70),Z4102,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1830,(R u48 Z2450 48)⟩,⟨⟨Z599,Z3539,Z599,Z599⟩,(R Z1291 u58 58),(R u71 Z1988 71),Z2674⟩,⟨⟨(R u48 Z752 48),Z3756,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1462,Z2156,Z2793⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3099 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z4030,Z981,Z981⟩,Z1725,(R u48 Z2345 48)⟩,⟨⟨(R u27 Z477 27),Z3355,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1130 7),Z4122,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1849,(R u121 Z2523 121)⟩,⟨⟨(R Z631 u69 69),Z3589,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1318 u122 122),Z2023,Z2690⟩,⟨⟨(R u65 Z824 65),Z3784,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R (R Z2195 u44 44) u59 59),(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z3205 u122 122) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1002,(R (R Z4050 u32 32) u96 96),Z1002,Z1002⟩,Z1754,Z2382⟩,⟨⟨Z527,Z3412,Z527,Z527⟩,⟨(R (R Z1184 u8 8) u32 32),Z4150,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R Z1900 u69 69),Z2570⟩,⟨⟨(R u70 Z668 70),Z3642,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,(R u57 Z2076 57),(R u117 Z2738 117)⟩,⟨⟨Z863,Z3826,Z863,Z863⟩,Z1534,Z2257,Z2857⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z3258 u123 123) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1057,Z4083,Z1057,Z1057⟩,(R Z1794 u67 67),Z2401⟩,⟨⟨Z568,Z3479,Z568,Z568⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1947 70),Z2613⟩,⟨⟨(R u7 Z703 7),Z3708,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1424 u91 91) u96 96),Z2117,Z2771⟩,⟨⟨(R Z896 u66 66),Z3861,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1640,(R Z2299 u61 61),Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2944 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z4015,Z951,Z951⟩,Z1698,(R u48 Z2331 48)⟩,⟨⟨Z454,Z3324,Z454,Z454⟩,⟨(R u70 Z1103 70),Z4107,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1835,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z607,Z3563,Z607,Z607⟩,(R Z1295 u58 58),(R u71 Z1997 71),Z2678⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z3760,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,Z1471,Z2165,Z2805⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3103 u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z988,(R (R Z4035 u32 32) u96 96),Z988,Z988⟩,Z1733,Z2360⟩,⟨⟨(R u27 Z486 27),Z3376,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1144 71),Z4128,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1875 u5 5) u53 53),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u6 Z638 6),Z3598,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1325 27),Z2040,Z2694⟩,⟨⟨(R u65 Z832 65),Z3791,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1512,Z2201,Z2837⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z3210 u122 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4054,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1769 u3 3),(R u48 Z2386 48)⟩,⟨⟨Z538,Z3422,Z538,Z538⟩,⟨Z1193,Z4155,Z1193,Z1193⟩,(R u6 Z1915 6),Z2580⟩,⟨⟨(R u70 Z676 70),Z3652,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1383 27),(R u57 Z2083 57),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z873,Z3830,Z873,Z873⟩,Z1549,Z2264,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z421,(R (R Z3263 u123 123) u125 125),Z421,Z421⟩,⟨(R u6 Z1067 6),Z4088,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1798 u67 67),Z2421⟩,⟨⟨Z574,Z3500,Z574,Z574⟩,(R u57 Z1235 57),Z1952,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z717 71),Z3715,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1434,Z2135,(R u117 Z2780 117)⟩,⟨⟨Z902,Z3866,Z902,Z902⟩,(R u1 Z1653 1),Z2303,Z2899⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z161,Z161⟩,⟨Z972,Z4020,Z972,Z972⟩,Z1707,Z2335⟩,⟨⟨Z463,Z3333,Z463,Z463⟩,⟨(R u7 Z1116 7),Z4112,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1839,(R u57 Z2496 57)⟩,⟨⟨Z613,Z3569,Z613,Z613⟩,Z1300,(R u71 Z2003 71),Z2682⟩,⟨⟨(R u1 Z798 1),Z3767,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1479 u125 125),(R Z2169 u122 122),Z2813⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z4039,Z992,Z992⟩,(R Z1743 u66 66),Z2365⟩,⟨⟨Z501,Z3384,Z501,Z501⟩,⟨(R u71 Z1152 71),Z4133,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u117 Z1881 117),Z2548⟩,⟨⟨(R u6 Z647 6),Z3610,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1334 27),(R (R Z2061 u72 72) u112 112),Z2698⟩,⟨⟨Z845,Z3813,Z845,Z845⟩,Z1517,(R Z2217 u123 123),Z2841⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1035,Z4060,Z1035,Z1035⟩,Z1775,(R u48 Z2390 48)⟩,⟨⟨(R Z553 u44 44),Z3439,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1213 u72 72) u96 96),Z4163,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u6 Z1924 6),(R Z2589 u122 122)⟩,⟨⟨Z686,Z3661,Z686,Z686⟩,Z1390,(R u121 Z2098 121),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z880,Z3837,Z880,Z880⟩,(R Z1558 u32 32),(R Z2271 u112 112),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z428,Z3301,Z428,Z428⟩,⟨(R u6 Z1074 6),(R (R Z4092 u32 32) u96 96),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1820 u44 44) u52 52),Z2427⟩,⟨⟨Z578,Z3509,Z578,Z578⟩,(R u121 Z1260 121),(R u7 Z1967 7),Z2627⟩,⟨⟨(R u71 Z726 71),Z3721,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1452 u61 61),(R Z2142 u58 58),(R u117 Z2784 117)⟩,⟨⟨Z911,Z3875,Z911,Z911⟩,(R u65 Z1670 65),Z2311,Z2906⟩⟩⟩,⟨⟨⟨⟨Z187,Z3095,Z187,Z187⟩,⟨(R Z977 u52 52),Z4025,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1718 u2 2),(R u48 Z2340 48)⟩,⟨⟨(R Z471 u66 66),Z3341,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1124 7),Z4117,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1843,(R Z2511 u53 53)⟩,⟨⟨Z622,Z3575,Z622,Z622⟩,Z1307,(R u48 Z2013 48),Z2686⟩,⟨⟨(R u1 Z806 1),Z3776,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,Z2188,Z2824⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3184 u58 58) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z4045,Z998,Z998⟩,Z1748,(R Z2377 u112 112)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3390,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1158,Z4138,Z1158,Z1158⟩,Z1889,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z653 6),Z3632,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u27 Z1345 27) u59 59),(R u57 Z2067 57),(R u117 Z2730 117)⟩,⟨⟨Z854,Z3820,Z854,Z854⟩,(R Z1529 u96 96),(R Z2222 u123 123),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3245,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u117 Z1043 117),Z4078,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1783,Z2395⟩,⟨⟨Z562,Z3446,Z562,Z562⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4167,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1940 70),Z2594⟩,⟨⟨(R u7 Z695 7),Z3689,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R u121 Z2106 121),Z2766⟩,⟨⟨Z889,Z3854,Z889,Z889⟩,(R (R Z1582 u91 91) u96 96),Z2276,Z2889⟩⟩,⟨⟨⟨Z437,(R (R Z3315 u96 96) u112 112),Z437,Z437⟩,⟨(R u70 Z1089 70),(R (R Z4098 u32 32) u96 96),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,(R Z2432 u112 112)⟩,⟨⟨Z586,Z3519,Z586,Z586⟩,Z1274,(R u7 Z1974 7),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3735,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1456,Z2148,(R u117 Z2788 117)⟩,⟨⟨Z925,Z3879,Z925,Z925⟩,(R u65 Z1679 65),Z2320,Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z948 u67 67) u91 91),Z3884,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1693,(R Z2328 u125 125)⟩,⟨⟨Z450,Z3320,Z450,Z450⟩,⟨(R u70 Z1099 70),Z4103,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1832,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3545,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1292 u58 58),(R u71 Z1991 71),Z2675⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3757,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1465,Z2158,Z2794⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3100 u122 122) u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z982,Z4031,Z982,Z982⟩,Z1727,Z2346⟩,⟨⟨(R u27 Z480 27),Z3372,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1132,Z4123,Z1132,Z1132⟩,Z1850,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R Z632 u69 69),Z3591,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1319 u122 122),(R u48 Z2025 48),Z2691⟩,⟨⟨(R u65 Z826 65),Z3786,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,(R Z2196 u59 59),(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z3206 u122 122) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1003,Z4051,Z1003,Z1003⟩,Z1760,(R u48 Z2383 48)⟩,⟨⟨Z528,Z3413,Z528,Z528⟩,⟨(R (R Z1187 u8 8) u32 32),Z4151,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,Z1905,Z2573⟩,⟨⟨(R u70 Z670 70),Z3644,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1377 27),(R u57 Z2078 57),(R u117 Z2739 117)⟩,⟨⟨(R Z866 u2 2),Z3827,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u27 Z1545 27),Z2258,Z2859⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z3259 u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1060 6),Z4084,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1795 u67 67),Z2408⟩,⟨⟨Z569,Z3488,Z569,Z569⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1949 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 Z704 7),Z3710,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1426 u91 91) u96 96),Z2122,(R Z2776 u53 53)⟩,⟨⟨(R Z897 u66 66),Z3862,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u1 Z1644 1),(R Z2300 u61 61),Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z4016,Z952,Z952⟩,Z1701,(R u48 Z2332 48)⟩,⟨⟨Z457,Z3327,Z457,Z457⟩,⟨Z1105,Z4109,Z1105,Z1105⟩,Z1836,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z609,Z3564,Z609,Z609⟩,Z1296,(R u71 Z1999 71),Z2679⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z3761,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,(R Z1476 u125 125),(R Z2166 u122 122),Z2806⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3158,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,Z4036,Z989,Z989⟩,Z1736,Z2361⟩,⟨⟨(R u27 Z490 27),Z3378,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1146 71),Z4129,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1876 u5 5) u53 53),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u6 Z641 6),Z3599,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1328 27),Z2043,Z2695⟩,⟨⟨(R u65 Z834 65),Z3792,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1513,Z2203,Z2838⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3211,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4056,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R Z1772 u3 3),(R u48 Z2387 48)⟩,⟨⟨Z544,Z3424,Z544,Z544⟩,⟨Z1196,Z4156,Z1196,Z1196⟩,(R u6 Z1918 6),Z2583⟩,⟨⟨(R u70 Z677 70),Z3653,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u27 Z1384 27),Z2086,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z875,Z3831,Z875,Z875⟩,Z1550,Z2265,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z424,Z3291,Z424,Z424⟩,⟨(R u6 Z1069 6),Z4089,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1799,Z2422⟩,⟨⟨Z575,Z3501,Z575,Z575⟩,(R u121 Z1249 121),Z1958,Z2621⟩,⟨⟨(R u71 Z720 71),Z3716,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1440,(R (R Z2138 u44 44) u58 58),(R u117 Z2781 117)⟩,⟨⟨(R u27 Z903 27),Z3868,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1656 1),Z2304,Z2900⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z973 u52 52),Z4021,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1710,Z2336⟩,⟨⟨Z466,Z3335,Z466,Z466⟩,⟨(R u7 Z1118 7),Z4113,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1840,(R u57 Z2497 57)⟩,⟨⟨Z616,Z3570,Z616,Z616⟩,Z1301,(R u71 Z2004 71),Z2683⟩,⟨⟨(R u1 Z800 1),Z3769,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1480 u125 125),Z2170,Z2814⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z993,Z4041,Z993,Z993⟩,(R Z1744 u66 66),Z2372⟩,⟨⟨Z504,Z3385,Z504,Z504⟩,⟨(R u71 Z1153 71),Z4134,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1883,Z2551⟩,⟨⟨(R u6 Z648 6),Z3613,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1336 27),(R (R Z2062 u72 72) u112 112),Z2699⟩,⟨⟨Z847,Z3816,Z847,Z847⟩,Z1525,(R Z2219 u123 123),(R u117 Z2843 117)⟩⟩,⟨⟨⟨Z391,(R (R (R Z3234 u59 59) u61 61) u64 64),Z391,Z391⟩,⟨(R u117 Z1037 117),Z4061,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1777,(R u48 Z2392 48)⟩,⟨⟨Z555,Z3441,Z555,Z555⟩,⟨(R (R Z1214 u72 72) u96 96),Z4164,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u6 Z1925 6),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3663,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1391,(R u121 Z2100 121),Z2753⟩,⟨⟨Z882,Z3839,Z882,Z882⟩,Z1575,(R Z2272 u112 112),Z2886⟩⟩,⟨⟨⟨Z431,(R Z3311 u112 112),Z431,Z431⟩,⟨(R u6 Z1076 6),(R (R Z4093 u32 32) u96 96),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1823 u44 44) u52 52),(R Z2429 u112 112)⟩,⟨⟨Z579,Z3512,Z579,Z579⟩,(R u121 Z1261 121),(R u7 Z1968 7),Z2630⟩,⟨⟨(R u71 Z727 71),Z3722,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1453 u61 61),(R (R Z2143 u44 44) u58 58),(R u117 Z2785 117)⟩,⟨⟨(R u27 Z913 27),Z3876,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1673 65),Z2313,Z2907⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3096,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z978,Z4026,Z978,Z978⟩,Z1721,(R u48 Z2341 48)⟩,⟨⟨(R Z472 u66 66),Z3351,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1126 7),Z4119,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1846,(R u121 Z2516 121)⟩,⟨⟨Z625,Z3577,Z625,Z625⟩,Z1309,(R u48 Z2016 48),Z2687⟩,⟨⟨(R u1 Z811 1),Z3778,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R (R Z2191 u44 44) u59 59),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3198,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z4046,Z999,Z999⟩,Z1749,(R Z2378 u112 112)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3401,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1163,Z4139,Z1163,Z1163⟩,(R u117 Z1890 117),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u70 Z661 70),Z3633,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u27 Z1346 27) u59 59),(R u57 Z2070 57),(R u117 Z2732 117)⟩,⟨⟨Z856,Z3823,Z856,Z856⟩,(R Z1530 u96 96),Z2251,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3246,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u117 Z1045 117),Z4079,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1784,Z2396⟩,⟨⟨Z563,Z3469,Z563,Z563⟩,(R u57 Z1223 57),(R u70 Z1941 70),Z2606⟩,⟨⟨(R u7 Z697 7),Z3696,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,(R u121 Z2107 121),Z2767⟩,⟨⟨(R Z892 u66 66),Z3858,(R Z892 u66 66),(R Z892 u66 66)⟩,(R (R Z1583 u91 91) u96 96),Z2277,Z2890⟩⟩,⟨⟨⟨Z440,(R (R Z3316 u96 96) u112 112),Z440,Z440⟩,⟨(R u70 Z1091 70),(R (R Z4099 u32 32) u96 96),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1827,(R Z2433 u112 112)⟩,⟨⟨Z590,Z3521,Z590,Z590⟩,Z1275,(R u7 Z1976 7),(R Z2644 u123 123)⟩,⟨⟨Z735,Z3737,Z735,Z735⟩,Z1457,Z2150,Z2790⟩,⟨⟨Z928,Z3880,Z928,Z928⟩,(R u65 Z1681 65),(R Z2323 u125 125),Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u121 Z2942 121),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z949 u67 67) u91 91),Z3885,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1695,Z2329⟩,⟨⟨Z451,Z3321,Z451,Z451⟩,⟨(R u70 Z1100 70),Z4104,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1833,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3546,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1293 u58 58),(R u71 Z1993 71),Z2676⟩,⟨⟨Z766,Z3758,Z766,Z766⟩,Z1466,Z2161,Z2796⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3101 u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z985,Z4032,Z985,Z985⟩,Z1730,Z2348⟩,⟨⟨Z481,Z3373,Z481,Z481⟩,⟨(R u71 Z1139 71),Z4125,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,(R u121 Z2528 121)⟩,⟨⟨Z633,Z3593,Z633,Z633⟩,(R Z1320 u122 122),(R u48 Z2028 48),Z2692⟩,⟨⟨(R u65 Z828 65),Z3787,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1502 u32 32),Z2197,(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z3207 u122 122) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1004,Z4052,Z1004,Z1004⟩,Z1763,(R u48 Z2384 48)⟩,⟨⟨Z529,Z3415,Z529,Z529⟩,⟨(R (R Z1189 u8 8) u32 32),Z4152,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩,(R u6 Z1909 6),Z2577⟩,⟨⟨(R u70 Z673 70),Z3645,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1378 27),(R u57 Z2080 57),(R u117 Z2742 117)⟩,⟨⟨(R Z868 u2 2),Z3828,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u27 Z1546 27),Z2259,Z2862⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z3260 u123 123) u125 125),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1063 6),Z4086,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1796 u67 67),Z2419⟩,⟨⟨Z570,Z3491,Z570,Z570⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1950 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 Z706 7),Z3712,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2124,(R Z2777 u53 53)⟩,⟨⟨Z898,Z3863,Z898,Z898⟩,(R u1 Z1647 1),(R Z2301 u61 61),Z2896⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3052,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z954,Z4018,Z954,Z954⟩,Z1704,(R u48 Z2333 48)⟩,⟨⟨Z459,Z3328,Z459,Z459⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,Z1837,Z2488⟩,⟨⟨Z610,Z3566,Z610,Z610⟩,Z1297,(R u71 Z2000 71),Z2680⟩,⟨⟨Z792,Z3762,Z792,Z792⟩,(R Z1477 u125 125),(R Z2167 u122 122),Z2811⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3178,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z4037,Z990,Z990⟩,(R Z1741 u66 66),Z2362⟩,⟨⟨(R u27 Z493 27),Z3380,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1148 71),Z4130,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,Z2541⟩,⟨⟨(R u6 Z642 6),Z3602,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1330 27),Z2049,Z2696⟩,⟨⟨(R u65 Z835 65),Z3810,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1514,Z2207,Z2839⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3231,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1032,Z4057,Z1032,Z1032⟩,Z1773,(R u48 Z2388 48)⟩,⟨⟨(R Z550 u44 44),Z3425,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1202,Z4157,Z1202,Z1202⟩,(R u6 Z1921 6),Z2586⟩,⟨⟨(R u70 Z679 70),Z3654,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1385 27),(R u121 Z2093 121),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z876,Z3833,Z876,Z876⟩,(R u27 Z1552 27),Z2269,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z425,Z3292,Z425,Z425⟩,⟨(R u6 Z1071 6),(R (R Z4090 u32 32) u96 96),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1800,Z2424⟩,⟨⟨Z576,Z3505,Z576,Z576⟩,(R u121 Z1251 121),(R u7 Z1962 7),Z2623⟩,⟨⟨(R u71 Z721 71),Z3718,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1450 u61 61),(R (R Z2140 u44 44) u58 58),(R u117 Z2782 117)⟩,⟨⟨Z905,Z3873,Z905,Z905⟩,(R u1 Z1659 1),Z2306,Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z975 u52 52),Z4022,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1715 u2 2),Z2337⟩,⟨⟨(R Z468 u66 66),Z3337,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1120 7),Z4114,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1841,(R u57 Z2502 57)⟩,⟨⟨Z618,Z3572,Z618,Z618⟩,Z1303,Z2005,Z2684⟩,⟨⟨(R u1 Z802 1),Z3773,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1481,Z2181,Z2815⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3182 u61 61) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z994,Z4042,Z994,Z994⟩,(R Z1745 u66 66),Z2374⟩,⟨⟨Z507,Z3386,Z507,Z507⟩,⟨(R u71 Z1155 71),Z4136,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u117 Z1884 117),Z2560⟩,⟨⟨(R u6 Z650 6),Z3620,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1339 27),(R (R Z2063 u72 72) u112 112),(R u117 Z2727 117)⟩,⟨⟨Z849,Z3817,Z849,Z849⟩,Z1526,(R Z2220 u123 123),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3236 u59 59) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u117 Z1039 117),Z4062,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1778,Z2393⟩,⟨⟨Z556,Z3443,Z556,Z556⟩,⟨(R (R Z1215 u72 72) u96 96),Z4165,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u70 Z1935 70),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3665,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,(R u121 Z2102 121),Z2764⟩,⟨⟨Z884,Z3840,Z884,Z884⟩,Z1576,(R Z2274 u112 112),Z2887⟩⟩,⟨⟨⟨Z433,(R (R Z3313 u96 96) u112 112),Z433,Z433⟩,⟨(R u6 Z1077 6),(R (R Z4095 u32 32) u96 96),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1824 u44 44) u52 52),(R Z2430 u112 112)⟩,⟨⟨Z580,Z3515,Z580,Z580⟩,(R Z1263 u91 91),(R u7 Z1971 7),Z2636⟩,⟨⟨(R u71 Z729 71),Z3724,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1454 u61 61),Z2145,(R u117 Z2786 117)⟩,⟨⟨(R u27 Z916 27),Z3877,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1675 65),Z2315,Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3097,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z979,Z4028,Z979,Z979⟩,Z1722,(R u48 Z2342 48)⟩,⟨⟨(R Z473 u66 66),Z3352,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1127 7),Z4120,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1847,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R Z627 u69 69),Z3578,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1312,(R u48 Z2019 48),Z2688⟩,⟨⟨Z814,Z3780,Z814,Z814⟩,Z1490,(R (R Z2193 u44 44) u59 59),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3199,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1000,Z4047,Z1000,Z1000⟩,Z1751,(R Z2379 u112 112)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3403,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1170,Z4147,Z1170,Z1170⟩,(R u117 Z1892 117),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u70 Z664 70),Z3635,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u27 Z1347 27) u59 59),(R u57 Z2072 57),(R u117 Z2733 117)⟩,⟨⟨Z858,Z3824,Z858,Z858⟩,(R Z1531 u96 96),Z2252,Z2849⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3247,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u117 Z1048 117),Z4080,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1786,Z2398⟩,⟨⟨Z566,Z3470,Z566,Z566⟩,(R u57 Z1225 57),(R u70 Z1944 70),Z2607⟩,⟨⟨(R u7 Z700 7),Z3703,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1422 u91 91) u96 96),(R u121 Z2109 121),Z2768⟩,⟨⟨(R Z894 u66 66),Z3859,(R Z894 u66 66),(R Z894 u66 66)⟩,(R (R Z1585 u91 91) u96 96),Z2283,Z2891⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3317,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1093 70),(R (R Z4100 u32 32) u96 96),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1828,(R u48 Z2437 48)⟩,⟨⟨Z593,Z3522,Z593,Z593⟩,Z1277,(R u7 Z1977 7),(R Z2645 u123 123)⟩,⟨⟨Z739,Z3739,Z739,Z739⟩,Z1459,Z2152,Z2791⟩,⟨⟨Z931,Z3881,Z931,Z931⟩,(R u65 Z1682 65),(R Z2325 u125 125),(R u57 Z2926 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2451806 ok2451806)
