import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3326217) (lf 286739) (lf 286739)) (node (lf 8560118005452542083208) (lf 119860995244116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728417) (lf 12913148743045081579550)) (node (node (lf 117110136348821) (lf 3522871) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446957) (lf 127007486173379) (lf 132506789388489)) (node (node (lf 2214830101) (lf 3375461) (lf 2214830101) (lf 2214830101)) (lf 35737953542169) (lf 15906513101) (lf 17114734831)) (node (node (lf 93469629776035) (lf 131951596797976) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021037) (lf 188022797295638) (lf 68726792364093))) (node (node (node (lf 368669) (lf 3277077) (lf 368669) (lf 368669)) (node (lf 4094009387) (lf 1785946) (lf 4094009387) (lf 4094009387)) (lf 13356277955) (lf 6913024035)) (node (node (lf 86871620378770) (lf 3522881) (lf 86871620378770) (lf 86871620378770)) (lf 434227) (lf 114912455614661) (lf 16040960171)) (node (node (lf 8117414157133615939732) (lf 3285391) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 14027448519) (lf 1974385)) (node (node (lf 125906229436579) (lf 138549740404776) (lf 125906229436579) (lf 125906229436579)) (lf 4362592315) (lf 1117012018962530504) (lf 69826438225983))) (node (node (node (lf 1204243) (lf 3195173) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 138553766936676) (lf 12684992677) (lf 12684992677)) (lf 11953868503918762827842) (lf 129757943210148)) (node (node (lf 119309428007061) (lf 3195211) (lf 119309428007061) (lf 119309428007061)) (lf 11363464594523139899412) (lf 7969930299079227113608) (lf 13429734148748914294828)) (node (node (lf 14966595743) (lf 3408249) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 132505178579145) (lf 141303419363537)) (node (node (lf 6912532515) (lf 109963645616186) (lf 6912532515) (lf 6912532515)) (lf 96114251527134608856825886) (lf 14698504347) (lf 141304359002361))) (node (node (node (lf 46731190509587) (lf 3309867) (lf 46731190509587) (lf 46731190509587)) (lf 11879702695) (lf 56629748359235) (lf 130857454854310)) (node (node (lf 120407194837147) (lf 3473751) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973103820822) (lf 981897982156300482) (lf 139104396091565)) (node (node (lf 88521290514584) (lf 3383707) (lf 88521290514584) (lf 88521290514584)) (lf 35738221977645) (lf 186923151433796) (lf 24831082546)) (node (node (lf 10920688686960707141640) (lf 125357211287616) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11806208975238779568176) (lf 139103053766813) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3260685) (lf 1335443) (lf 1335443)) (node (lf 1342097980676988962) (lf 131955623329876) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9445602264933595545776) (lf 140202699612319)) (node (node (lf 954862087519248530) (lf 3522875) (lf 954862087519248530) (lf 954862087519248530)) (lf 11216124835161333678124) (lf 1035941177416278210) (lf 128108474212521)) (node (node (lf 6241361941) (lf 3539301) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 8707854109071898132676) (lf 132507192058063)) (node (node (lf 55528894275619) (lf 98967321215016) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472885) (lf 14564384967) (lf 1711436585126035516))) (node (node (node (lf 1417373) (lf 3490073) (lf 1417373) (lf 1417373)) (node (lf 7315267629) (lf 136354072559706) (lf 7315267629) (lf 7315267629)) (lf 1630403) (lf 59930162520101)) (node (node (lf 13745439023113) (lf 3490115) (lf 13745439023113) (lf 13745439023113)) (lf 483379) (lf 128107132035271) (lf 15973843114)) (node (node (lf 4228128799) (lf 3408241) (lf 4228128799) (lf 4228128799)) (lf 1116998273120764072) (lf 14966972619) (lf 62129722499121)) (node (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (lf 4362592303) (lf 1794139) (lf 1720444884026638398))) (node (node (node (lf 1812127763) (lf 3211559) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (lf 125907840311491) (lf 1892455)) (node (node (lf 7969822186296669536392) (lf 3211601) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973625493) (lf 8560262142083443753096) (lf 16980517101)) (node (node (lf 12819095703) (lf 3506553) (lf 12819095703) (lf 12819095703)) (lf 103366643761306) (lf 1761493) (lf 132507057856689)) (node (node (lf 127004935774371) (lf 1523770) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117039) (lf 68725718605909) (lf 141304358969537))) (node (node (node (lf 46732801155093) (lf 3309873) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 56630687883331) (lf 130857387475110)) (node (node (lf 120407194820755) (lf 3391835) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 5436448837) (lf 1957999)) (node (node (lf 1335331) (lf 3506559) (lf 1335331) (lf 1335331)) (lf 68723839311901) (lf 1531274456545656852) (lf 25233924152)) (node (node (lf 97318121824421) (lf 138551351017536) (lf 97318121824421) (lf 97318121824421)) (lf 11806208974138999439392) (lf 995415378645057692) (lf 3260675)))) (node (node (node (node (lf 1122313) (lf 3211535) (lf 1122313) (lf 1122313)) (node (lf 12550774955) (lf 119861129461846) (lf 12550774955) (lf 12550774955)) (lf 9445602263833815416992) (lf 1004422578034032798)) (node (node (lf 47830836387863) (lf 3309885) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607919) (lf 44535120453701) (lf 136904835670185)) (node (node (lf 12684861595) (lf 3457383) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 7449747535) (lf 17114718439)) (node (node (lf 55528894341157) (lf 116559507521576) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 136903762043093) (lf 141304224653501))) (node (node (node (lf 385055) (lf 3244315) (lf 385055) (lf 385055)) (node (lf 90673421238059478307651620) (lf 1884262) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55530236715075) (lf 1603336999258325028)) (node (node (lf 10330428900450345598984) (lf 3342661) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3959840787) (lf 119311039013061) (lf 1941613)) (node (node (lf 6375596059) (lf 3359091) (lf 6375596059) (lf 6375596059)) (lf 94902964506261946789871642) (lf 16040845519) (lf 1657386792661942320)) (node (node (lf 1026919682631073957) (lf 1474612) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823350956063) (lf 1558297154291458074) (lf 141304358887615))) (node (node (node (lf 10403094675) (lf 3408169) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 139654083887216) (lf 7449485359) (lf 7449485359)) (lf 125908377215173) (lf 1612349146651181126)) (node (node (lf 32437539397651) (lf 3391829) (lf 32437539397651) (lf 32437539397651)) (lf 101167217803412) (lf 1486237360290627659) (lf 15906676941)) (node (node (lf 1318945) (lf 3375485) (lf 1318945) (lf 1318945)) (lf 35738222026797) (lf 1794263) (lf 141303419314353)) (node (node (lf 126455112851618) (lf 136351925076026) (lf 126455112851618) (lf 126455112851618)) (lf 864796144299262110) (lf 68725718556749) (lf 141304224686273))) (node (node (node (lf 10182981059645553156114) (lf 3473717) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16040583343) (lf 12027736550504854519879) (lf 128108608659625)) (node (node (lf 981871590655615122) (lf 3277149) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639541) (lf 7315497029) (lf 69826572574799)) (node (node (lf 6644080675) (lf 102264782405656) (lf 6644080675) (lf 6644080675)) (lf 95509714830349899919622172) (lf 14832803989) (lf 141303956185273)) (node (node (lf 128105521160359) (lf 1638472) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744825) (lf 1826911) (lf 3350935)))) (node (node (node (node (lf 110512261243017) (lf 3326223) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550758563) (lf 131955757547606) (lf 12550758563) (lf 12550758563)) (lf 5033746499) (lf 6913040483)) (node (node (lf 10256777031044749778962) (lf 3375425) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132504104607913) (lf 1477224663142154308) (lf 9150634525732254580904)) (node (node (lf 14832378013) (lf 3309933) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 6375989319) (lf 17114718383)) (node (node (lf 99517145063587) (lf 125355600674856) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401632412) (lf 136903762026697) (lf 140754468700348))) (node (node (node (lf 1433759) (lf 3211553) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 2080894) (lf 15906218155) (lf 15906218155)) (lf 46734412161093) (lf 130307766132901)) (node (node (lf 119307280507029) (lf 3408201) (lf 119307280507029) (lf 119307280507029)) (lf 29140480991253) (lf 128106595131529) (lf 68727060930637)) (node (node (lf 86441664369572614550798358) (lf 3506547) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584825526706189451290) (lf 1513254010252525640) (lf 132507192107217)) (node (node (lf 3154452519) (lf 136351522422836) (lf 3154452519) (lf 3154452519)) (lf 69823216705583) (lf 14832853195) (lf 140754603065534))) (node (node (node (lf 1269907) (lf 3162411) (lf 1269907) (lf 1269907)) (lf 4228243495) (lf 1026937276696404162) (lf 131407277777095)) (node (node (lf 50031738707987) (lf 3539285) (lf 50031738707987) (lf 50031738707987)) (lf 4228276247) (lf 14698520779) (lf 139104396091621)) (node (node (lf 1297071879269629980) (lf 3473789) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 33539064504349) (lf 1794195) (lf 9445818464107209818288)) (node (node (lf 26940786663461) (lf 116561118134336) (lf 26940786663461) (lf 26940786663461)) (lf 1144019321196232862) (lf 121510733455565) (lf 1157564759124345024))) (node (node (node (lf 117110136283283) (lf 3408183) (lf 117110136283283) (lf 117110136283283)) (lf 62125695688745) (lf 127007083520195) (lf 136904835915977)) (node (node (lf 2214830107) (lf 3342687) (lf 2214830107) (lf 2214830107)) (lf 3825541145) (lf 14832738507) (lf 13503521126143398363182)) (node (node (lf 6644129827) (lf 119856968712216) (lf 6644129827) (lf 6644129827)) (lf 139101174472891) (lf 990910679573102740) (lf 140754200232120)) (node (node (lf 128104447385737) (lf 136352864600136) (lf 128104447385737) (lf 128104447385737)) (lf 106115557171377) (lf 69825364451407) (lf 3514795))))) (node (node (node (node (node (lf 548883) (lf 3178765) (lf 548883) (lf 548883)) (node (lf 8560118009301034123400) (lf 1736788) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197695649) (lf 12913288357382577569822)) (node (node (lf 810733705035423890) (lf 3359035) (lf 810733705035423890) (lf 810733705035423890)) (lf 62126769446953) (lf 127008023044291) (lf 132506789388457)) (node (node (lf 4093911069) (lf 3391845) (lf 4093911069) (lf 4093911069)) (lf 66524816023605) (lf 14832738501) (lf 16175194319)) (node (node (lf 1351717) (lf 136349643374616) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 188022327394326) (lf 208915598770268))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 7315234859) (lf 125358956118106) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 13060754226330580041762)) (node (node (lf 117657945956498) (lf 3547567) (lf 117657945956498) (lf 117657945956498)) (lf 3959857203) (lf 119310502125765) (lf 15906463915)) (node (node (lf 1302559) (lf 3309935) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 14966989007) (lf 62129856946257)) (node (node (lf 99517413531813) (lf 139649252048936) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244527) (lf 977398781112287384) (lf 210015244632158))) (node (node (node (lf 1543675923) (lf 3227941) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 139653278580836) (lf 15906218149) (lf 15906218149)) (lf 11953940561512800755778) (lf 127558718357668)) (node (node (lf 6789122479188201341064) (lf 3244363) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608667668) (lf 8560226109437932765320) (lf 13429788193594314162220)) (node (node (lf 10671579287) (lf 3424633) (lf 10671579287) (lf 10671579287)) (lf 104466222637226) (lf 114912791199944) (lf 141303419363505)) (node (node (lf 6912598055) (lf 116560715481146) (lf 6912598055) (lf 6912598055)) (lf 106115691405487) (lf 999920078253801626) (lf 141304359002353))) (node (node (node (lf 46732801122323) (lf 3457325) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 47834058006599) (lf 1071984270166769830)) (node (node (lf 102814874558611) (lf 3490135) (lf 102814874558611) (lf 102814874558611)) (lf 1396146674166186006) (lf 1679437) (lf 139104127590605)) (node (node (lf 105563922088092) (lf 3408255) (lf 105563922088092) (lf 105563922088092)) (lf 35738221977629) (lf 186923151433748) (lf 2039929)) (node (node (lf 10920724715757726105608) (lf 126456722931776) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11806208975238779568160) (lf 139103053717709) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3293453) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 136353669906516) (lf 11745468587) (lf 11745468587)) (lf 9445602264933595545760) (lf 140202699579599)) (node (node (lf 1237015) (lf 3178813) (lf 1237015) (lf 1237015)) (lf 11216124835161333661736) (lf 1035945575462789314) (lf 136905372803273)) (node (node (lf 6241624093) (lf 3359079) (lf 6241624093) (lf 6241624093)) (lf 35737953443865) (lf 1695823) (lf 132507192058031)) (node (node (lf 29140078370853) (lf 102265856147496) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 122610110881991) (lf 1711436585126035516))) (node (node (node (lf 1679517) (lf 3522841) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 138553095848026) (lf 4094009381) (lf 4094009381)) (lf 1663171) (lf 55531981545509)) (node (node (lf 18143619751945) (lf 3178821) (lf 18143619751945) (lf 18143619751945)) (lf 417827) (lf 128107668906183) (lf 130857723052202)) (node (node (lf 6375612447) (lf 3441009) (lf 6375612447) (lf 6375612447)) (lf 1116998273120665752) (lf 16040714443) (lf 1657386792662171728)) (node (node (lf 810742502202319010) (lf 116560312827956) (lf 810742502202319010) (lf 810742502202319010)) (lf 4362592287) (lf 52233044189259) (lf 1720444884026638398))) (node (node (node (lf 3422773267) (lf 3227943) (lf 3422773267) (lf 3422773267)) (node (lf 3288719403) (lf 139653412798566) (lf 3288719403) (lf 3288719403)) (lf 125908377182403) (lf 61029808365639)) (node (node (lf 7969822190145161576584) (lf 3244369) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 1663051) (lf 16175177933)) (node (node (lf 14966579351) (lf 3539321) (lf 14966579351) (lf 14966579351)) (lf 104466155389082) (lf 1794261) (lf 141303419347153)) (node (node (lf 127005338443943) (lf 125356808634426) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117023) (lf 51133398294557) (lf 141304358904001))) (node (node (node (lf 46732801187861) (lf 3375413) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 56630687948871) (lf 132506789404901)) (node (node (lf 120409073901723) (lf 3440987) (lf 120409073901723) (lf 120409073901723)) (lf 4362543157) (lf 6241787981) (lf 69826572574823)) (node (node (lf 2617548835) (lf 3539327) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 14564368581) (lf 25233924152)) (node (node (lf 101716168335525) (lf 139650862661696) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421881) (lf 1135028616763703452) (lf 3285391)))) (node (node (node (node (lf 40134926082057) (lf 3244303) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082649251) (lf 1753174) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 1144036915530088606)) (node (node (lf 5838675991) (lf 3277119) (lf 5838675991) (lf 5838675991)) (lf 106114751766697) (lf 40136939708425) (lf 9150666052579048063176)) (node (node (lf 14832345243) (lf 3506535) (lf 14832345243) (lf 14832345243)) (lf 106115288703145) (lf 5302214727) (lf 16040911055)) (node (node (lf 10773132750418941878306) (lf 117659019165736) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 7084401006900703232156) (lf 136903762043081) (lf 141304224522429))) (node (node (node (lf 647199) (lf 3277083) (lf 647199) (lf 647199)) (node (lf 11879686315) (lf 1966192) (lf 11879686315) (lf 11879686315)) (lf 46734412128323) (lf 13134568224772871192612)) (node (node (lf 10330428900450345582600) (lf 3211591) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1482805) (lf 128107132035269) (lf 68727060930661)) (node (node (lf 4228112407) (lf 3391859) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051498) (lf 8781650092566125297862) (lf 1657386792527724592)) (node (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (lf 4228341807) (lf 1558296054712582170) (lf 141304358756543))) (node (node (node (lf 1220755) (lf 3424553) (lf 1220755) (lf 1220755)) (node (lf 3154468903) (lf 138555109113976) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 1612349146651181094)) (node (node (lf 50031738724379) (lf 3424597) (lf 50031738724379) (lf 50031738724379)) (lf 103366241058964) (lf 113813212455107) (lf 15906676909)) (node (node (lf 35736342749209) (lf 3391869) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026781) (lf 1761475) (lf 9445818464107210014928)) (node (node (lf 126455515512999) (lf 138550948364346) (lf 126455515512999) (lf 126455515512999)) (lf 1144019871287689390) (lf 68725718556701) (lf 141303956250817))) (node (node (node (lf 86321931657363) (lf 3506485) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 12027736550504854511682) (lf 136905372803303)) (node (node (lf 981886983818403986) (lf 3342685) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362543145) (lf 7315628109) (lf 69826572574767)) (node (node (lf 2886000675) (lf 105563317338136) (lf 2886000675) (lf 2886000675)) (lf 106115557187765) (lf 14295802005) (lf 141303956054201)) (node (node (lf 128104984289445) (lf 125357748158536) (lf 128104984289445) (lf 128104984289445)) (lf 106115691323553) (lf 52232909938767) (lf 3416479)))) (node (node (node (node (lf 11275534473) (lf 3522835) (lf 11275534473) (lf 11275534473)) (node (lf 837765199746654370) (lf 136353804124246) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 6778806339)) (node (node (lf 87421443301523) (lf 3408193) (lf 87421443301523) (lf 87421443301523)) (lf 864788446912544936) (lf 1477220814650114056) (lf 9150666052579047833768)) (node (node (lf 12684861589) (lf 3342701) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 7449731143) (lf 140203773452495)) (node (node (lf 125905424130211) (lf 126455112319016) (lf 125905424130211) (lf 125905424130211)) (lf 9298010295745849426076) (lf 119311307448473) (lf 139104060407996))) (node (node (node (lf 1695903) (lf 3244321) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 126459138850916) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 128108474179749)) (node (node (lf 119307817394327) (lf 3424585) (lf 119307817394327) (lf 119307817394327)) (lf 11363464596172608782372) (lf 128107668971721) (lf 68727060930605)) (node (node (lf 10805829787) (lf 3539315) (lf 10805829787) (lf 10805829787)) (lf 11584834533905444192282) (lf 1513271052884099148) (lf 132507192107185)) (node (node (lf 56628003282983) (lf 138550545711156) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 121510733373595) (lf 140754602934462))) (node (node (node (lf 1220629) (lf 3195179) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 1026937276964839618) (lf 131407277777063)) (node (node (lf 10404224882845128286226) (lf 3359063) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3422871575) (lf 13893198019) (lf 132507057823949)) (node (node (lf 106113677910173) (lf 3506557) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860085) (lf 981902380739608722) (lf 9445818464106941382832)) (node (node (lf 26940786663433) (lf 117660629778496) (lf 26940786663433) (lf 26940786663433)) (lf 1581121) (lf 139103053766869) (lf 1157564758855909568))) (node (node (node (lf 99516339658901) (lf 3424567) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 118211393167559) (lf 136904835915945)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (lf 8120639529) (lf 15906480331) (lf 13503584177088541343790)) (node (node (lf 11208532131) (lf 1245208) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 1761367) (lf 136904768684216)) (node (node (lf 6789194545579406164104) (lf 138551887888456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728441) (lf 69825364451359) (lf 3547567))))) (node (node (node (node (node (lf 548899) (lf 3195149) (lf 548899) (lf 548899)) (node (lf 8560118009301034107016) (lf 125358553464916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197630113) (lf 140202699612375)) (node (node (lf 954848893111279762) (lf 3391803) (lf 954848893111279762) (lf 954848893111279762)) (lf 11215908654132681343016) (lf 127008023109831) (lf 136904835899593)) (node (node (lf 6241394717) (lf 3424613) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 15906480325) (lf 16175194287)) (node (node (lf 29139809902627) (lf 138548666662936) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138605) (lf 1540282755446259734) (lf 208915598770236))) (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (node (lf 3288703013) (lf 126458467762266) (lf 3288703013) (lf 3288703013)) (lf 1614019) (lf 1876069)) (node (node (lf 117658348609682) (lf 3391811) (lf 117658348609682) (lf 117658348609682)) (lf 3557187619) (lf 128106595147973) (lf 16040681643)) (node (node (lf 2214846491) (lf 3342703) (lf 2214846491) (lf 2214846491)) (lf 136901614182553) (lf 16040730831) (lf 62129856946225)) (node (node (lf 125905692598437) (lf 102266661453876) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244511) (lf 1117012018962530456) (lf 210015244632126))) (node (node (node (lf 1812111379) (lf 3309861) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 131956831289446) (lf 15906349229) (lf 15906349229)) (lf 112713432342723) (lf 129757741613220)) (node (node (lf 7969714099905612644488) (lf 3342667) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447589) (lf 8560262138234951729288) (lf 13429788191944442740780)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (lf 104466222637210) (lf 131955422773452) (lf 141303419347177)) (node (node (lf 10847144907794660253730) (lf 117660227125306) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115691405471) (lf 1810525) (lf 141304359002305))) (node (node (node (lf 29139004497941) (lf 3178801) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 56630151028807) (lf 127558852591782)) (node (node (lf 120409073885339) (lf 3539287) (lf 120409073885339) (lf 120409073885339)) (lf 1396149973103722518) (lf 5167996997) (lf 139104127590573)) (node (node (lf 105563922088088) (lf 3441023) (lf 105563922088088) (lf 105563922088088)) (lf 68723839311925) (lf 186922681532436) (lf 3080313)) (node (node (lf 10920724719606218145800) (lf 131954281152576) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11806208975238779502624) (lf 139103053717661) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 3326221) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 138552693194836) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 140202699579551)) (node (node (lf 1677910035) (lf 3195197) (lf 1677910035) (lf 1677910035)) (lf 106114751783081) (lf 1035945575865442498) (lf 136905372803241)) (node (node (lf 10805813403) (lf 3408231) (lf 10805813403) (lf 10805813403)) (lf 66524816023593) (lf 5436465223) (lf 140203907735759)) (node (node (lf 55528357437477) (lf 105564391079976) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472861) (lf 14967038151) (lf 1711436585126035516))) (node (node (node (lf 1679533) (lf 3162395) (lf 1679533) (lf 1679533)) (node (lf 7315234853) (lf 139652607492186) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 1603340847750594628)) (node (node (lf 10330428900450345598996) (lf 3195205) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 417811) (lf 119310502125705) (lf 15839346858)) (node (node (lf 2080595991) (lf 3457393) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 14966972615) (lf 1657386792662171696)) (node (node (lf 1026915284316102818) (lf 117659824472116) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 8523358271) (lf 52233044189211) (lf 1720444884026638398))) (node (node (node (lf 10109040946669330530323) (lf 3309863) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 3288719399) (lf 136355548954736) (lf 3288719399) (lf 3288719399)) (lf 117111747322053) (lf 61029808365607)) (node (node (lf 7969822190145161560200) (lf 3342673) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366442524836) (lf 50033081294923) (lf 16175177901)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 1745091) (lf 141303419347121)) (node (node (lf 127005338427555) (lf 126456320278586) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 68725718605901) (lf 141304224751857))) (node (node (node (lf 10182836931263069331474) (lf 3391797) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12819226791) (lf 12027664488512367419458) (lf 136904835916005)) (node (node (lf 120409073868947) (lf 3490139) (lf 120409073868947) (lf 120409073868947)) (lf 3825639465) (lf 7315529805) (lf 62129856897103)) (node (node (lf 2885984291) (lf 92369177608216) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 14564368533) (lf 25233924152)) (node (node (lf 101716705222823) (lf 116561655005256) (lf 101716705222823) (lf 101716705222823)) (lf 106115691421873) (lf 1135028616763637916) (lf 3293443)))) (node (node (node (node (lf 145138219417609) (lf 3260687) (lf 145138219417609) (lf 145138219417609)) (node (lf 11745452195) (lf 125358687682646) (lf 11745452195) (lf 11745452195)) (lf 5033730115) (lf 1144036915530023070)) (node (node (lf 5838659603) (lf 3309887) (lf 5838659603) (lf 5838659603)) (lf 132503030833321) (lf 44535120453641) (lf 9150666052579048063144)) (node (node (lf 10805813397) (lf 3539303) (lf 10805813397) (lf 10805813397)) (lf 106115288703129) (lf 6375989323) (lf 16040911023)) (node (node (lf 10773348923201055662114) (lf 119858042454056) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9298023808194401697964) (lf 119311441666201) (lf 140754468831452))) (node (node (node (lf 647215) (lf 3522847) (lf 647215) (lf 647215)) (node (lf 11611234469) (lf 2031736) (lf 11611234469) (lf 11611234469)) (lf 55530505150531) (lf 1603340847750348836)) (node (node (lf 88520954929301) (lf 3227975) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834789) (lf 128107668906181) (lf 62129722662989)) (node (node (lf 6375596055) (lf 3424627) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051482) (lf 62127843434569) (lf 132507192107241)) (node (node (lf 2751782947) (lf 126455917625396) (lf 2751782947) (lf 2751782947)) (lf 4228341791) (lf 1558297154224209946) (lf 140203773386943))) (node (node (node (lf 10403111059) (lf 3457321) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 139654620758136) (lf 4228243499) (lf 4228243499)) (lf 954875284611965122) (lf 1612345298024710182)) (node (node (lf 50029859659795) (lf 3473749) (lf 50029859659795) (lf 50029859659795)) (lf 846777897163456660) (lf 13893214411) (lf 16980484301)) (node (node (lf 35736342732825) (lf 3416479) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 1761427) (lf 9445818464107210014896)) (node (node (lf 126455515504802) (lf 139650460008506) (lf 126455515504802) (lf 126455515504802)) (lf 1144019871287689374) (lf 12839352759550854397980) (lf 1157564759124410608))) (node (node (node (lf 99516071190675) (lf 3522869) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 113812943986883) (lf 132506789404873)) (node (node (lf 981886983952621714) (lf 3211615) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362543129) (lf 14027432139) (lf 69826438291535)) (node (node (lf 3422871587) (lf 109961363914776) (lf 3422871587) (lf 3422871587)) (lf 106115557187757) (lf 119311307415701) (lf 140754200363224)) (node (node (lf 101716168319113) (lf 126457259802696) (lf 101716168319113) (lf 101716168319113)) (lf 141300197744817) (lf 69825364451415) (lf 3449251)))) (node (node (node (node (lf 13423018121) (lf 3178773) (lf 13423018121) (lf 13423018121)) (node (lf 1417261) (lf 138552827412566) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 6778806307)) (node (node (lf 118207768879251) (lf 3440961) (lf 118207768879251) (lf 118207768879251)) (lf 1080961229026328744) (lf 1477224663142154248) (lf 9150666052578913616040)) (node (node (lf 14832345237) (lf 3162479) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 7449862223) (lf 140203773452463)) (node (node (lf 99517413499043) (lf 131952670539816) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 136903762026649) (lf 1153060608667254972))) (node (node (node (lf 1695919) (lf 3277089) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 131956697071716) (lf 12685025453) (lf 12685025453)) (lf 55531042054213) (lf 130307497435301)) (node (node (lf 88520954912905) (lf 3457353) (lf 88520954912905) (lf 88520954912905)) (lf 11363464596172608782356) (lf 119311039013001) (lf 68726792429645)) (node (node (lf 10805829783) (lf 3252619) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 114912858317001) (lf 141303419363561)) (node (node (lf 6912548903) (lf 139650057355316) (lf 6912548903) (lf 6912548903)) (lf 8523341871) (lf 14967070923) (lf 1153061708313116862))) (node (node (node (lf 29138736029715) (lf 3244331) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 1630279) (lf 131407143297191)) (node (node (lf 10404368998033204142098) (lf 3408215) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228177943) (lf 14698537163) (lf 132507057823917)) (node (node (lf 106113677910169) (lf 3539325) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 1744981) (lf 9445818463007429755056)) (node (node (lf 26940786647049) (lf 119859653066816) (lf 26940786647049) (lf 26940786647049)) (lf 35738356260913) (lf 121510733455517) (lf 1157563659344281792))) (node (node (node (lf 117108525703317) (lf 3473719) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605737) (lf 127007486189767) (lf 128108608430249)) (node (node (lf 4093878299) (lf 3309923) (lf 4093878299) (lf 4093878299)) (lf 8120639513) (lf 14027432133) (lf 13503584176538181550126)) (node (node (lf 11476967587) (lf 125354526933016) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 52232641372183) (lf 1153058409375531192)) (node (node (lf 8560118009301034123428) (lf 139651399532616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557105825) (lf 69825364418639) (lf 3383707))))) (node (node (node (node (node (lf 141841429446674) (lf 3244301) (lf 141841429446674) (lf 141841429446674)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (lf 7121298999747529801888) (lf 140202699612367)) (node (node (lf 954862087250813074) (lf 3440955) (lf 954862087250813074) (lf 954862087250813074)) (lf 11216124826914795126824) (lf 963883583378350274) (lf 136904835899561)) (node (node (lf 4093878293) (lf 3457381) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 15906611405) (lf 140203907735783)) (node (node (lf 55528088969251) (lf 139648178307096) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138589) (lf 14967054551) (lf 208915598639164))) (node (node (node (lf 147339658756124) (lf 3408153) (lf 147339658756124) (lf 147339658756124)) (node (lf 4094042157) (lf 131956025983066) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 59930162520133)) (node (node (lf 1253401) (lf 3457347) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 119311039013063) (lf 15973843146)) (node (node (lf 2214846487) (lf 3375473) (lf 2214846487) (lf 2214846487)) (lf 864792845361676440) (lf 13893198023) (lf 62129856716849)) (node (node (lf 125906229469349) (lf 105565196386356) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956091) (lf 1117012018962432152) (lf 210015244501054))) (node (node (node (lf 3422724115) (lf 3162407) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 136354877866086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907571876035) (lf 1062977070777794724)) (node (node (lf 7969822190145161576596) (lf 3178833) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447573) (lf 8560262142083443769480) (lf 16175177957)) (node (node (lf 14966579355) (lf 3473785) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 131955422757064) (lf 132507057856721)) (node (node (lf 96218610196643) (lf 119859250413626) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117051) (lf 51133398294605) (lf 141304358969585))) (node (node (node (lf 46731190542357) (lf 3211569) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 56630687899719) (lf 1071984270166769830)) (node (node (lf 102815008776339) (lf 3359067) (lf 102815008776339) (lf 102815008776339)) (lf 1396149972701069334) (lf 7315497035) (lf 9298240007367613317292)) (node (node (lf 105563922071704) (lf 3473791) (lf 105563922071704) (lf 105563922071704)) (lf 68723839311917) (lf 1531274456545656852) (lf 25233924152)) (node (node (lf 10920724719606218129416) (lf 136352327729216) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11806208975238511067168) (lf 1135028616763703500) (lf 3227907)))) (node (node (node (node (lf 13020446866) (lf 3162383) (lf 13020446866) (lf 13020446866)) (node (lf 11611234467) (lf 139652204838996) (lf 11611234467) (lf 11611234467)) (lf 9445602264933327044768) (lf 1144036915530088654)) (node (node (lf 2080579607) (lf 3277117) (lf 2080579607) (lf 2080579607)) (lf 132503030849705) (lf 1646665) (lf 132506789159081)) (node (node (lf 10537361557) (lf 3424615) (lf 10537361557) (lf 10537361557)) (lf 66524816023577) (lf 6376005711) (lf 140203907735727)) (node (node (lf 55528894308389) (lf 109962437656616) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 999917878962077846) (lf 141304224653533))) (node (node (node (lf 13691617436) (lf 3195163) (lf 13691617436) (lf 13691617436)) (node (lf 7315365933) (lf 1867876) (lf 7315365933) (lf 7315365933)) (lf 46734143692867) (lf 1603340847750594596)) (node (node (lf 10330428896601853558792) (lf 3227973) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3959840803) (lf 128106595147913) (lf 15973564586)) (node (node (lf 4228112411) (lf 3482023) (lf 4228112411) (lf 4228112411)) (lf 34638710399003) (lf 16040714439) (lf 13577312605488510795824)) (node (node (lf 1026919682631049378) (lf 119858847760436) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823350956079) (lf 1558297154291458122) (lf 141304358887647))) (node (node (node (lf 10134659219) (lf 3375401) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 138554572243056) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 56631493189671)) (node (node (lf 1269787) (lf 3375445) (lf 1269787) (lf 1269787)) (lf 103366442524820) (lf 1486230763086635074) (lf 16980484325)) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026805) (lf 1745043) (lf 141303419314385)) (node (node (lf 95668787273890) (lf 131953878499386) (lf 95668787273890) (lf 95668787273890)) (lf 140200551866527) (lf 68725718605853) (lf 141304224751809))) (node (node (node (lf 10182981046451145187346) (lf 3424565) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040452263) (lf 12027736546106405347394) (lf 128108608659657)) (node (node (lf 837756402579759250) (lf 3195229) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639449) (lf 6241755205) (lf 62129856897071)) (node (node (lf 3422855203) (lf 98966247473176) (lf 3422855203) (lf 3422855203)) (lf 95507501207548606221221916) (lf 14832804037) (lf 141303956185305)) (node (node (lf 97318121824393) (lf 117661166649416) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744829) (lf 1135028616360984732) (lf 3326211)))) (node (node (node (node (lf 145140366901257) (lf 3293455) (lf 145140366901257) (lf 145140366901257)) (node (lf 12550791339) (lf 126458199326806) (lf 12550791339) (lf 12550791339)) (lf 6644342851) (lf 1144036915261587614)) (node (node (lf 5838725143) (lf 3350935) (lf 5838725143) (lf 5838725143)) (lf 132504104607917) (lf 44535120437257) (lf 8855486620552901755048)) (node (node (lf 12684894365) (lf 3178861) (lf 12684894365) (lf 12684894365)) (lf 136902151184565) (lf 7449731147) (lf 17114718415)) (node (node (lf 10773348927599370608674) (lf 1376296) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 9298023808194401697948) (lf 136903762043033) (lf 140754468831420))) (node (node (node (lf 148439304618014) (lf 3178785) (lf 148439304618014) (lf 148439304618014)) (node (lf 12684992683) (lf 2064508) (lf 12684992683) (lf 12684992683)) (lf 55531042021443) (lf 130307766132933)) (node (node (lf 84122774184073) (lf 3342663) (lf 84122774184073) (lf 84122774184073)) (lf 33538661834773) (lf 119310502109321) (lf 62129722662957)) (node (node (lf 6375858207) (lf 3473779) (lf 6375858207) (lf 6375858207)) (lf 11584834534455803985946) (lf 62127843418185) (lf 141303419363565)) (node (node (lf 56627600613411) (lf 131953475846196) (lf 56627600613411) (lf 56627600613411)) (lf 8523341883) (lf 122610379350219) (lf 140754603065566))) (node (node (node (lf 1237139) (lf 3522857) (lf 1237139) (lf 1237139)) (node (lf 7449468971) (lf 139654889193596) (lf 7449468971) (lf 7449468971)) (lf 1026932878649893058) (lf 1612349146650951718)) (node (node (lf 50031738740763) (lf 3490133) (lf 50031738740763) (lf 50031738740763)) (lf 4228276263) (lf 13758980291) (lf 16980484269)) (node (node (lf 1297054836638056472) (lf 3441021) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 33539064504365) (lf 1794243) (lf 8892402629997261095088)) (node (node (lf 1384489) (lf 109964048269376) (lf 1384489) (lf 1384489)) (lf 1144019871287591070) (lf 12839492372788972978204) (lf 1157564759124410560))) (node (node (node (lf 99516339626131) (lf 3359031) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 118210990497987) (lf 132506789404841)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 8120705081) (lf 13758980293) (lf 69826438291503)) (node (node (lf 6644097059) (lf 116558433779736) (lf 6644097059) (lf 6644097059)) (lf 106115557187741) (lf 121510330671253) (lf 140754200363192)) (node (node (lf 128105521160357) (lf 131954818023496) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744801) (lf 52232909938719) (lf 3482023)))) (node (node (node (node (lf 13423149193) (lf 3227925) (lf 13423149193) (lf 13423149193)) (node (lf 3020251173) (lf 139652339056726) (lf 3020251173) (lf 3020251173)) (lf 11880144576919061954627) (lf 6913024067)) (node (node (lf 118208171548823) (lf 3473729) (lf 118208171548823) (lf 118208171548823)) (lf 1080969475564880044) (lf 1477224663142137864) (lf 16040960203)) (node (node (lf 14832607389) (lf 3211631) (lf 14832607389) (lf 14832607389)) (lf 106115288604825) (lf 14027448523) (lf 9372026984762097385646)) (node (node (lf 125905692565667) (lf 136350717116456) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 136903761928345) (lf 2089087))) (node (node (node (lf 13825851550) (lf 3178789) (lf 13825851550) (lf 13825851550)) (node (lf 15906250925) (lf 136354743648356) (lf 15906250925) (lf 15906250925)) (lf 55531042086981) (lf 129757943210180)) (node (node (lf 119307817394325) (lf 3162443) (lf 119307817394325) (lf 119307817394325)) (lf 11363446580124630417428) (lf 8560262142083443769540) (lf 68726792429613)) (node (node (lf 12819112095) (lf 3375481) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 132505178595529) (lf 132507192074417)) (node (node (lf 56628003266595) (lf 105565599039546) (lf 56628003266595) (lf 56628003266595)) (lf 8523341855) (lf 122610245001371) (lf 140203706269886))) (node (node (node (lf 46730922074131) (lf 3260715) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 47833655337027) (lf 130857454854342)) (node (node (lf 102815008792731) (lf 3424599) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973103820838) (lf 14698504387) (lf 139104396091597)) (node (node (lf 106113677893785) (lf 3359103) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860061) (lf 51132995510293) (lf 811059)) (node (node (lf 10920724719606218145828) (lf 1572928) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 35738356162593) (lf 139103053766861) (lf 3162371))) (node (node (node (lf 117110136316053) (lf 3506487) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 127008023060679) (lf 136905372803301)) (node (node (lf 6241361947) (lf 3342691) (lf 6241361947) (lf 6241361947)) (lf 35737953542185) (lf 14832771277) (lf 16175194343)) (node (node (lf 11476983971) (lf 126454038577176) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 188022797295686) (lf 2072701)) (node (node (lf 8560081976655523119240) (lf 117661971955796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728433) (lf 69825364418591) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x319e21e862c952b2d3c31647e18fc22a52632c4670afd318e3b28069129231865a9856298bf0d943c34c5d80d20af262dc43d0c5a2d342b04c59806e1be440b88f712451ea61d387a8917f253445f4397884613dc22d4395872e00a41ca4b878fa2315c5ac86df170d315e3cc87970bca2f4a62ac6190dfe291a629c78712a231463fe895f15012d661c68b58989f140427e863e989b2b7c2704c4b8f6e1eec1e58af29837121460d4c498a061152623c65f188b199438581ce988727c4620c593142530fe281845a98771c2c3ad4c37986e1b8c3728c3a987b30dc37086df18772a940178c39871a1e6261bc7950f2e0e2c5524c35860a30ce00980b2954b17845524c3187120b3a617c47d0cbd30b633a8660976304642838bb098570c0c3b44c2995b21d92613c7f31282297a612c1991847071c10048d18aca23443f989410ec930864b28c1f8fea1d9245ec92f1179307659c876498371c2432f4c198d6218fa60bc1b30cd130565a18940982709040174c11875a1e92607c1b30cc1303618e877898170c743bb4c0985d21de2603c783180b2cd44a84c038b2e1dea600c6eb16bd2ffe3808ae897fb255c3c14bfb92c224025fcc3ad0f4d2fde58b857e97eb251446f4bf3957215fa5f8c96111b52fbe14181e6920f2c1448047f7920e1e943fb896697db1a343ec4893902a2484449488d929e22325f5c1a70d061b1c3204bb98a1e2ee25b4c31316d12fa61b982cc903323e43f8c0370fe220625f3c35b06692f9615082be97c70dfc3cd4be18db600ba5efc3890f31215e3fd885697bb1bd43d14853928a214a5edcbd10f0d2f665a78b0097af1ac43c24bd588a218fa5e9c6df17612f46539886e979f29cc4694bcd8dd62f2e30c86509793186432a4bc78c321bac3294bc58c162f0e38d87b6978311fc32f4bbf84da00fa554caa912bd2ef63398774977721b444d47f98ff225243b44bb98a221e8a5dbc88b06e12ed618b877890db25544364bb396ae1e8a481c95512052ec6370802e975f2a244274bad929220a647d882897571a2c3ba4ba990ee258444c47f58fea250a416c94d10592e9e3488b40974b1e9c28e87a4974717141a68798902300dc06e8811105f253c4174ba18d662bfa5cdcb9b10d52e7e2bf851b0f452e7637887a297371ff44af87a6913f0dfc1a2485590aa0f843fb889e9733069c3448640972f251c4888652972b0d543c34b938fee21525c8c6e5005d2e3e33d8b8d86421dda5c5c86d0fe621440f14b898e0e1ee25c3c5e30f292e163b58787170725045c0c95512a52dfe3f989530f0d2df62c8877a96f716443bc4b7995ca257a5bbc3170eed2dd62c9877496e72a244354b71878e2a0a5b7c7f312192c7e58f81e296db0b7c5b5cb2510ed2da614c841096cf2b5c15d4b65869e0cca43ac7fb10e92d8e190829904052d865ae88d096bf1ff44af87a496bb1fcc5adc9410ed12d661c5802e96af2cdc3b44b558ed625044aa886d057d2d4e3fc88d696a31f3c3bc4b4f8aca2d36483892f11a92d2e15f8b4991ae2d1e47d8872968b22e45a1c95511a12d0618d877a967f2b144384b3d8dd62cee3b68b398f4a2cde49f8b3592c2257a599cb05127d2cc656c876a965f250c4a2892a8fd71fac06e4b2d88ca1942595c6190c612ca63f088590411212e49e884a964f0ccc441c7fd11052c963fe893f0ed52c8e3e28794963f2c7c42a4b218cda1dd258fc7f7128e1daa58ec6cf0f2d2c6e2cc8774963311ac2bf851d0ca12c5e46f894512c92c5618b8b138fa61dda588c813116b24f445a47e5806e1f944084b0f8be611ac2bf47e58fca216c1044ad78ed6217e56b886c8fd720cc3f5885f04112c363e28b0b87121e5a584c47f0cf21992583c2a306b60aea582c96112152c0e281802e960310f43184aff8c3218ba57ec11f0bda13e428386ac95f70b4c57cc387070a00ba56fc4f915bd2bde32186410a0a1b740174af58c861904282845495e714bc5754af184321aba577c1c90cf61992576c6ff0d5d2bae138803e95d31f1c3db4ae792162b964b0884e95c71604570c09312f52b7e27d879495bb0f3c1e6803e95b71c343e187b695b3240c56bc95512812b5604b809514f52b4e4bd8ad180d226c2567c87d122324bc4884acd80b6158a565c1830c892b261e7860d0f7d2b1e1e28344958b1fdc4834ac381260b82560c43d0ac12afe0de82de957b25ec55dc09300d216042b18ab99552236a55bc5070d4d2ad623389f095671a843d7879695631824303803e955f1fcc43682bc955b1fcc46885629557018c2b14aa98ffa233a553c6450c7e1a1c0d54a8d800e06445464aa58bbe00ba551c38315092a8635486af048a13ec0174a9f8e322a7638b803e9537204454cc027100b1f944024a978fc2018c54ac7df000d2a4e26f86ac952301ac547c007151b009c3ef894d10052a2e49f8a8992c221da543c80f129a231a542c6d70daa00ba541c37306892a061db87a494ff1acc53ec3650f0929ee0e081c314f3001c01b87e3129e204253bc811006d29d63c18a738fea255a538c7610ece24c44b0893e94df108c3534a6d898e131427e854494d70bdc4f24a6994be277a533c55314cb15540074a6383921992530c19905a1297e17b876894bb296c52e82fb05ee069c4c64a5d85d20b3452dc2f105ee269a52cc10f005d) (q (ReplayFast.packedGroup 6 0x258443b88db0ccf0b940d98c7b0ccd1f7e30c861f0c42001c0ca87df129a20fa702c75f0556064c3174e03805a0e72700c019019537fe26e86ac9bfb12143344dfb8d921e5a6fccbb1082137de26e86a69beb14c4291875a9be71d54292875c9be312443954def83662db26f6c4dd0e261a9a6f5c4dd0a6537a61778ac292a7254c3b44de7877a1e926f2c0190199378e0d9845d0cc93786227864290df25144374ddf834a19026eec6d10d4e13dc31f495392a625026edc113068937660a3834497631e5c5d887989baf1b2c366802e9bab2a143cb4dd384220d0a407c80f006d374626a86a69b9f08b415d4dcd86da1e1a6e5c25d04b60b7a6e4c1090579202e01388f71015371e2fa857e9b8b05042074dc38542024c17782e3196616126e0cb8111b936fe1bc87970f3236f6204840b047e141c6ddc119005d36e630c8a0498db11fc63647e38fc6001a6dbc285100b009c4028866915f24f44574db5849e093416f4db3842e0d0a456c94f115936c61bc87969b5f1a442cf877c9b5b1c443dc4dab8032030a6d4c5110e65369e00c859f0195369604989769b472c5c64f4da1980a1e124a9c95512a61e126cfc13d014936762cf877a9b371c443df4d998dd2197a531ca6314cd365e0e086210ca5224e37686ef006e224c1e04a87950e00da6cac2190685364e1a68d9183060aea6c7c1a717d136360bd81ae9b17183454f4b3396661d926c4c6870eed33a63598d80921733a44854d878d22332a6c2c6910ef5360e0a5803e9b031cb43c28b81125135fe227863e97c30d2c1a1811115411b7636e8be0888318bc31a861b0881243e4a2890f0ca535f615483b7066935ee56f802e87ab11f433243d387aa00e41e94d79877e35de2ff87a699d733ac5404d319a62243a6bac997146628e44e48283074e0f826b9c4870a4214bc3ab4d718bca178c01741f583ee07d42644d6f8a1a15fa6b6c02b005a0e4a6b5c767166619526b4c2d1059a046c0424d678a02150a62dc61918b535961798d63855235861d082de9abf1a34647493392661d826adc19b0c812d165a2849a9aab356c3e387010f722b746aa4d5d8e1e0f343dc4d5b8c162b6a6acc26d039d355e2c98baa9aab1f1c3db87b90c1618346a98d550eea164c1e882630eaa1d6c36f85429aab1f1c3dc87b70c1618346a9868b1aaa0f4413186c90eb135563a3854309fe1e526a9c3c9007d354601f8add1a9f18343dd4d4d831e353466a4b6f88ce1d845b78650901f25344074d4d967e0aea483c651120e18b2658c761196215fa48ec94d1239352e15182ba969b15845a686309a9334842bf4d478f821eda6a2c7c70ee9350e358878298c30a0c399495b80d231844ad48d3928a234c2b04d3f8d6634fa6a0c94511a534fe21e856114eb29d44694d3d8e561fcc4944d3b8e221eda482c945120934be69789669a731f243bc4d378fa62ef269ac7d317691ff635987fd179922ee4a288ba9a67255c43d82e09103228c4404943875a250a698c94512ca1e92697c9110ca134b630c86b318cd34ae37486a89a531acc3f949438f4a250c4b24d278f861c1c3db4d2588ce348e2bf86511a4324444704b25964a242a682c6b31a09347e0e486609a3b2d745ca4d1b8cda198268ccc271729250e4a2894314bd237e4a288df0afd32d61868cb49a2f1fe42bf492d925e24b268ac765182b30542b04d138d022f525a3c1a70ce2190a46bc8d7168e0af2688c3a70f492f2e2338bca9a1f1bac2338d0d97ee1e8a685c09305ea327c1d68cb305c1156e004800d0ab53426338863e85bb0b7432b4d0785c22b5416f4813902600da682cc6b0ec9340e23385829a032e0c3b24cff8cd618fa67ec6d9191533ee184876899f30edc15487a719820b8267bcbdb057533d6358864099e70d6c3c34c27984e254a3fec90b0ffa25443c147f38fe6254c3c14ae58ec2078c572893099e31bac3d14cef8ece1acc6354b5d96ba254a676c61918fd33ae395895f92be33a64b0892699cf01fc0664ce5980a1e1a671c783180a1e8a670cc6b0ecd337e3758c210f45337615082ba99b7029c1934cd9873e1ee266bc32900fe0caa66ac18f15fd2fee5fd887699a7165c6064cd183b21cb2667cb05119d2c462368b11006d333623f86790b26131a665c5930ef5332603482be998f06f43294b6f96de24ca662c3ad17f2330e16f8cc192ca21ee4a2887a997f259465ec945121d32ee0c782bb167e2c0265cc2f10ed132de1878768996b1da449f87fd12be2fe2659c8e311f621fa658c8dd12aa24ca657c467087a32b62bf8ab90ac1328e65182fd0ed132ae1a6878697e72fcc2b14ca9831e2caa653c28303c932965f8893e9947326c49f4ca196c2158a64fc0930b011fe63fc88e2993b233c64dc0930ffa236c2c04c95992a0af264cc2830e59325e1a682ba992b2fc44354c938ab203ba648c6e90f6d323e18d8776985330a43174c8d95b218ba645c7c30f2d32263e1879491430f8c3fdc7fb114129ce5398904990f0b7c0ec83e0990b10ec3164c83812632061d082e098ff06f432a4c7d8ce61f343bb47e3929e1f8a54dca9b006d31ee22e858298f3024c2c14c77845608941f44c7585420b82032c065057931ce034856498e30c0c151834f057531be0c186b115fd31b633e865e9007200c0134c6b94ea250a634c0690ac5) (ReplayFast.packedGroup 6 0x18cc40b8a371472392c7518a350eca24fc59a87a30dd21b3c3538eb78f2a1e5c56f8eac9d4728e45098e4b1d463aba75ac565057e3ace2168eb18306190a757c6cf0f2a1e5c31f85031d5b047c2f44eab839e3aa6006817b15e93a9e58b87a29d471a14336867f146628c474ecd0f13e1205e3198e4b102e3a7450e8a571d4638744b28bf5193e1dd42ce89849d4b1fec4b54ea38cfe19b43428a4f14923a8668789fa9d3b28e474e89b09d3f33047244e9d9c960cb44cb8e5313be0e9c1a782ff0f4e25944b5886f0ff6352c6ba81831d371b6474cc67f0c813a5e14182ff07c13a56191877c9d270bb455f4e83876e0b8273fc9630f4539e629784869ca319b432f48178c6628dc4d886251c960a8c7288a551346287c1838769128224fc43688e717e215fc2c0841b1cfe0d3c63882bd0306061402187ed102e1b3c233864508a227f2728ce4b1cf2267c7288e829cf3392c73c89650fea3a467468a349cf31e9c1d38e5c990f14842a146339c96183c19686331cf229044cc89b314860a8c748896512d621bc43d87fb1ca627841d382ff069e321c6a54e918f4e0e9c72989e09cf3183c1968e790c653a3e1dd83b915353a3618387689cf3392c73c4e8b8ce61dda744c9651d0f0aa44314e8581b22a3a741c7a7074e394c4c64e818b3a39c273fce5313d539f602485b49cf719e43ba4e79947228dc4cb89b1173639764ef8e539cda17942f18a01950a2d643cb46339ca60e7c50086331391396615088e69caf186438889cc8c67280c5178e7913620a8c1cf8a37132e39746a3818f10f2396441a8901119e21ac3198561086e395a73cc997146a26c418382a30ed225044738e590f6d39de1a78e75850623da739c443000e22c2732c88105bd398e15488e69caf0bb416f81b51cc918ce2e287950f321ac41a686330abe0b02500ce4b1392280451c87a712ca1fd472b4e618546239a72bc997146a395c7074a019c9639845078a05132228044ff89ab141a1e9c0c78b9b054625944b189d9120a2fd443188e30c32186c30e8e6d0b8a16c42d780d90fce230c731857e9cc3392c7304e7186461de2730ca2f13623984737c7a7147139864b18e5d946e265c0c78e609ca7394c3dd8e5d1391399e3f388309cbb26c41518e4b1cce283c502899113fe28345cd818f13b2280472e890311c6239c30c861b0c3a39b42e285b10b5e035c06c87e30fce230c731857f114e25a43d387a30772145c53b4e638a26398c267843b09ce18d2736c7950f320e345424e679cce28ba735c8231025399e73389969cd3239c4b14e67831e392c51c8a371cba39861518903168621b447386190c3618745188e6505d21ddc33c89f1087a3982732c2a3057e352c0358063069a0d5c3f38799100e171472d4e638a2611bc00388b69cc318d472fc5610d6217143ca4e5d92c6387272dc43f0ac1394e3dd8e529cb318643888a309ca728d44e48a391c96394a5cdc3a7173624c272bc3071361395672a830d0606262272ac98d060e269a729ce1d1ca325943fa8e4f8ed2393617d82f1131124c61a789309c9728e451085f51425392615482de9c8f182c722c60d007d390e291852d098d39061d08e3f86aa0f8271ec21917c138ee0408387059d38e670e8a1e8b0b024c2c24e3785fa0bec4b64e358622004c0f34e3382820582718c4530c8938be135826f030138b60e686689c5708646eb86a89c53375c3534e27807a14a4712c6af11fa086a711c6750cbd3886296848c9c3f38745fc89be9c3b0edc3d34ced9486268c6768a4a9c3714c438f86138072185a307c6130076183a70cc73d0e8a1a9a70bc2f305ea25b270ac267007d25e604989789c27384c4e4493b8bb224ea709c78506b626c2708c29d047e381611986a89273002449c4ba999e61e0c35989b292c30d6c359893d12ab2f443c2494f8c32239a4a6c6a711fa1b9a4a2c6a90c8a23ee0be88fa927b063c583493b8b6e177447e802e927301e449bc2d1059e09040d649358b3224ce33c877a92630a8c17f818f057524be1d082f307c124862cc88ff8d0a1dea47ec6a704721aba47dc235035523de15483a105e606f416f88ef97520f82476c18d15fd225e1508e04804f225c0134007912e001a400c897100100de47b80368fdb23dc3f64809924220223f7c9210fdd1fa649087e88fcf24f43f34843927a210a411c93d1045207e49e881e91d3253c47748c1929e230242dc94f10b521064a7884090b3253442c4847929a211a431c94510c5239e4aa8932902b255440a48e392aa23a2442c955110920d64b08834914725844734139914604e2026c8a30099222645188889057228c415480d91f62032454c8fb11d9229e47d88e2883f24bc20f4231925e08c23b0c93b0ec1229649c876090c724d43b0483592621d8240dc9370ec1188e47f8622902f23f4311441f914e107a40ac8a5083d2036454841e8463218c1184139906a04e2026c81b009900de40b80369013205401b4027901a009a403c807004d1fbe4048026800f1fbc00347ed8fda001a3f4c7e9000d1f9e3f3800690ef0bf443b48938dd6224a483c619120d383e3b48a34987b1f4461e4d6b8c3235aa6d7c3251b5d0f5633783d49c1b1a1c5c64da7864a369a705c685199538263e78db09c0f0c5c5f44d8f8626363a46dc6870ef521de0498769127e))) (q (ReplayFast.packedGroup 6 0xbb43194811970233ca319c99710220a8c319835b14420edc799886b10ea220c59a895d066a1e9c2d68cf29e670edc7a88f3314060d6c6a58ebb127a060c0c28a2f1ea6254459a87a50f4e3b547658e4a9ea72884151835b065a384c67986b109e6173c40385491c961e9c4b2896310c6221419a864101b219b43f3861f14613cce51082a306b61724679895712a221bc59a82bd127a1e9c0348a2f1e66392a7a8ca21146a2d741ad82a319e61da44a0893f110a2cd419a85ad0f4d237e23388de9e9f28d456b8a3516ba0d6c75d8a351dc228841dc83bb065a384c67984f30b9e2a644058a77123217e436086f117653d3660287a69e97281c3758a089e93133c01388c49023204451c4e77825a012406e4b2784aa0822408ce770b5218cc4cb83b705da0a8c1ad8f43146a23c44ab895110de220c59a82bd066a1e943d38ba501f6011467a8131102123c6151835b19e61e142798b270baa03fc0848335057a21bc44345d58baa1fbc4784f4396ba0d6c1518cf30f0a3d0c7a3c1091e8b2b5c15e4f4389e617544798ecf004d3d06177896c964f0a8c5934f3f82da087c1044f3d80861602323c4510c8d3cee6a58ebb1e7306145474f2d8092160277bc2a31d760af43f7804510660372767cad71d9d39de51c82a30c660d6c1db89971e5e3cb40188e7705fe0c144ef897b1ce2284c2ff8ef70f4d39de151835b1e721e9c4b2896310de2fd444282bd127a0cd40348a2f025a25ec2c08e7714253ce6151835b026217fc19a8a13110e21bc15e893d00d228bc799ce7712f53cb679789970b523ccc17682a306b633d479687a499eb0a8c1ad86f30dee095c5198a31066619cc443888910de25746a5893d0f0a060c67a8a2e9e67265c2d48f329def25944b18863170222146798785066617442e9817904463bda799c2ed1e653cde151895712a221bc4318883066a0ccc0bc82090042062c06e8f3580c60b02799c2a306b63cc45d28f2d92ca258c4378b81110a3bbc75d8cf3066a1744796882d10053cc6151835b1012203c4198f3119e61e142e885d310062c9e75d8223164e21aa798c2a312ae254443788831e5a0cd2797c99705460d6c51a83071c1e250449f8b81110a2cd43c283330f4a1ac4695c2071a553cb61518eef057a018c06e4f2b9222206a794c61919752e7e2fe8b9e9e4f146c2bf4f258bfa2fdc5ee4f23860e0a8c1ad8941170221b44428cf30f0a3b3c6a58eef057a13cc0c28063100620b442c80dd04120ce2219c80f086629da319c63313613c864db86eb13693c7e03380b29e3b1e643cb86e515493c6e33a8bc09e33010c1704433900610cc3f148a18c3a186c3f146338c6628dc4508e9b8a96280a450ca39132e0cb450089df074e0d3c17f88a11e0e24c46a58a2f03063c643d2896b0ff63a6c6ba4f199daa3c5e36786409e0f0bfc1a783a7054621ac439886d11062cd45a9889b066a0ccc3d287a707c60f8409882570a3a03e413e880f106e200c0ab80690ac613bc2b248a1932e28044ef82ff146a2d5c4cb8a391402277c51a83a705fe0d3c7708a2f065a1e943d38e0f1142252c36c87fb1ae9228628e834f0ed23c1c4a5812b11413a7e0de8e9f0f493c560bf821a9e2709045524ef98b3e3be2788c8d70ac53c3e41a89010c5d3c36128825b03bd3c1e2d48f069e17105c4734f0984ae0cea783c769128221b4777888505461e5c3ca834d0b8a0cd41998d931e0b018c650443388661582781c7f5110d39ae1708dcb1cd60262780c43d0c693bfe2c98e7a9dfb2cd470f4efb8dd6278a77cc6850ee93bde59488029deb167c73d4ef38cfe1dda778c20f0d513bbe15183591ddb01ac15e4eeb82821032774c01303c93146628893e9d83190c31f817b1d813b9e3638ee29dcb1b4c3224ee38cd61902770c18f15ae352a76fc18f0c693b665278ec71491397652786eb1491364e12b8810940339b42ef85e1140118ce4d88e5d146e265c3198a35060e2b5c76c8a211406265c76b8a2f060e364a76ec61f1db7188453c4d9385461da44a08b430ac210b43678b1d1b26191276cc997060e1714746832d12961fec76d4ed7860e0a8c0c7876712822d0c43688e71d9e0afc30d861d00d6018c3f088031da3171c72d4c4d8dfe197a319ce5d1406265c51b8633065a3b5c6268a2f1cee25ec0348ed110e621b45a9889b0ac6171476d4ed185463b4273bc5970eea1de4336867f064628c45198e7713bd31364cb8ed705460cb476c886b10e621b441a8b53113618645188edb0b8a31a44bd85970ef22ef41918c4c9db739b43cc879513be0d343648d749db3063c76b82a3057e24c403489df1ce225ea76bc2e9060a1de42cb897a9dab19b433f8ed394621bac5194ed1857a0d3458e4ecf860e3aee1518eba9d8f1bac5404b7396e624c25a5c30500d22d2c6344e718b2e39c272ec6331d8e28dc4cb8a2f13623b3c51a83070ece250443689311cb93b3e151899714720cb42c8877905d2394c4ef83a712620d3c435886d11062cd444d83330f4a35d410386e90d921aa2766ce550ecd3b2e2c887749d9306ec0db8a789d8f205c51b4ec596ae3872761c6430c7e3b0612181aa9d7f313c2a14ebd85060f8275dc3571d73062c15d48178d9e205c751cd710f2931364ef834f1ae9205e3728797048208dc32286a90d5a112c2958c4c8c67) (q (ReplayFast.packedGroup 6 0x1e123fec61d054a239a16bc6b30c321bac43387a512160b5c32889070ffa243465e84ef12062e044958aff0f0a1cb4085822b10160f744348891050a33541db836e85af1bac43387a50c32249c4958cbd178e0b5c43149278dd6219c3d18519124e1e9448581370c321acc395880f118e24a43168ac512b21e0c275853892531464274853890cf1bac30c86b312ca258c4b38905197a2e044968aff0c5a2f1c66887830f0a1cb4115816b09de09340858a991016219c422828514fa064a493c6eb0c321acc49387a312ca259c482892d1be218b2493cfcd0dd61864359892b1252249c4828b81166a2bfc31687830f0a1e94115843b0216242c7e7ca991f7d3f3637586190d661cac3968537092218b44808ac5166a25643d287830f0a242c7df810b044e2a62485c6eb0d6609641278bc712161cb27e5ca89106a0b8416f861f011a023c53d4fc986b617247884fc7862a2fa27e2c60b0e361efa7e1c7c91ce13f060a180a09f7f14647dec13714ed3eee170825905c53ee622f85829f6f017415382bc9f6b00642624fb38bf22f72770c3071dc13ec637f866099ff114c67f4faf852e1d6267dcf3f0665217e0348cfb10be0af2686c6f108c63432237c46f0b053eb60b881948ff31fe42c04b5f96be25427d5c0630fcd3ea6359872a9f4f13cc7bfc80b1efd3e962e685cf1d1d3e8e4a888a30b5d3e865a988a498bb09ec1f0481986023172300c8190c013e7e2138527090d2d265a485649f3b2b1440d4f9b87723e6637987a497231b8c5c84127824e05627cbc43909313e5645088e69f271ffc00b4f918a723e3e01388cc952f2a5c4014f8d887e1ad476f4f85800e188a7bac34f1d791f963f289b09ebb19cc3bd4f538d721e0a79bc35f0f0d3cd61ae8f318d761e12668cbc70d66334457f4f07885a158277bc22d0f093bbe1ae87849daf1ad43994cf5876e2cf25cdc1bd1c9123c631081b70ca522b64568a99031a11023f2c185147118ce22f857e865f093c0f24185854618cc19789970fca28dc1ad8f350fa6277c1d382ff030a280c47887a7174a1e9467a8f311736255c4a8895d10de220c3fd8eef066a0f8c0988ebb9dae055a5cdc2ff06b61e143588f0712622c1c51781831d3123c617f835b054625944b1896b10de2e0444287fb1dde33cc19a83e30b9217440928ef6830b3db42ae82ff074e1e9c5cd896512c628bc4378b81160e3aec4788183030a16a47a94f358c660cbc3f28a3706b6265c15187d914660edc7ae8a031f1a1e9c5d287a50de63cc44bd83231eea255c4a8886f11060cd40988a771e6e16a472588630b2e3cd45178ed50ef53dd6374835b0f0a1ac43598a2f0d523b547ba4f3186b60a8c1828f8510d621d4441895d066a33cc09885c91e613e36501835b054625944b1886f170222146798785066a0ccc7ad85c90ba2174c35886b3040e28843f7880b145e20cc4308a930d5a13647c381830582018c06e8863006205e60bc82089ebb3db47ae4f8b90de0af27aec55d06b60a8c3d3896512c621bc5c0888519e61e147ad833506661ac435c86b301fe1754403880b004e28bc40180d9103e2184462886302f208243f080350c3e28c4336864103062c1c1828f5c9e6b063c79a88a09aeb167c47f47e5932e0a8c19687cf0f9a277c1d3834f05fe35d444e889b113221bc4428b351d76352c19a83330f4e2e943d281850262095c3f24f89970221e279bc2a312a2220c1998257006e202443088331e6d3e1e32086450d0a11525e8cbd119e53e161828c5c9f072f4415e4d2f8dea11946978bdc9f0309fc35d872c9eff24643604f7d8b223dee336877a9ea30324065811502c53d3e19189338b3e24ca7a1c3a71d2f0d3c74b4f2f874e1e9a791c5210a890cbe1978a349d231b1c31f432f865e265c1838f430b523a445018e0f1e5e0eec1dc8f229e873d3c7a84e918aba0c1c2d48f42865f0cbc4b287f51d22265a7bcc6451eef23ec3564f7591f619027b9c12705c13dc633586d90c813dbe1db8ac2865f0cbc70e8f6d8a9615247254f6b840e0cca7aec2a310da238c160806f0006036426785b49e13238c2da4ed7901220f2041c10f00a2020a767c88511353a360de8767151639226c9ca850f350d661518358865f28dc51a8e1d1406265c15186331b2628842fc85fb1dae28bc7ae8ecf1d1a0cbc4a085c70b5a221454c8f5914ee3c243d24f698cde2f02197c997060e3a344a08b4310da238c2b0842d0d9e19140c188fb1a961ab435484cb0dd216cc19787a49b27265c1838a03054616a47ae8ecf1d1a3da44a085c5120621b444283b70f4a2e946c9834d1ece28bc0c782bf00c6157c47386350c3a186c2798a8e9b270a8c15e83350666018c0988d929ed316a44cb830714060a8c7ae8ecf1d1a3c144a0893f15123da44ef87d114660edc3d28ba50de63dac09a82e09ed722145a1843314ee20bc06e833b02f2239a7b4ce8d128222144368b43060e3c147678f5d05460e9c1a78c710f4a2e941998335030a095c09884329ecf1b3c3cd435986b237227b2c4f315313d8e367864480cb0a8c1ac80649ec30ccc7afc2070d513d76183876910be3bba767c3071d9d18ce31989b09eb70d743c2822306653d661dd83b914ed3d5e1db82a905f22b0a7aac6bf11d93a0e1548e8296db06f45b64f3389ea150a319ca39132e) (ReplayFast.packedGroup 6 0x6841695169875e1bdc3d24bef80260c2c5f7513d92ca258c6a08b81227a158260cc42d18312f3e5e7908ea2cf0d543c251658aaa0214169516386ce0f828b0c50f0a3a1caa8afc3ad1585457614183e8a2b710f48aa515984520f828abc6b10e4a1e6c1a683e0a2ab1d9456c8630a2a703b41a45151903e01b28a6c6b32299453e2e48782a29b18b48a5cac512b21e0a8a4c8e710f22b0a8a3ce69217145162e28ca0a28711746265141885a18fa89fc1b30cc944f62168c190f0544ee06580cd009e029289cc4c71fc2132289bc2990ea9442e338910aa26b0dfc1a14ecf80160212497c3a1055224bc7678332a2670864356512b85a20b3408d912aa2630b34897c37b06fa00ba896c2d1059a1904321811b0a0a44ae122802e924b1fc44925129842e1c643545127842e0d0c13886a89f33093c7cc51258cf62d02891c7830f0e1ae41af880292d30c6c18e801a915322a44b451218a0e047c017511f87021e5a88ec7990f2a0e0c5e9511b950a0e443cc511983961982642c6bd19090a5e3e982970816056c01742978fa60a5c204511788f2199288ac7c522271c741e487b8a2231f245c7510f8fa20a643ae510d8f4a2e94857825114ed35864f48d6113a5442e33b86e6a21318a46684c17876e2a0416f86e9182d441e03c808101e141461509050a20b0a8417582de9fd713247f584c4810f014c0435103a1fe0b7c17081bd012625fa880c989136a26dc4d38e75134943fe50b8b9b138943f625a8c48a1f710f454a50f985a2014c6b450f785022a6a87ac50508ad43ce2fa87a2a1e313dc27050ef847a0a7a876cc210f4d43ae6108a80a1d308d410d50e7887a3452872c11902c1438e08980f0a1c30bc41508b669f7b143c7de50df859e0b4c18d81aca1bb05cc0e250d986ca1e32448c43f086e2242406c6ff0cc5134658c846909a2203286ac61921aa434c86b90d8a1b7160c28c8580a1a72bfc47690d2a1b33b2453b81df04522a6286bc1bb1e1a194a86ac18d21a7061c54750d180d22d22867c68d0ef92f465e88b06a19b1c5481550cb8f861ee25a4c43d169e2d22864c36103220b0a09cc0d7074a04e285ec0132179431e2fd87a6a18b1c043dc50c384de1ee2860c5c91a292d260c78b490ebe2c0285fc5f50b0142f6230849aa1770ec454d50b98bea1e9a85bc7c90eed42d63e78776a16714c435350b18e2e181c3df50af825204ac3d350ad8f7e1cf43dd50ab85060d946c050a987c21e14853cb811135429615388e6a143096485050a382ea05ac15d50a1849a0f8284fc2ad11cd4276286853aa137010c5475099885e2a3a84bc43d0ac9199e43d8bf50ccd42561bf82d2a12717243c350918f9a2ef2847c5c90ac53ae61b08eb8a11b0d8415d908b844a0f82844c7010fb9421e4218194a10b1464328508391362e0462f4e65837a3992840c27107ad41fe10b83cd069541f61b283ad05420bac4b2896b10de21ec3fd82bb05be41ee0ec90769e9b17242fa8f4d18bd41e62fa8cc4a0ef0d941f0507585420bac1d5809705c13ce60c58f389ddb0d8c77644638bfa118c2bf50738cf61dea838c4370fcd41be3d38ba50c0141b61d68b3ca0d7309c62f48d780d2235c6344c9d98d217d464e4dc3837a119c6e150698fa61a2c3be5067839e19a2832cbb90a71418e28b85b4a0c30efc17081350f4d417e35e8edf20bb13bc3c1505b808a036a798c36b1e6141661df808f05c110ee21d84eb0931415e3b48ca5994a160a447c3710fde223a82ac87f114e327a829c46720a31864658504f8ba21e0a826c1b50411412e44082e2a0931ac43c6436f8fde223c1b75047906a24fa5cbc1bd05f62e5c3b3504586e60d0a821c265053941061cf85f10f7d217e184885ea07f1bc42fe87aaa07b0f9c08183e0a07713a42758560a07340dc1f181050202158a81bc10b020e158a81ac27b1b961cb2686c5fd1a1940ce1ad8952a06334043c2502f83220d8415d502d877a372c3d2502b842e1aa2814c3ad05bd409e5c086270f05409637f8f1a8c4f2d0c47386270ac1408e0c78c8d991a1d9a810c14d028e0d1a80fc61b0c3a1f8280ec201040a098414f4b49831e10f45a482bea037165c80cc3250ef1405e14181dea02b0a0c809c1bd03bd40463758d80a01f186c30e8a8e92ab255415e500d92ae1e12805c283125d402623388a5114e31e2803c0cf1af932560348c95193d401606680c9027a058a801c6c90d4d3c8e2628f23099140064738fff91ba327a7fec43d031e2d327fdc679090d3fe61e387c90f753fde21f8437151d3fd641a89509fe71afc1b3878c9fe31b4c368802e9fdf06f430f82e3012a1f9a7f6c31d1a4301fc167482b8b06348432a43df837a024c233801318f223844728b93105622040f280b107be0b927f5c4290a4212327f4c46908d629e27f3c38f072200ba581c7970f2a0e3c1c88b029fcb1e5c3ca8641023e304a7f1c7970f321b5c6b84fe1884212327efc8e710f12abe55788789fbb27ac1d089d49fb70d1411b834a9fb327ac4d18fd786aa39d27eac72b165e1d9a7e9c1a70c8134ce1d682a11a6629f2456c539115a23227e8c36902aa0fa27e6c7850f060da41b384eb1f213e76482886f1be318bc668c75f05752a3621e89299f3a18b2493c1a712171b4c36882cd05a2046c017489183122a32433c36b0d7e)))) (q (q (ReplayFast.packedGroup 6 0x1a5a96ec3e117760aea96dc7d31aad4b661c08dd2a5af0bf417b8972a59b315c96690a38f2e1e542f18fe6a1370d9417582a10f4a25944b1896b10de21ec5c087fb05be0b8462f8a7d211a0af4851810909e6426a85ac67921694b560cd8642a5a71b443368e510cc203440bf86aea5a3066416652cf8f321e54966c6df1fcd39e63308e790cc94b2e50e92c98f9e394a8c3c1a10c893e964a0893f17022cd47cd91871f4a1bc42fc87a29f4b0eec79a8fa5101e448a8c3c93f166a3e6c4a08b811e6a1e9c5d285fb101e29dc8c3912282e70e840b952c7842a00fa962c7c51ca54b0e1818ad795ae31c2960c19d071e0b4a95fc71d0f7138c695f838f072238c295fc2d3257615c45c8879aa57b0d240a280f0a577020416952b986ee0dd401752b78f360d3466e52b58cde30ba959c64508a615bc3cd92b187060e040174e31805e2e4471852af95e21aa4551824509f61b9a954c7c32552315c1c08d70a55b152450952ab8432003a954c7c32239335e1668cd705a54a9e2338cb0a54b1e945d28c58a2b308bc8ac508b8456422a951c2f3055606d481452a181e200bc0a28381041a0d0a94fc2e905a2393294ec7030e0a00fa94dc22f06dd438e1a48343028a438a94cc19115fe08bc15d52978cea1c2494ac47d0cc5177636486aa8bb317742ec802ea52715342a7929185a20664007528f822e3482946c2a3060629c2945c11101e14a261808fb6a50f182401f5285834e3f4c321850522554a0e52883ad13c94a065828a8918fe1d7c171527f837a28c20b9c2f702e61d9a93ec555014149ee5ab90b8a4f3091412182d4a4ef429c8b3527580f60c54167527394be0e840b95271950a1aa2937c38307020cfc0178aa509b2170a6ecc3cd068609ac3df4bb7829a37621eec2ed037a18640c78631120224245828a8910ae21d48cd865505be0b8c86b81df05760afc28d8133044e0f74083880f176d49b6332865f24d709bc0e752698016002422d802d035d499e35686a704d6086a932c3a105ee341a931c269043549862ef85e124bf3f9c6ea511ba2361e5292ec7cf1401496e1178a98a4b31b646bf8fe4a4af090c01750cf86421f4c86740d18a4e109c27040618cf61982026ca990fc60184068804ca4ab1c743df52538c32319a928c66b0cc1493e21e8498a49b19bc330524b81ca0d22900c68f2401211e423883e96530d9c14083e082e7252c3fd893f151225044428b8106aa0aa45ca91671e6a392419a833309e603fc40190a102e62ca282dc5b30b5e04c482d52498e1a1eda923c3cb1aa549161928de4a487147c799524192c62a0291fc3b705520b9a91ec783180a2fe291dc2330535012e02580daa4731ac462d4b4580262d1291bcd11180a459a91ac1c9040148ce1208342a463459c917cc051e5d48b65c091668a2f2cd445187a70f4616bc12e851718b148ae7fd8660a453137c243490788ce241a913c2a9134932061758c80a44b3fd43c152239396063c4c55221934e26941aa9100a43f05241e8521d805217ba90dc9cf0d66272a90cc6190c59485e50185c91441485613a81fca427147c27a8544a423058c0b2811500320322907ccb10ec211ac23488811a0d483610386ae9eeb24c45dd8f74a417182c38b87b6a4131c643dc4aaf955e2b0a903c48d240b131426384fd08b5480e00c8204a403006410151ff84de00fa60bc2a9182d45960eb91fc830b0acc0c2515f8a92459264ac2f522bd17ae1508c948bcf179c01585eaa3fb1e7c3f243df85e60f7a7e4c2a31f9106163cf81849a670bac6995023860e408a64ac2ef19293ae617f8eb899ff1b6c67f4e278a62389a111c7110cd105e611181789e2b099c78a50e982fa43a27e0c0551f8147ee17f8960985f30bc01f4bdb97b633728fcc3790f3147de1db8e48a3eb00240d08d68a3e70d9466ec2eb19b947c624381cf0cc947be3748c10a3db10942a48454a3d7017415f51e99816168a8f3c42b09c12e2e0098b8b1991479633f8b1492ab0d6c4aa51e380d20bbc15e51e186aa402a8efc2ef1991477603f91db86320b428ecc35b0f09475e0d391d586260b328e9c3ad220947460bd81cea39f412c48a4e958fa63a52740c7c91d012cfe176818f1dbe2cfc6a551cd82fa06b28e5c04300dd32e61ad878512ae1fd465c51c984321aa28e3c34d2061471603f82d2a3872d0c2b051c18632166c03f8de4a37f0f8c1f4824f050d46f638087cb23770f1c3dc51b9885212328d9c009236546de3e28bdea36b1acc3c151b382f635a28d8c2a105c546be4358a891c9146b61b38784a35718740b5862e924b249437e4c2d8e0e30b28d4c6f70f4a09648cd4d019a021e1a8d3c9410c32240c31651a58af2153422b4de9854237a28d1cce50f49468633c865ea33f16747ae519d844e0a1a8cdc6190ca546660bd81aca32f0c343b351958d6e200a8c9c3ad0c3206f46988652921f06f44874d8d840a363410151918d921e528c7c6b11595463608283e2a317237c4b251898bea31928c3c5cf0b9a2a628c2c7a7026616023f9c7f311b9460e1b491818ba61e1a8bfc5d1087215828bec2f705c943de13d90f6a2f71aec140872ca2f318fc32281f70d3545de3368776a2eb409c22151738a721cca8b8c6f31bcd45be3f888f90c0545b61b386bb12a53c9e28e8f26973f2fc459a8b9ea2d7) (q (ReplayFast.packedGroup 6 0x1d6412f923aa80f3bc400752278542489aa02c3b713a5367e06689391b3e0322a01c9d314a628744c282a9076e1d9471b8a8b1585500615483b71afa2a048308f5b174a0d7c6e58a9aa7ff274c1d389e8a7fb176c61f429185221d62746c9d314a626844f482fb07423a32781c7651e060ce29fdc3a113c14fe618b82cea7ef0bc44d953f584221ab29c1c9bd05424e0a9f9ca1d137637a44c24deb8c0e1c5c6f553f186924fbe076800ea7871c0435453bfa70a084435486ad09ba1c7a9abd133001d30569ab8c150b7244cc9714c158aae30549df938526ae152c2dc8c490d4e19bc34093c30e3d30569df863b26ae140c2ab8c150a963e1a910d22113754fb68538786a7bb16dc3da86a6a79f274467989b8a1fb2e544ec4c158aae152c9df93850c764d5c28185c5189243f425c866f0d121a049f685b90d4e1c5c923839f085a0ca41e8921f027e032c9e78b9b113a30544e189911412276474b89aa982b4f3c5cd889d1466305472789d127ba267a9f6c5b927ce1a9c35685ef005e1ec411b8b1ca7d70bec5b653e99a2a28329f3c11d023e0b4a9e1c03b27854f9657c9336a7c709c43db53e18fca4f7e68a89c2a7bb279c74b89b8a7b7060400753d99386283c0c289aa986f1f1461b4b6196c215829dfd3570a964efa6ffc20f1bfe00fa9ebc7e513914f561a793c6a7a74e141e853d186b60d544d353cf9caa385c4f34e8d93a629245298e8d13414f364e58b9513c12e6e43d87f50ece27444cf8b9b148d4f2e9c283d8a7932be416753c793a627a45248a4f1cea26829e2c76512822e043c38a36a78700f41ec53c18f9e39c29dfc557187d4ef6223800ea7771bac60e53b9a25e0b4a9dbc68b0cf21c7a9dac14d007d4d5e9ab92e2a7634eac9d88454a767155c007538f947e2954529938f148d4ec60169266a75f29549d6d39d0ecd4eae27b842308a94ea64e88a55030a26e287fd0ff13254e9e4e28c9f12e14e96151834f06694e8e3f289d4a74300f41e8539fa44626929cec2f113794e6e03c800ea7331084243539786320b3a259c4b309fa150a833c67b20cd4e5652d82eb13cd4e4e17b89d8a7231f443ac538f85ae29321ccc02b005a0e629c0c4a5084211629abc54b26ad4d7e14189e0a6af4d7c0069357270218ec56e938d007e03ac0a685c309b2086422a86a90cde1a0438f538d84da084c0c0537f879e00fa9bed2d70ecd4d5e9af937f094a12e425a842d270218ec3378689089e1a14340937d270a00fc0a69385007e051409f8149073e163c9ab871f0d52083c01783d314724e2c4b28d410fea4e343f28e4f13a14e3657c82cd02420ba402d876d0aca282a9c5ced30f494e263758a30a6af4e1401f813f02920e7c1e581d30302083c352802f0f6e1f743cd8fe7069a046c88080c526ae2d0c4369389141631cc4c153898542395415e8a31271201a45b68990a7132db44b6538793a2270c42f8970a70b09c413486a8a707268c52a89bd060e268c5258b6d14a94e069af839726f600fc13886a6a6ff003422c84550c7613dc9bed37926f705340a285c2a6f300fc5df826903014dde9ba87e513aa272c4e682d7139d4dd63f289d2a6bf152c9af4be785462f9a9afc4dd26bd4dce4cd89cd13c63a5c4da53718192032c08a8088a6db49fc4cb535fa6be00f401d936d07b14dbe5ac879aa6db4d7c01d800d0012181c9b680ef0056115425284b30e2e14ca9b6c6070b854dae18a8d20a6d31d9451a536785361f5c3ac536586364b421eec2a107b94d8e522846713ed4d860e98180a6bf1374899535d8f361e541bc87daa6b70b34169831901094d6627b9132a6af21e44a08765130637a450d535594fa277a9a9c383005d4d4627e8454a69f13ac2ea534d81ca046c1a44fcb9f9620d41de8edca69708bc54d5349805e4d1e26c8e28a68b1aa43658dd7268744bc92553418292050c1a5533f84da0f5a02ac14300aa029299eca490b9228921cdc02b005a0e6a99dc0cd11b6007a99cc18f05fe078a592cb2523350ed61d983b514ed4cde0d3831305a94cd614c867704054cce1c786e10f2d4cc62ed932f8d9e1e52996c7590ea6097c119868305354cae0178af9213548d60cc9234a6530c0c5ae8a7ea64f0ac441a53258cbe19a433881cea6471c445e0532183362bd260cc92d117a1cac60c8498a63f068c16a531d8ce21982742c0d31d094c6e1868ebca6330e5c26153178f864b3298ac02712361b12989cb230f320e345c850cb8e1e432a988c28d03f54a5638d9294a61f01a44df8fc913d14c369828668a617132c2d74aeb8a6205345754f1f82aa3c7a984c553001d4c1e389803ea60b1c24385803ea6071d6c3a9823f05354c064218806a5ff137c93352fd890a00fa97dc11d0109427624d909d093d4be6101820104760a7a97bc7170f7d2eb601481ac815f0c44009876d175a02ba58fc31100262c7a97ac23b05394bce2908486a5e3068416852ef8e361c7401f52ed88f6163a423c01f0b420322129c16b04a6087c4234dbb8642102420582931b753e5e81d8f96a5d70f2c3dc4ca5994a1d9284dc07b059d41de2e485b2908f071442381949ecb0eb4326861f213508a61b2889d12ae259483b83e314fa317c114910d020a3d92974c87b10c6187c68352e78d5e4b9647e8f14a5c7155c970c559001d4b7e6058c0d0b3e) (ReplayFast.packedGroup 6 0x17642bb85c50c7649cc34193db0e021f2c7d787bd0a4612ca9edce8d0eca25045c0938799560b4c7525273982a04ec56c85ef08a215dc281869b0b8a49cc9f2876512824d865c08a37288e1e1a939c7dd24e53a963c38847a7a251144d245ef8a06171431d842d0bde211c5298a0b0ac235044ab93e7279d211e2e293df0eca4fa44a08b8119e64f9c4d8438b9d4a344209dd3db1bda2b64338866b26c204ec3ca879b28020d343ed936f07120e2c1c683fb09ee114c9338b230fca00249138e15134a02242a88847270d4c6e72a90b30ece252c3fd931b2806262a98dc185134e26241d3931aa80726fc1d6931aa7b72b649b0813b0f2a1e6ca0094030d06515422993daa8071e543cd94010d36386427b9416a803113c34093db96b21f6a9d8d1d9136942ce4e78185136d38560a581430b85383ea1187a28277152c09d473fa65a1aa20adc9df1a22272209dcad902b61a0c335868126c218ec60a842d275611549d886a70d5a3864374873f0e064b1c70a813b0aa228e4271839b1c1e500451c4e15947250549eb4dff8e2a00fa0adcad926c2500c0ad86711bda3054337854b27564ec459186a7280e1ba48218dff0faa04ee20681410276170a6ffca39146a29743b3893f166a30444ef415ba6c2515ca01936115b218ec60a8689089e38543ea815b0ab24b849ed803d09ba42cc6ff86a70d5a03bc2e1829d2881056e01d80390e3e3844206815b005e3bc49704e15a6c22b643448e8d289638529edd2c727b542ce26e90b29df73bec4f25403a6c22b6460a944d28a219bc3388ded2806114ca2754038faa4eac22a8b230d4e00b4271839b0dd2410c2a88a392806383e2e185f102821e8c207896505d21fd4707540394721f54a00c0cf0276103c1748315280628d43b28941127e2e044428b3515125002a28d36128a2515e2a59454a80350044e45455a75611549d886a70d5a09ac015800901de00ec38f5451a89a4d84a288ad8a89b2b641cc944d0cde5152497c283125d514e4ea945314a151361cc944d28ab152c22a545382e627aaa26d36115b21a24a2654518d12113ca27caf927ad4f6e35491ff27b5513651a944b94721d944ef893f166a512c9c5830d074e262aa25c76d127e2cd49c589df074e2722a24c333025e0372a04c859164d4d869b09408a863285c64f897ea8132b6431d8c152162502435385bd0f7d5026a18803ea6c32b64a04854b0ab21e6c1a68c37182a182400787bf1b364d849d586ad0b86081c0678a350eca250444289c913be0e841548330a6c300e431d9360a87b187c79d515d932e28cc8ae89dea8133054a1e86092812366c2a585590f761efca24800e964f0ce45938334a89300e456c863b0fba51249b0c689089e4d84352c6a5041e170c070802ea8932b6431d842d0d364eac35685c3040e033c51b8a350eca25044429449244e26c4a0889c8a893419402d88d11405511e4d8835b139150263049408a88b0d944df54438e021ef2939c7bb24e61ee2a20c10d08190ca619480c2a87f119c63f50ff938a276c1d090fea87b3054858803f0e3250eea0792e2a873281c4ff8c6513d950c671792e2a70301a446852738e322ac270ac9d1133e291c5268fd713cd2ea651989c924e6277a591d3ab04d600fa56ccad917524ff42a585590f2a1e6c22d8459072e0d3401584b5097250c401d80390d4e2c8c3ed871f07120fec200867d0112033491387e5270e2692591d43100722ea42a583970d5a43a42ac800f02fe081c9fe845b08b212e43cd834d2702154456c8c150c12385459185c30d2a35b487780cf03f60ba418c943913a2286c4f3898305520e841988ac310f6221aa1cc9c91e070aa47815437a602064aa1ac3a113c950ce46881091a29411e8238764a6bf4d7c4cc54318a96116c016802b072e15645d493fd0d4e1ab40779266a85f00fc716800ea85b02547f4542b927e4df2a14c3a113b13e3e195893697532b6460a842d0a96156461f845b08b20e5c015802d09c612d425c86a70d5a09ac93380ef007643a410385590a963e3c34a871f146a18243dd85c30fba033c09d814317520224042831301952ea63b28941168603148329227175228344dd8c7313092ea65d49427945e509630c8a30a0cb0c4c1684f8f8dd2123c3888a39146a1d944a08947127e240c5c0892d166a50943d28a33280a1acc682872b0c6a1e14832810b04563e3a077c0ef258e14c42e1426b8d4e09ac35654259502272aa11d4210dd638744e754219c3a2732a0fd1d913712ea63b28941110a240c5d48a2f0c5a486c3c0833897531d944a08b81283e2ea468289caa83f273c67989b6a83b1acc8ec541b82e6278270acd9b1bda36b430487af04463854354541983460b3256ccad927fa152c8c883971c31505e7f393d6a1d70eb44df4ad9982a10b42a5855908b611641cb802d0cea1a3c35386ad1c32499c380873f0e0605f496386e915b228e4a0a90eb081e05746b450eb8dd20ba487589d11396262ca0689cca1d71ba48758a34a82b0e6416982cd00b60ba4a0a89d111a2270aa0aca81076e2e6c4b24ad98fca27444e5898b273e26944e6830715b1504e70e89c8a8230d6c19c404f809e003aa07d2c70d51501e10786ac81d303840749406a81b06f45924ad98ece2b64595540b841600faa03d407005d502660a90aca477))) (q (ReplayFast.packedGroup 6 0x2d9e4a2869b28de45e4322818303e643841a687d50811251659c946f0d8e2514a398a5713aa1a0c363946f137a0a8c1ad864514aa268c4de830703062d9aa39c645035251ca4a2d46f128a1b1c32281a9167251ce0d092671737137c970494596721b1c34189451736294a29dc7f1119a14ea5cdc9b913a20a8c1ad83b71a56267c1768b9a9a57221c4b283331a561e924a2cb390d8e1a0ca378944825704d40954fef86b60a8c1994fbf90262b2e3108fee865f06ec19749459c9e24fc59a8945159627324a2c94515012b2e9138e4d1c9e2504436893f1512251c488898b134a06f45b682e3077a2b2c4a2c6e912892b2e5d9865311e2195c7df861f0fc6010c56582be825704ac058453b89361274274853a82ab055454d547185f6262aa37c63701dd2ce619486d11fe22ce40729467a25e4aaa59cc3291fe21b44a338b38a8db0eb44f44b39946a039459c92b9255715642ab92ab069151a62e186a306912ce63588a5b0ece25045c08b3914ae27ac53e89bc96731ac452d94690ece24fc59a80e528da1a7c351876717c20e7c7698b38a8db170c2f8946b8f4e1e8c94186eb182951a62e2876712822e043c18a36a8cf1b1c194546580f60caaa31c87b2209515e30392489fb709049df8fdb1ecd5156341873d11f61aa29abcbe303522a92194c3290aae15649ab84dd0b824b8c10c8c0d0d524e1438f5383a26608640c084dd0d5209bc38f5377980e1e929a6c0ef0c890ca6077868306525184a2d945d007e03ac9bb8c0d26994dde1cf9382a69b19149a0c8fb28aa06aa995c31526550ca6340868301de4ddca30945b28ba00fc32280eb030623ec356946309b206ac0178c0d269a152c9a083c5027e0ca4a2b546384820d229bbc0ef26ee5186322945f83424b8a9bbd45d28b61a0c07787650c8a23ec35486e916720e7c9bb545d8e0a40aa919d2330355516e26e87030d4d0a26407886505114876016921ca8b31f9c42e5457948e282c4cf89f91372260c17682a1037a2e2aa2ac241068d514618b8936a89f08dc3cb544d876e3f72194c01f0651512e0de8990a88f0e844e94a6f8e0229ba7edd3f50b763f6aa22c2370d59510695c8346881b10343b88406a85327044c789f50bb2275aa0bc34304be10229fdd3fb139550564d5818f132103be2ab80eea8072fe44f0540185ee0bec4c653e18f8e35729c3c7c721890a4638787cb05214dde01f80eb06954d2629685310cd147ee52189a307ba26f27ecca4b134627f450f89eb07be261a60ac3ad13c503be0778c150ab2003c89985c1181b08641a544b58332476a22cc37326d5030616980c10599115e8d48a9a82c31c049a4413b8d4e09ac38f40ef885a04ec0b09387096a1dfc9fe87950f361f343e7834d01de35b422b86910cf244043f289cb13160f744e640ef8a9612d49c393fd02761e6c1c88fe709ee0e3c0b080ef08b112d62a584b48c2700f43094b238dd6464a25ccfd914ad12d69c381610276116434586910cf212d49bb40ef84d61a9c93386ad0ab24edc01d80ee896b04ec9c384590d2212e425a845b187e00b41cb91fb062e303459182cc981b0c5c13586ad0aa215648748c0d1ad147ee016802b07322c8c8fd53df998e26229eac2f319894e1e2a593869fb327545258fd914a14e1e09d86850cda19fc0b08c4928a9303618b8c0d080244ec70a80caa3f715642594161827647ec0b0866d0cf2152c22c51fb82761f042a587950f2e140c61f8aa504823e1a56cca3b1336278c49889b482c3152c0b045698742278a1cdc86b151217620b0cc1502762b6422d8459072e00ac01684b50d161a442b487c9176a1eec3dc839b0c12410c204840d064605822b4c9c90ad228cc51b8a2f132e26c48fd89de8ad300b42ac8569164706b40be86ac95b304ec60a868515b21f243dd86090c0e2c8a9bacea5146d2b664e48c15027618ec7c3867f0d0e15642b48a3115b228ca6b2d3d513d12b6651b899713be4f4473a4569805a00ac25983990f920c5c5da87b905a235a405f9043081d12ce16982cd063a021209dcad90c7604ec25985db189219bc34486810ad235945268a55148e1bac2ed8a0b13a217142168a8126c3234c4b24d658bb6171421693e10bb6140c2e2842d16061f6c6b293de8ad32b6409d84b30bb63124344866f0b8a18ec2168c370ad22744523899f1416279c2ec91c310f115a661b8aa50bb617142f793df0eca15a472a92271a2a281c4c8942916d915a61c782d300b6250449f8b43151215a450392738bb22642259c4b3146924ee3fd8e96896724ec56c84b3027619bc62485770ce2140c31d93610ce217149ba86710b8a28dc3b28941170232ac66b493b95b212cc09d866f189230546cd8711127512ce259813b0a06171456c863b24e61a043418c490aee4e1c4e88a47133e294c3f28afb13ce2e544ab93e990f61762917d22f17294e1e2e2938726c32bec9eb5273a4e628d2602cb95180a3442939c4b30276140c2e28ad90c7649cc624869b0aee4d829edc6eb1a214d863b2938712824f949b053878eca25045c09387146d49ce28185c50c7610b4228868924e54dd672a876712822e047529374a4e74fa49f093df1a3217bc6b2cafb00b61d944a0893f16862cd42b48a0f140e3b1c50445ef9a2a2762259c4b3146917660de8d648967305409d8ad90bde) (q (ReplayFast.packedGroup 6 0xfc382940ea9170bc44d85489a8d21d9449f8b350aae4b8477886e929072a044e450fda1fa270aa34c5f10652001434794830d62375c2a580e50eca25044818b8128d2521ea438a40a8d31ac43c187850b8a0d34a345487949227ec9298a0ca90b136489954838eca24fc59a855729021aa435686e90b821e941cf834aa9030864970547fa68613643565343a68600baa3dc37b052a08440d18246a7e308447788a9327e14fa61508862a79f44cc6ca84d925713b261d78ec8a6cf1bd42358650800b001451a535387860f1401f53479e5e4fa44b24c5197f2277a12ccb95139100162a58a3104b23144002531b8fca272a628cc51132d32d6286865098a332d462850bb89b215042844f37a8ee4b649a946c39fce1e6a002c329145e265c50182fb04b22ecc374800500564d1a002c3290d32123c12c86c313be18643b3893f17e22ecc37a8b350f4e42ec51b893f166a1e9c1cf894112062e044598f55000a26c498d8e8f93923a3c2e98f368d870964194869914060f6c3eb9197061a1c845d986c30dd200b436584d90a824d9c3ac825f0d554c6e57c93cf15051b0e1ed86191282240c49f8b350f4e4c6c7aa86c2a8f344bca3bc345279f0d0c072918ca6370f6c4a38911274618644a0893f166a2f743d3857d0d874c6c36189ba8afb2e044598ec884b34b0c12c8a31132e0bec3b38a030d921c842be8c51987a277a2bec6190efe1b0c4d88c51127e2cd45d2857c98a30e7c1d389c917c64b64552457d928e24449d18619127e2a242d48c5084b315f4518424f9e1a1e94127825903bd15f62be8996a35b1afc8d6457d8eca4b0c17d8a37140625044818f55128e24449d18619127e2a2459a85a912322e942be53a383761bdc8cd531b873e4ffc89783431b2a0d1410881ad14b20b4a8c6c211005d41764a587fb12822e041b4918d0f0d22ce5c089030d7a417490c40058c32250448189171eaa251c4888b81031e46043188a99100e10dc4598005214a1f9a48cc6191282240c48b893f166a251c48891a917022d0c3d081370ca2146448c8600a5870ca45174de78dee379a8b1c4d90a1109f613e9162a53313c43c1518186da460286bc235239942ee2c082d914e13b268c190ba98a30c342be49198bfe29dc0db8a988afb06f42be41b78ba640dc3c34005800a06dc2368654922f10fc35e862c8afb1954172857d026a1802361c18f060e1d9c4a089030c6210dc81184f1128e24445c990d712961fec49f8b3510da314437a86c307622462361c307101e245c361802125320a9c86a4919a2b21b0c48b8919101e202c857836307c531460c783070ece25044818631086e0c1c3b3894712221944329893f166a25045d987a50a3204dc8528ec8928b11dc007493b861a0c3c4b6432992762514a378c510d9e0ca43228b39274606940cd8aa524ce13649b74c51927629544a2946f13d61b3c194864513aa060c59c92c313792ce6a3b947892772514a378b3918a21b3c322931b148e2934375947f13a2267c49d947b0fc924ee4e88a4d13ce4f3c68883a728ee25ac49d89b8a63751bc4a286cf0c8a2ce4628931b28ff066c0d29267154a1364a3ec79526de1f6a98dd46f128a1b3c3228b3918a24c6c9eb947b871251e60d48aa51ecd4c6e9e7834d263651de12086cf03423f9c26c9266a8e32a943cd5455938634444ec542385524e94640812d009229ea9e7c7db1e39463e1748ed91c6d3c4e17e896e98a32514367832896732514a3786d906522ce432281a903422a949338f6709b23f9a59cc94528de1b6432294550f2a3c4c78e4945928a28e2588c5d30ba2200a4a2cb11148e251452686eb16722744529946f076e2a044b28963197a2e044428d9718a2463c0d386450d62459c4f38b6786262d9a8c7c9d114a629344dc93cf1e6a47645f38fef09e61ac407f82070d521ab440584dd10c21c7c124820898a32c445238945149a1bac59c89d11502259465e8d9712ce24b44b18b8110f6294c34d899f091e06f47c0923f0ca6195c30f8551143611ac04b80951fd21f8c3f082791192448c396873109e614e25b3c1a7124e1912588cb6716722514a37918f091e1a245888c510ec9242e31c890a9db301ec16a4c51927e2cd476c893f166a3144a11851d0f4224fc5448b35128222145c082a91eb651843588ff10f0603dc2a594710dd61bcc4cd8a0705f617448308a9aa8e326749f58a44a777187c3284b11939a273c4c594710dd62e5c3b3875f128e24fc4888b3515122c428c7cb6716722514a3785a90d36069c32286b1231e51dc5248a4f280a4eeaa3bc1a70c8a1d943588941127e2e0459a9167124e0c4c77d8a80a31f27044e689cf0dd61d944a3893f125a244459a8bf10e561e943d191710a6a0efc16e860096cf2ce44a28b67091e1a2485992271c9a393c4a3893f12222cd45448b11030a3c845404b11939a262c3758b97037a45c483087a30c3e0b8c32b857d0a322c4272ec86d170247648c78b0696cf251459c8b67244e1d941db893f166a1e947908e5d28eb25045c087f506b64764695c6b11a552d9e59c9227128a27044e689cf134a1bac1788767128e24fc4888b3517e21e945b382dd88ce0b746814b67939a25144e786eb134a0bc43b3893f166a1e941d689bf073e2a248309171128e24b45d985a916ce1ac4a39d1610c01) (ReplayFast.packedGroup 6 0x16fe3808dea891700142df87010f96122a2dfc0050b7e4dd49bccaa519114dd600281f91aa63b344a085bf25fe22143808559001e523430486a9215a081c1cf8e8d244e27249e88332a39b25045c093749bd716e43534d538b7e00140b080e5000a4b8ca4683cf18192e6e01581608e8f00a43809271046e322a2dfcb9b000907e62a581f8896b00b40b041f9800a12d43a281f90e02122e9e287b928ae354a0fcc005296a1c0425a874527e21d9449f8bf112822e0448186cb0d9a375c3a386b1239a1a3c2d0937f28ca521c3c2834d03f200340cc848b1bd61ee43db860926f107e69d993f114261ee43db92630be218242c0808b03f2059409085bf0d5d07e618c81f901914ece03b93b2a8cb1b343a287010f721edca2b86090b6e1abc963926283f307e416a537f81ca51e483f937ea39b0014a5a8701096a1d149f8876512822e043658dd70e8e1ac434c91cd25c6003422d8e8d0f0a0d34a32801b0b4a130471087b6a8cb01ec16981830eca25045c089031d1a2724517916715fe278a9f8c6050f6d473636586cd1bae0df49a191cd2256519416944b5800a1c0425a87cb278a523497153c5879618243de5273a5d642ee6a987b8896b0014a5a85a921764fc4939868f096a15449718009033252343048d69215a0ba41cf8a030eca25044a587fb1686240ca63805b05a60d349e28a310abe28bc90c89df22b2524aa63c565253f27c421e8a2e896b01ec25a92e2a4e7001438086a921764fc401492ff239a49cc94f8009065635a294fd4c7001d49ce9f88029000a1c0435491cd217652d42d4807b25c652343048551253e42b43b3839f127e2a249398e8d0ece25045c08a13127e2fc44a38911110a2524a6789c909a20aa47ad54cf9d1a1d9c4a08b8104b149ce50389d924e6270aa63c0771f1d524e3b28949127e2fc44a3891112824f1450984d1146d4fc6002816117371c047788b9b0d4d13465178a3109a2272285dc0050e0242ec015802926861a9c10c8b9aa17700140b09253292603bc00287010d3242ec017912f27e1524e0029493296b1f0c930537fa8ae4dfaa49c005298e1a64a5a811f2925531e34794c70009096612c89dea98f487438094b5023a047c35491cd05a552f603a800ea96b48740b052c38c321d944a0890325850936488892d0dde466c126872c800b001451c52c3a14a0ca2002d2c3000a28d2194c61906513cde54285e10d272a8c3cc432995fe2244316400594620ca40028693091e52d4a5e8f370d622a1407b89b1298e1d943758941128e240c496891115fe48643958bcd032213a42868f90a99330ac18489729e6f28c40778329000a1a4c79b94cf09b253248b154cf800a52d4a3e8f37a97a52d40028f36a99b31a44bd4f378c321d9449f8b351282177c79b54cb8bbe4ac43cb4e7f9cc239fa79bc9b127160e7c7308f371391532629e813aa98f00145194e699cd23442a62c5df0f2930a630c8c28a97b52d419480050d2a52f4a61c31307120b340cc92e287232bfc51841f18aae00ac3618391059a0b4c0f88077021e003c2e186a3030153063cd9397297f01ec54254bda96a00143ed9260a9770e7c89a5261a4c2446aa5ad4b51471527e5c087850f0608ac08584ef293e1752a5ccb810f0a460c4738367100e05bc4218192a93f2e043c287830456174c1b7949f100552d619494b5145d52de15c8630a96b00145198a3105ae28da988c1c7262123ce01388f30bad52ce1788c74a96308640c054af85ae28ca9edca4f13d24f6c4e954ad822a045c16754ab94120b5c50654a994320b5c50e54a78eb23ccc35554a58fa21e74208815f17a5134630c88e7055e0ac448189170ba6200c45f949f09a21f82993d3270fc1528e3659484a94306b40be947ea93f10dc47382b1055e1f82a4ed407001d00160028a389dd70534775549b84d20d12649cc930b85526644082e4a92f176c8c854958626068c0fd548985722342a27c93f237f2cd4a094e8f9c7a003a48ccf2f13bd001651a8329000a24645174d2f869e0c0c1f04919946218643b289410d9224643ca879b11ce1cf470c86a909b208dc361802f0706489a48cc6c9154a16e470c944f0d591be608291be800b152c002457d8a9a003a288c4670b09001651a89190652001434787210afa34bc4fa8a3b140e29244da87651282251c49f8b43170222f459a886723021e8c3d3825d22fe200c48e86f90a3614449274d2f8d1e34bc4f98765127e2fc46328551142934be3478765128224fc4f88a031686186421e915b136220d415c85648afb28dc1948a2f146215f448c8619291234bc3b28941127e2cd450187a711662e04481861918ce1afc747457d946e0ca45178a3112320014a448a030c3234bc8ad8765030625044a3893f1206244459a8c6723521e9c35f857d13be47561b991d4a913001434789f0a8f7070c8cd54698dd2314a48cc9191469494e366947a9ddf1afc7774919865228bc48c86b1000a1a3c2a587651282240c4f88a3124a6280a48cd2c30a9628dc3b2946929124bfc002868f03ae27242ac8918a8eb219c401491992822e042d48a31140652541518867123251d2a46d45b291952564818a3113e2280c0078619116610f40b48c6716021afc0c988452866202aa49c11d27ce07dc16752ff801a4bfaa48c19926b5523e21e89d8a91b))))) (q (q (q (ReplayFast.packedGroup 6 0x501c51c54af85da2582a53d0b314a1527e13681d4a93b293c3758a56a933141c373549383523b92a46c3171a7151e6a3c8a36a6ff06f49bf5479a8f2447c3f580e90d0e28cc54e89c9290f265c7eb89dea8f328dc3f5911f147203a4519946f28c2272435886eb246e242c18b89dea8cb28cc16b8a389e0710f44fe4907887a2f2c483890d0d6e1ad478147eb946e519488f80e9139228e45178619153a28cc4ef86b30fd52a763e487bb0f6e0f241e58a9ca8cb447ca03d4af145d4f2649488631a55447e88f8a309b3f01fc18e859d1b3d4dfe63c809305f252644724cbb9326276c4d682ff054632ea97fc31715f22f6621e82cf059a016c0c18bd8a33705ec007511f81d2447c2a889c90d1627c430c868d1d0f265c50984671d0d447e074867f145d3c0e5a18f030ac1404e1db89c29e073c0c2b24f2b8dc65312781c10911e53b3617689b89d0f0aa47958c7e9cb3024c17c82e29caf06941234e558d420602592ccbd0cad2a4e55285b90dae501a3f5d1670eb33a1c4ab40e981d228d2352c27b0dde33a20cfc6e5033e19122f7c9cf131632644df4331948a092e4f285d91339087e5c8879b0c8a09041c941f1861e25ba074c75901d207c434a8005186e1b3ca37864503062ce476689471726395410f89df127e2a244a0886d18e2447c4da421f939a273c4c589bf0506404a0f8c75903e251bc367937f0c8a4bfca3241f18eb20014500800506621c6438b87590aae152c2a885590eca25044a389110fd6087c125800f033207c4542935b0d860d3426c85c30d5a033c1038f0284971ba44e589cd1cae00fc4e2800f2336194409181690386427c7f4421f800a1d6419887170e32152c3f58765128215642ab8e5914b600fc007821f0f362a4c542421f82d2489c3b2894b0ff62504442886d0dd216a41a68d6d0d4a239ca3c83332586334419a821f0bde3d140c180ff008a060412581b313c22c944f14e599396395c72c89a48fd715642ab8aa50b721b5ca4e45ef85763d140b6804501f6092c4f089d9112217ba125c3e107c6092c09287ea86631d64002833114031f145004331800a1d642a585570ab21edc3df948106624834542800f033207c2906c6c31ed713643534331a9021d944a08885073e489c52d93c91ed61ac4542879101ee0cc49064f6b8f361aa41a68f6aa41b278490689e286631d944a587fb1282489c44288e706624b0e4d98619136948364ec92c3134d0cc61a783e31e8a054402d8121019e17049068330a9032a942dc88fca8f34f241d093fb2742278a9e4c9cb139a4e8630c8a708917255c2454df780764e825b6c7171bed2a4e34f80e10b851d669e486e9152629243ac94790d1226843b28947122223c449f8a89000a1c5c38c803f0246274c2a88a1d05520bec0de8b6d05c6195c1d9942c95271d64a3c86892792001438c871728de1d944a08b81007e506c32290e91526156400781a11c9a272472e89b0a027404c4c554798eb24f2451b946f000a1c5c38c80e90d36155c3b28941170200fca0d864528cb066c970541b8d623fc434f878301c217142e153c5834e4f129e4d3c9146d503e5658806a79300143b289412836503c07493c90009506e26e86af0d4e081c358941b073e1efaa0dc88517021e0c2e289c90b860aa4067833aa81f491c3df53c98fba1eda9e2cd430c894ece26e88fca6ff069477247598eb228da8b7c4dd12991d668b780e90d2a075c00285a90f761edc13887650e2e2b3c3ac8a30a4cb0aa49324759a4361d644a05375827e0524065521b947a506c4e547598c32398c5c09375139e26fc53f86191702240c4e7921b17421e143ac9218a6f34f349bac7830f0e486c359835513c945be51b80e90eca25045c089030fba0f6c2d48a31139228cc51786190d662e848ec949f2431458e189819905a93ebe18993c89de318645174ab789b22ada649c293080d2b3e1e5803e8e7f00ac2838c928e7b1c3c1e487bc896b119c10dc5d9159e31fa074c0e90436001438082918d8e155ca4086a88437001477880e90d021824303873d02c31c0436384b502c21aa4a07873f1f5e0a4410d473d9de21d1439e85bd0d4d447e2ec89889de3001485680e928de3bc400250bb826a45ba778c7010d8e4e143548deba1d219126a9caa50dc2447a3dac7b50bbb09a42ee85b72321134636484d09737375ca2d40e981d228d2558c355170222148b383330d623d7a3acc4ef0456042c1b794b90ba91d3e3a789f285b7195416d88348e9f28ec6328a1483f326644f085d9139503a6002870101d21d140fc8005278a1edc30390ba8e8f0c7c20741f9800a03a43a281f91aba1c0455887b68b7f0f3474741f98a9603a436486b103f21d944a08b81120627242458e8d0d1e521a245d3d10f0903a62a580050e02122c34780e90f960a643ac84b502c305843038542896b00ac25a44d18e8e4de2074c0050e0203a4245868f02c2181c304803f051e1d64a53854304162e6a0b0c7010f6d03a66a9848b0d1e07e400285a90f861d944a08947127e25245c0891117e227c407490ad0be2181450981611d4a272451793d10f0a1afc2688a0282c3319452440e983f2122c34780050eca25044368b431aa61f0c1ca874f01de1c042df91630aae4b8ca468ef101d204fc0b0812114b6489c02d94c7141a26ac4e193d10579) (q (ReplayFast.packedGroup 6 0x4db432b512d834244b2a73c9c9146228cc3758a81055225945fa887b10c625ec1db80930b06193c17354e581d2021ca5c8317216e28e2a71c0e9010e2c54a5c54e18a0618fa4adc95b19e5537627788f2a207440c4b64aaf80d20bbc55754b9946e272451894dd29c216a451c8a03146626c437583b70f4a258c4428b8112ca0d6c62985d30ba252e2922c59f2489538654e8086a9bb021c49e80e929ba1b1c31f887127ae537e3e990cf053212c43ae54dd8fa61eeca2b9246a9b70f7c4d0487190e25362161c0691a8221bc6398eb3058552e679894b923b15366363863f0c824eac7bb51e9864a1df27c5c3a71f15122e6b482f512dd021e51b8a31139203a48f4848b010e1f646479478810f47a4043893d01d25356363863f0c824eac0d481a124cd47a624591e9010e27249138a1313be26c451c89f114660e9c1758d0d25d208a28f4c087091624f407489c90fca21c6363863f0c824eac0d2819b24cd122e24589c88e5335143e391e88917122c49e80e917fe1ca418e928528f11ca62458bff010e03a42d18b4128f1122e4e48087127a03a45ff93d1244e284c4ef89b113e228cc17583a108ce155c57a8871030614d496e92e90e52122aa69c1a115e953169d58c1984d643a4356487185460d5457a8183160e4b74438886f1832255c3929354a8df0c943bb4087939203a4a3780871a57167c18e877a810f021c4bd8a1313be28e41aa83b70552320c43c887b170234ac8b3546fa8de272277ecefd12a151be04380e90fca3f84a1ac59f265d3f86501897b244e234e9e889df136251bc51c40e1863a35d2043c9c917fe24f407488d301c223fca1a8fe112d2021c1929478a86b313c2a285250b713f8626384c91fc214bc2dccdf70f7d038649e8bff11a6167c3b980870ab2155c8fa800e810f03a42ac85570146021c1cf94350f7e42c438c803f001e534c3208ff10d3e03842e18119029d021e9e880870aae1564a629227072a0ccc19a8207019e16e43df90b10e3200fc91394c527a20cd40678a33014603a40a7800f02ce04642e1869f0c82534e0cd94868b731ec435786a90b723fc409094c7827e0592a62c88710f6284c4ef941b990625ea72ac3251ae9234e49e80e90eee1eec3db8ef904e2280c1e8813f028a234c18d81d30ab2155c00781a11caa1902469c395064e15642ab8087001e066c32086431fe2506c216812112ae171446954b98fde202c419886110f60aa46be8863066639dc0bc81c3247d52ae1aa878512ae21ec6414f8b86aa0a8c7c54c8385520bd464150d1860a43429bfc46726fd51be1d38f8a9ad30bac1778972927b24f454e8d68a8cb28144d58a0912c226426b4ca37146251bc6b4831b28ca2724a3cd487146535a6517946f01d21deca328a03139228c451989df0d66459c4ab89051a5a2e844f881830b3e15646b4546fa8ca28bc5188a3313be489c4d886191fea29faa32cbff12794ff61548fdf0bb124f649e93c9946e28bca328a3092ab0a8c177895496273a243d14ae7a956281249ec55115ce0ba449e8a31146e28bc4e48a3913be284c30c83a7162626c491391af90c608a2589c31d16252b9e2a88ae69f170c040348c959f1608a2573ca39146228bc30c893d01d23254573877a992b284c4ef89c9162725ec15488e710f23252573c93d145e28e45188619146e280c2cf89f1087a27244ef83a706aa0aa49e4493d95ce2c4c1748321146e28bc4e48a391362265c9b6893d076e46ba589c0e916254e7e028810f01094cbe192877a9dcb2b341674e878c3210f47d04ccf862e0c849eb4b4b8a0e13fc3ae4ae781d22c524fbca2f0fd727244f886191d0d03a62a587eb01d253144fb8ae70f824cba573c0e913ee53143f587c11e3a51bc77249f78fd603a4a628d470f821eec13886e90efe16a457386910d1a1544a5c83d1028a4dcc2e28a3113ee531c51749f7943227dc5048a3d087a2f2c667856095cf534c3f580e9298a351c3e087bb04e20e7ca6a86972972489c1e8814504964dcc2e285e11baa0d3457391010b3e27245a58e17132e0a0c73a92dd031e28ea5a5c9e113b226344b9818f16952b9e3f580e9298a52e43e087bb1a8e09c41e8814515ce4dce3e08d470f2a1a7c2e14ae781d21faca6287c10ef20ba4a6994d52972351c34b855104961eec6fb9227073e1ba42ef85e10aae15146ea848d27fa0d34260910100222b9c4c5939f28f226fa573d10104962b9c5ddd37317762b62573cae729af39d44cb4b73831e4b72573c9e1131a18640de818f03c62b9c663424b933a273c5228a3d136e27945b9824aa97352e4a6254d58fd61344a6254d3a98a1fac07494d18f824982a62c7eb01d25184a624ee5954a090477254618d0e4f5ca3786cf28c153162a887eb01d25314348868d146228cc517877f0b5228e4a67c6eb298f280c483c9f1120e284a7d0cfa10ac15316a6293d69ffb26f44fe8ffd134553163f580e914624cce9998a2f1472272437586191d122a02999d2cf14652c8e5178a39132e2c8c4ef52cf8f9a4ccc55292cea8f30a0c96e511f833235a23f5ca3128f2447c07487eb298e1a1ca62911f01d21faca6386871466533c4e448ef91de4412a67c0e9153a521aa63c0e90fd61a1ca3c93d6a98b26ec54e8d64a8470e84a114d659aca274aa5cca9d01d152d69138862a80f) (ReplayFast.packedGroup 6 0x1d543588ea1143a0aa49074ea18eb23a768b389de82c3058451a4dc586421a443be45eb8bd6261a6b3cf652051234e34691e8914b4fa44b246038dd61e8ca5a8964897b229447388a712c631944eb8f2f13f905869988161146227245098603097a18646b382b30fca17c44698dc49beb295c7508a4e9b8b539c51c4d67856628bc33f87e518e71f4c19082991bea185c0a68dc4897b272425e8a1290e31b3c78b90e90d5112f630182b3097a1f9430c85a910e21dfc63989071ace1a1c9c44d679486531451e4c7385661f9451c8a2f0d0e31ca438c2b30fca280c2f8887111a7241c5198e9d147121c63af82b3146e234c4bd44bd8c06186415988711e5a12f498d487185661f943468d67120e21c45174d6785663f8451b46038c0e18249e886090c0e180c30c87c1007e28bc3678719270a1ee2301cd671406182430385f11392284c2d48603007e28dc30c875f145e1c64a37c9df28f20c941d08d75156227c44adc8dd18c9180e51b8a131466277c4bd86030ba6256a6b3c6090c0e1864a37475b8eb6359c3aa53dd8f8e1c048c886c927ba1ee2a37c03f145e455e60085dc82c305845184e7f92c63cba0b0d33102c227249e991570be228cc73f8a38a7a7182430393d18f9200fc904c3c92411455e4e482b327a2455a834c3230b3e41a29e8c3230fa6348c3f282990d1a37d430b814d29e9455e61e85f122ae280a9b1cc69130d455e509897b146e0d6c2f54e69993e261a691c6070c1200fc5d1c3c90bbb1f1c1cdc70f0f7105860b089c884370e6c49841618bba058410d49078b3e00643488e430c2e052c0a08da6843728e451986eb1cd1058699885dd140605842f886091746284c4ef85a9120e0d3c51b87c11df2432c10d915708ce348c37487b90d9e4f4a8abce75131d086e4ce93630435241e1a78a370f8228cca6b8daf145e27c448383a105d610f46328caf11ba23942e289030ff6455c3164ba3a662058450185f1146e284c3e093d112e62aee2f58ba315754f464bd834f0bd5432e1928d888bbb17744e44c018d8e4e122eed33102c217741598c01146d177699881610bb932ee4f7834f197517763e386090c0e28dc01f870f0bba432a796c7cd0cfe53a2600c7e5097b1a3425e4ab58f9a1a34a37472f8d16167c6a24161939205842f88a030e5e2ad450982a311ce28cc46e8c6513e235d41929486956b277c1518835146628bc4a88a7e91f314042a24161939217c4151816110c625944ef8f2f147123d655a8cb082c3181c3048a030f8e1c043dc872f02c20a8c41a895110d6277c01f8a2f26aa24c413186b1132e1a343aa472f85664f44151883510d652e20b0cef902c1192e14981a52405180e310861f0c32300435d82811e6a255c4ac895117ea24b4441864b0b0615fc28786030dd648da287c51d0a1e1cba301c1350c0623d447c882f0fe239dc1d193a48c97192c8bd4c01869e0a8ca7b85d129f23cb443583a7180153de1a782a318be255c4a88d4117ea220c55587e7106221745938e7701ba04c42c04f2d869e0a8ca7c87ef100621ac437883310b21f844418bf112ae2c9c73b8f2d21b653daa7cc803100e1f844218063057a0b0417f8194a9ef0d3c3c28b9509e60a8ca7b8131074b0e949d254f78c0623d447c8a990fe20e8c7ad54f582ba103a73fc6eb1cfd53ce0358562a9e31adc0c88afea663021c51a51239e6a448a950c00925412abe1508aaea4b31a0492c5275870e49d240bd331102d4fc638893f11b5a2f143db860d007e09a4357938509f62efc068866882c33fd40b048ef85d623ba950d2a101e52e2e1828b8a9e4b11ac79254178786505a957c219255d4cee6ba933aa50306f49405165856645920dfc621037d463e8c78e4c99030a846404eaf902e3aba2dfc7190b7d52561499494a8230a8ca0854ef8af64ab2a26c32d2899122e1ed848a8e7b1f2c39e539585664e52878c42321e144861229120a9d72a644018a77037e1f82a67c0970b01480e18f9202837f1bbc0df8652a8b71bb453b5425824a03729b9c619208d3fd6363945a9a570114593424b9fea3a92043c55114624dcc043925d049653bc69580e927124ccca1254c5a99e28ba9c4c6cf0c7e53143204d2b81d24e24695808729de49749b98a33139250d65188a130dd62a044b2887b286a53ac4b9543590f6506a9c4d4ef0496021c9b980e929e231cca1a93d698e728cc4e493890d9e18fc3208183085a49745018a8112ca350443789b118e625cc1a78cdca9e353bc125808724ba4dcca12d425145d39a61518e6913bd509691389c9289a4e2c4b2942510c553be1258a38a9db1b3c59c8640a9d7320c4ef5373810e03a425ec7cd23224dcc25e8aa58b3e1dd225ec7cd23221b243cb8aa5259e4dcc11e87550e0a1d741208c3d0eee1dd419384bd03fe2a4c0ea53738bbe17845528bd30f2e08f45ddc75d1be6150a125c0870f82498404380e90f8253ac2a887771a8e1eec138839f24ba0f440a293730bbe17846ea8a85069a3f94a768325049627245dd94d713bd53b69138a13140626c4557897aa9d7134404354e99e561b647f24da59b4a27fa043c551010d53961ff8204a9c744b40d3820504020a340ea54b993be24f640c897a810f284c4e48a31127a021ca5c831729c6539451994e70dd62a044b28cbd1aea03a44f8928508ce))) (q (ReplayFast.packedGroup 6 0x21c33f8ff520aa1b1ca2e8641250e536447d8fdb088e4ae48a9803f001e0f149e752878fa619fc14c94df1d7e1d72925c763010e38445188763010e004494392b928ee28e43b1808700220f0c1e2839f24964e2c4d88997007e259415082ed0a164ba2943d28725c5492e3b1808700224b8c10c819b250e492c9c14d75864635d2943c6d12909492e7f892b9249541c62b082ad055641c2907c7c71abd2a9e15687e680231d8c0438011154e4b8c800c21920024d14381803f01d60d24a51912ea0031c1410b9344954f400455346138c26281a553c763010e004455392e327920864004837f226a4d941a480e5150a12cc9df94a09fb71b6c6bf4aa7a0022a9a7d5c1a129613cb601481a915ed2a9e0088aa70cfe1b1ca2f8640954f00443b18087154e4b8a795c31d16253c76343831b25092c4e8979131059e06a403d802e954f068410c93830da61b449a142918d9e4d5c077c64501de1902008ca131462280c5898763010e00443748aa713620a4451c8f1d14664f843e38ae928ae4a1a78ec9df146e0d9479586ef0dda4d544ab895110de21ec15082eb20ea20d415e88130c3e18847d542918dd21bac1488a32954f1ba479686cf1e3a1a9c35493ab0422086455340118022277a78ec6cf1e3a1a1478b863f089e3f6c9589470802300444b28957162626c43b18087182228e478e8a371e5629f28abc3a904f60f9a008c9df002226c283fc75f205100460088cbd1ace28e443d8f2520fd359e23493ba98e71ffc40180170316079a008c9b10ec6021c5898f1d002228da161c095236100466398763010e2c4c5018f2b002242ac4cb401186ca1c8465e88bb0d0e0b0c1928e5513e2119c32b81b301da4be40088d67085a126a161c36512f60c041614d6790de3ac466e4c739362359c63950558cfe3a426b3c763010e455c5898d6720aa28cc33f872f29b141563b1808716263c745018a3312f628dc33f830106ca0b0a6b3c9b120aa31ce589887b147228cc7968a3705420bac6b38c72a0ab280c5898763010e3c7482a915795ce26da82ad05521961f1c519505590de28dc1b2897b0542206279bc17b03a93cae35880ed16da41526c0c6bb1b013c763e08f1d1e564ac2589c9b1145e277c5188b131e6e28e48ab896523d30eb49c551578c324fa283fc2a1075a0bac6834f37a0fe1d8c04387c11e6e455a8d7c27b0e59455ea658794a0ff2c4c80093c8a0ab00fc1e78fe0a0031d8c0438e119c222b747f08e1b807e03b670d80ed20fd3f860758fd7981a4b8a7b2c59f0d224cba70dc719042e16fc26f86ae9c23137438b8df595e24b8a6ced21d29312c4e3b180871626354e3e68d5322392c4e4d88a37162628e45178a310c3231cc4ef4d238f4e1e8c1cf86e91c7931ce15083ad05d646ba5cdc68b1b392c4e3b1808715cf4f843e39457250e2ffa483d4a9142923d604b942c8c272b9c50746038c32180a25ed1e1133512d63438fd2810f021c51a4297834e44b40b042018d9e2ce49a694ec82c30814100826103a9021e51884b502c226c418b84bd24ba021c2f886191a46184c47a8a1d14ae290414b8e1b293a37d43d1868512ca44b46ee8bf51c4e2be430b814d0282101c7088c9f120e261214bc317052d23d60b084b5136223d44e48d23280e284c04385f1147238744b28bf518ca27c407094e691eb27240b084b5097a26c469186190ebe021c517867f18e623d450949f7a27a387247ac0870be219fc47a906929a923d651c897b132e3c941db8e1d05f223d214bc6c71fea19fc31f861729aa113c0a68af9052d12f604385f1097a4f4c52589cd1d12508225ec4bd1392348c04389f70be228e451986eb162527de4e48a1313ee021c69186170be21fac93a8b9a93ef1f4c18b8087029a050420791e514260a6404385f10fd641a44fb460385524a9a25ec0870be2269425e89b71a46180c4de4d23a7a6021a25ecd230fca1a3463944b59462272425a861902c212f47b289b11fae28bca3094ec9faf021c70d85f113be1d7ca268a39146e3cbc55889629ecb12f44d894d1010e182430385f114263bc44ef875f007e28dc1d08719156251bc43c941a897b021c2f884bd1362277c30c8a2f0cfe1b1c7e98a39268e265a47ad2e912c912f604386070c124f7447a87c71abe12f430c875f148226644f093fb0e021764558887891eb4b0c25ed157007d12d651889c902c212d47b280870be223d425e89ad143e276ca35896510f617644c98fe1266512f60b08f65010e17c425e8a3913be265c9b682a927a912f60b08087096a3d942f88fd7147250d4154890709793f8618d80870c2651840d3912d03aa07f414f823f1fa53f5e5288e8928d53d9647a87c124c226c2750cc9f1966320a47ac087096a17c447a4cab96862e046558ee495d7207403648f5946e2bac50982a911e92bae57594789cdf276c7eb899295d7284c4d88ba70b3e1fae394897a896b021c25a85f1289a0aa443189651cdd1ed67448e1c8e530aa480044b5810e181c30487c7096a00fc3da85dc896b1f1c04386090be226c46af87eb15d61f1c6af87290cfe278450a8999096a27ca575c0870f8e357c2f8872f0d162bac50e89e91342261482a85d895d7181c30487c715d6177401f4aeb95d60f441318ea10d621d523f5c7eb0f8e1a2c3bb82e90e021ee41cf83d104c6) (q (ReplayFast.packedGroup 6 0x15ec2ee925504da0e7c69394b9146a272451982a905ee1da44a3893f125a2a245f882e1012e088c22e857f0bba4954136822304d21c743248249007a1e7c2ab84872232265c35482830d62143c492872c8c0f19b4a4c45dd8c12181c2ee803e8c0b277ca948a328bbb54ac2a580ed11ea004430285dd1b5a1f244e489df1466152c00892290e3254a64cb82a9074254a48f0552b91ea152c00886051b5a1f0451b55299562226a914c67b0e2918162a580110e321824303860504da09a457982230d5e19e491448f58c0a23d45094e2d840e0cea47ac0ed0c0a152c7168087049217c451889c905521d944a0893f11ce2fc4310857f11ea1602716ca350c0a284c3b287190be224fc5f8857f08ba38b4971534d8d9e4d3478b446b88d628c2a93d4010ed154968b389c2aa4711742bf8a12997732ec4d64cb1855232c2a55d4ab146d4996a8189c888d711ac2349264a86b09d4a1a5521946227c46328a12aa3f158c50154a9807200f4a54551d8e9a097c3544fb58b363ed2a8dc1832771541638c95050f7d4e569ca8a5b13714b5634492d4a067261481989709e270bc478953bf8cde4efa700c31f1c01446633e911888030fec200913aaa33284c5e58a2eaa2f3a744e4550d948a54344e65515908229da14ac29503460812a89c01f0185469e8d38764aa230a5410282430ead543e18c9284aa1b278c0b98a48aa171c44a8584df090e088c5df82671b5a1d14354550ba95a38641348dac848f0a4c20381eb048d542652789a1193227a2a83c71d24aa54163db83c90fb9540e6b189de9eeb454c7ba54af931a52bc4d35501884e197aa7fc4870cbd53f638d85b8a9f71f1c74554f98e0e2ba27bac9e9134229044e98f75137553de17f896ca7770d949dd53678b3a4d9aa7acdf721613f6e01f91ff1fb53ffe5c08ffea957284c4e494ab12f553a62cc8ba6a9cf28bc3598a32a9bf459c4e454db8e2e2b72a6cc59d203153564f1897313b6275c8e7898c95b32b644e654d18c0e2f0a58dc6851635532e2338c78a39f119c0de82f90126473c63f47158e2a4462a62c4872931115657a8ec3035600b422a54ad8e2a1aba70dc0111526386c30483cf1b354d8e18e89329c372a4c9b186071c354d8e549801129724d8c9714163a95a058aa5cc3cd24a952d69af83e0a9532bcc92a803ea9471c6c240865e9faf21ec63a4a93867e2a4c075814d1fad51fe51c8ce599ca1e8a8dad1b5145d2a4e19f80110aae15642a8800f1526185aa3bd0d706914d8e549803ea55f073c9a450ef8a5a14c432f50018f4628e2130c26504c2198275ed363141d380e10886cd0d5137fe32e87569aa700ac701433fa5c60cfc6a980110ce637fc1cf90010dfe08647158a930cc21aa40728af303661ac41a483c5069a28dc3c2895710f62abe4ef910513610cfe19f801125c62a4e26e871315e112b601e803b07ad08361068348867f004425686790cda19ec971800d001237fc10c8551294603ac1a492af0cb6060412081b1067e51fa256cdff25c62a4c25648ef93d63af44d144ad80222bcc07583c500720e7c10c834921de12b49bd91210d5912b61a687d900221ddc17487750aa2003426c912f095a4abc37488ef090e167c4ef8aaf140523be3328aef036623bc3d2896510f60b7c937c2a1136112b63bb8775001a0024a3b8ef9064e2bbc0e4819b095a07fa579d499177e2bcc3304a939bfe2a4c97148ef94a227ac4de88ef13452a4e9378a9304321e6c1a480e5150947e63e78b8e9d1f1f3c8fc48ef850623ba6ffcdff1d1e00427f0c2a113653a3e2ac87130aae3a3a6ffc55900223f842ab800f1bfe38f2a51c4871bfe50baa50c3ad19852abe51c8a13136225ec1d68aaea9371b5c3cd54998cca47fc32f54878e2630baa3bc48728ee2bd2a42c52b0a4e197aa3cc6610a5e1992a3bd19b0cc941462339050a8e3097c1a1546f949629444f589bd13460d9414181bd11dd51865248a5713d226ec4d0949d22a60a84a2fc1bd1985515e1d682a1037a50fe3758cc2a86b081c139542d942a27cc51d943f13310cfe897833f224213ec2e154219b421e9aa0dc29b046608f41a15407848606ba9fdc09312e54f760068ec28bd7283c50f85eb13794f5608a8410a7a708447f886aca7a321ac66e53cf803a0812483c907142d478e15091e2a77f190c121863ea7770a841758ae6a707287452489fb29b626129b3c32511b54d5e1e387baa6ab00ac01486e6a68f0754101534593be27242ec8996a687274c4f485d913414cce3469286a663526c1a4532f8eba1d4c132829aa63722c422145ef8bde521c51b43318662273a97fc31d180520664e48a0313be25ec4d8834f10314a9e3489287864a300a925c68706360a5a8a9c2eb05e6262263ac2eb18e900462a880109feb09040d84fdb84ca080a1cec24507393e0e2c986910ee900460088a129987330c3d24ae79f061e1a008ca3114063f6c51786191fb628bc3b1808700222b9c7038ff520022e348a981ad13e200b497f51538d162c52573cff50ec6021c5738a311fea3f6c0088c3d0e420f6c4d88a2f147228dc30c82a111ce20d44288879121a24045c6899726da063c17693a31eaa077c16f9367077e0a225c6c7d30d1a2e327fac763010e38447ed801124ba4f227edc0111fb61d8c043945f1c0d3f6e008924b0ec6) (ReplayFast.packedGroup 6 0x4da49d9c44f168d4da69a293690eca294a88bcc250cfa0c7c00c923527660a340f49116a76719f410181cb252a0f2c0a58d9aa6d3485c5178a331a0a28d294ad2ef185d445e94a803f0136445c0074c25863e02e41678c250b36167c1a68389010e4da49a2c941170228dc90b8786984b006418f80b926e630949a282d507124f229b9c68929c54d1618f80b9184a069c61893c8984b02ec18f801905321a3c900920302f64c646128af8a63b0c7c6184c25834e02e418f801918624f243478541184a06640d384c30a0a30c49e482990eae080c13781d4a6334d1c970c03d00720a341018bbf080d4a3e18f80191bca131c262815f09fa329657c931f005d309618f8019194a027423d8477013e003c612803e994b0c7c00c8ca50406480c0bd924583aa00f401c928e994b117404592e1080a491465252e18116323c652c299063e30c4a87938f194a241e4838a1ea51f123400580a4a4c705241ec5257813605746d551eb86120a9c8f5521d8cde18fa8c7c1a1226315342a7800ea2470c5c71d5119a6ce007c066c081063a167494780cca20337cc31f803d04ca44043a94df38c7e37cc3ae910189623afa86dc8e511021762807c3890f9e1e5a5a4c18f169a2d24031806b201d42c61929072a1070b3c898808124ad41ee1b2828321060f82827c365075a317c114895d10de21ec3fd82bb20f640a27e6c87b04513dd67f886450352068493384f9005d3dce2a480109e0704a47b94e9b941e3c0c5214e11a232282a702c2f5130536763668e050ea9303e0d48640962319c47e94125824a03e475d4ab1931a0c444b9474784f2203a302d1611ade1caa2eec6b9209d12ce7e68c6087a306840774245981e0b7a0b9c15d0e8d021e0b9854b00221c4470d85dd010e1edc3e494f9162228dc30289c8810f152c0b980110e22021c2ab866d0cc2072497040878aa2152c0b98e1b010e17740088d9b0e221edc3e48b1129f20f442ab839f1d3619e433081b31b3a4dec97084d90ab207240bf817b0d521b9c01482450966386c9138a3321623dd44e48ab110f23842858c9e9137e52bc4f050a7a8ca270a6ced21d1b3a3c543544e9b9622152c0b985dd00221c443db87c91c36366c2ab80871d36487c1e88487027e088c32f867b0ede1dc4833801f019605fc35486b12956277a844ca0d138628244c8835523c240ce85387889d37152c70d801129a21f24a7e4e638cf6323a708d1531c9137b69f384b296db109c2434b118a9605cc00885dd0e22351a1fac66b0cbd05ce2a8817285cf4d14518420181da0b820b9ca350bba3844100817329ea1c5c04387b721620fd41f882e701d2137451b8b1127662db435786b121d23c5493181fd225a39343b48941186f2e047094b119c220b9c500c7650e7f25047318a3085cf1774708820102e653d426e87170076152c0438d9b1bda5344a83839f27661abc358873f07e20fbc1fb90e91e2a498c8b7802f0cc2493498e8009231e168400f80a512161da40659227127e2a245098ac3206625ba0b9ca13010e05cc567854b1c2208040b98a370bba021c5008a03146216e44e4803f14660aa409187651282251c49f8b8111ce24445448bf10c3e18841d982e70dde436a1d9cf351622448a173c2a91b2e359c86d87e103860ecc04a82e694032b3c6cd41738402384451b817326321c0451948778f7e42243dd48718dde51ea2dcc7cb28851346154937288d705fc0e742018bba38441008717140216e2100ca130bba1344708854b10e21c44074846b186e1b3c1008f17271218fc9138a5b030610b4223876912822d0c4368a030ac217147b3834d0ab20aec007819b220111ae50088710e22384423548719c22021c2ee887701d221c47088a0108d71e7c2d48765127e2a242358a3090ef3a6ca978a01010e38441e8953109b204fc90f8557073e28044ef82f70ed224fc54494bf0cc221dc0d991051c9226944b88fe7290152fe17b876912961fec4a08b4320722804268877f0b525372a40c5592902466c3cd94bf05a5537617b876912822d0c4a587fb127e2a244e48a3324ca320c0d9897b0cd2121c25584af0cfa03144cb805b2016158c2b2835129b954c6a40937aaa5f16a470885dd1402366c04380e910e21d9449f8a8914621e7c235c9c913be03b423582a905ee070c16f552da44e2062a95cf37240554a6178929e9f77201c40187e721b602547dd550b81ba0ce2a83c7072a0b1f2c3db4173946e27240b989dea933069c18c82cca8771cb4395903b21ed4a7e1508a70a1b7203c3f0809521b5094e74b82530665347e68f92e2a2b710f48ad88d10306016c84a5255887a234288cc9f9087a28fa7fdd29f1405021e2a885dd0a96021c008925504da155c01e94a91ff6088a85dc3c90e321efa304c9111791021e2a88087142503b64e483a113bd021e2a5857b2176182407680868c1318242ee80ed22321c3c39e8a37263327244ef82a914be0e845588940a233177430495049cc7272451786191cc542ee304857b0bba541c92a826d007200f4a548c2d2a1518263048a0113bd18263048039007a1c64367943a8c1318242bd854b01da021c124879f0b5211ae3b2893f17e22a244a3891114622724517846b0c3215fc6528b192175349e90993188c13445430489de91eb43dc54c835107c11c761a88a988c13)))) (q (q (ReplayFast.packedGroup 6 0x19f491a800f01762d1c2ab80b90b3e166c22d84c7017e00bc05d831f003219f491a84a5263a01d40078479088a130a05fc0bb0cfa308a05dc4c7017216542cd859f063e006414a8475028612ec25580c1194a00bc03a80bf292a0fcca4f80ba81830c7c6188389063e02fc060828d080e09c41349270818301d41f9800f017e00141c4831f018212a401d871f150a135c35340c180ea0fcc00780bf07120c7c01f84d3018207cc203839f007e016c1c4831f03e610443e2860f1c9614cc50186e9298217142b188cf16862cd44a087ab0f79050e14a84c70172166c00c8143052600bc98e807507e6003c25284450852130a254c7c50796102a0a1c295098e0c7c00c820302861002252c38909fe14043cd44758712131c05c859b063e0a643478c3d17a6529488784ff0bd10a5605c859b0b3e0c7c00c829508ba4dcc2528299240206cc51a8765128e24445178bc914610a5626384a9052a00f405c859b0b3e0c7c00c937308e9131e04d831f00f6057c6d544a9863e00649b980390172166c2cf847588ea100414c84a588b6021c9e44401863e0064a958202852b02e42cd859f063e006414a8075007e4dcc652828d080211d634784a88803080c8ff84010a821d5c28284c28803156422d42958172167c2008295000a00fc04d8019063e030c14692e10596480a14ac0b90b36167c3088019063e142405c859b0b3e185c0f4c31f00320a540f4802e8803006418f85090172166c2cf80bf26e63294971845b0d1e07a600c854109860756222800e8173026c18f8019019207a4700807f00ea057405c84a50802142423a81d5128a131c00880050a792516200809b1c02057400c831f0cfa520401f44c7898e14f689c84c514da13f414a802e83ab026c00c831f019201d4700815d080214240ea44c78d22184223ac9450b1d1006252809b25da131c05c8019063e026c064807500fe016c0f48401010e00440028475184a0a4c017853d099210b4227938f11a2184a612c4c70136006418f80c900fe00440028203240605ec97144c783d2006433e847d098e14f40178c2383460a4c9014401807a026c700815d063e006461186911b5e10042029365268d308e05c809b00320c7c064807500fe184423a8617a9c6116a23ac31f00320a6429f82032406131c0bd8475001d1846344868f08b5129605c809b00320c7c064807f094a390c344868f0cfa1a44254c00508b5129600c831f013638040ae8509094a12a2284c199262200fa254c019063e026ca5e80c8894b154c1f7c611010e185a05cc0b90136006418f80c900ea01fc0f483f303ab10a400740b980320c7c04d80c900ea01fc0f483f3001e0e2405c802f0346525414992030cfa07540a1c26f04ce49c205cc445098a1304347853d11f213fc3cd409b863e050c05c838918620b3405a81f30136101a1ecc7970a0e17a205cc0b90137026c04f809d063e00641f7809f013a0c7c2a9800f03324c447e383d887df0f2401f920b0aa60fbc968800e83d30c7c03d815f1bc902e604d809f013a02e418f801903d2154c0078199262200fc23d84c10a7a2be416641e98136027c04e81e9063e006425280b502be12a401f8ca5088a003c0cc9310895300f4948800d088a0754a4a802e894b026c0a1868903d2027c34780b9063e00646f2807b017611140278199262200fc9e483978c164bda04dc31f013601fc949409b83d2050c34880050d1e1a2405c831f0032026c89d80b51862116a002c0870009026e0a186910d12015434781e901720c7c00c803b013605240ae8de500f602ec0168397094a12a424684270a12141c00692670aae227c2f347bd8eca2952284c149017638542848a8508b50e5e0a480bb0d221a3c3448397009e111426084ff0a0213d470a845b07121e6a1cbc14901761a44344868f07e60e5c260921309fe385422d439787e600341cb8c3f1c2a52441a6936888b728d45198a37145e485c68243f383320e249ad414383d202e418f801907e600ec04f815d29c647040a1800d240d050e05c831f07e605746f2807b013e07a400c803b2272050c0a4804f08b6058426281a30596109c0178501068a30621f9c1e901720c7c00c8c231bca4a3c9b98c25007e11ec721852f014a002461881d504060a6420283f30f7a4f22612c0b9251e07a418f8019051a480c1018199248a02744a24c2383d202e418f801900fe01d403d80b51846013c22d84c508ee0292611c00d033244b4611803f014a11ec902445b809e111457c802f05264c620f4c0b9063e006433e948103d200fc23e928f098e01d42928bc1014907a633e831f003248d405c809b029205740078de508f201ec26384c509fa02ee57c8c93005d02e618f80190b3e02e42cd8c250cfa48d49d980bb007651941a6838915f24f94a3d40bb80320c7c612867d2902445c05c80bb0b2a166c2cf803f08fa52bc57c845b03d20b5222dcaf90cfa520401f847d276602940058c3108b61044261853f0fa952be612867d00324f94a21548183960a34101547b8136003c23c84c30aae15049b454658172309433e831f003248d405d82d525c200fc04d8149001e101c23c81e983d21992a21c47d0a7a130a9f2cc250cfa0c7c00c9235088a015c00753b3a7664f9288bcc250cfa166c05c859f063e021c88b82d524060d341c48af90532) (q (ReplayFast.packedGroup 6 0x386c59a88a3173e255c51087a70b5e1e0c7f984e71d91233633994fb162a277c51c897b1b462fe2333c6731eba31f4a7d83f5162a467c2c889df147225ec50983ad01260bd44668bf912ca1bfc33348cd946e284c4bd8a3913be392c4668a79150e3e2412c4c3f942630964ef897b190627225d5d501290a53fa1fac67307ea0c6c5a08c7d175616442a881a497570fd418d8c7d0ce62d045d593630b3a0694611c5570ab2003c0e48e78975719cc58a83f5241e0c6c63e89df147225ec50988cd12f6284c0498a39217e28841d68a37150e21e443d888512ca1e945fc86e914f252ac4e486b10f020aa47b04a87812628e485f8a211906327c4e48a799eda386a466c09305ea0eb44728bf51102259417287a503661ba433044c797e2327c2f894f887eb23341fa86730a92131a4afc6ff0ead0fd646683f512be15b4169495f919a16442cc867302c6153473c919902f608ec1218d73188d0fd646685990b22058c33983f50ee6257c1658241126e4664532c00d1cf1257e46683f50ee615b4168494593be28e451b83ad28410fd633988cd0b32164458a854d07ea3132466c5c5119a021c3e39191034923362e2827d0f9a4642443c8cd21390496092827d2122164c0b1867325fe15ec4cb897b18863fec009890911aa22f48a1849a84fb19cc58a8163024a4bfc2bd872113be28e44cb897b140628dc17a83ad128a16a470d89c905520d544af85d114ca221c44e8965066a09f470f8ba5026202ea532c9c9055225ec4ef82f510f622ec9329059036606e458489f11ff6004c24d849f213a1434543495f8552277c17a87bd245e30144ab851d10f641646e58600928b19cc58a89df075a28dc0b181a50f7a255c4a88d41166a1e943748f1b1213280c7fd85608f7b09643c186b10dfe4334330846b0d5104960b18673162a049470d8e4b10ae06943de89df147225ec501936317f23fec9b048578f9a44741bf879717a64f9c08994768f7b049470d8e4b0ce62c5450989df147228841d684d3993e2fd44b290b8824b19cc58a812526c6134c9678e4b0f5725ec50989df1d422722269c673162a04949b189df132e28dc70b86ff09a504960b18673162a1eac053831d18fa28e450986dd13be265c4f88a37140628bc7fd89c906aa0bcc15487bd110e22744b28333066a0f8c0ad8ba504ae04923dec9c90552277c1798d4110f62fd4431856524ca4a8c74184630c36010c0dc87e7012e204a3d5c6730b46131a3a5c349068605148404741873e0d0c36e43f5890e4bcc01e83f48dbb3f74a2690ea8c2f27ec21e8a408c2336941724509875a27720b1c16303423b9a27ececb1aae2bd21fac7092605058e0b183f5090613f4339816307ea1084284863e87eb19cc1fa86110c2d142639b850924a113f60b18673191e10a430b44a993d217244ec4261a89a39220b1c6731e3a29940b187750c2e09842cc84a884c34bcc2438261039e51e2254c6731e3a058c30b8775181629942d184a320a909861308c3a82c729943398f1d1e5a058c36e802f0c7e113c27e84a90e121c2c8f84617988a0fd20b1c7cd0ce6003c2a785590bce29943e3805900ae014c78e8b150c2e058c0b2812106fa1d020b1c31d26c6058ca894741834a392c5018a39146e44f470f46179e3a00e40e786168cbb1e9c4b2896317ea2e042bf87891439185e3398fb08c23357c39b8fd28a1306cc5098673162a277c006842108f212045a3863f1d7e265c0e786d90dba1b6c179824904c228dc61d87c714720eb428482e524ca024c29ecf2b12f5142651c83ad01ee0bcc4f88a1310f221ec5a1889d12ca09f45fc8ba51af2392c53b854b153245fc50144c78dfe424451b877b062e277c5a089971a8a0c7417484c709a725ec50980931472277c1d68a030cce22744ab896504fa2fe45d28d791c96386c4e4825906aa174405d44c78dfe25ec509809314720eb433081b305ca21ec4b284bb9eda2fe2254c6610eae09840e74465837a11943768656894b2fe41d68fd712c911d60cd8f1688b7273c4e58bcd139911164d889df075a31d21f9d419005d0a5635a9194851b05ec73c4269831e1acc7ce424788c2119453c41f3854224044848a8910ae21d48d881e301520afa0f4c7d31755076657f872d235608940ec943683ab28cc5188cf11471069690b8a3682e7407c360415586ca32520a5d1212145050e33d877681833fb403f87931fce11342bc40bf9932257c54040bb87c20f8c13b81548173052c1f74089805e2e446bf407380320c7ca40809b05324cd4901803f02ba01cc0148243046a09040d2824708224dd40a4859b0186022493480b90cba129ca8840b989861d0435440738032026c14c831f266a480c0e480b902ba00bc0d78073233611e422384c3017605cc20881490236030a05dc74b243901ce18f807324ad02e6015802d0a8206bc22786dd1bfe130a04dc31f0032026c26380bb0cfa520491a80bf005e02e414c93352406030401f815d018601d40f48479233503062a094430e1214143ab40b98172166c26380bf005e026c05d8019063e19f4a4080c100ea495c01f93b31b5611f4a218d270a0a050c10181d506e63c543558019017619f418f9481018201d492b930683ab0c7c0608075059d050e1fe82ce8183131c05f802f01760c7c00c867d246a075405d831f0032) (ReplayFast.packedGroup 6 0x1e9c1cf889f1b470edc9d34ca3859a0664984457d86260b3a1ffc9871946287a1f6c67b05b107ee189854f03f60e246d182cc85b31f3c5bb41fb87e614142a78b4706261ac489d834d06e615f40e4819923ba06040fe86a100c2152c2a486610cfa00740fd83ff07da36b416c41fd8cee0a640fe4983862619eca728b7685b3260c3b28941127e2e0459a8bf10f0a293c5208a2b143a295ca02903f05b144ee1899117859e0b3403c8da3833215f21f9c3131c762be41f9498394aa260c51489d1143617d46d18e1ca20f1a7c32f50eb833244c22d3c5790a92169a75ec78314ad20360d9880c952f1bfc365875709ea1a9a101c68d0b3a007454b82029573287c75e8ab91cd1438e50585c9145135ae0de8d6a85b335e42fa90b9217e3f5c16c8a768e131c243e58d3b237a14a49a492e515d9424623e8e22a10727344f18c8312fd41de33b81cea0ab08cc14e4ff3948a50344ce4fe58366330a58bd0b9162e42fa5fbc5f517ee42e27eecf150d5d3f66344950e9faf1e8c12e87a69f3b1a1c85b4f5d90b61f8c06c8b269c671a245ea4ded9c662dda6f1cb93117a329c6f1849a9a431b3c549c7950c7e25a62818fe48dc71c941f441f990f6218c30c81f88ae337dc3dc85310f7514066b88571258103d607a81650241134e18b8b50847308e42aa85008473284c69082390f8214043718e4b1472134c1cf8059113d1b8e11c87c10a962a4a269ca2109a625ea280c2390f9a1f04690837f1bda2f8c28086e3059a0b3c9cf83490d4208640078e1b12d21dbc2a984290cbe24e24b4cf9d0aa624e65098e4b12f6368c0ea46e384721b8c2808e1b1bda2f8c3e687c10f9e34841bf831b12d21dc43b9893905a64e7c1a493310d4208640e78661001e154c2128feb1fb2392ca3589651e6f2fd4a90493986fe090c86b81ad226a0d243a58f6b001a051401583d70d5e00f427046e39bda1b3c5f145019bda2f8c11c837f0a022e443718081210642543b9863d0af114067eb8ded17c60dfc7ee8f371fe6140401780810432437a280c2391a421414280854b1eba006c49c877109913fce5f18a850daa02048d24f3784720dfc3b98f369fbb08e46f68be30f9a1f043e7837f226a0d240a28fdd059e152c8834fdd869205144b487710ee61d2c1eb933f007a23e42a685490a96198489c910721ea15e27ebcded0dae2f8a6f6c2390f8234841bf878f1fba438c6f68f93842235c26f6cded02fa08d40078fd7023a3e4c1678771084a18fa7ebc085005e0b3c86f85030ee218fa11cc37f0f323f5c11c80871fbb176c5494fd786fe1e6476d80091baa3e4e014811d21bd08e61bf87970f32141c76d90e3047235c40178ded023a05f486f4d2186fe0c7469082cd059e386c03d80751ed608d40178f930f2e141c3cc4f9386fe0c741678075059a348470d807b1ed605f40078235005e1f047c68f931c962a1426b86a70dd21e8c1bf831d059e01ec6908a8517c6171402d8f889f3b41cc7bd90d69f270c74167807526113dae1bf8f6a9f1b1f0451c4f8992ca3de66a0951e92730dfc16682cf1272435c0408f6ba57a44d27aec37f06363cde36a90829e37390c5364edb86fe2c7275fce7908521992719c7c1062e403c1c491b71c660e2480783170f824b7c5c886391db138ce75f840b0f7604647194ebf87960f248728411047e0a72753c7c91c3f48249058d4f807e0f2c6a74e15871e1e5a700d1811bff177454c488f857e0aec083822f111d14ee009853a9bf70bec0de91f68a332f7437a85190cad37963678f7885bb24fc54481bd05f6251c48886530ebe0b8c16f81330c3e195c4788bf117260b7404980951fd21f847c9832e9aff19c43324d61912e239a6abc23f053d352636a8f6a84430cec6be8221041129ce5878c6508ce340c2fb8a72901b19dc406490f837a1e9466189650ebe243a693cd490cad341685f85f51d4d33c62fa8d0e96c71a345b14ca5837a0bb404994cb192b32cc8d84c938b3207a20aac3ad05d60a840aa4c898db2322216cc09505b23e5263ec029042249c2623c7d11bf52fb65f68778988b0c6c2734bed97da1dea54bcf37040929ce04a8ad50cae19543778eda919b35843adc2a913a512ee3ad84bb26050fd617f8283031e0eb45fc82a1198a259496e81b5120a21bc431836106c63e3415f861b152d04961fa81248f7b49dc72046c19ca249ac3324423834e18f400d84c8856f140c16993e70aee17a20b9d121023e19142818423288a00ba001cb811686424c3c18561045e041c27888030fde009c41088b112361b04001806d056e05cc47340038006011c8ba46c196861584278843d0d81150e001804520ee16c428ac515099d131e3c18a731dbd09f6273831d06360fd43398b1504fa28e44bd87bd0f8e254426393f1142512ee2a1802d053509f6273831b0efe1e7c13e83f50ce62c544ef87bd12a22cd425d466790f63092273c3f502c619cc58a8f5d18fa199c27388cc8e3b0d4c38e48cd946e280c12c89571a8221ec4668a130ac23fec9b18c24919b35042c9890889cf139c33394fb1eba386c4668e4a89cf139c5098a879eba233633985891899139e0b18c7d0cce19cc1fa88cd26c6139c506861714f315844678bf1228615fa273c673162a058c1fa94fb0cce23349b189df145e28e45018ffb245e15844e488cf1a82))) (q (ReplayFast.packedGroup 6 0x1ac4890937b069a0e7c8cf8a37234a251495c83eb0efa46542cc820327ad25161cf8945232b06948ca51a586fa0e1c1e9519f869a0e7c8d28af9233d46961a6839f07a60df48cfca370f0a255c4a887f5166a1e949d75195a346290c4de8a4b0c320a8491249458a92392c4a251758d5214ac3564dfd8e2637f28a1d143007a085c1a18271228f154c2a884fb8d521abc27d84e0a287451c8a182cca28f451c8ba821914cd45d61a1834907ae05147e0803f0c161c5c90587730b1e149c35751479c0e0dcc18b9143a1ae0b3c1a48549273d447e3e98e7112f62e344cb92db13e226c42a490d1140522964528bf8a20f1edc3dc8d5d2769437e05389df075a024c3d28d0512ca288443d854b1c363092041c3f1062e0fec19180830689426695887cd0bc6447283fc59d063a01fc064502186462d426d3c59f00321a449b88da70016484401d848d14d907660ba86190b8e172c0ec8ff7204218c20ecd4f10d6e0762810c175054250da55aca2f0c32218c65e8d41120a075c2ae8ffb13e2486431886b70d6a2ad44844c2f940627245188b8f85523a1a55ac16f0b9628e4a1b8807179a0a9c23087e68573386c2f382391362280c2e28e1b0bce2e3c55a87cd0f8230bc15c897b00d2277c51c9021146541e66c488ce857328e451989df064a4a9c2cb89f111b641cc5178ffb14621bac30c82b91603259460842b9920a35044318b010572159a810cd89119e158a617ce1b0bce08e461789b087af0d241a1814507ad36ee37590f2985f280c1968e1b0b8a2e3c55a85e70f9a1f047258a2113be28cc5098a39094a0a8417590791b120eb48a38bf9012e02540bb886b12c63bb447185b10b5e036c20e8e66956b280c55a8e1b0bce17146178dbb1b5e406c5188a1313e232bc8108a2e9b7730bc5018e1b0bce08e42e28dbb1f0626c451889f105423a1c51786871a4140863438eae9b77280c55a8e1b0bce08e464ec5c515792ace5599020985f280c70d85e70472171433d81430eea0c946dd85a3193a19ec3888d3b245236b40a68c2e957b26c455e8a12993b386c51c8a211362284c64e897a9b77386c2f38a03156a2e3c11c85c51f062f1451c8dbb207f0eb44ef4dbb8f4e25946a08dbb13612f165e28add1c8b2f143dd92bf1c892ad650185f1156a1edc7edd4db0f752ad651c8e1b0bce392c7c18b8f0472171451085fb0bf2277c4d883ad05d60a846dd88cf11b22a246c4887518ea441451981b3156a1a344bd801d176a478c0468183069a3f2c0ff879714621cec0304dbb8ac615840348ffb219625ea6c4c3ad166a2a243d291050dd21bac0d9806114612e3e70d85e70472280c3e78b8f1c12141c1bc8dbb073e0f1c19085e90232104414c8a310d6228e451989b10dd60a846c487ad12ca218c30c8b1d145d36262f387cf064217147258d8713e2362462d8a2e9dab26a463289ac9cd34ae41a24bb58542477a566ca4b13d6268c2ec89d483c32f3c8a7409d83ae214c336809d0b2e25ec00981e113be0c2c13cd36d194d07862cb897b0cda075c43d885326da0be40f181831c0e272472483b71d4e28e204ec66d1cd228e476a8fdb146228e465e88f10566189424781d7003e21ec42981bd08ca331c3af81e104f209fc04e897b00260be40f190592a2a065a04ec31716a228e443d8d410a9200440d28a03159a2ed418b933b0192057c0ae83f701160274078923f150627220f0ca31147232f40de8657198e1d7c18b8b51146e214c6a0903f05f225ec2a48011034a280c83f818303c2124c2b0507f9f8e27246299065869a0b3281fc1bd10f6214c0f28abf03be004c1db818312f63f1c4e44fdb9cd228e476a866d1462075c65e887b13be4db4179907f198d39a6336948d13be0a0c4ef8a3103ae21ec42981bd05e60b9c0ef81831c73154c708c5550b7e003c0e994b09b47423c2b0917f00ce017c84c4ca384320d225bbc61f11cd260e97c80391fb5249e2a7854d001e114496a465da55e00fa30bc671250915f63888fdd04450ffe27d80d1220d02161ff857d03f6185c368802d00564d9486f80530109185e2be83ed06260b3449382430dcd15f61ff83ed03f60c4c35883871fe215f42ac911f25c515f633d8b7706e60d34189877b0f9206942be8593003a260c0c18a2f13e2280c21e856111aa2b14780457d834a392c51b878512ae25445fa8b35274e15f422e865f0dd2185c6728e688afb15fc71c43ff87da07ec358809b00ea0d341b983ff0cf62ddc94387c90afa392c0d28ca30dd2197c22e8a390cba50143c291bf12a1328e0d28a371c9651fa30bca1f19ca28722bec67b18450ffe03a834d03f6026c1f683ff1fe21ac430b8ca30afa1e144ab8d410fea15943b28e1099471ac430b805b1b46294c4fd8a410eca25044818ca29b471ac430b878512ae24143fa8765147e27e4651cf010306419230bca0b206228322beca53141a185c46840758afa07ec1f686b106260b3403a805b0332003c2ab81a514eb280c51b8a750ac52f7e1e2834287ff00ac014838700f64cdc37343ed87da1b5436b932a87db0e2418983ed07fe0e2418982cf07da07ec97d8bde87ff30c41668077048600bc2838bde87db0fb42aa83890626328a1f6c7c507da07ec1c4831329860ffc167489f966a2fc46d187a687ff4e7c51a8e4b07fe1d9449f8b3517e2) (q (ReplayFast.packedGroup 6 0x8f443f88a70ce61a2ca904acd83f2244e5d18913079600fc3868adb0a52400a489c7cd21891d3e5498a2e83f32a4c51781f90ad308f43398a3083f31f34549823d0d1a19cc34581f91aaa15a43bf874f1362244c4c681bd05da09844df83dd18ae523a489c74f1362186411e868d0ce607e46aa868b15261dfc45289a3159a176462b8e9b23f51d3e4d887cd152608f434686730d1607e46aa85690e9e124e43e8911172621e44818619131a06f463f818f05da124c0f1474f847a1a344cb860990fa24445c98879120618640de8c7f031e4ce4249c493165515a64f989a9131e275c4fa89fd0542063c17681bd075a40a45fd88790d6221b464b879683f308f434586730d1a2a4c0fc8c57244e15a44f989f5285218647ef4569952628bc0fc8c57047a19cc346926903f2315c913823d0ce648bc3468a930f9a18244da89cd144a278c56c8569069e21ac44188a30666081c8c886c90d5a17149854609847a1a3430484670c3231fc82889888c13244c4538c6483f308f4339868b0d1a2a4c0fc89ff140a27b44c88a07287206f4233860911c107e611e868b13e21f340fc911d0b8a08f434586730d1a2a4c59f89b31fc2266450a89e114761d3c176846711ba23844728bf3168621b445e8911110201ac7cb8eb9281e50b259fc7cd03f244742e2823d0d160cb4346877f087a158446788d511b22fc45628875167e319476a83dd13252cfe11e843d245e19cc34687cd136a278c4cd82a11dbe3ae48a986b11692138c6bf41f9847a19cc345868d1526489c0fc90db167e27144e0905313992cfe922925721b6489c59f861920a632ec4ed4b3f887a489c4da89e313362b642b4834f10d62cfc44186b106661c047af41f9847a19cc345868d1526436c549823d0d1a19cc917868b24ae49dc93581f912ca1b749119051146149de4de8a4313aa27ac4d1821b1495436e4cc89cb13c21d3c86d8a3aa4d72854934c9c5135a276c4c9821b142d495e4f989a91382263c4eb821b13e9491650289c31322281c4d5821b13b148be11e86730f9a525c00850998ae21c3c3808ffc98af1f3484c8c56a44726bc85c89ac8d3f26ac809869e847b1b2411e4ffd8f7205343db470f807e0fbc3878ae88d3f281c502869f13213dd64e689c118b6270a5a5c14d0f7117ae5218a0f149617ac30c90691ff91d76a8985a287f3285c2fa8a2483f3489c43781f915b108f63e687950f2e047c3ba83f9005e08f43ae8bbb0b32129c6bf8c4d00210fe63e68777023e00b45a585e309fe0fe499782b91abe0e4a549c6d90cfe1f34549496992d21e526f9cdf31eea1902908c7c9237501461bf9095069201440878f6a959f2b3c3dd5207a4ea2f4a0bac62111ce05d432a4ed98bea3cba15bc6cf1ec64d3415b4e6586323b626fdc2f928bd0f661ec87989bab1f3c1c48e6d1cca3752659c09305f2327c6598e8282e737ec0b952038f823be2666c31b034e2c44102823f199940763ec87769e3738f45334ccd834e4072536cf1b14da163c01d927c8a4b164c3428ccd08fe3da42928a6ca4030034a6951ff983252148784b7996f22fba880c687191d42d618b90b49d5b0e245e9874927aa0b3a6bfc7951d5a1e5a0f5c1eb1afd3dd6880823b05353b6e14d8756856f0adc3cd407780ee0b4a581cedb0d9e446c58e8b03023e3dd28f8c077001d477e3728c0e894312849a851c19d861ddc1938ef50d8211542409398a37f299c2a994d30b263da423f871b14d946f69cf82cea34b14c41f751958f9e383242ac30b05060d541d3885517dd426e7d1807701c60b3c1a28121062e531a7d1c31d21353a663638e989f0f102c20882630539399608e93f882e71b3c58e8795023e00bc12081731f0d37fe33d92869bf71b543ca8d8395be34ce2818de499ab14b46c14cb5a1e214ac3544b6b843218fc8ba90f122652cee4f583650d621b1c7f88a5114fa25743fd88ef073e365455cc111181902ce3bd87790d161f62038c0b10166010c0384a53a8f2199473c939927b925e600680092336196c3204945957226f23fbcfa30f051cae3768cb50e551cee30c861d03891cde44e89571652460c6ff4735930228640498b168e0b26bc4d389bd135a26ac2fa85c924791c0e4bc8d3313b91a7e1768bfa86531f8c21a8a9884071b1c3658dd70d921ac437487050d421c0c37f87370e761a7c380803f028a04fc101894514ae29045248b3b0e6a26ec5248a41027e0e7c20882e917f62684194832114a50ca61cf8a41149226ec1748bfb13420c7c4c28b6b29664fcc04687f701ee0ca42a48a0c97f70a8466a8bfb157d2cee30c8a5706920f4c4e98b691342331c4888411062e21f46fd8a52928b25143808a38928b1c0437f86c91bae1b1c34f87050e0600fc3658203028a1a844a28b3b0e692d7e2f38120967704fc39d87370dd21ac41cf83c50822465491391a516be1ac459d91d913652cee17486e90d622cec7328321283d399637486b11cca1ac48ec89889ccb186473293df06b63532732ce651229469617489cb134a2cec4e883210646488c4c5897119aa06f40f951958dd21ac41cf919526ed467e1548fdf1c91465609f81450b8a04849bd80810349251609f81450e761cdc374839f0e6a0f1420882e916be251418b8b3b148d25164e686b127611cd61a483d284071cec39b87350dd2) (ReplayFast.packedGroup 6 0x154c533864911ae244c4c193c891af13f4519806114721bac2a48a03136225ec034855114ce1f944e488d7034a28dc2b188cf1a822cd44ab87a50f0e0e7c1a68d9491af25ec4f8854911ae280a4c1ca031ff628bc2b28619119e2a5441a86b11c12489a4b6c18315e924565338aef0b1241ca489c68726411f364d885490aa2277c4bd8a03144227c4034874f146e1f3446bc99721a2087c51747cd8aa2152427e806113be280c5108a3912f601a43a78a37146608f47fd90790ac91d3e90b8bcf18bd13f62a485510186069427e89b113be25ec5018a21146e317c0348bce89fb26c42a8854900c21d3c3e985530cfe13f40c187cd0b1215548cd8665171a299c42b88d713861b1c5b548d792f627c44cb936d05422e2a42bcb8d0fc920664cb90d1145d1f363e987750cfe1d3e88f8a2e8427084c1e1834b25160d0a3a4ca670f4a08643749147095a2f8236fd3db149112262e4907a872f3c7c2e58aad104d07de0fb897329ee25ba0fbc1f7060a0c044c641f7934e0c2c4c440618a923a9c030855114ce07dc244839724162b721cbc5491d4e01841cb821f14623bc4913883510d620622b4c60b24910e5e2a8854914ce3a9c03081f7091215242a88a31034a0e7c1cb8957241628dc56e8ea489131f043d881a50912255c51b8ea50432350c354448994621f041cf839787fa26c443d886f1a8206941cb82a118ea2afc244836519ba0af462f804310c625743ef87fb211512264c28c6914190e5e4ec8c6912e507de1cb80611d4e15242a885550aa6299c24481f70f761efc3e081a50ad2163c0458fc1181a28dc752895710f626c41fe89c91902161e4ec8973134e4c3c4ee45698f8e1f0400e87730ede1c642b48983233605fc1028d57053e1ab401684e08ad3074c4ef81a5146e26c42c3818303022bd410c85688b0f0d945ed41f79d4e299c2c3860d007e1b7c3dc87750ef238bc0fb83268dbf183434fc7af0927299c963914680c301847228fc51b3602862aa85530b1a18343d7942e80c3299c9f887b10142072403040a1a7e21ec424985510a921f040d287b31d4e15541938f7b146e15a456e83cf090a02842c745699d4a255c6a0890889271dbc2c4865e843f08f406186cf091619b42a48011092605cc3e087cf14ce154c2aa856927563d8c47d91750d52138438f802b09f200e413880f1181a087a2b4c55314ce1b3c6f2913323da31246b68f66892715242458b030ee247d4533448b847a152423ac6cf0c7e3c5c9c493ab04723dda11ec55304790ff62458d69134d09867c68f82847b1a1c2aa8475001d086e3e08bc483f336b469d814d0ae20fba061c23d0d161a3400f86731526030c10d826118ae15246cf9257152628bc10d8261047a1a34549868b003e030c2a48d9f03f217c43398c570ad248bc3e6869f07fa2f2c3748d4724ee17d451143fd922a220410d8261047a1a343398c5705cd09861308a02843709845c38a028187086c11e86730f9a030c13092cd140d086e06187cd259a030c11c8261047a1a2c3468a93140a27b44c889771386512c30c82f90552473c8cf89ff1aaa17aa061c261047a1a2c339868d07fa030c62b89ed1322281c4bb89ab282a512c30c830500260a8457240c384c248bc11e8673043626d4503854901860fe45258b87167d086e91383fd04c208f4345868d0c32086c4f6899112ee26aca0a944b060a124a10dc23d0d1615241fe8619244e1a3410d898f132640244b6421b847a1a2c2a483fd0c32489c0de821b13de26a44ba809305da3f7c171421b8a920ff430c9227043625bc8e789ac843708f4339868b0a920ff430c92270d1a063c17686df12e2086c5c394d48dbf06f4249c01315c90ff6130823d0d1619cc3468a93136626644f98a3b140a25f42a48ca5142909863a48857047a19cc130922f0d161f343a783fd27820c8c72586df1c121e5491385c5018626d474389a887fb1d3c3a48261047a1a2c339868d1526124c1fe922705423a3c70489a90b8a48e21feca93047a1a34339868b0e92124c3a7861904c21f341fe8a93047a1a2c2ae8ffb1f411d2611e82610f9a235a249ca3b092627d236fc6df0e922d646fc4857922609861308d55047a1a345498acd10ae07e42f890ad15b60f3c3874b498f2e35b46bf4b3f83f22cae2f88bfe959b09846aa87cd213128961d0919e84c308f434589f104c208e42ae87cd047a19cc3a7911b0b8a30ba304c5c52235124e4da899b21a225fa130c2610ad10f7654482e684c308f43468a930efe18244f0898d134e10f40de82ed092609841ee4609952628bc4d8823d0d1a10f4549877f132e0a848a981bd0c12176481491fa9447288c4ca8a25145a27744d782a1037a0bcc304902891af0c5c1c48ead0f2d1a7e4ed8a1513de264c50b89c50bb2182496689ac818707e45c381f90f9a030c1fec5c51cd9030e3e6823d0ce61a2c3a782a1159a07e459f869f16561a341fe80c31cd91a7e31389fd143e414c5254627876e27222f5d013141d0ff615083fd13223a4c50343fd8542189c46e952081872a4c11e868d0ce61a2c917874f159a07e459f85c50d922cac3e68f75188e35fc1a684ff0bd61a7c1db80c305da263c62d899a8187311c1a682a1047a1a2c346801f0ce60b8446b8f110116016c881832301860ff40ae929d27212cfe3648e089657)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1efc3b987190d4244e421181d30302299a6c8cf1d1afe006c05f86d10d8e44ac3bd90b7225a18f453391310b46367c2618429091a38846c84d9f8a8a148c6c8cdf725ed35fe78e85570da63fc436886cf0d8e1ac4795932b01c23e8c88c834d034a4f1c6b6c7831ad3254c4ab49558bea0eb44ed493992721bac3d2896312ce2e044968955193254244ee914f13b125564d08991229e265249cca4913c6281c99e83f924791cd639a8a50817f02fc368912f12aa35a45338f2b0aae1b1c49c4d69843206846aacd95271a0f5a4aac0bf0da23cac89786cf0aae1b4c7f886c70d62448c18b82cf14b20d141cf81a523ea299c72589551d7a261c7ff8a1e92ab255451b40bf9fe202fc89186cf0d8e28e435886dd0fb24404518938b1466259c375892d0bdd02fe36785570da61b4436386b11e3a02fc4858d5515f24cac167805b1aae06943c18f7912ad355e52b89d3149226844c29405055252746fd4d559e3a02fc80e4c97949e295c50e8a49145633c44fd40bf85d20c5c36e84b90dbe12f46738c970b9202fa64bd44b192d02fe5138995138e277437580be99cf4cf450344bd8f064ddc4ab895d1df621ec3fd83310dd612f44e64cc18dd60fe263aca5713a628744d08cb3130917ae0d28e4b12aa383c89e85ea980f104463a840a92ab4e2c0d28c068dbf29249a18cc10dbd1cd639a8a2692a721ec173455792a6155c2acc54b0021155e4a989550cda155c18b912d25c5155e4aa89530a9615643368551010e1b3c36387d915de1dd42d18a390aae003c0d08643094639443748a1321be25ea4a9c953000a255404386c7067e28d4971912d05d21da449f8b351472189e313938a92a7254c51a8ce71a87021c51c4ce7867e272467382fd05f60bdc4aa87650d6225045c08785069a277c4bd8075132d339e363876912822e0449f8a89166a0aa41db8a8120c22e946e5854b1466280c61bc80f076525562a586b10d9e0cfc61b89c9136228dc4bd8a0300d2255261bc087067e30dc9eb4cb99dea3d3c3ec4c37997230dc36786d10da6442c51a85511eca308a65dc71511f932e64d886cf146e0cfc4e486b1197130de3638a330d9e0cfc3588a31010e28e451b89c90dd62a0461b8962992f270c5048a0f0bd6281c154943e867f0cfc640c54b1c350cfe51a8953010e320419f85f11fe21ac464b8cbb28421e144ab87f5275932ee072834d2555325e7f880e5073e325c1a68344992f254c358903092a71b3c51b433f99023fc407280870da21b3c358854b067e4b8c651834d257228dc51a8a5b12a532067f880e50da2519a47ed487007d01e608e8d710bb601e411a8f6a8afb23f42be4c7fa36e141c3cb4c7584c64bd2637c07f236e0c5485192791ae1315e17d8947127e0b744888a8917e24a0463f80970ebe2b2c7938c499b96204a617c1fb16212fee17985c906ca0a8462f874f19ee255c03580631a82218c8bf861f1e7104f600f907f063a1674673813d0a9e15240524bdb82f607425e7cfcd22092f1601c83d6978316c42d780fb082a2a3a5ddcc6f03010e067f1838115463a8a5c5c3ad1e992cfe150818f106a4f42580c2a1031e3c3a579c7111b5a34ec0fc8ffd079a19741f7852915e12bbe59090cb0cda3be42ce8c0b23823aa45294483801a120c3604ae78cf211fc5e086650dd23f92572c387080d2b6e0a68af2959b01fc80240b38b3202ca55ac5911d961dec19087d8955b0bbc4bd41afa80e06bc0168bba952b269c1d689bc952716748584a61966a056a511c411081204fc87249f386362982487c4830cbd13f6192814284db0baca2b421b84da074a109c4fd0b2e15242a885550aa6299c10d8649121e39c49e083231f861f4c60193c91226007c3f293711392027c1098219007e074c0c0863922e9243e27e890f13e64ccc51949f3921e27cc0618a3293e7086c48784fd0b2e15242a88a0313e226c44ef8a33034a28dc4cb82a105d6122c1b28f29147228bc4c7c67f1a89243e10d84fd0b2e15242a8855314ce243c4c7901912261f045018a2113be28e455a86eb1601263e4878549043613f42cb87210c9226c44ef936d05420bac4c787c1130628e24c7c77502e61a5a4c1c6eb2941243e10d872109fa029c2a48a6702d215442a98a0313e226c44ef81a5146e0a841758c5f06ca255c4ae8ae7120a21ec43187fb00d6018c696861f0fc628bc41c891322ba3c0c0ab48d78c92269c4c489bd1e420eb448745898542192417583ad28c2330c1b2944b037a468c2e48994843713f410d8dff1461131e256874b228d122e15082ff209d086e26384fd0b2e15242a88553136228c44cb89df05fe0a8410d81a5146e122c5198bbd0f8e413c51c448b86ca0bfc1348c5f145e255c336886f1b222bd210dc9971362086c336848a8437277c0618a3305060bfc517818f0436162451c87cd8f824fc22c4c2a1075a4b7210dc9df14ce0d341a789c90436328c6ca8219028a4204256914684d30bfc53f836504d2255a263c4fd0a92154473893c106461f4c0d28a37180628cc4d88a31132e19b47fd8a2f0d66131a27ec5490aa215542a98a670f9a25ec5018a2113e226c403484fd1462235c4cb830521a228bc3368af5233605f433285890eea1dec3e783fb07e228dc1a18fc91391235e190891489fb152450189b112f601a403084fd0f9a) (q (ReplayFast.packedGroup 6 0x365210ac78512a2257459a87fb0e9223ba08dc39f15721d0208bc6b10d8e1b3c2ab806128c224e438289eb22a62cea030c061294d02a63ec8b1a80c312e436f88470dba4f643c284bd267a25443758a6080ab02a403081170eea1f2436380770d9e48846b286b10aae01540d2811a83ef04fc090411781520184367855700aa069403b86d30d8e1ac434281170f92482469c8a9d1d4e0a7419185f106960d341f587b90dd218dc50987af1b821e2a08bc1a5081d02a605486391c7202a4030805500ee155c36986d10d9e1b1c35881f70d0a069408b877108aa14bc10a44558e3228da08bc1a513be1de41748455146502a6030805500ee155c36786c70d621dec3ba82e90f9228cc05481170c86111c70889df034a115651b89b11462265c5098c5f054241ec8558957244a0eac1d486ed10f63efa08bc5570da63fc4363863d0356156c05c871708f62bc490984be8173002400685bf007e2b7408b40a980ee155c02a80a50426156a052c455084a3b0a030c077015202942cb8060814b02a402a80770aae1b4c7f886d10d9e1b1c35880a5017207de3e49209053a07da05cc4b1141a02e44ff44b1946e02e45088a17135a264c4f78bfb13b502e651981a513be454c4d88a31132e27c405c907b0a8e1ba482040a5834a0294207d2211aca046e6b48788814b168c3e4920902be0c8c54e829d1f0e103c08d83cb0eba00fc05280091c4d02a602a80770aae1b4c36886cf0d8e1ac4342859f0b26006c05487c9241242dc14e81f7153a17c41a5834d07d61ee438b88f9096210b476184c3001a1232258c1a5096228344ff897112ed12c62b088d91a8221d44ab87851376478c4c2434ba4123bac01f855b1c4d07de3e48ff924224ae477591a4815301542c9859f0d0a1b3c2ab81a500ee3fc436386b1064e284c51987770152156c761842d0962128c223800f01c607dc1a586a10f7e17c448541f78d620e7c3d887b315ba14cc3518349069a280c2b088cf1a822a244ab878d27e502a60fb81a5244e17bc05485868e3328cc0d289df144226c44cb8a030f060d943a7828305fe257402d87fb267605441f4452f93be26c486c89571a825334501411781be303205cca331362265c85589de80ab01dc2ab8ff10da21b1c05c87c900aa1a14490859908a20c9c76186430a92153403e817d0af244840898ca31b3e12fc068848d0a5e1aba02ac5490d8e1b3c7f8807701721f243f9807d003e1ac408b87bd00aa1c641ca89530242255c91085c51aca1e2642387888e3301542a7854d001e02940a48c0c822f1b1c3678ff100ee02e43e487f30b3a01f43588119022e04342bc844b0a9e003c65192210e3235923f9c7f31425015e02b80a28fe727c44d88a31132e32944bd4215a70627a205cc0771fe21b3c3588b1b0a92007c10a87bb0f7217c437487170d42469405c8147028218dc3de8a1306961fcc4d4897513820d6c4b8cfff0f091fce518846726da349a3dec07d0b3a031231bca49134228744fd8467037a349a10ac5491636007c03b86cf073e086c10a8637078e48241e5803f0e2e1edc2f885290d5e081c3de89bb1492268450e8985194a27ea3decb1b14261ebc46e88850f7a26c47f789cd12e2370c4c547bd93523fbc4e047afa8621604632809312e918de03b86cf0d6228dc31b8719908e37e231bcadd0e2e1edc2948af1226108567f8807d1d0216743ba86390c6e153c2bc854d001e448408981190302328c0628215243d17be84489d88153108c3d781a5132e28dc14187830f7a255c4e6897110a621ec0de8ca705c602a42b144239c2e25cc17c898c817f287450b8e6f138901de05f85571fe21b4436786b11e3a35fc00d8077225e17bc21186850fe6299c89887190bce06943db909b001e10947f58773059e016c53a490b946e25ec7ff87828fe706847d58e3d271a074a38cc6d1225e2edc34285571fe21b3c533913107de179c296852321364ef4261442380ee02fc368912f0bde155c36786b1084636543df8a67226217c40d28719146d151e3f98c648847108c36886c7017e01dc2a3912f0bde3c742ab8ff10d9e086c1e783cd0f663eac01f91310bce426c0078429085614ca211c0bf00ee1b3c368912f0bde48446bf8f1d0aae1ac43dc87b7073e086c2f88fab14ce44c421181a527061c6679b8bfc8bdf1c6438b86a1007e0f3c1a140779afe3c7405f807712161dc417483170da2155c2b891e70d9e1ac42f78d6d0f721edc357814d258d01de78e85571fe21b3c36386b11b220c5c03b8d6d0342480495d834d278e37e64a9900c9adb44c40d28d6d146d17be2ab86cf0d8e1ac437487190d42074c6fc913114ce06945198a370f06255c4ac887b125a43fc2f790829bf306840c0442393c6276c4b9898d26fe275a03bcd91062e3c746bf801b017e155c7f886d10d9e1b1c3588d9f084637dc6fc85930b32156c50181a500ee18f48dc84c29bf3006c35891390992152421681a50f5e158450147af834a233c6a08a8912ae28c43c1934288471b1c36880bf1b220c5c6cf8f1d1afe006c2ab8ff10d9e1ac42118df90ee6390c3d74df9862e1dd458d87b90b26280c2f381a5234a156c0a3814100ee0b14164812080ef190c21684470ac2003c6a0807712ae0d343c293c68f5f1dcc3d791390c1a124a211cf1d1afe006c05f87bb25ee) (ReplayFast.packedGroup 6 0x15248df438f9ae20e3c6b881a90aee0b4a5dfc44b0c8915de6b881a90bca2e442bb8644879b1edc3dc83cd1c8d2eb63f28ba39c36272246bc79f134e26d48a988d6973b1bbca2d4a258c3228925c1c6b322cd24de49b90f900a62eb47674b5f8b922e520b9cb0302e52cee17682f912dd181e5298b37007a00e40e694c50c0e10847614b379d56294a596c5c91b452c96731920124d928960de8a24812317dc048858095cb17240014ad18caa096c3284acb8f8e4f842b48d50957318dc346813c94eb164469a4a6d8b9e3732530cba30ad2353a516c43d218128463b48b3721e527d69828bbf0cc507f60cc81fc93bb4c143ab49bd8bfe46124ddc7d31d1526be3e58707237526a64018295032218d237acbdd0dea42124d0c671000926563b28b83230125d617882a120c125c637a8b2c92a70a84178836d1b922e124a2cfb11b3a3c5249cc6770532244e9218756921717ec1d887a691f318644818b8111ce2e8415a878491df0d94849484d80d21d3a423c59308fe29b400d832120e51fce70585250642006a3dec7030c811ec60d98fb08f5f2a4c3c6d36302791e261d5815307cd1d762cc8e7a835705ec0d547498cda4e223a0c30b00262e4c6f18eb317dd1cae2fe8b9c8e332afc3af8cc68e0b31a45548dba8e07060c5da46a38d0a2f5231ec8f917a918de2ce8e9482973f8c0a5911a8bdf167c81045eb983203ba2e9c59d0ef516fe34386408b131d7c32782e28b0f176ca3e457d8d6e063478045738b262e9c00d867908fe29b2019c5b10b5e150c06d8033099d15be8c78e308aab174c0338ca08a9f1da44a08b810ba24a645b044579166115a2a3c6b706c206446f84533876235da297c6f3075e1e92001cb430006423a263c2a700c60afa261c84d03890ca6450862f0c5a062419444bd8b220fba25cc21b2186074a258c7c10f7102ee18580ba89530bac5e7439780ce0e5a0f9c2f903e5124e3cf946a89231d7c56544898af61eba232c6190e55115617f907a881f1c442be440d801a244a201c2a91edd0216622808484cb1544611412584ca5472079cc450249038e38886a6801f038c00740e781ce003a02cc059001d014e029800e80830104007400b801603ca078c00b01e1028e00580a28013002407943fb801203c21f5c99b12fe27d45228bef13c50e561859016869726542e48990853f11ec2ca858e83ff3fc48ba41d58b1e183430584928237171c21c8d14821b3c141508b771ce503d61898ae48173315c3b540a98bee533a052c6b10d8e1b3c2ab8077008601840528a03015206943438a370f06255c6a0886f13be15842168643030647cc4d840a9834a0c847ce8a370f06392c0ea40a58d9e28dc02186b10d9e155c03b8061034a1a1c943878312ae3504501897b14422b4484740618086249c34380770aae1b4c7f886cf0d8e1ac42a7854d26ce003c0cd86430ad615cc2b788db05d20c840308a37136200740528395108e03d43c2803912ae0a7c43d81ff03664992052c0b904321c5c5f08181073e06cc4ef8a7d28c6255a030c0430d0e153c2a6800f0336190c2b588db06424d9c2a4892700ee155c36786c70d62325c51c8061135a28644ed83ad0151018603085f50e0626ba030d46b12ca2fd43d7405580b6423a021c04300aa1b3c03b86c700c2295c4dd8a491342527408d406180aa1b3c36380430aae01dc3588a3900c23db43d3896510f626c4518899705423a4a030c1a5132e4ddc3c18f2112ae21ec15082ed157e28c2021c04300aa01dc368839f00c20d2c08693d72572365405241d592a22cd40ea410d873e010c02a80770da63fc436886c727ae4ae41f5840d021a0d121f5d47105390d2e3428061073e010c02a80770aae1b4436786c70d620d2c2c98e0b14ce1f943ba83fb1b2a27221a5cd750d0a156c7618447001e01640d28e4b128a39a42f58d56822f1a1447f877508060fec5af406180860184342859908a235d42a4801b1fd501863638ff100aa01dc2ab80f70d9e1ac451b8a391362265c5198a21146227c437583bd077e01842e68117153229dc7d98cbf08c9045e13f836b202101861de87831a7a338c4ac85371f7a24b47c08a988087015451c86cf00aa1ac4363855700ee0184021903f28c251bc08b8efb13c6269c4c6811b85420bb4a2f4117946651bc8a980a911ae26d2054ca7d06ca2544a108b350f4a152466040439466010ca3080a9137a28b44d189eb141e0bb424440a9a8c202a48a981171e421bac150899b19ce413a08bc0a922a64ddc673858911ad02a677d89dd09524dda021c043042a046c60a85090dd60eb44ec898d13ae12a48a781bd1a7a255c2488b2480c31b1c02a86cf00ee155c35880a9022e10b451980610087010c10ad46d14ad010e54a811b182a1bac28483ad13b22634254914f077a0a840de82ed19c6489469e89570c42187c7de8d4110f61f8c2b380432361046e52589bd145a268c4f58a0f0b920a849dd83ab21560ea491280630dda3b72030c6c70d9e01dc02a80a91466155c358946100c224e43828a2d134627ac50785c922a641ea030c6c70d9e01dc02a9461015228cc358855700c2045c223863d0d0a40742aa82e9001e085410c834d1aa9045e3638a330d8e1b3c03b80551fe21ac42ab80a900c21a14761864302fa046ca308117203a0ba410a834d098e))) (q (ReplayFast.packedGroup 6 0x1fdc0c0820706720114a1e8a3081630c8446d406f85662cec7a040658b7a01bc436835b0f52277c0328a2f0162352c17689970d1a18dc55640b18306063c47e899680cb1ea403789df0fa616f4442886d06b619fc58d86371d9627c44bd8a131afa0edc04982ef1fde37a458380651f6e05b443f81831052229c47e90bf1f72265c3f3801310625094058493785de33e23d4cb810f525074519492f806203723d4c06f13be2e041ad877f0f3e1e1c8ec84f30d6216f42ae886d05461ea45188a2f146634ac798818513e21a1c55a86411426060c160810919e217523d4c7a90b79245e177863c8f532e048ec86b110da0d6c517866d0c8233040c1897b05de352a2dec86d17020d6c15182b3065a0c0400885bd14061ea451791d90d623114077818318320b049d58d7515a51ea62de8b81283a28cc3e98b81283a28cc1808011170250743d4832d23b21ac437f89450d511ea63398a328b7b01bc4ef430197021dfc0d28cf280df22145c082a314fa0e9c3588fef040e01bc18085bd17fa1ea44a78a068f53152c5c08a7d0d6222141d38fef040e01bc1808bfd07b61ea4312886d05460acc196894f15b11ea62a4806f0d1a1e7c7258a1306022e0453e82a310da0d6c3d482e91133442447347a99e5e259443d83db065a174c61245bd97020d6c2ae909314422ff4008430180de1c845c08c5f110a0e9c5f380ff14fa13cc1518f5b1efd01be5c08c5f110a0e9c5f380ff14fa13cc7f782a31eb621b41ad85bd008a202c4038803108a218440f882d146629fc3d48d4b060201bc5af80dd006205e447347a982da065462f80ff074e0acc19681d721663a5c79f889900621bcc59a80dd0b5a1ea22dec2bd05820bfc0b68a33101629fc2de48fda19e1a3419082990b3a16649e748a38cee44da3fbc6291f591e262e78b848e6b15349cd46f781d62b1a373c765165e1cca349c66f00090abe30e82af106916f642281948aff1a4c3ca433196f2344202cc00d0a55015e08b80830fb2015c77f93c880af020c02b86792791015e02b811701064f249b1833100ae392c0d28117010628e451b857f146e392c0d28a390ab6016437487a3145e34a44b140598cbe198423c8059039e4cc410b837d154115fe77e937880af045c3ec80830022386c33c93631dfe28cc1e9857f0dd24b8c330805702fe073497386a911fa13642e085bd0dce053c014816686971e8c1a587a48aff28e42bf84231c36272436e815b12c625ac5c087fb13be2e0c1aa94b48aff27a44c28215143a1e9404989651a0a21ec5158c8317450ebe9d186f7075e34c2292c6bd2296245a08bc083022e19e46ea93c8888f1e0c3fb8951114616c4359878312a22cd44ab8d410f461e9c7eb86f1025e29dc460844709ca10dc2674447a29a159c02288a0822f020c6ea93c9062e1dec2cf8ccb0106375451c811712ca350443d8bf5088e1ba42928e4b1c36272450989971eae25ea292c96517ea0c5c29292e32366548c3324525834a28e4292805b27f20d341b98ce518e914960d28f88888f0c5c3bd859f1996375432f866108ba46cca2892e300b6392c0d2857f0ac627fa08bc3170ef6167c66581170dd219848d98936822f400451c8e4b1c36520a041c2c9022e2eb41648083022f1a1418b912d022e010c320863f0352113c2238af91aae00ba08bc685062e44b47bd86c108f2128c6b2921c810714241648f4f1afe1a1442387e5139236442ad8ff11d861b0422384a3001e1dd47bd8083022d142634280431b210b261648cb91afe1a1451c89b1064e06144e48e1b1b2202943ec9176869725542844331a5061cd2164c6851afe32e400d8a3906621f6429287750eee0f442f3834b1392156c360847909460b2402c863f0c863fc41629331068a048409f88fc869728dc1a58a0287a3155c1e892e28697069472589f685930b248f88ff10c810cc602186850c8218fc0d481a10696113c0178447095a0cc489786df801e0d12198ccb9084635fc02180111472272419886df0dba24bc35486e9242e30121a5c01121e204ea198c9c9002228e410384230dbe1b74497835506960cc45048a270f1221e2497c98d13c63bec74f434b86aa24bc4cd834b0dd6301265cc68519724d8c02180110c8218fc22784471e5614ac60c8dbba1d200f48784cb99afe32e4342804300223646320863f11f6113c223852a9aff1a146bf8d91196b3c5c36788fb0c7e32d43564da3957a280a6cfc68516e936465d68d7f8d0a08e4a7682391aef1a146b6cf170d9e306431f90f1089e111c01e90e90a5511d633684749ad310b47b14d658da23fc457c8d57a3e24fe26aac14507f5353e89882191542328a295c6a90d5a14ac2704d3d9c5e1c7a695cb1b1a5635d43ec4d2b963624843ec832100361312693c03d00720fbca5c44b19a8e2b6c25849ef93de28744ff8d3f1429339e2968d4699830c8c2e94c038646300a65fc7c10ee9325e18b90b68f132e04849473786160a0c44e87370f1229da634cbaf194d288e6b89121047e288a566c093217d033618e859d019a2b3222dc947127e244459a8ced1502116a241c66d09053116336863e984716442a8921697fb1bfc3544bfb86d63bdc6684befa50608a231ec06f000234aa262c4510d0a166426484c50a4218f25eec6f10bf22eca5e7c09308ba44fc91f45778cda) (q (ReplayFast.packedGroup 6 0x45e424784431162200400b827993be28cc13c8996821b1d944a08b430ac224fc5f889471222296c5098a33144226c45398d97021a1864a94463181be364a26bc3cf068a037c54287970f8228d2230c2190422039c06f84d7005d0b0636480c30fa22c2c4dc863111321184160879691331b243e887970dfe1b2435387d115be2d62318c6c90fa22c2c0618a3f0f2a2c746908b590d0613e4699446181861b243e889f90f2e030c3e88e53141610f452386190d922c2c4dc837913a20a8c3188461053220d44cf8901195118c65ac87d109fe39b2230c0c306f227443908b59187a22643e88e5314161b2458589b90546138c1a68a47087a186447e939114aa1ba473088350ec22434480888912e21944329863108c205ac0c88e851eba3d6419a42c196b21f4436480c30a82496451f82c1133e1a3c88748fd96b21f44364870111b72b7c35342c1831e0b04061837913a20a8c1a6883510d60bb415d42c18fa2030c62a8619148e19d436491370581226651380c314512046068894c8e8f197c8b78b6d129918f63a3867b0e2219840e492290c791d1e33d8711096228dc33d80870e22444491486610392299c3a38a9309620694192893329f628cc4088ddd1626197c06880e30d621e0c4ab886f13be26c48f9818310bb10a457a4811810e06944f78a030e2219840e481b30cbe117440885f11b360e7c1e7803f290a528c357833d00a64e5c7fd8561119e2a2455748119ff632b23a3c67b0e2212c43a38a368fef1ac40714747a222277c4bd82f50cf61c4433081c914ce284c4bd80930cbe11740d984b1010e160c46e88e5110246c44d89131063606946558a028963197c67384b08c7b1c44330865f010e38941ff80d10d5200b478a46059b8e23745a18b812126453c2ee903724b517462e88e5a8777069c166400f801e00ba1dcd0eb23b90d663638bfc85233c5c14891df0d9e18fc60c8d6d09ee4eac6b886c285230a4459c43099a42030c3e08309196a152c164847486131b3c31f8f17047253b48ff42c18dfe1b2435486a70eaa1d4c6ce825f09ea0a6c5ac8c46850b3e6414242558e5a18143a341af81ba0c1c5ad417982f2173c2e6880a82f31e1c3c183690d7a202a0b6c3210fa60a643468b631abe08140bd81ae81bb060451c805d80ba019451a405d90da2e041ad878700ba0bc41ac405d970247641ad878709e60174151818503ae204202ec86d05460d6c16080ff170247643c384f3021201743128f7f10da0d6c6a582f11702019415188851eb606041db8a5480bb21b4151835b05822e043c3810923b213cc6a5806511ce0374184805d147e407ca3a40dd854621b41ad82c11a96019415980dd27ee28fa06ecb8106b61e1c08491d909e6221415188670ffa1fbc40588331042218431e8b270b92037207fc065110a21b45c0835b054647643c38f3109e605b42ae80ff0b9e05e46a582c10fde202c41088610c7a0c2451a417981fe2e041ad81811e621e1c8ec84f30b9e202c42282a30566239c0bc87f681ff060415980ff02f3075c3f240ff82f20ee45c091d90d660d6c3c38f31110a03fa0bcc32d05662e04032818123b21ac4359835b0f0e05b42ae84f31e62221443682a3145228fc9d489a10c82060c6a582c102121fbc405882110c2245a0b6cb8100ca05b40c08a0b07662164416918114aa236c1ad91d9110a21b4151916511320b0403180dd11ce05e419a416d91b62e040c091d90d663cc41ad8787110a0ee41dd8a0f22ca03fe44c80ff282209540b6908710b922665c091d906b622643c343bb87722e048ec86b306b61e1c2798f31110a21b415191810766202c4168859108a095406e82bd060e0654000816d289103765c0918123b22214151806311ce037409788fc87732e041ad81810f0e47642798f31110a21b415182b31a960b0418481090fde202c419882110c218f403188e711fa4e740bcc3b9077605e4a8548fd9fde2f9c497817891b72e041ad806503021e1c8ec84f31e62221443682a30b52424c2e790e3141e1fbc405882110c2459446d8d4b05820c2431e48db97020d6c3c385cf23b2226627982a3102109561ad82a3066a504412a8f3e902316fc47347a994121acc50246378c32285224dc683226d106e29490f10c8906061ad8b810b7a1e1c8ec84f30b9e21b431b8b07045a201c40f880b10c20a8c15e877f010e06940c08a2f0aba019451a88850c7a3edc72e842d08a227c43b38947117a29c42df8f3b0026106c24d463780ca0bc451a45bd810e28820c0c06517020d6c15191d9146a21b4178889880cb01940c08b8123b2221418086b10b7a539a2dfc22d26021fda2dec7c717fe1c043dc839f029a3fbc10386ab0a521524387430189720c020c0c1810973021c032c06514710ce68778ada83030604436877f102206942c885990b3a284c4bd89f105de2c1c0c18339146232944cb80a50b7d0ce615188e710da0bbc583817103060d6c7db8093030216642c886250c9219b4321844b1cf206cc8d8887f114e3ee47c2418183020194442886d17020d6c1518d4323b21ac419c82bd05d6277a19cc7870efe06942e2854d065a016c2bc84530a56081c0768332830321b41ad82a300ca02c451c8d3905d20af458381830f922c84043888517021dfc8ec8787045a13cc0d283591016211489888e70972) (ReplayFast.packedGroup 6 0x1bbc8d746379c9a3b344cf461583423f1a2c6d1ad2306200a298c75f127e2a2417d82dd09223122289c93f17e2251c488841985b6160a1fcca2101260fe44ef40fd91c62e040d287830f0e16c42d786bb0d7203f420c85131e9113fe695808289f3435c35444d7957225ea260c239136111de51c8e4b092625945fa8a130b02022c4319521146628e423b82c911ae09b430c83f488ef0c946d3445b957e1f7a0b9ceaf0d0e05ca223cdb9140d102e2f18d7116b21b943cb44098c6e285a0f1c1bd00260be46a08853197a078c0f28d97044a2cb2202c61919610fe61d68b1687eb0fe450389e307ea266a136ca3b13c2266413689b287ef119c0de809305f231e441588e50ebe412a1cdc275257210221c2c09305f20b9214fc46717e509ae1b98bde817b02f451f4249a26613e402c40bd948e186405e8a468173119ca0080b88277051c8d240bd93a2279c9fe899e816f1ddc3bc85930d2d02d6357852909f5028633e8cba813f3fcc51e400984921524223813b070a00241a681a5170a28da004c45b00560e1409d82490a9215ec223809b062a029c5338553059a0b3c0d0817d014200240ae80b507f6117423f847b069200fc85d826a801305ec0be802d005602f405b83cb013e2f7c004814e816f1d8c1cd83f70d2a02dc9238405080d02de2ca847b053e02dc90243f78f9615a439e439b88fe4bbc33440bd82f605f40158763017a0fec1a4839b08fe4c343ea8c0687371d8c2ca857b014e09ac22e858f016e481434a83f70d964f2a05ec5950af6029c04f8bdf0b1e117423f826a8143299c0be8763014202f423b814d0816101c3ea874d0e861aa205ec60b1c8e18341cd869f180d02862c685530b2a1d8c0ae80bd240a11dc3058e4707360f2434a80a1257d11de30a85290a621aba22dc249062a299c166819d2655101682187be87ef102c3a88406870b1544124426b8ece25044a3893f12222cd45448ced04d60aa45408e1d076e0884830851d04e70004735426b939a272c6b5898a844322141548a811c3a0edc741902d20c2147473580370092218411040b58b2a163c05a82ce827709242a88389049215244a6813b071209242ca809b062a1d8c61882cd017a02d4135803d08f60a7c8e88e430a4614c4260863b070909ae09d8315186202d41c482cd02ba057c04d82490a9209ac2ca84470c2a00fc2c783d908ba11fc23b83f7080a2f6ca5e81a102fa44d413987670dd2116a09dc13b062a026c11f878f089904ee04d82490a9209ac1c483150ec61e6c61882cd00f617a427f850309f2135c09d809b1002435c35644d78b2a00f423d91d1097e130405b829f0a620a741c2c6690d290a760d08a66847f0e247c3823f1c2909ae1c4831512a9092604d83150492021c14e826b07122552135c44704920a74247876904d6029c04387210709110ea5e82ce84d71da40438a3304d6110a237c25f20a9110e51b876912822e045a18087034a0acc1ed8a030f0e1e0c2ee8970867f1e1c2ee836e84d74d1415489411702069451b87831e6a0d7c35c802711622684501424984d6152c1358447062a28e426b876912822e04124834d15f20dcc26c833f14061e1c3ad89b8867f1da44a088850b8a272415483b71d8a0cd42f880cf0b85092650189c70492016c16742498ec6284c3b4893f173e2cd46bc89411686123c2b2842d09de110c15489c90dee09242378693067e18fa124c249077a00fc3d284dd0dd237d2237c8130c6210dc51744438ed224fc5cf8b351af225045f88a89205a29c4785880f0fe229dc45588b70886228430c809508dd271e3b4894116863b924dcc769127e2a2459a894117022d0c830902d142628dc5cf854f0f0e1e0c0db934a93432d0c2b090271e1613c422144d7888e1da44a08b43089a17145018389062a3b92226c38924ea364a135c44704d60a7451c87211c96029c22687d109ad25363e8927507b1135e18a87691d8a24fc59a87a7073e36fc4e4444d8ed20e164a08a3714062b94510429d862a166c03f8459129909ae223809b04d60e149b583151372135c11d8be884d7111c04d826b1372135c1b9829d078651c2135c59b00fe2684995844d0af2141c27c826a89af392c18a8769128224fc5a18b81166a135c1c489b91f8e30c402d807b1472271c4f7c5c52a3d271e3cd8b910f4e435ca5d49b98ed2392ca278a3889af1d8c3ea8a391d8a1e9c1cf8409069a0dcc26b49a1862a166c03f845926d60b44618932b21d2113457e8578930b0ccc19d80fd1ced25c681b929a92ab1f141ec879702be481c11f444785f62552208c5c90d66111a11fc411047e3e1a4aac09b132d25369b582d115f211342bc850709f2306239ec73d007d251633e847f14c524ce336950e925f19e4423cf4f108d245e3dc87b7270a391a47ec701241649ca44cc37326ae505c723438786260eec34181a7070e2bda400c66f08fe1994321817b14cd18c61558aa684c719d461d826317110e6e1e487cb0735135e4e189d32126271a086ca1518f225f200bc3cf068608441a280df005e138c6ca80e7082611845db8d9b010e2a1435387970dd21c043e087c509ae18c42e28d7109fe140c5188a031b2a299c3b28947172625045a18343042215842b1805b021a425416780170b4a0cac0d381f51211005e02d82cf05d2029c9cb81ad0c4a)))) (q (q (ReplayFast.packedGroup 6 0x8944cb80e90f8e28cc51786b313be096c3c18959125a326437487bf073e0a0c4ae87fb049608c4179903c849708944cb80e900ca392c3e38a33145e1acc4ef825b0f0625644968c990dd23184482877f09c614dc27489f1243228c440891a08463019451085f713be03a472587c7146628bc3598225132e096c3c18959125a3184141850f1932092c5018d3f0a72231c464880f1532095c1b3818d0461092e0328e4b0be208944cb80e90f8e28cc51786b313be096c3c18959125a326437487bf073e3184141850f04d226c4482887b0aba092c45689f7091e0c2c00f80cd12f5096e112899700ca28840748e4b0f8e28cc4ef8a2f04d226c443d85f1242e284c2e685cf09461ba43df839f0eb2092e0328a210be617dc112899713be0d341b38803101e3fb412d824a894701945108a130be617dc2e785cd242e08944cb80e91c961f1c51989df04d226c41418ce9069a0d9c401880f1fda06e41d4824b870a25ea112c24b044a28bc34384a31362069c21a44a380ca392c5108225145e277c251895711de018450144a393be0d941258225145e1a1c4378cdd030610d60528640844b092c518806501d2392c3e389df0c32089451989b114fe4fa44ab4225886a060c1258a3103ae019451080e91c961f1c4ef8a130bee17cc51986b3174208944808ac506ce0da4582895910e21e0c40785cd100510d618d824b1462075c0328a2101d2392c3e389df142617dc2f98a3320ca089635986190f0a1a944ab89591026203c4828863125a210c31888c724322e8444b8431086a08948b942c9834e19ec5a08ccd0c8615d425b81608497019431e8e4a81df018c548406581d2277c3bf80870fb228e464089c901de1a342ac827d1362019443c87b123a503be64089c9010e03a43bf87d90fca09f42ac40e98be203bc5ff8e4b01d232044e440e981de17c45ff8e4b01d21bfc2ac40e993be03bc2f88bff1472392c074824b132e357c4d882eb00ca0b2443c801129b21d6a125c0ef0be22ffc4ef8355147203a417982c9146223dc2ec827510f2092c3aa42c9865a3ec46ce81b31e2a47dc5fe887904971ac491641eb8fda130a077c9df0ec227241aa824b01d217c45098a3301de28e404387bb1a7628841cf8a310be639d41548997191e26c470982eb25d2255a077c7611392092c4ef879f1c9648dc76982c90aae31140778b2103d645da164c7610f3e392c12589df142627243bf92370dd23b4c07486610592459c4ab887b0e8e3bd461242c989b24b9a125c0e90be21ac451986b3145e1ddc3ba86410c7e092c0f5c889010e152c60c801127560b2425181ea911317c472587b718321c5c878424b9902092c72540e981d21d863b08c811c951d862f8824b8f761edc1e787170ea103a64ef85f113920d541258e4b147203a41d386730cf619b45198997145e1d6617989f68497277c4e48355010e288452a8a3114b61d64913824b0ec216b444480ed0669296e51889df0be218645178bff0d0e535c5194a558be219cc33d866d1466265c5178283192233a23acc9df165628cc0438a2114aa280c3ac8b5e94ab284c4ef83550be21edc3748e750552265c5b794e913e128ae1738325184928a6927872318cd289e5e584670dd22f2435481b31775286e65e858793e254645184051a58a394c9648b870a96161c9ae8d7104224b6402883f100f230c22c3ce530d9e2a1436a8e3b01020fcc1f8909521ae44d2002d2c5170e28cc51c8549144e28c44f88a2b25922e1c66f8a1b147e33c42c38005145128ae96292c9170e392c51780050b0d289e51889f10dd618949649519166628d21f6c38907da1e6a2c3d2c525921b3c78b863f08a6112c5ac85870a563d9c11a8d70841b178c6b885db25624a8410648998bc635c42ed820f00b112f618384bc8a831a3c2a084c8897b063c5aa42638cea1c1c1319302881f2a743e48c97291a04ec2cc86971b5a0f2c20784bc82770c5c3e48b7126ae226409d9210941717c454e49f98f8e23f24fbc6b3050642a2499c6f114ed174e06187cf062e0e2411f911b02320f62206c3250ba50a5e6da8db6810b0c5c7058687250e007414b80851fa501de18e80770da61b441ff87111a362c4c7ee4161881a058400e893300ee12d2030c6870c7a01844e8c641033644c24e3d07d09521e940d986e924a126e647d923282c3069c343831b199a05822b5c9c71a750ce633683390cda325c5908e0d222639144dc8b370ad63b024e3c3391b5926e63368a530cca391c6254173902e05ca4d9c03d00720fba207c5290a5a103a20ccb0517e21062146c28d0c8126865b3845307e525c617c8abe92ab0c847ce452388a23faa25dc7c715d212ec2919302929b06f455f9029073e4e1c51c48b1843244c234fc0a522661a7a455c31d10011d363a684ce818353a42cc80c301824b7a097c12f0b6120ae03f8d710f2620aa280c50122611c3601e870d1db517ae2ab85ea90570c6498f480180fe4bc489847638e261aba211c423146627c4a81897b13be265c0098c688eb725ec509809308891d461f7803f27c61eea0cfc5791ae2067c898474d918229da3a1c07f0632069c168473da26207245324575834e449418d8b470aea0b4237bcdcb12491b968c391308d3f306432246478d02191a0c5c18b06d64382349c19923a9175608585d48c77) (q (ReplayFast.packedGroup 6 0x41c19f40fd96862e04471917f0ac21e1c2178107100e200c3f388bf0a8503a63438997144215743bf87a312ca258c4b38d41197a027407e892d211e45fc2b0817513623e04074429f93e233c4509421d9aea27c4191855d010e1f247e18a21242e45dc509802114623194233829f11ba238465688e3122210b421784390b6216bc0ba804501f6132c3f487e717821a7c052883311860874933832d006502c62ae8011144217240588a39094612ec24044a38f921a146cf8c97094502c64bd8a310aba004451085c90efe1c843cf8ed308e6020c0f4868501623104010870519ca26c41a691d688e727c42ae801108e62882058c57b0aba0044510928712aa02c451c84731885130e043855d242e27c469f8a2f12f6124424084bb13be265c5098021193e0f7c4708429146112ee2ae84b7a91a3a9c2d14481810e157490b8481094700846d14491810e28842ae921713e234fc5178721092228d44aa89df02c221344d844918aba485c69f8a2f0eca34544a0842d18c62e049e289b083c727c42ae897b010e288490b81e3146a1d941888941128e33845a189110d7623c459641e393e215744bd80871442485c0f18a130042237c233829f1a4a23ac4958957195a017c3108f810bba2f020f1c1d7010e28842ae921713e234fc517897b0c9212040f1895721261e0c1a686b11d4e0964533912703a63eaa240c97b010e28842ae89b1109a3a9c4ef44738b9234fc5178a3112f61c847698cf1142611ac6a0856315a602140f1899688d728c46788a130e423b4c4ab896521261e941a6839f076e27246ca8a66867f0edc19f445592ca259c6a08cbd125a23c47c08b2c822b04540b344298cda1d021f2c8cf10d63ad21e8c92f0fb23bfa073c0e706890cde4b188e312ca35042e5856301f616c2198cf3d203d0b5e50681a5158104e600982f5072e0aa416b81b906620cdc2fd890b02a6023c09c896a866317e437885350f6a0cc43148cea83731bcc0dc8cc2866f29dc4078813052a22d4546861b114211cc02f824a85af17d4685428d8b32361212dc4ad09f5092e5a2856483d307a405884fe8463021c38886610cbe11f423c84fb044b099c23541178e0e53e44d984ba82031f1c3398707177a040457485690c1a162c4fa41018f8e2e22074c42f01dd017600684812649008e36d94e0804300842f88a9d1c96152c2f88021153a392c0088e1b1392008c0798856804700842f88a9d1472392c70d8023136201942f88021153a392c008867b1472386c4e4805d12c62a0405dc6e91a3d008e51985f100422a747258e1b139228e41e88a2f0d66008c1a68af90f0a13644a888830176401c2e140bb8be2008454e8e4b07a228cc51c8a2f0d66008c57c834d1c3627242e29469156d01968fe89c88047021c51c8a2f14660b5c5188021062e008c33c93f9059a27c402d8183140610f45a78f008047004404380f3062e0b34971819902f6045c75f40218be2277c07480651c9628843e38225132e28cc14180211256255c05d9217142617342e785f70be6040451782690d66326425989b10f0a1ba42478367100604f470b87bf101e06e44bd839f070a2ebc01141018462019451080bb142617cc2fb85cf0b9a00844ab889d13be08944cb80e91c961f1c519828313620d9417f8f31020108c60328a210176284c2f985f7242e173c2e6802112ae277c112899701d2392c3e38a33050622ac00d897b061608c43c283671006203c0dc83a9070a21f45c984c5004508c6112899713be019405d8a13242e22ac4bd830b144217cc2fb85cf0b9a008444e80e91c961f1c51982830d761e04080c80307c20ea440740bb80ca284c05d89f1144203a472587c7146600844ab91b513be08944cb8f530be617dc44e85f10f061e1c35d83690fde200c12b883d101e0bcc518915707ee055a05dc065144203a472587c7146600844ab91b513be08944cb8c5f1362284c7a985f30bee17c407080bb0f061e1c4bd88cf0d760da4544880304ae203c93f83a9070902ee01089570d0a1e0c3588bd50c7e3c1c50140239dd227c2010c0e900ca392c3e38a33044a265c51089df0be221ec1188a130bee095c518824b173a1ba43df839f051a11544d8802106aa0d9c1b489c9153249fc27183850a79008607480651c961f1c51989df044a265c51085f104961ba43df839f051a11544d8823104ae284c2f985f714621bbc4078837173a3504141802104b6008c5bf889b01760f944bd81011156547a12dc02105062a6412d86b92065008614180210d7640cc12d428d80ca392c11882250be2095c021824b0dd21aa410387bf073e288450985f30bee03a43e38a3314621bbc4078837173a277c4cb8283242e16b42e685cf15320d9c12d889b110a0cdc45889c884b70f841f2830b02ad092e50985f100ca392c112823104ae28c40218a210be617dc65e89df132e03a43e38a330506092c90b85cd0b9e1a8c4f884670cae06ec407880306ce360212bc66d0e2252a47288d1b1bba034435392d3039d092e4ef8225132e0bcc0328a130462392c65e887b13be08944cb80e90f8e28cc14185f10496095c1a683551392376438c8a310cda1c446cd8e511a360f3c2148d59256a4b4c1464257a7da0f82125ca210be617dc72589970be20e7c6cd8a31198e0ea424888128463284c0328e4b0be2) (ReplayFast.packedGroup 6 0xc8c4f8855d043a03e451c8a13004203fc51980851a1e28845188e1b0aae17ac9d58c4481ff1f4c77940fd8aba0044518921701fd03e6074859700ee0c8c2ae8f7b0ef60874008867f147228840428a3281d3157407c8a211c3627240438a39002203a44d8897b0aa2284c01085a3196644944cb40f981f228cc07489b100ee157404284b7147103e603b80e913620c5c2ae897b13e21c848f284e7171a28bc7fd80111462265c90b8619002624245a68c5b119e23540c181870d7a22f4703909d217a272499388c681d300742ae897b00ee27c407e8101147203a45108e1b13920d6c180882710f20acc2ae8a211c36489c4e4806907b60bbc8f190591d060edc724886b0366220c5b18d7d132e30d407c8e7702b220bc41c40e980ee03f44bd8069211e03a446c8875176a060c74c410180ee03f43e9855d01d2263c53085a281fb0acc2408a33056625ec2ae8a39010a288470d89c9244e0c0443c896305de100c1db90591f3641ba074c01d12f627c40b6881880ef15744ef8077136203a44bd8ad3020228e408b8e1b01f905867fd8564822f15743a78a2082031574043817481d301dc0748a331362277c2ae81e10f8e040408b816321960bac5188161132e239415088811299045e2ae8077136203a451981e10202021c90b87c713be0d944f88a2f01fe28c427e8a2f1362277c4cb82ff13e20a847948a310ce6045a080c7c70202165c4698acb13920b9c180887883c328e412580770425058e03b80e9146626c44ef816303c228e41258dff132e0eb44e3424b80ee26c44ef855d142600840f18e1b13920c0473f41e3971628820f0c7c702022bba0b1c07701d228cc2ae81630202168c4c7416392f626c44ef855d02c6386c0bac84d1441058e51c89b113be25ec07ecf8b139101de4ef89f10aba1dfc07e817502c60b243368a33132e01dc51080871c3628e43ec89c918162c944bd885d030621520bac0fd13be15740088a21242e01dc519867f02ea1f1c907898f1816168c56589c905ce0d5443c8b81209237ca0bac0fd0aba0044510807713be28e4519867f146205d400e855d12f6004451092170c4a27c4925936d05ea265c009839703c2214443c88b9121a258c0f29029254614644858277055a091c29d41e196862e048bf87830f0e08bc7bf41758aba004490b8a21014e4bfc0b0800311b903f615989df0aba03f40088a311442485c03b8175147228bc4f886190a4a15747fd890918b62d3474388cf1a821afc0b78b3512ae3ecc48591830b1a50dc1d7880e82eb27c451780ff146615747fd87c7241e265c669897b1212004c1858c5b11aa0e5c35e86bf117a009c44340ff9426008465740fd8aba03f40438a2100ee28cc3e394fb02022ef418e85a281fb157451789df147203cc51980770d66288470d85511392008491840e993be1c842ae877f13620d9407e8a2f1ff609a453f86b3132e255c482886f01d218b43ec93c90ebe13f449e40fd9362277c390855d0efe05d407e8a21010e386c51c87d9139245dc07f889b1e86265c1928ad302a905d64ef89b10aba004451088ef12ae2fd410981618042548207ec0851472277c03b89b111de255c48280e910de35042e4866d0ac210b475891f281d327c451782691a5a265c31e8a3080ef17244f8817501d20c743908085147217242d489f10aba05844cb80fd142600840f08a310cda078c4ab8d410ac210b403b8c4483c719b412c8f2b0e2237720f0c5c918ca32ac46e40fd863a4bfc04e89570f0e0d3414e82cc81d3277c3908085147217244f8897b003a120426184911a7e265c5178013061603a4518827926da078c42984230dd21bb437789c90e6e0e7c78d40e98e4215da042c5a90aba02144ef80e9136203f4097c84d12f503f607489b1010a17244f881750efe1e7c39087d913be432c245899681d31dfc3cf8721010a1f642e489f101d2334c14f8d3f14622bbc51740e98e4202144ef85c913e215744bd8d3f145e05844cb80e914623b4c22a8c1081d3172469f8a2f0cda1d0446a887d12b24a8c3c38367165902162e489f10aba03f418b80e912ae350442988bb025e25ec23989091ef619b4847856123ea168c02d842d010a190c360899703060be422e801327f2079c24e834d06e61c9c62989c8825f03f4074895713e2078409786870cda265c518809d053d07862e4817513e103f62e489f101fa05d669f8a2e81fb03f4097866d1462084c14f412f8b9227c46018a1300420a7c6868a31227a43cc85c8fd70dd2394422e8dc70c0a237453b88e3025d03f64d885c913e225ec2398ad31a7e158c0f08a2f11b21ac433688750f7903a62e487830d6628bc3588787069a27c42ae84b5062e265c074897b016247d43368c45085a1b049fc845d00b6092a074c3170b921e0c3598a2f0d621e1c1a6855d01d2165c14f8a310cda31149008c0f0886112499540e993e21dec7bd80e9053e28c2074c55d0022288451892170e423b4c07485f901fa23544ac8967211e45fc2b087830f0e1e9435d8107076e05d4764836f054a188440d40fd8aba0044510921701fa158c6a0846a81fb28c434389970e423b4c48888f1125a3e042ae80111442485c07485f90bf603f44b187a502ea15846a089570bba1e1c0838a99077a29da0bac687132e10bc21c80ef136202744ab87871d92))) (q (ReplayFast.packedGroup 6 0x1c4425843d99bb60f62262cdd1005d130e0c18f6289770c0c817436386c60af225bce3d17c21b1c1c286a7001e0d1225ac6c70d52344c3539243265909ce8528fe8808f011c78c4221974a0aa413982208953117411144a78c562342251c07f272d12763cd8f930d510e0e38087c30d92322c958838315be38a2248c5890b05122e88a8e46890343744c244738f8a44545e18ace88d70e7c9a98def1bf911861bc87c5078e4d5c3dc8ab32349115632986570c3e11b2221c7c51c3d102e3e2840b0f8a4c4a21cc9130d4d10d61b982d3059e0c4c0d644118f9623f2206c389188d0fe6533821922e908362f2820c87cb2a143c892ba828f3654606814702220fea1eac153011e02b21ddc62f18ce422c7c843a1821e42521cbc56321921594277843710061f9c1538eec870b44bc22986e4867f252c3fd893f1512250444283a105520d546b18e41066606cca1a4331a31a14aa180c0dd24810bbe150902c801f085c1088461007e135426d800e8593144c3b542b58626015a152cf9b186d0a7630c86f508ad09de3ee8dac84df46ac15582de84d3041c1b742638c421f9a125c4370c5618c441a421d98d6297a10dc93f17e2251c4968f2722c235bc7ea41ab812e0b8409b87f8833f1da449f8b9f0a9e2a6a03ec451277e19bc3218bd5124e086c2a581ab11f64934374807d0496067c2bc85070bda1c4410e424b924e11449df866f0c86086c0d586650b3218dc2cd845d146a4ab43b4893f17e22b842c1421d8d62171489081131eda1f941a489d519c6274a03ec56d124e11449df866f0c86086c0d5924d07aa2f5410e84c9003601f47f8421d989e1ce42a2421b88a244c40d0864283c70a6454b83f2822f19cc7d88225189a34dc6498591022e2bb20f0c68d081907462b48d5d1aa1061e49d8ab082eb070c1d482de82d7252c3fd893f15120eac78183e282c71c945ce812987c204a41f44127a2f6194c403816b210d02be09380ae82b325d44074155a2b2422c614413b843236546a98058825f0fdc51d4117a90a2db2037cb3b00de2622080c66d0c0d03fe0c78bb481fb07440e9821b04de38f207dc4cf20b503e69cf8ca281e7132c89940e98f8e15c45a5870e81c3156c6ac40b7a2821582058c04501f6036a042c06915c901de0108e1c80af0eec5a3844f15f1010e2ae877f00ee010c51980850d0a015c4d880b71472020c72a897b15a60a84177815513be07a405887f31882008464d83e4816f015c4d8808500ee15740438a21016e255472a812f13bd02de02b8077010a02dc0438508816f01dc042868501e5015e03b80850d0a015c07980b7132e010c03b80850d0a015c64b89df0aba021c90b80e112f628cc9b680a5086a18fc0c1842d072a470c42840b780ae01dc0428685192e010c0d382c90869015e04280770d0a010c2ae877f00ae44040d3831b07761f646f08af8810b03a42ae8077010a19e40088a2f1462186490b80430efe4f2434880f90f92523418b813b016e4b7c62089c900421faa074c077010a19e45178a310c32010c348899714661acc58089b0810b010c5198a2f0d6601dc2ae877f010a004451893c9242e186407c8c970f9226c458080e9132e36bca6640f9808628cc30c86b300ee123c4ef8783229a48944ab8959086e10fc15582ad0c62241465e892d0fc2232c232883f0a7231843998281112d03a630c86b3119e23546a08835158a255c5d082b50f1502160428a21008628cc51780e9004203e42088a3881f301dc079c63d046103a602180770efe4c8c1e84085808601dc3bf808707a2010c0438a390aba386c5198a2f0d6601dc5098021282625944b18bf51702327c709936312f5010e07c82a9139201dc3458085199603a44d8831b132e164c6a2855d01e628c497f8a3925b6277c0218a2f2286464c1be86e91c56299a021c55d00ee1a2c04285931a8a03a44d880f319960c6c021829d0c8103e62ae80770d1602142c98d4501d226c407980111442485c665831b132e28c497f897b14724b6c4ef83ad12e221e45c088e704b2453c30c86b1145e2dac53340e980ee1a2c04285931a8a28e496d89df075a332c17482b302aa0a842548ad31eca2b9c9b6408581f228e43e3855d010a004490b802100ee1a2c397877701d20ba44ef897b142615740088a21157a024c64f8ea1241e2374472899726da2d0c4718881070a547c2b085af0b620b8c1d5805f00ce10541558e6701b503e62ae80850022485c03b80f920d22e6c7b289df063a265c24589b081f30214509855d0022485c01080770d1625ec1fc80e9962a368a042c55d01d2485c0108077010a03e451c87c7177a3bd407e84a704c6483c6d140fd8e0e388a07cc08513be03a42ae8a130f3e03cc0f189b0810b03a45108021142601dc3459069162a2b4c84788cf17e20212074c55d0042284c03b80871c3628e407989c913620c0446e8963123202168348ae280ef157403b80e90646021407c89bb002103e603b80850fa6157407492171ce202142ae80f91ff628bc4f88a13004203f43398a78810b01dc51980ff1442021451c87c924122a742ae80f9145e27c407483231f8642dc07e867b0e224bac2ad865c81ff28cc2a88a130aba386c4e48087147203e45178ffb0af60084a0986b312ca258c4828d4117ea2e04316856506620eca07cc07701d2) (q (ReplayFast.packedGroup 6 0x3d944f89367145e1acc5498a31007227244ef8b8312ae241490c84310c3232145d089511106021c51089b129e2062474280ed2749080e51b86490072033443c82e6819b25ec0218a030b3a277c01c89c9170203744d8831d019a22ac3bd801f145e1a2c5c18a3283ef25ec32480390f8207dc43c88dd121a0b9c8658f652a42161c2f88c9083ef1f044818b4310da07dca6c90cb1eca280c7fd8a2f1cbe48620fbc7c1018619244ef8087007227244cb817325be28bc49889b083eb00e45a441d3818606c651b8147808605162a48a0281d31bac1c540bf83ae00e44e4814501d215244ed8a191cea02fc1a687c11fc503a601c8bff0e02152407441459d4e284a09dc9b101ba21e2096c32116a104462cc86850a4503ce318880681bf030c9018cb881ab25ec5098093192a033e01080b5993e284a024ceff0cf21f4c42340398072012451b80618086280a02cc217219a0ffca56404980b2299c0308e090472030c01c8e1b01aa01242e2879b0afe0d343e08a3913be0eb45fc8a3312d61fec05a915307c20a0c4cb40b59472277c5fc896b0ff6259443d886f075a26c43ad8aaf054233741758477064a06cc0c183e10cf64852024c0d5007201847048239016a0ae42bf87c11472386c510832d13be01244d840b580c200e470d80b5019e1f045188eb701c5033e26080d50072386c510832d147201240308e0913bd012615082eb17f212944528cc512ca258c0bb886f11c616c42d78049025a10743f3883101620d8c06d40b581aa00e470d80611c1208e44d880c30542033c3e08797069a02d206ac0391c3617c47258d470f823f6a05ac0c30542033c3e080b4819f192451c80cf16ee258c24940b582e628bc4ef89970c322cfa030c039016a15fc15c86cf018608e402c8aa30dae2a142e281190226037c70d83d92662299c1a486a100c248445798add0a16351c2f88a3301ee1ac45108a310222104c51780f30c320ab4431881b125223ac12685b10b5e0354272874c822300e40618239016a15fc2e2805915462a1453386cf0dae0ae408c811301be386c1ec933106921a84030921115e6351c2f88a3101ee1ac4510804101e728bc30c80f3120a218c90c8aff05420aaca0a898911da3fda079c8eb0b5e49bc30c88351252240420a84e515fe434ca0a88911311018670d839f146628e4725811126a61e9c07989630276018446b826d05420fd45bb80ce827748ac24641119c9612b47c383231b45037e1128d59068d02d63e787c1154602d4350874a816b01645518a8514ce1f3c3e08239018600e470d80b5007a12b407986de816b1e3c5428aa300b200e405a8217007e037c088834500a607da088c7cf0f8208e40618e1b14ce03ce2098a39144203cc93780ce81e7018422e8a13207e2fda067ce4b147211dc24983fd12ca21ec5fa8a31142606c42c08f2515a902d601c8e1b09f610ac3574061a0ce197a02cc0391c36003410c805915462a146ca8ca30226037c2bf8e8f0f8213a412d40598072386c2ad82190472030c02c8249226647248ba87951c1243c427a86e90f8228e44d889df04260a841d682eb0b262b9c6618d3d26da07d46c3403980c202d437485490a9628848988d95181a0444067803925920e045428a391eda44cc1a584cb1e12258a01cc061226230342a58d95019e0d340a38a210a9202d451b8021007204ec54e8a39028a03cc89941458d62368469140f39472008437484cb040616d201cc549146e00842a58a2100c244c46068d95019e0d340a380b50dd200e43dd8a390f46258c5c088e309fe03cc2da403980c244c46ca912f043241142a48a370a96303425f8111069a02d437480390d62375c7f885050fb21c440e98579059652c407e8ba7028a1e120e9ca37226216642ce856d0ee627cc16887850306255c482885307d62bfc517403980c244c46ca837b0a9228dc010854b1442303408883fb0076033c2a69133070a132c2da88eb17ea00e42cc859d0ada1dcc3b7848713e60b448cc86650912284a01cc06122623034067854b144215240109133099616d44758cbd1b2a04441fd803b21e212fc1c28039016a1ba42bc82c705961deca58865b03a62e9c2c3413b981a3654088813a840722a43d141b1a0520b8c9fd89da828b286c4ab40b580c2029671e913080c344c40d8854d0682152c6aa802b0a5601849649353016a080c38980a526a902d62a48061078e152c51c81b11442033c57884cb1c9616d447189631a4501860d883410a9615346aa802b0a56051427484fb016a12b45ff838100c106c61cf854b04e244c410c8ca30a9212fc12b8059226647249c2917509ee1ba49a98add1aa628e40618e4b0e3e1eb4622896510f615243ad8aaf152606cc0d84257a262328c10c8aa304ae4d4c1e3837703fe2a846eb87132791095e8988ca315461ac41a6854904320034138854b073e0e742838add0e2e02d45ff8061a6aa029403082568a0f28dc0109421147112fe10c912104910e063e0838084e31534138837327f2328c9cd4271847228dc2a6839f22621524651834d225e0df46a786e904e213a401d83cf14721e944b28963197a2e0427f9133070a13dc27a8a2f0f0a1acc519827d091a161c2cc93b7097d13fe5eb8a3689d32a7c840413b873a04ea0d8d4b11fea526c0d844c98f0a26c41b289de8963) (ReplayFast.packedGroup 6 0x10c010827d140602cc51840c1827228bc06f8a390212284c01c89c913be0e9c02680bb132e0c2c053872105060304688852f174a1e9c299938b0dd229dc4078e4b027622744958f43207a23d44d8829518c214dc4f88679126a19848d992e28277042401c8a13009a029c33340c180720424509804d014e030209cc0df147200e44e489df074e013405d89970616189409c813b14663b4c9c5828312ce25ac49687fb19321cc41f0903d22b213b41aa9314827704e451880df1472042450989df007227240618a370086008450180b39e5e02cc4b288df13e104e606f80bb0072272409c8a3309ce1f9209cd1770cda037c05d872106121f62084c0bb0212382c09c8f7d1406010c23a8a36827302ec4cb804d0212382c4f8801301be28e44ef830b007227240e98ed31a2225944298278821300e44e489df01be28e41d3804d0176265c1858a2f021228c41d781d314663b4c1418d1112ca259c4b58cbd125a1fec5e68c990e620f9c81e82950a1a054c4074109945e00e44e489df01be28e41d3804d0176265c1858109244e26c41a7818f25ba0a0c5438a328213277c06f8a390176013405384e70ae628cc2a480cd932e28bc01c89c9074e27c43248a031ff6154406640df81be152406f804d13be02ec4cb830b014e00e4509810929f624d451989f1002604e40d98ca7109e2a2461241398212013450980930952284c02680a70072160c47288811849042650980df0176265c02689df1462042449083df13e104265188039139201344ef80bb132e0c2c5128a2e81bf01340538a03008628dc3e087770ef2037c2d186790191037e05d8a03008628dc06187c10ef21ddc02680a70b26037c50180430f9a28da06fc21f0d2d033609c8a208177277c05d81d7019a042451c80df0a92361c48a8a03008628dc0618a33007227245178a3100223b4c30c8a211a2225944b389051a8232f4431892d12122f1c15881d88213037c06680bb009a04240d880ba82131e7c51780a70a921f041308a03028627c45188619021243ec62d860915a504263cf826113e2152450187c10072272435887950b8a2e3a06fc0cd0176013405380390636037c51b8549140654b4569887316a604243cf826102c1042602680a7063600e405d80df146e1524a96886b018628cc4ef89b11b1228e206fc1470175033605d823d036102ee06f80cd018628dc05d8a130072272418d813b1455037e06680c3146e010c5018021007227243468a13017628c43bb828d0f8e27c451c918b1231033605d8a13009a029c01c80ed184a21ec4b280cd271628e2066c04d014e00e45098c2510fe229c05d80cf146e032601c89c9010e277c02682f5055203b45188a130f8205cc5178619229102ee31e80ba8183199c4b240bb942628e401c89c913be0e9c33d804d014e309443d89652172344405d8a20809b277c01c89c912f603340268f650182284c064867b09fa1f0451c83a701be259485c82651441037e066897b009a3d940648a9301be3fec51780c1142613f43e089df140619ec6a0887b17ea15842b2810904ca04f20a8c1b3155d04f651c803913920e9c33d8a211c962fdc79e845d0cca06cc3da91d3203e2baa06fc0cd12f6013406480391eca2a4c3a440c9818203344bd804d1eca030c4ef8039139228c40fb8a39074e3b4c9c58965197a161c34393672711030602680cd018625ec4ef8039139237fc80d823d14621f045178a390c323b4c7448d10809b03344bd89df007227244cb80c1009a489c4d8834f05fe032404387c103ea1ac407680df0b2e07845188d4d02e628ba06fc039019203343e081f7031228c2064c04d011700e49eb404d8182280c06680c31466277c4cb828312f600e44e4831d01be4d8c4f8801f027a28e41d3804d0b2e4bfc7bd8a2f1ff60aa417981b90aa228840fc89051a8221ec431857d20524a8c100861b0366022c6fe80c901963d4402d81510282159c1f3858f0aa6171c44d865909f63a144428e2c83f322744b2903d07ce2e944858eba809b00e44e489df027a28e406680c312f6037c9b1831d0182265c5198a1303f211d44f88d0d074e0acc5018283145e3fec1018a210472233c46a88d9166a220c1578ac5125a14cc688852f0afa00dc40486e914ee21844198d4904123f9c5ec875f0c362614109804c84732884141877f0ac215942e2810900b608e468886e9241a1e44167423992ca259c482892d0afa23cc109c5371dad080e85c85f512ca0cdc4828d4117ea15f47688565100e3cf48a841f9942600e44e483a7140645dc7fd911b24c217145108561155242e209ec0cd01be00e4074c7c10311037e066897b1462037c3e08cd303ed037e060897b019a03a406f89f1002228845188997018628cc4ef8039139228e43758d11053e259404e92fe81d303340618a33146225ec96f87c116450306066897b01d204f44559363018103a64cb80cd018628cc4ef8039139226c40fc8a3101d228e42a481f681d303a47a141f9807225ec2ce80ed03c3265c06680c3146600e44e481e1145e19b465f87e483c3277c4d882ff007227241a7922705062dca0c4d3f103f103364bd89df146e010c5018189019a080c44d8a310f1a265c0218a030b3a00e44e491e1146619cc6a287e4831325ec51b80431406167419281e117da28cc1dc80431406))))) (q (q (q (ReplayFast.packedGroup 6 0x124021831716fa284a041c97b00ee075c324805700860124008848f009a3304455869680ef010c956808300ee28e2041c04d0af6020c51b80210022119c01c89c9132e25542028a2e81070134964804280ef00442bd8057009a28cc6788d0f14420084030d25d146d015e02680490fa6357c0308057132d01860218011091e013426b804880af01840de801100ae021c024804d23ca010c01c8a75147227241db831709ce0be41fb8409233d01860268049062e139c5184057809a010c0248a75062e139c0308a39018628dc0108011091e2ae43e98d5f0072272402b897f133632cc50b4057809a010c0248a75062e139c0308a39018628dc01091e50072272402b84090f69015e0308a39144200448c48bf512ca0134021804914ea28e40618057146d01860268049062e139c0218011091e2ae43e98d5f23ca01dc030897d025e266203bd2ad008501860618a370072272402680430022123c0248ab914ea1f4c6af82a9062e139c0108061286225fc4cd8a1711ca0be4049888105c21c0466c4061818628dc02680430022012453a80210072272430192ac8087013402483171406010c51b82d9071201841668639201d01865178049009a280c0218a3700220e2418b8bd90c32013492e8049146247e42e94057807201dc4e44049809a015c024808323f2022a02bca3700ae0182041c0bb00ae0124008848f009a00e44e480872222030451b81a5008626ac4c882ed01062f4433680b302010306026804908e602ac88887c9010e015c3888dad1ffa03849a487508177012402b8011091e01344dd8d370646168c4fc8057018628dc0218049009a1f4c4d58a39017645dc50286730efa00e44e4835b05460044247801d12ee05b42d18c23282a26441828cf68177013401c80c9139101be067897a80af1524024804d00ae2a4c33d911123f228e40378a3680af012402b81170099015e5198057009a26c44cb830501163a044bd4057932e013496480570072272451b89611361015e02b8a2e8157122c23940578a92013402b87c914721f3c51b80490cda3304037c021009200e44e48e1d12ca258c43d8bf501ba26b44b78bcf0b09015e4d880570022123c024804d0cda3304765917705d200e47068a53036626c44e491f71472102c06a8a3680af013401c806f13910126026804900ae2e34043808a80af015c024804d24ba28dc0108049010e013492e8a37147200e44e48ed313621e8c25c896280af3dcc024c049028a015a037c87901ba4b2451b40578092004402680391392280c4d88a3114264b2451b802101ba256a024c011009a00e40218a370f9e28c491381731cda28bc2e28e86802327c402b804d00221f2406080490d2219e434580ab00de37b496f8a3700860084084406f81820044055805700921a2c33c8691009a1f2401c89c900de020c2f780bb019a26b44b792c30e51033605d8109009a1f244bd8abb142502ee505804c80df01bc2cf8c088157033400840838072020c51b4049809a1f245528b750091020e02190a680930134505804d192e012451b87c9096239b464e810880af013400887c9010e03046ba86851b3e325c02480ab146d012601c89c9008600844ff8977135602ec64f40118182013401c89c914720124008808323ca1f92008c03913920edc0268d75064246547058a37008600844ff89771b4a2c5c49b8a211356015c00840498182012406f8a370182018206fc04d007227248fc90b50fc90126024804d002203a406f87cf0bde392c0848dd5193a39b2084c039139227fc4bb84470e5103a60248011147200e44e480c3146e392c02184470f69012602680391392164c02490cf1a6a1f92024c04d0092164c01c89c901be04b426987e481bf28dc0218612818303044f880df01d201340888c93021216642698d2b27910446045804d06420a32084c04d1dfe1f3c1e840e981be28e4026803901d224d4190831700c903a606f8599009a324c074804d03d2241a074d2c90099037e2cc804d192600e44e487c9291a34e46e28b1b05d203344d68a19132628544b092ca819b3a9c02640c986420612060c9f1009a00e4060875d126a1f2466740c18b320134649857b01820c8418b8323003604445198a31132e28bc9b689b112f6063c0f992c9174228da060c04d11fe34e45a893c88177037446e40b3890625b2055c0391aed013601c89c913be013405380bb132e037c51980ab1426309443d889d23c228dc05987c103120322059c0b30182037c51980391392277c05d8997009a029c0558a13184a21ec44e91e1146e259443f88a7012603b451c8e1d15024e2c72592610ee231ec6cc40ab816602ec02680a7064e00e44e480ed0176265c4ef80df14660a0c026830b019a28e40748a3105ce39d443c887d10f60d341aa8b431726227451b827907ce1f04055814b13de1e62074c549019a28e401c8a03008603a451b40cd8072272415480ed0176265c4ef80df1466013418581090a9204e40d9813b1a22259c58489f10852033209dc03913920aa4519899706161ba45738d1b019904e64ef80bb009a265c18580df146600e44e482a9021203b40538ae708450426518936d1305037e0e980c3146e0134053803900421eaa060c0b30176336c02640b38176277c01c89c901be28e40848a13018228cc0618a370fca) (q (ReplayFast.packedGroup 6 0x30c51b906b136100c600180c90186016401c80c10e021c8401883b9010e288400180c3007201645188021142628bc4bd86190eca0c3c8238947127e24445448bf11632024404982ad0a260aac026c4691fd229ec1d482e48063004451a8087144228c43cf87651282251c49f890317022e4c4888bf1009a284c5878a370b9e173451789970c320c347aa904702f2201c49180b300620ac402091c9139102ce23480b31acd00c63f390d511e200c437d404d946e00441ed8d01069a013405e91c927363e3a026c4f9009900e638080c1017e00e203bd1c9226100e639080030186016401c802103ae0f6c0438a21145e297c4a0893f12962e0454487fb14620384a6f86bf139203b40bc835505520bdc43483e102ea0a1a01cc0c10e0200e4815870100ee00e402c80c3019200441ed8e8d146a50043b3833f139102f668c89c880ef00e406093848073004402c80c901860f6c0018701010e391c3df807701aa2b7401f8149027e3a340688699095612bc2a49147034a435c01c80cb018a0ba402d80e9002202f2074cd191942270a01cc011034a0cac87c803881a31c0403b80c101860f6c04380e901a200b427a8eda81d31c0406086a681ab004402c80c101860f6c001870108f6149c29086990d561d5c119870c80ef1c0472387bf01aa01dc56e80c101860f6c38086a71c0603a203bc0d50e02391c3df80c101860f6c06480031bee154c8a38a6721ae083c353829b00ee3ccc3ab40e98a3e1c3206ac0110e02016406080c901860f6c001869914ce00348e486a90d4e43a403bce470f7e021c90f8df703aa15242708595034a00ac1cc915f007101660608701010e03548e490cd00ee2b2497e80e900b101de060870101aa472486680e300ee2eac7cf80e98cee073c11140778022030406a90cd0e02472407180c307b603240439091185a19d4711929508f22b7487880d101ce1efc54b8d5309ea01dc66a814103de07b489885410b4a52f46d540d58182038c38086a9010e035478a826702fe00b406890771899037e4e481811361035600880c101c603240618003185a088c2138527090e28d406a876512822e041ed80870a9206945ca93cd1386439c4e040d5810e29044fd876512822d0c2a482d68183030c1ed80870d9a035406081890e8a0ffc7d88f1515d9030600880d50d6203240618003146a037c06089d281bf309ca6f40d58d96375c35880c30192000c38080870042035456481d10e8a038402c80de81c3032451b40d58042375c36586b10192030c001808701aa28dc06fc3db14be25044818b810f0613240d28a2f010228c430c951b0c5d035638080871a4e03541ff8af100421ac406480c3146e087489881a481ab1c0433b87450f6e441c3dc814d0a522bc432e405980b2306c01f40cf9c8e1ecc6d940c381860082064c7010f861b2464580c911b62d62064c7c3232203241c18701023e0e4c11b927081931b243e187010f2e236c7f340c38186000c51789df017628c430c80c9019b54a44d840c98e02380c1e38e3d00062dc421a806f021e375a061c00313be02ec50040c19492134452040bb88221f2c38095070e124bac1f740b395a21bea045c61b0c3a3eea00fc4670591003e00892d71c0a279a001c0b301860304053838301161c0436391c90042021c5108721001e0cf452e9131034a1da44a08a370006280a007c0110166030c060808b0e021b1c8e486a7001e02ec0648e910c8a1a04341801f26820d14162837d0596401425b85a081931c0436386a7010e43c429492f68187022c38086c723921a9c0078087078e1f2c24d8b710b724d0420d40c18e021b1c05991c922621c0436386a701660e0c04591c9001e085c04385e701821efc1e7833d007e059426d84d500a6048419840c181660e0c04381a500421c0436386a7099628842f885af183e23aa059c0c10e02541438086c70d4e021c04580c30d0619ac05940c38d8e19046dd8e90816702cc01040c181761c0436386a70116021c29489b321e237aa05dc6c70e0202ec05fd1c914cd02ee38080bb0f7e300436386a7011643a432086450d0215249d540bb8d8e1c0448b841100421a9c04580871c8e182c10b812504ce43c492880bb0d023a4205dd2430eae1a0c059c765013b0f7449f408b8d8e4f0a041c6c71a2501de4d7941b0ead01be354800f0d4d0186008827680af15842b180671fed013600884a319ad012600889eb1df630744f340438b36148a01cd1cd00421da4a6481f1134d008651a8011809a004424780490086015c03b802114721f2454e91110672103a010c04d00864b2451b8049007201dc3d78061004227241db87a712ca2fd4037407780ee28c2030c549008500862f88077009a012402183171462008451c87c908e62dec041402180861e7c2a4804d004201847254083804228da03bc0570092004424780391392192403b81d701161a5c0598a370176020c0108a33013a2594763408380ae28cc02b8011091e01dc0eb864901161a5c024808301761bac3d1809d12c9020e0418a128177020c03b8649008602fc51c4083802201dc1fb80828167010c024804d0f9e0e241c7879881170134024804305b228dc18b8b7d0042325c3248a3900ae00e404589651c1d022e008808b009a012402182d9146e0c5c5be802101062fd4288408b809a) (ReplayFast.packedGroup 6 0x1ff41a78ee10c36025485081ea81d7008451780eb22624ab400580110ed224fc5448bf102a205a42c18109146105a6005913101d64ab40088769127e2a240a892a9136228cc4ef876902d225044a38911127e2a2451890750c3221c4139415180161c4471e8af1073e2b7429381510cd105ae1118711039200e432f41098c3205fa075c00b021228e401080eb0301042651c802122623db400580110ed224fc59a8d2281d7004491389df145e27244d886dd069e1d9c4a0893f1296221459a87fb066a34bc1f180d9221a228473040d39362277c222808d05420eb40b991d302124a9203cc1ed01d64a72005c9df00160dfc07694ef14260bc4005834d00423f9c2b78079262e0dfc2de84e30eda252c3fd83e1127e2fc45448941110a28bc4e48a3305020aa40b59047066a034c045407980160084a77837f05e21b7403c818082132ddc53d4101840e099a005c501001601fc2b7810905a6060c2cd802105e21e6c2bc86b1085a0674517400b82fa0e3c6b8810102fa35c4010800b02961524a158a89187d052e00b8a9f18f9002e0be814b0f1e22649cd85490015068e0f886ae82fb364c040817c833b2cc431a417d85ea44c20b3cb5705fd028e8798a1280f31db449f8b3505fe28e2005c1d503de35c42f2814b019205f40b3838f00f2028c1e9800b029d05f694e8e2924e2136ca0541098a020422080c2d3033a0b4c0d18100821304247b3879b0d92052c01082f129de1db44a089471206244489892ad07ca0ee40be817b00723afc4f88a2f144e28c2084cd9301021e6c7b3810885ff42e450942f9945e469c51841098212109487a42f585a60b3c0cc80d485e7038c3888baa80f31b2444c814b0f2635c492980e900f20402178c02105df0bdc4ef40cb8eca032a068c0d12802032a015cd0904ee114c6b8936e801b00347158af1005607c2176c66f08fe49b2175c1b10d5901be0378a8285cb0dcc03990cd26a600fc075834483db039416d8e2b03d90b8649c86a685b706e435342d9989a2a5c643895e85af45d4168c21127ea4d4c0f094408597365c123861f0fcd091e6cb86530ca2070c12342c9a2e21e8c7de87a48337066c163c1c929610a4e14983750422395a146d0cd23921a9c0e881b903624d4c01f92b901cd090e379893280e71c4c146403d84861a9a01dc073007600f2162c6a71c06090e0d8802e840b2cd45cf8d7914ed006600c868f1b1a090c10242b9807e4b1ca5642a58a6e1cca14fc5ff05490a3ea45802081130e34044428d83a21a9a01ec68f053200f429f89dd0801048615983070241010e344807d0032010a011c11f0cd63b8c0118c1283cb004c17c81e485170b3c16981a701a9044e320863f11f625a4281879303ee044c1a441cb8ce21c2c0e5828f0cc61d5c092863e850b46c45da809884fb06f472c4279889618fa13bc6711bbd09c60f181d3005d03c607881f5297909b63cb879503a62d62133c33306761c7406b8a7684cb017c7fb42618b92347212dc2250445095e11281cf0d521abc00686d50a5207c2124ca6707f22b746ca423d927e187c5f88b0514e508e604b853081a30bdc17980d084671d944a08b432075087e39684ed0e610876142828a8427119c62b406fa39201ba02ec71b00b904fe3e2813e840700a49e941f78b5217a2005c5a9001507d62d483fa81e316a407841f38b52156a0f8c5a909c107be2d4860e83db4fbc51041e98b6e28820f1c5e1144107862dd8a2081cb039451040eb81d628820ecc5c1144107562ed8a2083a7177c51041d189ba28820dcc4df144106c626c8a20834b4b8c51041898aa228820c0c54b1441022e3af808a80671724019417f960a0b6a0b9c2f105dd05b61de81b881871d7c22d409f813e030a0b2c5c90a85058634781e2829b1e3c51141498606151a02cd50d00b1012e90d804a828f0c44619414585ea0f5202ec03d00b9050e5ef8bc480e719f403941418a921cf209fc38918fd04f68908dbc82771f1463741398d12192a098ca6b018504be3698c0e825b000c51c412588421282090ce4d01a1045e01791f115f63ebc0d6401180224e52088c0110c6d042600885a6820300447c740f3802221da074c01119ad0386008935c81bf00442d040d580220caa068c011133d032e00889e6819300443ed40c580221692061c0111499030600887d4817b00443eb40b380221f72043c0110d3501660088a468097004451f403980221a72018c0110d29000e00880030192030c02c8039006228d404381a5144228dc5018a2f142628c43b286191a0234548238941128e24fc1aa836906ce10dc21f88e312222fc44018b19105a22fc26785af0b6604c4025403180b203240618003010e28840188413004202cc51b85cf0b9a28bc51886190eca411c4a08903017a265c7aa80f2817b1c0400180c30182016401c8031004229bc3538427145e1d9449f8bf11426136c06280bd12f6327c5098a8907b617c46128add0f7d03165188a130c3227c42338418817b1a3c7da40b3946e28bc51886190eca34044a0836906ce2e043c186bd100e18c44734031802228d401880871442000c0648059007228c406087010e421d944a08947127e24445f880bd14262c3c4d88a37010e28845c0879f0b9e173451780df10ce18643fe91c9100e200c02087e7123a02ca05ec0310192))) (q (ReplayFast.packedGroup 6 0x1fec10080d1069a0d443cd8e8510061ac419d8859206a0822050ca2f13be04240278003022a0dfc00b8a9f01420f3406780d90f7e0e7c3b28d151282251c4a58b4317261fec2b1805b212a060c02d82cf05d228c40b4861902aa4e5c823897b0556019c13240a18212013c00185bd022a439c51989f114260bdc3b28ca11282251c49f805b168624445f8909501520284518861910e22c648239071102502861bf804f002e16f400580a1029607cc0d641158212013c1bf8017153e000c2de879f0b8a277c2e585c722362f8c51986b105ee1d944a0893f1296240c54487fb022a284c06780d90f7e28c417c839f0c320554137909f1fed04564a587fb127e2fc45448947122222f449689411686240c17b80a9043650ec87b8733022a24940bb8148822b0bdc1d48dcb0ebe0eea06cc37f002e2a7c1e680cf1bb200fc06c8a85049104260058a0281b30dfc6fe8a6702f60e8465140d185520424805833501b207aa035cb4315562d0c2b084370ffa399c058404f804228e44ef80d1009e01ac390828f0ed2250449f8a89166a0a3c4d883ad0542474c3d288e70c9a09da068c021147203440c289de81a301ac08a8beb01a20cb4148866b013b02743b34185809e01ac08a8beb01a21da449f8b35075a0bfc0f889c8822b013c035820b022a008451c82ef0e421da44ef8a2f05520612105c02114720a3c39089df145e26c41508769030b0eb44a0893f11ce186413b41158042272451c81151842314208aca39009e17d40f88a12809f002c035804f030a045436489c90fca1a0c6ad81a483970d640e590e8840f1bfc92841158d922c0c14886811c3206c49d586c3292604520c2c06b0d92061403586c900f24ac40f4cca30349013e0278020830b06c489981a4822b078c017404f947207a4027818513bd013e4ef806b009e00443b4893f166a0eb436487a50dd204520f4c04f00221da44a0888500d61b2437f86a9040e07a436e89df244e27245b289b083d301ac36486ff022b47240d2404f93be01ac02781150309078659a8a8904b5061651789c914620bdc0a7c2a927410456364807906fe2f8c1a481e303a64632027c06b0d921bfc039900305b61aa40d88fe70d86078c0f481e1007a0b14107823504160f4c169803f297a013c08a814e81632d0c4718563016216c20bfc09322f901ae0358020823f1b3c3ca8b1d023e1aa435382371af501ae4ef806b14723b4c4a141438d9e1aa435388fb27563d8a064d11b03c6074c92f406b819228e403586cf16062c746908795136219c40c289c91b064ac2035ca3913be29a449f8b35182228cc51c86f30dd228bc0058a0313be31441d68a5f05ee25044a3893f117a2a24035817f036619a40f7845d13e2493c391814282ff49940f88aae82872d0c481848f212e319c023875f114221240a1406b94be252c3fd893f17e22a244a08b4312060bdc1d686f30de2280c50989bd00d60814407817e85030a8c1a78cfb18e109e62e594f284ef2cd4544890b04b5099e830825ba05a4a92129c5f51d89091e5088a18848b0a84a948b770c421f9c04a8490846741b450b41ef88fe19a20f6c3e7233a0f8a0a4c80f048a00940f7406b848621042fe86f3101e1e843b2894b0ff6251c49689411686240c81c829500d6203c463829503da10fc11986350c5a18740a441f9843e07e2122ca77101e2a6414a843f2431064e27884f30ac105263738c610502064a035c7651282240c4368149127e2cd45a186f30de21ff429982431026203c1cb806b00c60ca20f7c8c703dd07c61bf81f114ce08643a54241a30e299a11dc6712711083629b84f30e65080617b8d6282ef18645e5846714510006312842d085e3d8c3118183000205dc14241f99f221cc20f8cf1b14ce12b410c914683df0a540f6c53921ee1cca0cec43d21ce127ca1985370bad025e2ff80970ff105fe81c9255052a011c4508c66807b2a1401e414385be239c122873b03ae00e20a0c0e5194503ae10c80e681a72284823400b80160082061c6710281002e4ef800b01a626c400880eb0286030c228807d02fe1b3c7b18e3303061d9c4a0894710da2e4c63889cd139e40544c5417f991233f436c8d710482191a0bec7110d52038c1798f9f0ce2096a0b8c5272649030e06980030286002c4d885bd0022489c4e489f114660d3c3b38f451282251c49f894b10da22144888a890ff60aec06b817114622ddc0769265211a508c02386ed0186091a0b8c0eb01a6000c519800b0286489c4d880110c4a19244e4834f01da094c93241699466265c9b690168287002c00880eb13621d9c4a0886d0d9e44c4959820d03064ada069c9df030205c40b487210286002c0088a3914621d9c4a0893f12961fd44368b3515121fec7d9890b22d200dc43480d305420eb49f581f9211a0a1a0a1c00b002203ac0b48f71030605c40a18ad71391050e075866b0db209e47b88cff00fa002c958879b1ae2083413b823b046a299c4dc81431ae612b44fa4171801626c20b4c0eb0192205a06bc0d7074904261d18c5c81d700840758a2e800f05c43ef80070fc60a0c48d8b9d0e5a087c36240eb93be03ac00581091362272451886192519054651880ed14262c3c5bb8d06821328bc2a4800b01d6489c324801113621da44a587fb127e2a244a089df1392284c473820124ca) (q (ReplayFast.packedGroup 6 0x21b44888b35151245c44ba8017029228c47698293020203846cb8bdd16ee17146b8881314062aac3f340178d9e001c338802b1e2e1c0c5014015946628bc003803d00a2002400a80a713e2009417d8997012a1d94501893f166a052400b83ec812b001c729800510560fb2012c9c905520092028c015007a029c1479227004b1d9c4a0893f166a2a244e4802520c20edc540857b04410096a098a130bea03ea00aca33145e00f400a828f0eca01444a04015802a00f43b3893f166a2504436832d014e001c1ed877f132e01444d882a1031e00943788bb91faa1ad444740519686001c004844d00a227c42e28ac1140500963b3893f166a45c45448947172624b44a08903000e0f6c3bf82a112ea063c25e880f21c2041c4458371044e0a5401281e70e663b7c24b8c72802b001c1bc803d002a02541474015800e0de401e8015012b002402889f11406530400bc5c521cd00563b3893f166a45c4544803d13620a844ba801514261cac53b8101127e2fc44a080171f2900564d885490ece280c49f8a89166a25d48b8877f002a1e8c0808767127e2a2459a8975054245c44a0886d1686240c2fc8ed104f2025200ac947117a250448181d7014e1bc47698243101e251447487ff13e23fec00a90e7286626a42e3819c807b28cc01e8e370ece24fc05a8a89166a25ec4e48149080647dc5408a1303661ba40f78039014102d601e8e37000e02d408a8765128224fc5a18b3501fe03242fd85f90bea28bc5198a03142645c440988b502460e7c59e8a3108d61d7c838863122b616ac21b84711029048e00383791b2a048a07fc03d01fe04567b680b48193001c1bc80c90212078c0e9802f04224b641a483f1237903fe3b2894110da28bc501897b136203fc4cb40b5816a1d9449f8b351a461e9c1cf81150247001c54192d9273e10d2076c1d5021102d60038051007a393c49f8b351a4644c2052c0b512f500f65198143014a048c0768765127e2cd40a0803c82973b1c8fb8e8305520edc240414993923b1c51841418bea27245098ec715020504518414381da02943b2893f166a050c44f40a5800e048c18980a517d230c40cc939f15060e7c08090ed0bea299c50941439c1e1e8c0a0c6e918d9048e052811594060a3c3b4894110da0a3c517897b13622b4c1508cc9094e29c201ec9c915021ba43758a31000e0c4c1c483ed03c6506401e40ed800e03b41c480a50eca04542e283ed0f361ac47fd82f8822b25045a1890881db029407641018202042600383791b2605040d24101800e078c0e98a85005e084416b40ed940626c44bd8ffb2701029607680a502020a3c91380fb946628bc01189c881db02940768c2101f504060038389227503ee003854901460bfc3d08e0f07da178c1f940ed814a0a3c2a480d781ae1da2052c00700a206041478769127e2cd42a480a481b7228431640a581460bfc374839f0149035e49f8b3501460bfc3d0941281a7001c18a823e817f001c1c491d680c7001c1ed877f00c6131c15e822b06e102568238a77101e204c45089a90496131a035ca190bea091c93d8d170ff2097428d813318b1013e3b5893f17e202a44a08b4304f23b4454488e310da240c15088e70ffa186c04581910d6e0aec15f84c70c6a0d5c2af87e700d620c446185f301f5008e3b4893f166a3e6c5449061076e2a04741906f048602540694017812a42fa005cb4301622aac73340078042013c00189df0046005c02789b1002203b42de800b140628c45198769054225044a3893f1296411c5a1886d110a24b45448bf10ff609e40ba86cf01b6001c09180a901ae2a7c50980bf1391036e07680171362131c03181831ad21592003c01713620a845bb88e3002203b4312877f01de20ec40980db10be43840ab8c77000d036e41880ed009e005c4d885bd069a0d3c1b08f6701b6201c2e284cd0b65008e076804f0202008c67e410193be013c2de8017136200443b489411686042413c893f151221b407686490c4a1e7c3bf8a33054204045099075022a1da449f8a89128e24b44a08b4304361bdca1d411583264c541b08dce820303b400b804f00161b3c38880e31ed24eac68481428047322436c802281db008400b804f001603b2077cb7704c6239a076c9b10b7a280c008929f145e277c3af8769128221b45a18ed109761ff430d80d981de129c15f40d1888e239a00bc0170041028632f8661090a08948a340178016013c2de81090142000c367801701a20a443b28941127e2a244a388bd110a033c4ef8a31139203b41738a3304020aa40d386890386239c7b189f10c9e10b49d5811b09321ab429a8100802f013c2de800b01421b3c06780170eca250449f8a8917e2277c4e482f70552054200bc04f0b7a042405086cf05660cb41bf8be32252052c00b8a5d056e171454f803f0ed2068465086a709b613544a0804100b6132c01788e3051603dc053806d103a20b482d40d186fe0922067c71101c62c443548225044649349d582411f3d028651780a10016033c50189df009e16f40018a33139203b417b82a90eca34546509047128224fc4a5843f086e186430e888515121fec100804701a2407c1a983511005033e050804f000616f400585c513be280c2e585c71466272407682f705521d948238941128e24fc4a586190c3a186c442892d1512) (ReplayFast.packedGroup 6 0x2cd44de8b9f14ee0b0c06d4089945e28cc3f280451362005c2ae805100d20222050d05f132d02263b4894117021e143c188671206022476f8996811313bc2ea40698d621bfc14689c8808b28bc022812d14a101163b4800100a201144d88941127e1fd45c08b3500d2022433b80bd09921ac437f87530142409492186a68143028c17f80958f423142044cbef13c901a602889b1008a28cc14c867712822e044338a6d127e2a2459a86490112409404a87830f0a384c2e6834d15320a840b9897514ee11ac37f87151c7a142c4878068812b1ac416c4089927e284c03ccbf1166a17d48798b9f137a3f5c62c406981ce00fa022ca2f147226c40348051132e33842e78767128217345c0886710062a6449f8a89166a251c5c988e310da063c811824f203e25d45f28a77008a17e48318bb280d326c43248767127e2cd4544805102e6265c35f876712822e0453686bd153224fc5448b35031e43844ba878114ee17e428b403d99de1acc3b3894117021e14085893f166a45c44a3892d17ba173403c8a9900d2242c01e407999de17343b3893f166a45c45448947125a250447186b30456089c646872d0ebe186c830803d10262304450884b099e1cec16f82e30f4239f2034c767127e2a2459a894112062a641b7884905520edc8fb902d04de0712033c3b704cd019667786b30ece25045c08785021624fc59a8bdd1f4a1734032836f100614bc485880e80cb1d9c4a38b93125a2504481822b04fe18d439981e7092e22b2031cbf1166a42e487989bd08c6097462c404f854241848b8803d94ee090c5dc8fa8807702144a04017802e008200cc0190075005e1478a03145e26c43b4894116862e04436805110ce00f40278016807b1da44a0875f0079013e30e804e80a3000451b404f8c36174406c401985320c7c00c403d92062d0c5c087fd11ce219c8c082a71fee52dc2b2403186da3d1c5c2402b81ca375c03c401b8c321bd44ba8456802f1dac4a087fd0eca25045c08867132a411c1538ff729124552003c0070ec900563b4893f17e22cd44de819e80171da4003cae512810006010800b00021034003400b8042005c01e8017000e2e1c00b802b0062001c00b87d1051e00545178997142626c45018767031e0a844a0893f11ce21b43fe8bf10c36334400186c901520d3451c801b0f3a17d419685c5001500c600b8031000e1f4400a86c91b624f5a01ec0070fa2005458e91911b062d6200dd3d7002b001c00a87d1007a006c3418d20807b001c3e8838917622da200dc01b002a001c1609427019900c620880068037006c00a402b800e1f4413686e117a609c461c401b800e1f4437f86c9114500560108001802e00ac00380010f8a46dc09f85bd002a07dc08c80d3009e006c1c480291f0e0ba458686b10b8a1b3c01e876b0062250448180510ebe4f9c0c1862f145d01465a180c501a215842168f231ff500ae0038001002e04fc8db85bd062600ac0fb80070002005c8db87c5161a0c4c09e83c9079600fc1e38389023a458c7138a9f0f6d00ae0038b0d236e04ec0a640179466000400b8007009e0a3c01589b10f8a16f43b48941128e24fc4888bf110da28c450982a116ee29cc58e805113e1013e0008443000d00ae0008017000e1f14388811e802f018c00089b10056048400387c5258a387c2308017244e013c51e4063800200ac01ec00708e644543e285bd0e223ff412b9349007d00ae4d8828f007a28f4150802b009f4e84522402b8056000201ec015002f0a3c0008007136216f422180168057001c23980ab222a1f14388856b08c23ff433e803f0a5a05ac7134017945e280c0278a12802b00049628006800328e400b800700020c541c480151ece15bc2e280058eca25045a18ee5140500065198015000200f41478005002e00ac0324051800e0d345ac82bb089e130a01ec6cf000e042413881d300d100ae003803d02721a24015403d82024e243b48671127e2cd40a44005800200540ea8007000a3d9c5ac845303623792000ca33051e0054367803d00a21f944d8899713920a840b6876717ba03844a08947127e044c4888b351512418440788130fe2202444588b510660004247866f14624db476982dd08a900061508a0311ce005400089f080a30a3c00a86cf007a005c0038a0300a204e4344863f011210b47b385c516c101464d882a1007a280c147801513e21d9c4a0893f14e22f7459a8a8922e2418453b88130fe220bc446800104760522000c823168609e443682a10d9e0cb407080630b8a03bc05885610bea000201ec03d002a001c36785491c9e24fc59a80a305fe1ba43d086a911f63d8c2298b59093a504a01ec005002900ae138802a802f28cc0038051071200547b3801704e206a415b4017802a001c02883891ece1714367803d002e38dc3b4893f166a251c4888b9312822d0c4bd8997140645c45ee8d15194210b402f80671ec6060c04a921d13e2046c71a8b1f085e09fc0da8a8e812b49fc5188ed303be2cf46cb827f077e10ca034c2d103a2080a028c0150d9e00f400b87e51c6e25ec4d88a03139201a48a280e0807b00542b780170a92393c49f8bf10fca25ec50989c9012642fc0764017802a02fc00b402b81123d9a002c6cf000e38cc0158004802f0a3c4d882a112f6005436780070ece25044a3893f1686)))) (q (q (ReplayFast.packedGroup 6 0x265c5098f31054245c44ba89530e56202453b8821011e2a6450186b900fa1e0c4f884ef09d6083424f81dd03b60afc8e591b0806f048c0058769128224fc5448b35128e24b45c08a3907b6075c0998a3313e2284c79882a122e225d43958031006e29dc4348a99043a1ae415241338246002c3b4893f166a25045c08035002e28e403e8a031466284c04791710409048e14789b10ed228e44a0893f170221b459a8a89023a3cc48b8897512a6048a096d14f1405048e0c4812197ba02fc54d411d801628ca089c1bd128224fc16e88e715121bb411c82e2822329c411e876a81330a84088408f9e62380201ac051006a002c1ed8f13013226c45188a33132e4db44bd8767054206bc0c593eb1282251c49f80311702244454482e3011e02344498cc71b2e187c3f388070d721e0c2758fd4813300d4789801b0c4a002c0eb80990b7a26c45188a3312f61d9c05f82a11282251c49f8b7700622e04436891115123cc4088c80b100e2a6442280b5032a47ac3f340b58382365c171808f173902664d8800b147200d478980990ed225044a3893f12222cd45448bf11da628c4519897b1426365c150809322e2416417185830c9e09ca04cc00b1472075c01a8f1307b615ec7698a3114662ecc3b38b3d054204dc4a08947127e0ef40188b81125a2cd479880b50d7202fca39403580a2026400583db0222044c3cf85bd136228c4519899726da1d9c05f818b05424fac0d78941128e24fc0188b77125a2e4c4888a891016009c1718895116e04cc44983c105ba195c01a8db5065e11b424a8730822704440058a3913623b4c5188a33132e4db45d98767167a0a840c582dd026e251c49f83bd0062244459a86570a323f3c05f86008133014404c89b10b7a0a3c00d800b146228cc3b380bf054225044a3893f00622ddc5c0891117e23cc440380c514061524509804314e627c2062c5c91e0a03ba04cc05113620f6c04c800b018228e4147831f03ae3b4c5188a33167a1d9c15083bd073e25044a3893f00622e044968b351e6202d4271839b043d02d654c8db7018902660058a39051e02d404c811301f7039c076cb3d01d902d6147800b136a26dc67a89a48133002c51c8ed306022722005c28f0015020e5c090930105002e001800a8107020c4d54085968602148474089941e09844f5400b804228e400580b480771bfc022400b8016047404480fb00a226c43908121140617243b4803b1941022608e800b0112026407d40898016047407d811d00fa0a6404440fb86b223ec77340998dfe1b1c14681cb1dcd022633586ff0245002e010800b1471020e07d80dd1385002e0418a03001628c44d8805114261da449f8bf1166a26f44a08b81230221b46f3952917f6067a005c083140601444d88a310e421da449f8b3515120a844ba81890b92002c7d98f051f95020e0108a390242020c4d8805113be265c04491968107048404c8769010628c44f88a130426265a041c083023902664d88a3902421f9402889c9023a020c2bd83db0e421b1c07e8a3113e2265c9b687670542062c4a3893f27d62e4c4888b3515120ef41df851905c60a2440481df03ca20940c1809929622efc02041238d8e10e2090c11d0d061b1c4e8411f9c061312079d20b079a2b746c580f2823b006c01040018002511a030c00100c1046e00093548233000410a40f3800203ca02cc00100b1045600093c882270004a02410980024ffa080c0011199030600080c0817b000405e40ff800227a2059c001016503ee0008a0c81db000452740e780022922072c00114ad03860008a1c81b7000452040d98002274a00dc01b145d034e1b58785045a438200dc0171462000451b801b1362034c519401b8006014406c89b114721d9c4a38911127e2cd44a0861912062e040668a89054200c400d40d9802e28c2069c76712821acc47c40d18ece24fc59a8947122246a44a088b30c32240c5c080cd12961fec06890af0762417440281ec81a3186437a91a9053a00dc1b488690df22e12066c6bf0f0a08ac31740c98ece24fc59a894712222504064835f0f1103265c08eef0c321bd422b804f876e431a00cc3690f11005e5178019136216f43cf8649002e157406487210ece25044a3893f12062e044968a8900a24ca435980bf1e6229b43c2880710060d3445789df1c260f1c3888d95019a075c02740cd932e063c8118441203e123c02080390cc2243c69381ce81930064050c0031465006600c8a38809f0a8402782970e59013e40589231b9636dc6d486fc803328bc00b89b10032013c02880a10aba1acc67787671282251c49f8b81125a2cd4544878506da3cc4359932903ae4d3c7d487330de61bc410e815910c9028651789b1003201443b3894117023cc4481804f002e15743598cef014217543c2404f803226c40288a2f19de1d9c05f85cf1282251c49f8b81125a2cd45448f311532013a062c2c90e6102fe35c85cd19c1006651c8019016b26c402880ab8ed202263fa89df075a08a2034c6b10dfe1aa435380450cea490c91d40458d5236743aa825f053500665178089008a26c40288a3303121da44a08b8101ba01a43c2878310ce24fc5448b35128e22f400b855d142617540b984ef003227c421d845d101a02aa00cc2a10cee00644bd80930f620b8a055c7671282240c49f8bf11512) (q (ReplayFast.packedGroup 6 0x41400880450cde0ad4118410992f21ac406e41058192011408285bd29ce0372082c0010192011400485bd0a9203863b3893f17e22a244a08b81139228cc79a80bf29ce33842e780a512f6284c54c82a901c104063b480b7947227247d28a32808b01140088769127e2a2459a8a39139202dc23f8c1681f700040d2819921f101ae0358a5081df3cb400040ed8ed225045a18b810ac243f2073c9df0b925492072c9df0b92283c4e18ed913fd03862f983b51585032600180c881bb008c3b440db96ba545a064c0110cea0324069c76912822e04a8b86b11392252c3fd86dd017a004437f875504ea38fc4ef4069939202f43b48941170200444ef806922cd032600080110012409405bc9c912f6027650980431471025e3b58941127e025c473409995ca282204bca8917e21242008c01100a101265cc8000802301240088ba8810b2d740644011810a012400885bd012e1da44a08b431702238c0968a31146627244bd8a031e6a0ecc35c8555211e22fc4038165055203ba04bc099010a1da449f8a89146227244bd82a90a92284c04b827d132d026639f8766810b014404280990139021e000845100fe166c2bc91310dca44848b5408581a6026402480110b7a0114043876712822d0c5c08085025a1ac450185c9016d03660038a0881af17740184085810a034e02480110b7a1d9c4a08b81013601243b38941170203240228549003d03264e48a3313be2e0c517409980021d9c4a08b81002216f404c81a70e8604b43588645085a00442de90c11405026602480990ece25045c080110b7a007c061c5490137539c096401f945e27c45188619003e284a04cc001009200442de809b07723f643b3894117024de402cc5c9140501260018010808b0024000402392822e0409640118132004407380e50212030c076401181320114a2980450132016402280990dba01240088625167a008c4e740459472026400880bd008903165f58000818702643b3893f15120b9c0008beb002101160008769128224fc5c08b352a2e056c35886e917d61aa43538045265a1a049214099813228e2055c02d1fe206c4933402f80022be401781a9059a000204cc767127e2cd43138001002224fc54489c9070e4db48fb409793420002042c001062a2002041c2b10fc1008e59e87671a3a25044a5802317021fec8b391591f4d008e1d3905c8023004407380d9029e036a008ca2f0022292c0a789d48023004401180830109008e0088083139a285c04b82a9076e1da401181e1127d020e0418767127e2cd44a38911235225044818619170203345a18011002902164e68253142d020e00880d70301010e3b48a8b08050056509801514050046008805080370edc1548b35151238748168ba5003500c6005909304d2423a008ca2f147228c43b4893f15122cd44a389110af618648d486f513920044a0982a90037418430040178b92423c157805f00ad00460648a3080170acc000c02113620144005803101320d9400b8011003600043b38941170229f435880850b7a020c38880e3219a010a04cc0850002152400b8011003601f4018876712822e040918a7c810b28e400b80110155011e2978120808701848e4817115b900c600b89de8003008400b8011010a26c42de80430062039c61582a1128224fc5448bf102ea00040708b0f0356091440940018062010c04289b100020d3c06180d88003005c00889b105423d1400b80110062010c073808513620a84615893f151205d44a08b77110a21b406180d900020404140804703825162018ca31006202144d8804306ca005c008801b0c4a16f461580bf170a25044a3894b0b9e2e04436892d12221fec7988a7d1532023c41c82a116ee0aec04c82831e720fa4094928902ad02662df8126806302144d882a100860d9400b8011003618942de8a5f170a00c44a085cd170229f40698f7e8087005c0088085136216f400580ff13c627943b382a1017e25040188b811e62201c02180c513b1010e00b80ff00221d9c4a08085136203744df80c3010a26c400b80ff0016279400889e30ece25045c08f31127e2a244a3891110da0a8401885bd16ee02fc00d862513b6044408989d7131a026402189728187005c00580b1816603ca054c5cd0b9e200c7429408811f1b8c0b18105153102160108a39002e004404280ab002e002c08c80fa810b005c00589b5152a2cf44db403786ea374a00bc017004100d650c8acd130100560db801480671454019401780a200dc4d885bd006a0214147808f0ed2250449f8b431702238c06e8bf114da04747988a1313e20a8405f80271006231441680a9002e280c84785c91a2a02c482d842f0be6133a00bc649142616f43b4893f17e202fc05488031512251c49680170f3e030c4cb812304aa086c37b41238d6205f2047c035051e00dc4d885bd0ed225045a18b8111c60374536811d1e62152405f8a031006423c2e4882d20b61e0c26587f6810b00dc4d885bd001600d4247828f002e189403e876912822d0c5c0808514da3cc450185dd2a5217242b08027082e4c6a042c085141100de14789b10246002c3b4893f17e22a2459a8941170228e401b8a3312f6284c8b889750e562b3453b808f0302280a01bc12300161da449f8a89166a251c45e892d128221b45c08035002e28e405380371466) (ReplayFast.packedGroup 6 0x475400040df84d6000206dcb7100010366a5e800080e3002c03840d396220002067c00b286d032e7d58000818f002c1b740c3a4a60002060d1db000102ee9dc8000816f03a400040afa3ea0002055c00b253502a689780008147363c00040818102000203fc07f00010276005819681370b4c0004095859e0002036c00b00d902261b98000810b06840004083834e000203ec199000101ee189800080eb0c6400040738002471c251404f800203f47d5913080970eb44ec404580021b1ca2e812f1db5010e0028767127e2cd42a48167012a028a015c051147200a40158721003b029c00e402b800a53bc3b2893f14262cd42fa8c5080530044004c1a5000200ac10c8ca3225e1b2c175400580a20004004801106e6116418a8059000900260008011001218540d2401d8eca01144a0400980220074014804300120142021c001062a0dcc2de8b71078e411486b846f05aa101c03d815d01e10026000801d0052004422c83db014e00243b2894112062d0c5c08a0313e228bc021800100160f6c008832d22fe045417286b120621e0c780810b06de06344cb402980a200040088459140600741ed80a7005216f4021c011065a1d9401180d912821ae435d802d96862e0401840298002007400884590eca25045c0802d013600a2016c01d022900a6000837300ea0b9200ec0510002004422c80a70eca25043908045002700040088373005607a2008c0110052003c0148011280200a4008804f000200743a181a7005a000400985bd0b9200441748d010eca0d344a082d516860152016c0292726004200ec0110052013c00e813100961acc0088029009e545c0218956805300b40288001002616f4014805900e61d944a08b4317021e1c1a6933700b6423c501407380a20074014801300d316f4033d4e70047008c3b2402980c600a200ec0030025005e4c8831112ed004e0168011002e007403180130eca24fc59a89411702014451c89c9076e38745d28a3314260a7c50140638772000200ec05100261d9405b818880270044178802d0022005c00e801300c60044174806701be000414c867701ca375c03d815f01ea031c38a926280cf004c0648063800200440048016803b004400e801300220ba45338001039207f2022cae51405004e0098044809f0bdc07f404585de0042021c7f505ee032a017c97d061e2782016c01d002100a600b801080270044009801d85f6265a00bc2fd12f5004e00083871401004602880170026004400e85bd005e1da44a08b81005200b2017cb5d005e005ca8b402f8002004400e8013008a1ac45888038803b00743588769127e2cd44a088851702005c51c80430f020962016c0e70f05007606d8017803a004400980170b7a0374014c6b10037033c0004017802e1da449f8a89166a251c4968941110a2e0451c80b700361ac43c289c914660d747cd8e1d150247dc74183b70552458409a88130486212c417885b029641344c2401b802e1da405b8a39127e2cd44a08885002600444e48029003625ea014c001062a2c440608a3900860d34016802902be3e1a016c00100e60c54588802f005a02ac0d88f8702ba0ae2021c9c915020edc15486e91ec100d601a8a508037010c00d401d800201140098011185e0f6c3b3894112922e044148181003a1ac467087850b9e17344cb89c913e20d341ae87ef107a013c8b59130809f000402d807f12f602bc0a3401d800200740228013002230bc01cc0e30e221aa42a482251f3e088a00ec1810ece02dc00bc011002619ac07783591e2a081a009c01d010a005c00e8003002601143b38941128e24fc5c0888517e200e44ea89eb148627f450f8d1d06aa459c35f82af009e186c218845f0c6616ac20f404f8b9e17344018083015100e600e80030026005c3b3893f0e421b740088649166a2a2485c80671389005e00e8003002601142a480390112004c00e80450ece25045c0854900723a744a587fb127e2cd45a187210022192402793cd172a3bbc4ec801715c9013e02785c913be1e04a2a83a71e5e0f8428e825118b100e64e089c3145a272a00ec01d008a01a401c8063002201f4388866117564b9a03ec01d0202004a034c01d0ece25045c0801301360004031801d00260ee40704063803a1d9c4a08b810186004a012ca1313e2018c51c401d802202ec3908a39020a1d9a009c1890b7a004c51c89c9013a0092009c013003a16f4034401d802600442de867701a5004e2de81890302007407686b11bae01f407b80450ed625045a18949105224fc5f88a891702240c3c2810913aa290c50789fd1346261c50f835d22fe319c0098c9f0256022a084c76b0e42041649f8a89166a00443248067139103b60c480450022007437f86a70d523e7c1128668803b00040228011062619dc14c8a9715f203946eb86cd01da007499a92351e2a2bb40dc811681db000473281990349039637f82e08193000437f81fb05c101f693a800080cf0aa403340458022032402280010b7a19bc388812f1bba493432f8f1508fa11e40d140458022032403e8045020a04243b48941127e2e0459a80e50f061ac490e842d01d904260828011019219bc03e847f1ed21994088810905d9044623f866f14c5041608886b1020904460008011019219bc32081a10349032606480450109041606d80458002))) (q (q (ReplayFast.packedGroup 6 0x20404d80ef030247440069297004900be701806f23924d4c0778081023d007e07880c88003017c02685bd0002001400f802f030e1d9c4a089471292240c5c0892d122220a401b8ce10f0a17342e785c913be28244bb8a05140e26441b38465243231841268a99100e12cc24b8a77103e054c0384037804e1ea2017c011000a022406d83c7273e00dc6ca80ee803f017c008804d0b7a0004002855d0eca25044a3893f12062e045c98a89008e061c00f8ce10f0a17342e7834d00ce02dc0c190d7068600bc1cf897d133228ec4f08a15037a05fa017c00500220cb40178367100e22bc57f8441091e0faa017c98d13c63d54063401f8002001402381870eca252c3fd893f17e2251c4888b9300be01342de802f003e25f44cc8a3b13c228f450a935f22da02fc0488b0f1fa22a6c40381bf0376210c04e8394803f00040268047005e00140c387651282252c3fd89471222017c2de879f0d66007a023c001000a1d944a08b8100be004402685bd065a0f6c04480db078e365401b8e3701de296427194e719c21e1402385cf0456031a02fc003009b0454026805f005200143b28027127e25dc50789ff17e22b3202fc04d0312015e0138a02809b00140008e370ece24fc5f8854900660602025c08901be0f140754033800a029450985f51471000602585bd0002009e2e48011065a1d940168d011a2a25041b4836716862e04471908f0f0613c401387ef118a20cc82d841500650006000804b009a000c2de81d7000a27644bb8a090f5228142238a07196e0c3c05f8cef191a25044a3893f0b9e240c5c089111512033454c80cf02de02d2026c011000a022403d80db273e0252025c115009600040eb80050e4200a49be894116862e0402685c921261e0c1178ae5005a423c2b0918300be13c47bf80570556409a026c00512ee27645078a05009a281a025c00114060f6c025802d8eca25045c085c9005a1e0a025c00500f603ea021c3c3042e039a016c5c900220cb43b28d011a2a250411784f10059000602185bd00da152400081d7000a000c9be800f128e24fc670892d17e217342e7804b12fa28f451d89e1142a02448b6863b161e2a6a025c00526fa250448185bd001e33842e785cd127e2fc45448b8100961864204897f148a278c048916d0115012e2de8ce10b9e173431780cd019e05bc41a4043822a01b42a4800103ae0014390818100ca003c9be8ce1128224fc2e685cf12062e0459a804b0f0a010c1b38a43100e18644218d6080db004407081830002011e3b2894112060e44517402f80ce0042000c005008e1ae435d86b312fa28ec2a48a150eca251c49f894b12222a245f887fb00da16f40488b0f000200bc4f0810d01261624234809705560ab4a758fe904f63f42000c011011201ec000406d8e420452023c0a1008d019e00180b0808f011c519404d861e0342023c005009a011c00740658eca24fc5f88062809b06040eb80050ece24fc59a8a8917e21524023804b00c6010c50f8987193e024c2f985f7012e415c15582ad0099010e068804280c700144f58973159a276a025ca1700f2292a023c011018603a407f80ee800b0014028400b80162642021ca150bea500a01cc71100ed00ae11989da803f2e0451e89e5133a291450c809f0d7e1af40bc894f0c3206f449186550a3611a437d863104a2097481e8806803b242c0234005805600e40118005003e010c35880d328021d9c4a088e3170200e40158059170a08bc501801d0bba019a021c02b0072018a015c0430072007c0258189005628cc00285bd14721ac435d80d32802549c4a0893f16862e0459a91710029012e0328043805600142de8a39007228cc0c487652062250449f8b4317022cd48b882f113be0d9c00a403980fe01b401c9031069a039489840398d62007c0368087030200140259401008600e451c406d830200140259401003e192401587671282251c5c0892d1726152403290310f06265c4ef8a3314260d342e6810b008632641b3821b02022a640c1891f1e1a1bf2032c02b29cd012e00f802b00ea03b4a738072803f001401580a7003e012c02c80652802549c06e89411702238c04c87870d721aec5018067814e32840838027100e231440f816500d90196032801f0181019600f804b00c700ac033404b800a00ac2de8a390096549c49f89df166a47a2025c5bd0172004403a808301ee038c1a69031034a1ac49ac8644803f012c0028063003e021c4cb80651461007e002802b0096018ca008769128e244449689411702007c2478a2f132e277c51994e714621194259404b800a00ac0598011009603cc51c404b81b20014a00854901ea01640158011065a1da406e804b170a250449f822f16862cd42b185612716041c27883ad018d03d606c8005280200ac2de8a390ece251c49f89111512265c4ef8ed314620eb438c404b805600145048a0700962cf206cc54902120306008807501ee020c07a80e3069a030481886b10c8a4eac224913301b10426002802b0166004407980b9822a00ae001802a80cb284c05c89f08017002c032403d801600f2000d117000101be0378000820b0a2c0004101a38a000207fc735000103dea4c800081eb3f6400040f182c20002077c435000103b630b800081d31a4c00040e7a08a0002072d16b0001038e589800081c3) (ReplayFast.packedGroup 5 0x20a44a08b81168600242de83db002a001c05f8011078e0014196802300b21ac435d8b85015601bc0188103020e2a7c4bb80ad0096154c6d2401d802200241e380891b2a44c200ac00300130144004800105de004e0088005014638da003c0071411002651c80010012003432487670022004c00a801f003a01ac1ac866b018a1bfc1128e91008a0494331401d8ece25045c08b4300220cb405f801d006e276200ec767127e2cd400c801c803f00043b38009002600540068005127e2fc459a80630032007c01a801da2da007200ac00d004a060449f8b3512822e045a18a3313be14bc8b68014804b19ac06286c7017a00ea009c009004a000400680130ecd00960148010801b00440028a670a92066c05780cb0432073406a80df007e02240ff8ca3021e0392004ca3900121d9c49f8bf1166a000400280110066009401a800d092617d4015400d80220004019802500121d9c49f8bf1000a00d405f894117022d0c19683db014600340168037a126453c1178030804b0694065821901fa071c01280a301520f5a019c18900121d9c49f8b350066124c2fc85fb12961fec51980bf13be0064297906d182a2ca454d4033831200243b3894117022d0c0008011065a0f6c0518549005a424c8a7822f01ae001a016c767127e2cd45048a071e962f7459e9171077e005c40940258da20baa00bc991000a25dc3b3893f1512251c488944b172e365c32b861f0fce02342c44009804a001400b876712822e045a18001002200b4004402f800a054c1d5814507c60d3402d8104805b424c1a680550209009e04080ba804b000400880c5009e280a00fc0bd23de12d200bc01700220f6c3908009000f1d9c4a08b811686004419685c92126001c67085610aaa13c4055401794060004006c0110146013a005c00512f50006028800d000201a4005400180160044000800d0b7a00e43889131023638f46a783cf03e90036001800b804a0034002801f005a009c00b8a0f140a002c504402d804a001400f8011005a03540179031069a069407c8094805b004400080298112069410c8ca31b2a07643b19352804b00a4002800d003e1d94012800f127e2fc459a802d006e00d40318027206200641b3801d141d00b60088001005a0692017c00d29cd00b603e82c68053001400f83db140601ec01680fa804b0014012800f03ae0034000801f0c9206240138a0f140a00f45044025803e0f6c501802d0311007e0c0854900261d92006c00d00ae00a2006c00d03021524002937d002724fc5f88032801b003402b8012801b004404487210002192400286ff0086380c00f8e370ece24fc2a4802f1bae)) (q (ReplayFast.packedGroup 3 0x9c7f8400b80a2002c0038011001216f400080050006003c9be8941127e25244a58b43151220a43fd8013020a016c9cf8ca3068a0e7c56e850b14ce423c503897713b228243088019005e02fc59481c31535004e0038009000600149be894b0ff625244148947122225045c0800f0002002c2de8011069a02a484987870f0a138c3688a0712ee276450485cf0d76201c04780170106012432289ed2756112401782cb22660102005c0070012000c2a485bd000a1d944a3893f125a2fc40078a3313be45b405f80191532002c5098091002617cc0498a3121ee340c5ce81f88027001405240078002007400987671292) (ReplayFast.packedGroup 1 0x84028800f00120004008800b0b7a001400681f3000e000c56e801b00ba1b4402980a90209000e0018060801f00040058011001244c404280390da2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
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
  intro h27 h44 h48 h52 h53 h58 h59 h61 h64 h91 h105 h112 h113 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u117 := (R (R (R Z4142 u48 48) u53 53) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,Z4114,Z1001,Z1001⟩,Z1629,(R Z2404 u48 48)⟩,⟨⟨Z466,Z3579,Z466,Z466⟩,Z1178,Z1784,Z2685⟩,⟨⟨(R u6 Z644 6),Z3775,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1387,(R u70 Z1947 70),(R u117 Z2834 117)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4028,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1516,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3178⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3417,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1065 6),(R (R Z4132 u48 48) u112 112),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3619,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u57 (R u27 Z1220 27) 57),Z1826,(R u117 Z2730 117)⟩,⟨⟨Z682,Z3823,Z682,Z682⟩,Z1419,(R u71 Z1991 71),Z2859⟩,⟨⟨Z880,Z4046,Z880,Z880⟩,(R u27 Z1535 27),(R Z2270 u112 112),Z3231⟩⟩,⟨⟨⟨Z368,Z3489,Z368,Z368⟩,⟨(R u70 Z1100 70),Z4151,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1715 u2 2),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z569,Z3663,Z569,Z569⟩,(R Z1294 u58 58),Z1847,(R Z2776 u53 53)⟩,⟨⟨(R u71 Z721 71),Z3859,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,Z2049,Z2893⟩,⟨⟨(R u27 Z913 27),Z4078,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1558,(R u105 Z2320 105),Z3291⟩⟩,⟨⟨⟨Z428,Z3524,Z428,Z428⟩,(R u71 Z1142 71),Z1749,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z610,Z3721,Z610,Z610⟩,(R (R u27 Z1345 27) u59 59),(R Z1900 u69 69),Z2794⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3881,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1492,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z974 u52 52),Z4095,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1609 u64 64),Z2365,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4119,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1635,Z2424⟩,⟨⟨(R Z472 u66 66),Z3596,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1187 u8 8),(R Z1795 u67 67),Z2689⟩,⟨⟨(R u6 Z651 6),Z3783,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,Z1952,Z2838⟩,⟨⟨Z854,Z4032,Z854,Z854⟩,Z1520,(R u105 Z2198 105),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3437,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1073 6),Z4137,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u105 (R u65 Z1681 65) 105),Z2548⟩,⟨⟨Z529,Z3629,Z529,Z529⟩,(R u57 (R u27 Z1229 27) 57),Z1831,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3827,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1423 u91 91),(R u71 Z1999 71),Z2875⟩,⟨⟨Z889,Z4051,Z889,Z889⟩,(R u27 Z1539 27),Z2276,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3500,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z4156,Z1110,Z1110⟩,Z1725,Z2594⟩,⟨⟨Z577,Z3690,Z577,Z577⟩,Z1309,Z1851,(R u117 Z2781 117)⟩,⟨⟨(R u71 Z729 71),Z3863,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1479 u89 89) u125 125),(R u121 (R u105 Z2093 105) 121),Z2898⟩,⟨⟨Z928,(R (R Z4082 u48 48) u112 112),Z928,Z928⟩,Z1569,Z2335,Z3297⟩⟩,⟨⟨⟨Z437,Z3550,Z437,Z437⟩,(R u71 Z1150 71),Z1760,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z619,Z3735,Z619,Z619⟩,Z1375,(R u6 Z1918 6),Z2806⟩,⟨⟨Z792,Z3885,Z792,Z792⟩,Z1497,(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z978,Z4100,Z978,Z978⟩,(R Z1613 u64 64),(R Z2377 u112 112),Z3323⟩⟩⟩,⟨⟨⟨⟨Z141,Z3384,Z141,Z141⟩,⟨(R u117 Z1039 117),Z4123,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1639,(R Z2430 u112 112)⟩,⟨⟨Z481,Z3603,Z481,Z481⟩,Z1198,Z1800,Z2693⟩,⟨⟨(R u70 Z667 70),Z3789,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,(R u7 Z1968 7),(R u117 Z2843 117)⟩,⟨⟨Z863,Z4037,Z863,Z863⟩,Z1526,Z2252,Z3199⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3445,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1079,(R (R Z4141 u48 48) u112 112),Z1079,Z1079⟩,Z1696,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z552 u44 44),Z3641,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1235 57),Z1836,Z2753⟩,⟨⟨(R u7 Z701 7),Z3833,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1449,(R u71 Z2004 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z897 u66 66),(R (R Z4055 u48 48) u112 112),(R Z897 u66 66),(R Z897 u66 66)⟩,Z1544,(R (R Z2299 u41 41) u61 61),Z3246⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3509,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z4164,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1733,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z586,Z3708,Z586,Z586⟩,(R (R Z1319 u89 89) u122 122),(R (R Z1876 u5 5) u53 53),(R u117 Z2785 117)⟩,⟨⟨Z739,Z3873,Z739,Z739⟩,Z1483,(R u121 (R u105 Z2102 105) 121),Z2903⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4087,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1581 u91 91),Z2346,Z3305⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3568,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u71 Z1156 71),(R Z1771 u3 3),Z2677⟩,⟨⟨(R Z628 u69 69),Z3746,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1379 27),(R u6 Z1924 6),Z2814⟩,⟨⟨(R u1 Z802 1),Z4018,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1505,(R u105 Z2150 105),Z3096⟩,⟨⟨Z986,(R (R Z4105 u48 48) u112 112),Z986,Z986⟩,Z1620,Z2382,Z3328⟩⟩⟩,⟨⟨⟨⟨Z187,Z3390,Z187,Z187⟩,⟨(R u117 Z1048 117),Z4128,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u1 Z1653 1),(R u57 Z2490 57)⟩,⟨⟨(R Z496 u3 3),Z3614,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1207,(R (R Z1820 u44 44) u52 52),Z2697⟩,⟨⟨(R u70 Z674 70),Z3816,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,(R u7 Z1976 7),(R u117 Z2847 117)⟩,⟨⟨Z873,Z4041,Z873,Z873⟩,Z1531,Z2263,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3470,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),(R (R Z4146 u48 48) u112 112),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1704,Z2580⟩,⟨⟨Z557,Z3653,Z557,Z557⟩,Z1277,Z1841,Z2767⟩,⟨⟨Z709,Z3840,Z709,Z709⟩,(R Z1453 u61 61),(R (R Z2033 u8 8) u48 48),Z2888⟩,⟨⟨(R u27 Z903 27),Z4060,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1549,(R u105 Z2307 105),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3517,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u7 Z1127 7),(R Z1743 u66 66),Z2626⟩,⟨⟨Z599,Z3715,Z599,Z599⟩,(R u27 Z1334 27),(R u117 Z1886 117),Z2790⟩,⟨⟨(R (R Z763 u8 8) u48 48),Z3877,(R (R Z763 u8 8) u48 48),(R (R Z763 u8 8) u48 48)⟩,Z1487,(R u121 (R u105 Z2109 105) 121),Z2909⟩,⟨⟨Z952,Z4091,Z952,Z952⟩,(R Z1586 u91 91),Z2360,(R Z3314 u112 112)⟩⟩,⟨⟨⟨Z457,Z3574,Z457,Z457⟩,Z1170,Z1775,Z2681⟩,⟨⟨(R u6 Z635 6),Z3757,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1383 27),(R u70 Z1940 70),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z811 1),Z4023,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1511,(R Z2169 u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z993,Z4110,Z993,Z993⟩,Z1624,Z2396,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1002,(R (R Z4115 u48 48) u112 112),Z1002,Z1002⟩,Z1632,(R Z2406 u48 48)⟩,⟨⟨(R Z468 u66 66),Z3589,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1181,Z1786,Z2686⟩,⟨⟨(R u6 Z647 6),Z3776,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1388,(R u70 Z1949 70),(R u117 Z2835 117)⟩,⟨⟨Z845,Z4029,Z845,Z845⟩,Z1517,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1067 6),Z4133,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),(R Z2511 u53 53)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3620,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u57 Z1223 57),Z1827,(R u117 Z2736 117)⟩,⟨⟨Z686,Z3824,Z686,Z686⟩,Z1420,(R u71 Z1993 71),Z2862⟩,⟨⟨Z882,Z4047,Z882,Z882⟩,Z1536,(R Z2271 u112 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3491,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z4152,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1716 u2 2),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z574,Z3665,Z574,Z574⟩,(R Z1295 u58 58),Z1848,(R Z2777 u53 53)⟩,⟨⟨(R u71 Z723 71),Z3860,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2059 u72 72) u112 112),Z2894⟩,⟨⟨(R u27 Z916 27),Z4079,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1562,(R Z2326 u125 125),Z3292⟩⟩,⟨⟨⟨Z431,Z3531,Z431,Z431⟩,(R u71 Z1144 71),Z1751,(R Z2643 u113 113)⟩,⟨⟨Z612,Z3722,Z612,Z612⟩,(R (R u27 Z1346 27) u59 59),Z1905,Z2796⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z3882,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1493,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3052⟩,⟨⟨(R Z975 u52 52),Z4096,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1610 u64 64),Z2372,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3378,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1034 117),Z4120,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1636,Z2425⟩,⟨⟨Z474,Z3598,Z474,Z474⟩,(R Z1189 u8 8),(R Z1796 u67 67),Z2690⟩,⟨⟨(R u6 Z653 6),Z3784,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1392,Z1958,Z2839⟩,⟨⟨Z856,Z4034,Z856,Z856⟩,Z1522,Z2201,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3439,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),Z4138,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u105 (R u65 Z1684 65) 105),Z2551⟩,⟨⟨Z538,Z3632,Z538,Z538⟩,(R u57 (R u27 Z1231 27) 57),Z1833,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z695 7),Z3828,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1426 u91 91),(R u71 Z2000 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z892 u66 66),Z4052,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u27 Z1540 27),Z2278,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3501,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1113 7),Z4157,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1727,Z2606⟩,⟨⟨Z578,Z3691,Z578,Z578⟩,Z1312,Z1852,(R u117 Z2782 117)⟩,⟨⟨(R u71 Z730 71),Z3864,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1480 u89 89) u125 125),(R u121 (R u105 Z2096 105) 121),Z2899⟩,⟨⟨Z931,Z4083,Z931,Z931⟩,Z1570,Z2336,Z3299⟩⟩,⟨⟨⟨Z440,Z3563,Z440,Z440⟩,(R u71 Z1152 71),Z1763,Z2674⟩,⟨⟨Z622,Z3737,Z622,Z622⟩,(R u27 Z1376 27),(R u6 Z1920 6),Z2811⟩,⟨⟨(R u1 Z795 1),Z3886,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,(R u105 Z2145 105),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z979,Z4101,Z979,Z979⟩,Z1614,(R Z2378 u112 112),Z3324⟩⟩⟩,⟨⟨⟨⟨Z161,Z3385,Z161,Z161⟩,⟨Z1041,(R (R Z4124 u48 48) u112 112),Z1041,Z1041⟩,Z1640,(R Z2431 u112 112)⟩,⟨⟨(R u27 Z484 27),Z3610,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1200,Z1803,Z2694⟩,⟨⟨(R u70 Z668 70),Z3791,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1412,(R u7 Z1971 7),(R u117 Z2844 117)⟩,⟨⟨(R Z866 u2 2),Z4038,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1528,Z2257,Z3200⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3446,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1086 70),(R (R Z4143 u48 48) u112 112),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1698,(R Z2566 u58 58)⟩,⟨⟨(R Z553 u44 44),Z3644,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1269,Z1837,Z2764⟩,⟨⟨(R u7 Z703 7),Z3835,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1450 u61 61),Z2005,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z898,Z4056,Z898,Z898⟩,(R u27 Z1545 27),(R (R Z2301 u41 41) u61 61),Z3247⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3510,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u7 Z1122 7),Z4165,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z590,Z3710,Z590,Z590⟩,(R (R Z1320 u89 89) u122 122),Z1879,(R u117 Z2786 117)⟩,⟨⟨Z745,Z3874,Z745,Z745⟩,Z1484,(R u121 (R u105 Z2104 105) 121),Z2906⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4088,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1582 u91 91),Z2348,Z3308⟩⟩,⟨⟨⟨Z448,Z3569,Z448,Z448⟩,Z1158,(R Z1772 u3 3),Z2678⟩,⟨⟨(R Z631 u69 69),Z3749,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1380 27),(R u6 Z1925 6),Z2815⟩,⟨⟨(R u1 Z804 1),Z4019,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1508,(R u105 Z2152 105),Z3097⟩,⟨⟨Z990,Z4106,Z990,Z990⟩,Z1621,Z2393,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3410,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z1051 u69 69),Z4129,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),(R u57 Z2496 57)⟩,⟨⟨Z501,Z3615,Z501,Z501⟩,(R Z1210 u72 72),(R (R Z1823 u44 44) u52 52),Z2698⟩,⟨⟨(R u70 Z676 70),Z3817,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,(R u7 Z1977 7),Z2849⟩,⟨⟨Z875,Z4042,Z875,Z875⟩,Z1532,Z2264,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3471,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z4147,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1705,Z2583⟩,⟨⟨Z560,Z3654,Z560,Z560⟩,(R Z1291 u58 58),Z1842,Z2768⟩,⟨⟨(R u71 Z714 71),Z3841,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u61 61),(R (R Z2035 u8 8) u48 48),Z2889⟩,⟨⟨Z905,Z4061,Z905,Z905⟩,Z1550,Z2311,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z421,Z3519,Z421,Z421⟩,(R u7 Z1129 7),(R Z1744 u66 66),Z2627⟩,⟨⟨(R Z601 u5 5),Z3716,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1336 27),(R u117 Z1890 117),Z2791⟩,⟨⟨Z768,Z3878,Z768,Z768⟩,Z1488,(R u105 Z2112 105),Z2910⟩,⟨⟨Z957,Z4092,Z957,Z957⟩,Z1587,Z2361,(R Z3315 u112 112)⟩⟩,⟨⟨⟨Z459,Z3575,Z459,Z459⟩,Z1172,Z1777,Z2682⟩,⟨⟨(R u6 Z638 6),Z3763,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1384 27),(R u70 Z1941 70),(R Z2830 u53 53)⟩,⟨⟨(R u65 Z821 65),(R (R Z4024 u48 48) u112 112),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2170,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z998,Z4111,Z998,Z998⟩,Z1626,Z2398,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3373,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1003,Z4116,Z1003,Z1003⟩,Z1633,Z2420⟩,⟨⟨(R Z469 u66 66),Z3591,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1184 u8 8),Z1789,Z2687⟩,⟨⟨(R u6 Z648 6),Z3778,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,(R u70 Z1950 70),(R u117 Z2836 117)⟩,⟨⟨Z847,Z4030,Z847,Z847⟩,Z1518,(R (R Z2195 u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1069 6),Z4134,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u105 (R u65 Z1675 65) 105),Z2541⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3623,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u57 Z1225 57),Z1828,(R u117 Z2742 117)⟩,⟨⟨(R u7 Z688 7),Z3825,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1421,(R u71 Z1994 71),Z2863⟩,⟨⟨Z884,Z4049,Z884,Z884⟩,Z1537,(R Z2272 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3495,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),Z4154,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1720,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z575,Z3670,Z575,Z575⟩,Z1306,Z1849,(R Z2778 u53 53)⟩,⟨⟨(R u71 Z726 71),Z3861,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2061 u72 72) u112 112),Z2896⟩,⟨⟨(R Z921 u3 3),Z4080,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1563,Z2329,Z3294⟩⟩,⟨⟨⟨Z433,Z3545,Z433,Z433⟩,(R u71 Z1146 71),Z1752,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z616,Z3724,Z616,Z616⟩,(R (R u27 Z1347 27) u59 59),(R u6 Z1912 6),Z2797⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z3883,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1494,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z976 u52 52),Z4098,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1611 u64 64),Z2374,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1035,Z4121,Z1035,Z1035⟩,Z1637,Z2427⟩,⟨⟨(R u27 Z477 27),Z3599,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1194,(R Z1798 u67 67),Z2691⟩,⟨⟨(R u70 Z661 70),Z3786,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1393,(R u7 Z1965 7),Z2840⟩,⟨⟨Z858,Z4035,Z858,Z858⟩,Z1523,(R u105 Z2207 105),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3441,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1076 6),Z4139,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z550 u44 44),Z3633,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 (R u27 Z1232 27) 57),Z1834,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3829,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R u71 Z2002 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z894 u66 66),Z4053,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u27 Z1541 27),Z2280,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3505,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1116 7),Z4162,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1730,Z2607⟩,⟨⟨Z579,Z3696,Z579,Z579⟩,(R (R Z1317 u89 89) u122 122),Z1854,(R u117 Z2783 117)⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,(R u121 (R u105 Z2098 105) 121),Z2900⟩,⟨⟨Z937,Z4084,Z937,Z937⟩,Z1575,Z2337,Z3301⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3564,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1153 71),(R Z1768 u3 3),Z2675⟩,⟨⟨Z625,Z3739,Z625,Z625⟩,(R u27 Z1377 27),(R u6 Z1921 6),Z2812⟩,⟨⟨(R u1 Z798 1),Z4015,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,(R u105 Z2147 105),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z982,Z4102,Z982,Z982⟩,Z1615,(R Z2379 u112 112),Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3386,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u117 Z1043 117),Z4125,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u1 Z1647 1),(R Z2432 u112 112)⟩,⟨⟨(R u27 Z490 27),Z3611,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1202,Z1806,Z2695⟩,⟨⟨(R u70 Z670 70),Z3792,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1413,(R u7 Z1973 7),(R u117 Z2845 117)⟩,⟨⟨(R Z868 u2 2),Z4039,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1529,Z2258,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3467,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1089 70),(R (R Z4144 u48 48) u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1699,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z554,Z3645,Z554,Z554⟩,Z1274,Z1839,Z2765⟩,⟨⟨(R u7 Z704 7),Z3837,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1451 u61 61),Z2017,Z2886⟩,⟨⟨(R u27 Z900 27),Z4057,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1546 27),(R (R Z2302 u41 41) u61 61),Z3257⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3512,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z4166,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1741 u66 66),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z593,Z3712,Z593,Z593⟩,(R Z1321 u122 122),(R u117 Z1881 117),(R u117 Z2787 117)⟩,⟨⟨Z751,Z3875,Z751,Z751⟩,Z1485,(R u121 (R u105 Z2106 105) 121),Z2907⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4089,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1583 u91 91),(R Z2351 u48 48),(R Z3311 u112 112)⟩⟩,⟨⟨⟨Z450,Z3570,Z450,Z450⟩,Z1163,Z1773,Z2679⟩,⟨⟨(R Z632 u69 69),Z3752,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1381 27),(R u70 Z1935 70),Z2823⟩,⟨⟨(R u1 Z806 1),Z4020,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1509,Z2158,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z991,Z4107,Z991,Z991⟩,Z1622,Z2394,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3412,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1057,Z4130,Z1057,Z1057⟩,(R u1 Z1659 1),(R u57 Z2497 57)⟩,⟨⟨Z504,Z3616,Z504,Z504⟩,(R Z1212 u72 72),(R (R Z1824 u44 44) u52 52),Z2699⟩,⟨⟨(R u70 Z677 70),Z3818,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,(R u7 Z1978 7),Z2850⟩,⟨⟨Z876,Z4044,Z876,Z876⟩,Z1533,Z2265,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3472,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z4149,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1707,Z2586⟩,⟨⟨Z564,Z3656,Z564,Z564⟩,(R Z1292 u58 58),Z1843,Z2770⟩,⟨⟨(R u71 Z717 71),Z3854,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,Z2038,Z2890⟩,⟨⟨(R u27 Z907 27),Z4062,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1552 27),(R u105 Z2313 105),(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z424,Z3521,Z424,Z424⟩,(R u7 Z1130 7),Z1746,Z2639⟩,⟨⟨(R Z602 u5 5),Z3718,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1339 27),(R u117 Z1892 117),Z2792⟩,⟨⟨Z771,Z3879,Z771,Z771⟩,Z1490,Z2117,Z2911⟩,⟨⟨Z963,Z4093,Z963,Z963⟩,Z1589,Z2362,(R Z3316 u112 112)⟩⟩,⟨⟨⟨Z460,Z3577,Z460,Z460⟩,Z1174,Z1778,Z2683⟩,⟨⟨(R u6 Z641 6),Z3773,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1385 27),(R u70 Z1944 70),(R Z2832 u53 53)⟩,⟨⟨(R u65 Z824 65),Z4025,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2188,(R Z3104 u122 122)⟩,⟨⟨Z999,Z4112,Z999,Z999⟩,Z1627,Z2399,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3375,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1004,Z4117,Z1004,Z1004⟩,Z1634,Z2422⟩,⟨⟨(R Z471 u66 66),Z3593,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1186 u8 8),(R Z1794 u67 67),Z2688⟩,⟨⟨(R u6 Z650 6),Z3780,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,(R u70 Z1951 70),Z2837⟩,⟨⟨Z849,Z4031,Z849,Z849⟩,Z1519,(R u105 Z2197 105),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3433,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1071 6),Z4136,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),Z2547⟩,⟨⟨Z527,Z3627,Z527,Z527⟩,(R u57 Z1226 57),Z1830,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3826,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1422 u91 91),(R u71 Z1997 71),Z2869⟩,⟨⟨Z886,Z4050,Z886,Z886⟩,Z1538,(R Z2274 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3498,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1105,Z4155,Z1105,Z1105⟩,Z1722,(R Z2593 u122 122)⟩,⟨⟨Z576,Z3689,Z576,Z576⟩,Z1307,Z1850,(R u117 Z2780 117)⟩,⟨⟨(R u71 Z727 71),Z3862,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R (R Z2063 u72 72) u112 112),Z2897⟩,⟨⟨Z925,Z4081,Z925,Z925⟩,Z1564,Z2334,Z3295⟩⟩,⟨⟨⟨Z434,Z3546,Z434,Z434⟩,(R u71 Z1148 71),Z1754,(R Z2645 u123 123)⟩,⟨⟨Z618,Z3733,Z618,Z618⟩,(R (R u27 Z1348 27) u59 59),(R u6 Z1915 6),Z2805⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z3884,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1496,(R (R Z2142 u41 41) u58 58),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z977 u52 52),Z4099,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1612 u64 64),(R Z2376 u112 112),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3382,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u117 Z1037 117),Z4122,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1638,(R Z2429 u112 112)⟩,⟨⟨(R u27 Z480 27),Z3602,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1196,Z1799,Z2692⟩,⟨⟨(R u70 Z664 70),Z3787,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1394,(R u7 Z1967 7),Z2841⟩,⟨⟨Z860,Z4036,Z860,Z860⟩,Z1525,(R Z2221 u123 123),Z3198⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3443,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1077 6),(R (R Z4140 u48 48) u112 112),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1695,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z551 u44 44),Z3635,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1234 57),Z1835,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3830,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1431,(R u71 Z2003 71),(R Z2883 u64 64)⟩,⟨⟨(R Z896 u66 66),Z4054,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1543,(R (R Z2297 u41 41) u61 61),Z3245⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3508,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),Z4163,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,Z2610⟩,⟨⟨Z580,Z3707,Z580,Z580⟩,(R (R Z1318 u89 89) u122 122),(R (R Z1875 u5 5) u53 53),(R u117 Z2784 117)⟩,⟨⟨Z735,Z3868,Z735,Z735⟩,Z1482,(R u121 (R u105 Z2100 105) 121),Z2902⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4086,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1576,Z2339,Z3303⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3566,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1155 71),(R Z1769 u3 3),Z2676⟩,⟨⟨(R Z627 u69 69),Z3743,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1378 27),(R u6 Z1923 6),Z2813⟩,⟨⟨(R u1 Z800 1),Z4016,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1502,(R u105 Z2148 105),Z3095⟩,⟨⟨Z983,Z4103,Z983,Z983⟩,Z1617,(R Z2381 u112 112),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3388,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u117 Z1045 117),Z4126,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u1 Z1650 1),(R Z2433 u112 112)⟩,⟨⟨(R u27 Z493 27),Z3613,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1204,Z1812,Z2696⟩,⟨⟨(R u70 Z673 70),Z3810,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1414,(R u7 Z1974 7),(R u117 Z2846 117)⟩,⟨⟨(R Z870 u2 2),(R (R Z4040 u48 48) u112 112),(R Z870 u2 2),(R Z870 u2 2)⟩,Z1530,Z2259,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3469,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1091 70),(R (R Z4145 u48 48) u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1701,Z2579⟩,⟨⟨Z555,Z3651,Z555,Z555⟩,Z1275,Z1840,Z2766⟩,⟨⟨(R u7 Z706 7),Z3839,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1452 u61 61),Z2023,Z2887⟩,⟨⟨Z902,Z4059,Z902,Z902⟩,(R u27 Z1547 27),Z2304,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3515,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u7 Z1126 7),Z4167,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1742 u66 66),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z596,Z3713,Z596,Z596⟩,(R u27 Z1333 27),(R u117 Z1884 117),(R u117 Z2788 117)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3876,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1486,(R u121 (R u105 Z2107 105) 121),Z2908⟩,⟨⟨Z951,Z4090,Z951,Z951⟩,(R Z1585 u91 91),(R Z2353 u48 48),(R Z3313 u112 112)⟩⟩,⟨⟨⟨Z453,Z3572,Z453,Z453⟩,Z1168,Z1774,Z2680⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,(R u27 Z1382 27),(R u70 Z1938 70),Z2824⟩,⟨⟨(R u1 Z808 1),Z4021,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1510,Z2161,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z992,Z4109,Z992,Z992⟩,Z1623,Z2395,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3415,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1063 6),Z4131,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1661 u41 41),(R u57 Z2502 57)⟩,⟨⟨Z507,Z3617,Z507,Z507⟩,(R Z1213 u72 72),(R (R Z1825 u44 44) u52 52),(R u117 Z2729 117)⟩,⟨⟨(R u70 Z679 70),Z3820,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1418,(R u71 Z1988 71),Z2857⟩,⟨⟨Z878,Z4045,Z878,Z878⟩,Z1534,Z2269,Z3211⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3488,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1099 70),Z4150,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1710,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z566,Z3661,Z566,Z566⟩,(R Z1293 u58 58),Z1846,Z2771⟩,⟨⟨(R u71 Z720 71),Z3858,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,Z2043,Z2892⟩,⟨⟨Z911,Z4077,Z911,Z911⟩,(R u27 Z1553 27),Z2317,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z425,Z3522,Z425,Z425⟩,(R u71 Z1139 71),Z1748,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z609,Z3719,Z609,Z609⟩,(R (R u27 Z1344 27) u59 59),(R u117 Z1895 117),Z2793⟩,⟨⟨Z777,Z3880,Z777,Z777⟩,Z1491,Z2135,(R u57 Z2927 57)⟩,⟨⟨(R Z973 u52 52),(R (R Z4094 u48 48) u112 112),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1595,Z2363,Z3317⟩⟩,⟨⟨⟨Z463,Z3578,Z463,Z463⟩,Z1176,Z1780,Z2684⟩,⟨⟨(R u6 Z642 6),Z3774,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1386,(R u70 Z1946 70),(R u117 Z2833 117)⟩,⟨⟨(R u65 Z830 65),Z4026,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3158⟩,⟨⟨Z1000,Z4113,Z1000,Z1000⟩,Z1628,Z2401,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
