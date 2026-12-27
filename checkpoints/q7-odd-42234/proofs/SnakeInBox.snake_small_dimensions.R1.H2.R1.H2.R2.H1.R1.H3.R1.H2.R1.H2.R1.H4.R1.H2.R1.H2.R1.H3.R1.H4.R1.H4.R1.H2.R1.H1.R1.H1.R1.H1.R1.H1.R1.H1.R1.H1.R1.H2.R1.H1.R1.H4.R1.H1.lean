import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2470805 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 16107044871) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 745557)) (node (node (lf 253959) (lf 3457321) (lf 253959) (lf 253959)) (node (lf 89462576903014139050622984) (lf 139649252048936) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551833759) (lf 1603340847750594596)) (node (node (lf 30238247673875) (lf 3424599) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 126459138850916) (lf 7449600047) (lf 7449600047)) (lf 98531217785703672605851654) (lf 130857051963562)) (node (node (lf 102815008776339) (lf 57349) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 7583965257) (lf 141303419363561))) (node (node (node (lf 1335443) (lf 3178761) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 12482723857) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860085) (lf 6376087639)) (node (node (lf 1187857) (lf 3506485) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 117659958689846) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 855787295642878112) (lf 1892455)) (node (node (lf 118208171548823) (lf 3375461) (lf 118208171548823) (lf 118208171548823)) (lf 62125695672361) (lf 1486230763086635074) (lf 15906676941)) (node (node (lf 10805813403) (lf 12482723845) (lf 10805813403) (lf 10805813403)) (lf 101717107957927) (lf 1744981) (lf 203416228479026))) (node (node (node (lf 319495) (lf 3178773) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 2031633) (lf 56628003282983) (lf 56628003282983)) (lf 12685058205) (lf 140202699612319)) (node (node (lf 10134659219) (lf 3522875) (lf 10134659219) (lf 10134659219)) (node (lf 12550758563) (lf 138550948364346) (lf 12550758563) (lf 12550758563)) (lf 1017924579749298371) (lf 1071984270166999206)) (node (node (lf 31337759301641) (lf 3285391) (lf 31337759301641) (lf 31337759301641)) (lf 3557187619) (lf 14027432139) (lf 69826572574799)) (node (node (lf 6375858207) (lf 2031621) (lf 6375858207) (lf 6375858207)) (lf 1405154423310975000) (lf 12617996332616565440534) (lf 17181941996))) (node (node (node (lf 368669) (lf 3244315) (lf 368669) (lf 368669)) (node (lf 127005875298467) (lf 131951596797976) (lf 127005875298467) (lf 127005875298467)) (lf 11732696719070832476190) (lf 6913024067)) (node (node (lf 83418980840616371454885892) (lf 3408201) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685025453) (lf 16644735060) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 1117020816129425576)) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1482805) (lf 14966989007) (lf 16040911023)) (node (node (lf 10625473221738958618640) (lf 12214255623) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 136901614280857) (lf 136903762026649) (lf 140754603065534)))) (node (node (node (node (lf 286727) (lf 3227907) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 16912449543) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276715) (lf 8389353557)) (node (node (lf 647199) (lf 3195179) (lf 647199) (lf 647199)) (node (lf 10920724719606218145800) (lf 116560312827956) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 17248542909) (lf 130307766132963)) (node (node (lf 47832447000599) (lf 3391835) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 62129722662957)) (node (node (lf 837756402579759250) (lf 139269) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 131955422773392) (lf 141303419347177))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 14227767313) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810909) (lf 8523604055)) (node (node (lf 663569) (lf 3424567) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 131953610063926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1153025970560958624) (lf 1612349146651181094)) (node (node (lf 118209782210711) (lf 3506533) (lf 118209782210711) (lf 118209782210711)) (lf 11879702701) (lf 14698520779) (lf 139104396091621)) (node (node (lf 12684894365) (lf 14227767301) (lf 12684894365) (lf 12684894365)) (lf 855785096552530086) (lf 1531270608053633044) (lf 141303956185273))) (node (node (node (lf 1368199) (lf 3162391) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 17046683665) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971885) (lf 1004422578034032798)) (node (node (lf 12013723795) (lf 3350935) (lf 12013723795) (lf 12013723795)) (node (lf 4094009387) (lf 14630469704) (lf 4094009387) (lf 4094009387)) (lf 55530236715075) (lf 132506789404901)) (node (node (lf 10330320810210796666888) (lf 3441009) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959840803) (lf 15906513101) (lf 13503521126143398363182)) (node (node (lf 12819112095) (lf 17046683653) (lf 12819112095) (lf 12819112095)) (lf 136901614297269) (lf 12617996332616565440534) (lf 2089087))) (node (node (node (lf 1417361) (lf 3211553) (lf 1417361) (lf 1417361)) (node (lf 8486322024707295297670) (lf 98967321215016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 17114325179) (lf 1876195)) (node (node (lf 99516339626131) (lf 3539273) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 125358687682646) (lf 15906349229) (lf 15906349229)) (lf 8412670172895966150788) (lf 16040960203)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 31339638464533) (lf 16040714443) (lf 140203773452463)) (node (node (lf 725166411895472272) (lf 589831) (lf 725166411895472272) (lf 725166411895472272)) (lf 136901614182553) (lf 136354006204568) (lf 140203706269886)))) (node (node (node (node (lf 548899) (lf 3293443) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 10200743953) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844221098) (lf 1024085)) (node (node (lf 1695889) (lf 3178801) (lf 1695889) (lf 1695889)) (node (lf 128104984289447) (lf 126455917625396) (lf 128104984289447) (lf 128104984289447)) (lf 17248542897) (lf 130307766132933)) (node (node (lf 84022336846697872777953286) (lf 3318163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452267) (lf 139653412798566) (lf 16040452267) (lf 16040452267)) (lf 1035945575865442438) (lf 68726792429613)) (node (node (lf 1286173) (lf 10200743941) (lf 1286173) (lf 1286173)) (lf 34638307680279) (lf 5704933443) (lf 9445818464107210014896))) (node (node (node (lf 565253) (lf 3293453) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 14630469649) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12685107357) (lf 52232909938767)) (node (node (lf 1712273) (lf 3178809) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 12482838586) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644342851) (lf 131407277777123)) (node (node (lf 7896026205551489900678) (lf 3424615) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11879686313) (lf 14698504387) (lf 139104396091565)) (node (node (lf 2214846491) (lf 14630469637) (lf 2214846491) (lf 2214846491)) (lf 855784546461073558) (lf 118761551593620) (lf 140754200363192))) (node (node (node (lf 79790579942186610048679940) (lf 3375385) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 100065759117336) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148527) (lf 778321)) (node (node (lf 29138736029715) (lf 3227973) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 2031688) (lf 7315267629) (lf 7315267629)) (lf 55531042054213) (lf 132506789404841)) (node (node (lf 10330428900450345582600) (lf 3359091) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12148170915) (lf 5436465223) (lf 16175194287)) (node (node (lf 14966579355) (lf 1105937) (lf 14966579355) (lf 14966579355)) (lf 101717107875993) (lf 122609976533143) (lf 210015244501054))) (node (node (node (lf 1679493) (lf 3309861) (lf 1679493) (lf 1679493)) (node (lf 22542605918217) (lf 116559507521576) (lf 22542605918217) (lf 22542605918217)) (lf 17114325167) (lf 15504007363)) (node (node (lf 117108525703317) (lf 3375445) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 138552827412566) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 16040878283)) (node (node (lf 10404224882845128286226) (lf 3539325) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608782356) (lf 8781650092566125297862) (lf 62129722499121)) (node (node (lf 6644080675) (lf 14362001415) (lf 6644080675) (lf 6644080675)) (lf 33539064422427) (lf 12765570287405265141786) (lf 141304358969585)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 12080021521) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855786745484361882) (lf 8389304397)) (node (node (lf 1433759) (lf 3375413) (lf 1433759) (lf 1433759)) (node (lf 128104984289445) (lf 139650057355316) (lf 128104984289445) (lf 128104984289445)) (lf 17248526513) (lf 1062977070778040516)) (node (node (lf 87421443301523) (lf 3473761) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 16913465468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101424440460528091144) (lf 16980517101)) (node (node (lf 270365) (lf 12080021509) (lf 270365) (lf 270365)) (lf 11437260579666835947542) (lf 5839151123) (lf 9445818463007429755056))) (node (node (node (lf 1613957) (lf 3244303) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 15435874321) (lf 1368103) (lf 1368103)) (lf 139100906021045) (lf 122610245099727)) (node (node (lf 5570207763) (lf 3359035) (lf 5570207763) (lf 5570207763)) (node (lf 12550774955) (lf 125356808634426) (lf 12550774955) (lf 12550774955)) (lf 13624713411) (lf 131407277777063)) (node (node (lf 13745439023113) (lf 3309933) (lf 13745439023113) (lf 13745439023113)) (lf 8855234388183685070992) (lf 663629) (lf 1957999)) (node (node (lf 2080595991) (lf 15435874309) (lf 2080595991) (lf 2080595991)) (lf 31339772715033) (lf 52232641470535) (lf 2072701))) (node (node (node (lf 368657) (lf 3490073) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 117657945423896) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705567) (lf 1859683)) (node (node (lf 46732801155093) (lf 3211591) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 119860995244116) (lf 11611234469) (lf 11611234469)) (lf 97926681115943859833552900) (lf 136904835899561)) (node (node (lf 119307817394327) (lf 3506547) (lf 119307817394327) (lf 119307817394327)) (lf 12282388627) (lf 7449731143) (lf 140203907735759)) (node (node (lf 8191210140627843104918) (lf 11274616839) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416622745) (lf 122060220711062) (lf 141304358887615))) (node (node (node (lf 918828892453732484) (lf 3260711) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31339370061861) (lf 126455112319016) (lf 31339370061861) (lf 31339370061861)) (lf 140200551866551) (lf 1876069)) (node (node (lf 7822122132367603810436) (lf 3490133) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243499) (lf 131956025983066) (lf 4228243499) (lf 4228243499)) (lf 56630687899719) (lf 130857723248842)) (node (node (lf 120407194837147) (lf 3441023) (lf 120407194837147) (lf 120407194837147)) (lf 103915996995733) (lf 7583965263) (lf 13577312605488510795824)) (node (node (lf 11208532131) (lf 15301640199) (lf 11208532131) (lf 11208532131)) (lf 11584834534455804051482) (lf 14899962010) (lf 17249050873))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 16107233392) (lf 12013854883) (lf 12013854883)) (lf 103916399648939) (lf 745549)) (node (node (lf 385031) (lf 3506473) (lf 385031) (lf 385031)) (node (lf 10920724719606218145828) (lf 100067638165556) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9371806279240076607646) (lf 1603336999258325028)) (node (node (lf 47830433718291) (lf 3473751) (lf 47830433718291) (lf 47830433718291)) (node (lf 91277957943850287122169894) (lf 131956697071716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 98531217821735768159698950) (lf 1941613)) (node (node (lf 120407194820755) (lf 1105925) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 132505178595533) (lf 132507192074417))) (node (node (node (lf 1597587) (lf 3211529) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 12483436602) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860077) (lf 6376087631)) (node (node (lf 139273) (lf 3522869) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 119858981978166) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1153025970829459632) (lf 61029808365639)) (node (node (lf 118209782161559) (lf 3391845) (lf 118209782161559) (lf 118209782161559)) (lf 11215841098488869093392) (lf 113813212455107) (lf 15906676909)) (node (node (lf 10537361557) (lf 12483338298) (lf 10537361557) (lf 10537361557)) (lf 101717107859607) (lf 5704933445) (lf 1859763))) (node (node (node (lf 581639) (lf 3195157) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 2031761) (lf 56628540153895) (lf 56628540153895)) (lf 16980091061) (lf 140202699579599)) (node (node (lf 10403094675) (lf 3178813) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 139650460008506) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 8781695141208057757862)) (node (node (lf 18143619751945) (lf 3309935) (lf 18143619751945) (lf 18143619751945)) (lf 3557187603) (lf 13758980293) (lf 69826572574767)) (node (node (lf 86441664369572614550798358) (lf 2031749) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12416639157) (lf 1540282755446358038) (lf 140754468831420))) (node (node (node (lf 630829) (lf 3277083) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 16644243480) (lf 127005875364007) (lf 127005875364007)) (lf 12819325111) (lf 6913024035)) (node (node (lf 86321931657363) (lf 3424585) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 138552693194836) (lf 15906250925) (lf 15906250925)) (lf 954875284410613892) (lf 1117024664621465768)) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661834789) (lf 16040730831) (lf 17114718415)) (node (node (lf 10805829789) (lf 12214919222) (lf 10805829789) (lf 10805829789)) (lf 12416524441) (lf 136354006221012) (lf 140754602934462)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 16912539772) (lf 1351717) (lf 1351717)) (lf 105015911276699) (lf 8389353549)) (node (node (lf 9961593105864873607174) (lf 3260715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920724719606218129416) (lf 117659824472116) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12819308721) (lf 128108474425541)) (node (node (lf 47830836371475) (lf 3195229) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040468655) (lf 131956831289446) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 68727060930637)) (node (node (lf 981871590655615122) (lf 1187845) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638441930775) (lf 131955422757008) (lf 141303419347121))) (node (node (node (lf 73733) (lf 3195149) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 14228267092) (lf 125906229469349) (lf 125906229469349)) (lf 11658900734477227884572) (lf 6376054815)) (node (node (lf 1187977) (lf 3473719) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 16644489270) (lf 1400875) (lf 1400875)) (lf 1153024871049330848) (lf 1612345298024710182)) (node (node (lf 6715326495144419672198) (lf 3539301) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11879702697) (lf 120410416439491) (lf 132507057823949)) (node (node (lf 12684861589) (lf 14228168788) (lf 12684861589) (lf 12684861589)) (lf 855785096552530070) (lf 119311307415701) (lf 141303956054201))) (node (node (node (lf 1630343) (lf 3211543) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 17046839422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100905971869) (lf 1144036915530088606)) (node (node (lf 12013756563) (lf 3547567) (lf 12013756563) (lf 12013756563)) (node (lf 7315234859) (lf 15301640264) (lf 7315234859) (lf 7315234859)) (lf 55530505150531) (lf 136904835916005)) (node (node (lf 10330428900450345598996) (lf 3457393) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3959840787) (lf 15906480325) (lf 16175194343)) (node (node (lf 14966595743) (lf 17046741118) (lf 14966595743) (lf 14966595743)) (lf 12416639145) (lf 122610110881991) (lf 69826438225983))) (node (node (node (lf 1679505) (lf 3277089) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (lf 12819292335) (lf 15369789635)) (node (node (lf 117108525670547) (lf 3195211) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 126458199326806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026937276964839556) (lf 16040960171)) (node (node (lf 50031738724379) (lf 3441021) (lf 50031738724379) (lf 50031738724379)) (lf 33538661720085) (lf 14966972615) (lf 9372026984762097385646)) (node (node (lf 1335331) (lf 1105992) (lf 1335331) (lf 1335331)) (lf 1531963) (lf 1794139) (lf 141304359002361)))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 10201735192) (lf 55528357437477) (lf 55528357437477)) (lf 855787295844221082) (lf 696349)) (node (node (lf 1302663) (lf 3211569) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 131953475846196) (lf 128105521160359) (lf 128105521160359)) (lf 17248542881) (lf 130307766132901)) (node (node (lf 84023517438318590189256710) (lf 3375457) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 16644964464) (lf 12819226791) (lf 12819226791)) (lf 44535120453701) (lf 13429734148748914294828)) (node (node (lf 1946378261) (lf 10201636888) (lf 1946378261) (lf 1946378261)) (lf 30239992635415) (lf 5704933395) (lf 8892402629997261095088))) (node (node (node (lf 1122437) (lf 3326221) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 14630920282) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16980091067) (lf 69825364451415)) (node (node (lf 1204243) (lf 3211577) (lf 1204243) (lf 1204243)) (node (lf 1342097980676988962) (lf 116560715481146) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 5570617411) (lf 128108608643271)) (node (node (lf 7896026205551422750854) (lf 3457383) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030833321) (lf 981897982156300482) (lf 139104127590605)) (node (node (lf 2214846487) (lf 14630821978) (lf 2214846487) (lf 2214846487)) (lf 1515577) (lf 14295793812) (lf 140754200232120))) (node (node (node (lf 684626317392527492) (lf 3408153) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 100616656707747) (lf 102264782405656) (lf 100616656707747) (lf 100616656707747)) (lf 34638576148511) (lf 778273)) (node (node (lf 29139004465171) (lf 3293509) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009381) (lf 16912449608) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 136904835915945)) (node (node (lf 88520954929301) (lf 3391859) (lf 88520954929301) (lf 88520954929301)) (lf 12148170899) (lf 6376005711) (lf 140203907735783)) (node (node (lf 12819095703) (lf 1187975) (lf 12819095703) (lf 12819095703)) (lf 136901614297257) (lf 122060287959238) (lf 1720444884026638398))) (node (node (node (lf 1417373) (lf 3162407) (lf 1417373) (lf 1417373)) (node (lf 31339370061863) (lf 117659019165736) (lf 31339370061863) (lf 31339370061863)) (lf 17114325151) (lf 15504007331)) (node (node (lf 117110136316053) (lf 3391829) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 139652339056726) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 16040878251)) (node (node (lf 10404368998033204142098) (lf 3359103) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363446580124630417428) (lf 1712209) (lf 1657386792662171728)) (node (node (lf 2886000675) (lf 14362402902) (lf 2886000675) (lf 2886000675)) (lf 34638576050203) (lf 122610245001371) (lf 17249067257)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 12080783412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1548349) (lf 8389304349)) (node (node (lf 1695903) (lf 3391797) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 102266795671606) (lf 128105521160357) (lf 128105521160357)) (lf 17248526497) (lf 1062977070778040484)) (node (node (lf 100615582834835) (lf 3490145) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 17047683198) (lf 1450033) (lf 1450033)) (lf 1477220814650114056) (lf 16175177933)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 11437233557518980268054) (lf 6107586627) (lf 811091))) (node (node (node (lf 1105927) (lf 3260687) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 15436226662) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021037) (lf 140202699612375)) (node (node (lf 1812127763) (lf 3391803) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 126456320278586) (lf 102816082649251) (lf 102816082649251)) (lf 15235326147) (lf 128108608413863)) (node (node (lf 31337759301653) (lf 3342701) (lf 31337759301653) (lf 31337759301653)) (lf 1466419) (lf 630853) (lf 69826572574823)) (node (node (lf 4228112411) (lf 15436128358) (lf 4228112411) (lf 4228112411)) (lf 31339638497305) (lf 47834326425623) (lf 8389500989))) (node (node (node (lf 630801) (lf 3522841) (lf 630801) (lf 630801)) (node (lf 127005875314855) (lf 119856968712216) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672815) (lf 6913040483)) (node (node (lf 46732801187861) (lf 3227975) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 125358553464916) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 136905372803241)) (node (node (lf 119307817394325) (lf 3539315) (lf 119307817394325) (lf 119307817394325)) (lf 12550824099) (lf 7449862223) (lf 140203907735727)) (node (node (lf 1318945) (lf 11275395112) (lf 1318945) (lf 1318945)) (lf 16711622837) (lf 136903762043093) (lf 141304358756543))) (node (node (node (lf 253969) (lf 3375401) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 131952670539816) (lf 26940786647049) (lf 26940786647049)) (lf 140200551866543) (lf 59930162520101)) (node (node (lf 7822230220957683957892) (lf 3539285) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 16644784218) (lf 7449468971) (lf 7449468971)) (lf 56630687883331) (lf 130857723248810)) (node (node (lf 102814874558611) (lf 3473791) (lf 102814874558611) (lf 102814874558611)) (lf 99517816152213) (lf 5436448841) (lf 1657386792661942320)) (node (node (lf 11476967587) (lf 15301927012) (lf 11476967587) (lf 11476967587)) (lf 11584834534455803985946) (lf 122060489179290) (lf 17249050865))))) (node (node (node (node (node (lf 548869) (lf 3195139) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 2031623) (lf 15235080355) (lf 15235080355)) (lf 103916399648923) (lf 1024091)) (node (node (lf 647175) (lf 3522857) (lf 647175) (lf 647175)) (node (lf 10920688686960707141640) (lf 102266661453876) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12819341497) (lf 13134568224772871192612)) (node (node (lf 30238650343447) (lf 3490135) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702699) (lf 16644866148) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 68727060930661)) (node (node (lf 120409073901723) (lf 1089543) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 114912791199888) (lf 141303419363537))) (node (node (node (lf 1597603) (lf 3227913) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 589841) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860061) (lf 8523604059)) (node (node (lf 270353) (lf 3359031) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 125356540198966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1153025970829459616) (lf 61029808365607)) (node (node (lf 100615985488019) (lf 3424613) (lf 100615985488019) (lf 100615985488019)) (lf 11216124826914795126800) (lf 13893214411) (lf 16980484301)) (node (node (lf 12684861595) (lf 589829) (lf 12684861595) (lf 12684861595)) (lf 100617327796375) (lf 5704933397) (lf 1851570))) (node (node (node (lf 1122439) (lf 3227925) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 16912449553) (lf 30239724199971) (lf 30239724199971)) (lf 16980091053) (lf 140202699579551)) (node (node (lf 12013707411) (lf 3195197) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 14227767368) (lf 1417261) (lf 1417261)) (lf 42336097181763) (lf 1044962122311188646)) (node (node (lf 31338296188949) (lf 3375473) (lf 31338296188949) (lf 31338296188949)) (lf 3959873587) (lf 15906480331) (lf 69826438291535)) (node (node (lf 10805829787) (lf 16912449541) (lf 10805829787) (lf 10805829787)) (lf 101717107974313) (lf 1540278906820018198) (lf 17181941948))) (node (node (node (lf 9887797121271134814212) (lf 3522847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6715398561535624495238) (lf 138548666662936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12819325103) (lf 13060754226330580041762)) (node (node (lf 99516071190675) (lf 3457353) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 139652204838996) (lf 12684992677) (lf 12684992677)) (lf 1026932878448541828) (lf 1117024664621449384)) (node (node (lf 7969822190145161576584) (lf 3375485) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286629) (lf 13893198023) (lf 17114718383)) (node (node (lf 10805829785) (lf 12482723847) (lf 10805829785) (lf 10805829785)) (lf 16711622825) (lf 119311374647448) (lf 1153061708313116862)))) (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 17046683655) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 8389353501)) (node (node (lf 1302673) (lf 3309867) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 119858847760436) (lf 97318121824421) (lf 97318121824421)) (lf 17248542905) (lf 128108474425509)) (node (node (lf 47832446984211) (lf 3277149) (lf 47832446984211) (lf 47832446984211)) (node (lf 11745452199) (lf 16644882534) (lf 11745452199) (lf 11745452199)) (lf 963883583311200390) (lf 68727060930605)) (node (node (lf 981886983952629915) (lf 1089553) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772698647) (lf 5839167571) (lf 141303419314353))) (node (node (node (lf 172037) (lf 3244301) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 14362001425) (lf 125906229502117) (lf 125906229502117)) (lf 12685107381) (lf 8523604047)) (node (node (lf 1319057) (lf 3506487) (lf 1319057) (lf 1319057)) (node (lf 32438747504683) (lf 138550679928886) (lf 32438747504683) (lf 32438747504683)) (lf 4765294659) (lf 1612349146650951718)) (node (node (lf 7895918115861830975622) (lf 3359079) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132503030849705) (lf 13893198019) (lf 132507057823917)) (node (node (lf 846764701413228692) (lf 14362001413) (lf 846764701413228692) (lf 846764701413228692)) (lf 828762948696850582) (lf 14497259716) (lf 136904835801273))) (node (node (node (lf 1122313) (lf 3227927) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298010295745849426076) (lf 1144036915530023070)) (node (node (lf 801725406134829203) (lf 3178821) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288703013) (lf 15435874376) (lf 3288703013) (lf 3288703013)) (lf 46734412161093) (lf 128108608659625)) (node (node (lf 10330428896601853558792) (lf 3482023) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12282405043) (lf 1062963875027697860) (lf 17114734831)) (node (node (lf 10671579287) (lf 139271) (lf 10671579287) (lf 10671579287)) (lf 12416639129) (lf 122610110881943) (lf 210015244632158))) (node (node (node (lf 1286277) (lf 3178789) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 102265856147496) (lf 26940786663461) (lf 26940786663461)) (lf 12819292319) (lf 15369789603)) (node (node (lf 117110136283283) (lf 3162451) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 15906660555)) (node (node (lf 50031738740763) (lf 3473789) (lf 50031738740763) (lf 50031738740763)) (lf 93089501971846011145191444) (lf 16040714439) (lf 1974385)) (node (node (lf 2617548835) (lf 14227767303) (lf 2617548835) (lf 2617548835)) (lf 34638710399003) (lf 6107586635) (lf 141304359002353)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 11274616849) (lf 55528894308389) (lf 55528894308389)) (lf 855787295844155546) (lf 1024077)) (node (node (lf 1433735) (lf 3244337) (lf 1433735) (lf 1433735)) (node (lf 101716705222821) (lf 16644472884) (lf 101716705222821) (lf 101716705222821)) (lf 17248526521) (lf 128108474179749)) (node (node (lf 84023517546404981246148614) (lf 3408225) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (lf 1477224663142154308) (lf 13429788191944442740780)) (node (node (lf 4093878299) (lf 11274616837) (lf 4093878299) (lf 4093878299)) (lf 34638307581975) (lf 6107619411) (lf 9445818464107209818288))) (node (node (node (lf 1220741) (lf 3162383) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 15301640209) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665325) (lf 69825364418639)) (node (node (lf 1543675923) (lf 3277113) (lf 1543675923) (lf 1543675923)) (node (lf 11745468587) (lf 117660227125306) (lf 11745468587) (lf 11745468587)) (lf 6644359235) (lf 128108608643239)) (node (node (lf 1253401) (lf 3506535) (lf 1253401) (lf 1253401)) (lf 16174686381) (lf 1679437) (lf 139104127590573)) (node (node (lf 4228128799) (lf 15301640197) (lf 4228128799) (lf 4228128799)) (lf 31339772813353) (lf 118761551593620) (lf 136904768684216))) (node (node (node (lf 756683911430455428) (lf 3424537) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127004935774371) (lf 10201137176) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705591) (lf 663585)) (node (node (lf 46732801122323) (lf 3342661) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 17046683720) (lf 7315234853) (lf 7315234853)) (lf 97926090784102505085681668) (lf 136905372803301)) (node (node (lf 101715094462613) (lf 3424627) (lf 101715094462613) (lf 101715094462613)) (lf 12550856883) (lf 7449747535) (lf 132507192058063)) (node (node (lf 14966579351) (lf 10200743943) (lf 14966579351) (lf 14966579351)) (lf 136901614297241) (lf 122060287959190) (lf 1720444884026638398))) (node (node (node (lf 1679517) (lf 3211559) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 119858042454056) (lf 26940786663433) (lf 26940786663433)) (lf 105015911309487) (lf 1859779)) (node (node (lf 117110136348821) (lf 3424597) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 125358956118106) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 16040681643)) (node (node (lf 87421711769747) (lf 3383707) (lf 87421711769747) (lf 87421711769747)) (lf 11363464594523139899412) (lf 5436465225) (lf 1657386792662171696)) (node (node (lf 6644097059) (lf 14630469639) (lf 6644097059) (lf 6644097059)) (lf 32439015923739) (lf 14899962058) (lf 17249067249)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 12214255633) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504365) (lf 12839492371139302883356)) (node (node (lf 1695919) (lf 3424565) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 12214403126) (lf 128105521225897) (lf 128105521225897)) (lf 17248493729) (lf 1044961022799544484)) (node (node (lf 118207768879251) (lf 3514795) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695688749) (lf 139654889193596) (lf 62125695688749) (lf 62125695688749)) (lf 1477224663142154248) (lf 16175177901)) (node (node (lf 237589) (lf 12214255621) (lf 237589) (lf 237589)) (lf 11437260579666835849238) (lf 6107586579) (lf 811059))) (node (node (node (lf 73735) (lf 3293455) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 16107044881) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021021) (lf 122610245099679)) (node (node (lf 5570224147) (lf 3440955) (lf 5570224147) (lf 5570224147)) (node (lf 11745452195) (lf 131953878499386) (lf 11745452195) (lf 11745452195)) (lf 13624729795) (lf 131407143297191)) (node (node (lf 18143619768329) (lf 3162479) (lf 18143619768329) (lf 18143619768329)) (lf 3691421747) (lf 7315497029) (lf 62129856897103)) (node (node (lf 4228112407) (lf 16107044869) (lf 4228112407) (lf 4228112407)) (lf 1405154423445291032) (lf 52232641372183) (lf 208915598770236))) (node (node (node (lf 237573) (lf 3162395) (lf 237573) (lf 237573)) (node (lf 100617059360931) (lf 125354526933016) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672799) (lf 6778806339)) (node (node (lf 83417800140907063963435012) (lf 3342663) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 126458065109076) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 1117024664621465828)) (node (node (lf 119309428007061) (lf 3252619) (lf 119309428007061) (lf 119309428007061)) (lf 12550824083) (lf 14027448523) (lf 17114718439)) (node (node (lf 2214846489) (lf 12080021511) (lf 2214846489) (lf 2214846489)) (lf 101716973658265) (lf 119311441764505) (lf 140203773386943))) (node (node (node (lf 385041) (lf 3408169) (lf 385041) (lf 385041)) (node (lf 31338833158153) (lf 16644374568) (lf 31338833158153) (lf 31338833158153)) (lf 140200551866527) (lf 59930162274341)) (node (node (lf 7822230220957885309060) (lf 3359063) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 138553095848026) (lf 4228243495) (lf 4228243495)) (lf 56630687948871) (lf 130857723052202)) (node (node (lf 120407060603027) (lf 3506559) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 62127843418185) (lf 1657386792527724592)) (node (node (lf 12013838499) (lf 15435874311) (lf 12013838499) (lf 12013838499)) (lf 11584825526706189451290) (lf 14698496154) (lf 17249018097))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 2031751) (lf 12013887651) (lf 12013887651)) (lf 103916399583387) (lf 745501)) (node (node (lf 385055) (lf 3162411) (lf 385055) (lf 385055)) (node (lf 10920724715757726105608) (lf 12080185396) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12819341473) (lf 1603340847750348836)) (node (node (lf 47830836387863) (lf 3539287) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 62129722662989)) (node (node (lf 120409073868947) (lf 1106053) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 1080978823360118928) (lf 141303419363505))) (node (node (node (lf 873787397950718084) (lf 3293449) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 1187912) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 6376054863)) (node (node (lf 401425) (lf 3408183) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 126456051843126) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1153025970829394080) (lf 1612349146651181126)) (node (node (lf 118209782145171) (lf 3457381) (lf 118209782145171) (lf 118209782145171)) (lf 11216124826914660876304) (lf 13758980291) (lf 16980484269)) (node (node (lf 10805813397) (lf 1089608) (lf 10805813397) (lf 10805813397)) (lf 105015642742935) (lf 46734814781461) (lf 141303956185305))) (node (node (node (lf 1237127) (lf 3277077) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 16912621692) (lf 56628540137507) (lf 56628540137507)) (lf 16980091037) (lf 1144036915530088654)) (node (node (lf 10403111059) (lf 3277119) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 14362001480) (lf 3020251173) (lf 3020251173)) (lf 46734143692867) (lf 1071983720075411622)) (node (node (lf 31337759285257) (lf 3408241) (lf 31337759285257) (lf 31337759285257)) (lf 3691405347) (lf 14027432133) (lf 69826438291503)) (node (node (lf 10805829783) (lf 16912523388) (lf 10805829783) (lf 10805829783)) (lf 101717107974297) (lf 1540282755446259734) (lf 16980476092))) (node (node (node (lf 1286289) (lf 3178785) (lf 1286289) (lf 1286289)) (node (lf 8486285992611741450374) (lf 139648178307096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819325087) (lf 15504023779)) (node (node (lf 117108257235091) (lf 3490121) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 119861129461846) (lf 15906218149) (lf 15906218149)) (lf 1026937276495052932) (lf 16040960227)) (node (node (lf 7969822190145161560200) (lf 3391869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538930286613) (lf 14966972619) (lf 140203773452495)) (node (node (lf 10805813401) (lf 12483354682) (lf 10805813401) (lf 10805813401)) (lf 16711622809) (lf 136354006220952) (lf 1153061708313116862)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 17046757502) (lf 55528894275619) (lf 55528894275619)) (lf 102816351084699) (lf 696397)) (node (node (lf 1433745) (lf 3457327) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 125356405981236) (lf 128104447402149) (lf 128104447402149)) (lf 12819243169) (lf 130307497681093)) (node (node (lf 47832447049751) (lf 3342685) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226795) (lf 138553901154406) (lf 12819226795) (lf 12819226795)) (lf 1035941177349128326) (lf 68726792429645)) (node (node (lf 981886983952621714) (lf 1187973) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638307680295) (lf 6107603027) (lf 9445818464107210014928))) (node (node (node (lf 303109) (lf 3260685) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 14362484822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12685107373) (lf 8523603999)) (node (node (lf 1450129) (lf 3522871) (lf 1450129) (lf 1450129)) (node (lf 32438613270563) (lf 139650191573046) (lf 32438613270563) (lf 32438613270563)) (lf 5570601027) (lf 13208364209366475784230)) (node (node (lf 7896026202252887867526) (lf 3408231) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16174686383) (lf 14698537163) (lf 139104396091597)) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (lf 855785096552431766) (lf 14497259668) (lf 140754200363224))) (node (node (node (lf 40134926082057) (lf 3277079) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 98966247473176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1564735) (lf 1144036915261587614)) (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 16107044936) (lf 4094042157) (lf 4094042157)) (lf 55530505183301) (lf 136905372803303)) (node (node (lf 10330428900450345598984) (lf 3506545) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550840499) (lf 1695823) (lf 16175194319)) (node (node (lf 12819095707) (lf 1187847) (lf 12819095707) (lf 12819095707)) (lf 16711622839) (lf 119311441649815) (lf 210015244632126))) (node (node (node (lf 1417349) (lf 3227941) (lf 1417349) (lf 1417349)) (node (lf 31338833174565) (lf 11274879016) (lf 31338833174565) (lf 31338833174565)) (lf 17114325175) (lf 1892579)) (node (node (lf 99516339658901) (lf 3277139) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 16644751446) (lf 3288719403) (lf 3288719403)) (lf 43435608825923) (lf 15906463915)) (node (node (lf 50031738707987) (lf 3506557) (lf 50031738707987) (lf 50031738707987)) (lf 11363464596172608782372) (lf 16040845519) (lf 62129856946257)) (node (node (lf 2885984291) (lf 14228185172) (lf 2885984291) (lf 2885984291)) (lf 33539064487963) (lf 6107586587) (lf 17249067261)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 11275477032) (lf 55528894341157) (lf 55528894341157)) (lf 846779546229620890) (lf 1024029)) (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (node (lf 97318121808009) (lf 138550545711156) (lf 97318121808009) (lf 97318121808009)) (lf 12685025441) (lf 130307497435301)) (node (node (lf 84023517546408279781031942) (lf 3440993) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 12101424440460528091144) (lf 16175177957)) (node (node (lf 237595) (lf 11275378728) (lf 237595) (lf 237595)) (lf 11437260579666835947558) (lf 5839151171) (lf 9445818464106941382832))) (node (node (node (lf 1351813) (lf 3211535) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 15302008932) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665309) (lf 69825364418591)) (node (node (lf 1812111379) (lf 3309881) (lf 1812111379) (lf 1812111379)) (node (lf 11611234467) (lf 119859250413626) (lf 11611234467) (lf 11611234467)) (lf 13356277955) (lf 131407277777095)) (node (node (lf 18143619768341) (lf 3539303) (lf 18143619768341) (lf 18143619768341)) (lf 16174686377) (lf 5436448837) (lf 9298240007367613317292)) (node (node (lf 6375612447) (lf 15301910628) (lf 6375612447) (lf 6375612447)) (lf 31339772813337) (lf 1761367) (lf 1153058409375531192))) (node (node (node (lf 237585) (lf 3473689) (lf 237585) (lf 237585)) (node (lf 100617059377319) (lf 116558433779736) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705583) (lf 193520355377184)) (node (node (lf 29139004497941) (lf 3162439) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 117661971955796) (lf 11879686315) (lf 11879686315)) (lf 97926681079912863791333380) (lf 132506789388457)) (node (node (lf 119307280507029) (lf 3473779) (lf 119307280507029) (lf 119307280507029)) (lf 12282388643) (lf 6375989319) (lf 132507192058031)) (node (node (lf 14966841503) (lf 10201653272) (lf 14966841503) (lf 14966841503)) (lf 12416622761) (lf 118761685827734) (lf 141304358887647))) (node (node (node (lf 1679533) (lf 3227943) (lf 1679533) (lf 1679533)) (node (lf 31338833174537) (lf 125355600674856) (lf 31338833174537) (lf 31338833174537)) (lf 105015911309471) (lf 1859747)) (node (node (lf 6641530511650192507012) (lf 3473749) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 15235375275)) (node (node (lf 102815008792731) (lf 3408255) (lf 102815008792731) (lf 102815008792731)) (lf 11363464596172608667668) (lf 62127843434569) (lf 13577312605488510795824)) (node (node (lf 6644129827) (lf 14630838362) (lf 6644129827) (lf 6644129827)) (lf 11584834534455804051498) (lf 122060489179290) (lf 141304224751857)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 12215001142) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504349) (lf 1826911)) (node (node (lf 927837191354318982) (lf 3473717) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 116560447045686) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17248428193) (lf 1062975421309026468)) (node (node (lf 100615985504407) (lf 3195235) (lf 100615985504407) (lf 100615985504407)) (lf 62125695688745) (lf 1477224663142137864) (lf 16980484325)) (node (node (lf 499741) (lf 12214902838) (lf 499741) (lf 499741)) (lf 11437260579116744491030) (lf 102157552558725185994768402) (lf 679987))) (node (node (node (lf 188423) (lf 3326223) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 16107315312) (lf 30239724216359) (lf 30239724216359)) (lf 12685058221) (lf 140202699612367)) (node (node (lf 5570256915) (lf 3506491) (lf 5570256915) (lf 5570256915)) (node (lf 12550791339) (lf 16644522042) (lf 12550791339) (lf 12550791339)) (lf 15235342531) (lf 1071984270166999238)) (node (node (lf 31338296188951) (lf 3211631) (lf 31338296188951) (lf 31338296188951)) (lf 3959857203) (lf 893005) (lf 62129856897071)) (node (node (lf 6375596055) (lf 16107217008) (lf 6375596055) (lf 6375596055)) (lf 1405154423445192728) (lf 1540282755446358086) (lf 141304224653501))) (node (node (node (lf 368645) (lf 3195163) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 126454038577176) (lf 127005338427555) (lf 127005338427555)) (lf 11732412989545260630046) (lf 6778806307)) (node (node (lf 83418980732527781374738436) (lf 3375433) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 131955623329876) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 1080992019110461608)) (node (node (lf 6789122479188201341064) (lf 3449251) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 6863008549520194945170) (lf 14027448519) (lf 16040911055)) (node (node (lf 2214830105) (lf 12080701492) (lf 2214830105) (lf 2214830105)) (lf 136901614280873) (lf 136903762043033) (lf 140754603065566))) (node (node (node (lf 647185) (lf 3424553) (lf 647185) (lf 647185)) (node (lf 31339370061833) (lf 138549740404776) (lf 31339370061833) (lf 31339370061833)) (lf 140200551833775) (lf 1603340847750594628)) (node (node (lf 1237015) (lf 3408215) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 139652607492186) (lf 7449468967) (lf 7449468967)) (lf 98530627489893313900199942) (lf 129757540335786)) (node (node (lf 120409073885339) (lf 3539327) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 7583965261) (lf 132507192107241)) (node (node (lf 15235063971) (lf 15436144742) (lf 15235063971) (lf 15235063971)) (lf 11584834533905444192282) (lf 122060489179290) (lf 1157564759124410608))))))
set_option maxRecDepth 524288 in
private def p2470805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92c43a8877100e202c42f883902e618c40454c0d8e8e022a451c81d11452fae1f28337054d21e62228078901f00144ca8239027e06e407f805d000600044c08beb133a045c425884f100e203c42f887902e2092c17e8c0d133227041e98bcb075e226440f897308de194c3e889c8981f25a444d8372981b0d341e283ac97d726b40028995047204fc0b480ff07260e544e08beb0db21b6c36989a5136a26f44dc8c0b8cb6301a604c81b11f1301e018802f00561604602c51f11c2300e40a8c0192461a0a5ffc7f90f652ff6018802f00561a0c491881511c2146c27685d697f716a4493894d11ed2fc647c891d11412fae0ed81351316260c01483e517de26e402989a5054e0cac5f889b517d626645fccbe90f622fde2ed8bf58ff226a430889c497e725a44794bf19316260c33387b50f621b14248850b0b96076404f4bef806200ac3d887f30ffa26944e489bd17db160439d851f0f9e2f9446f4beb806200bc016802b06e6226c44f881510322384493851b0d0613b432c86c497d30f7c3da4be796d2227a5f2c97512e52f8e2c0851e97c318ec2ec488b911605ca5efc4f70d4d2f7632d868297b722445ecc803110e0aca5ebc98300522f361ac8357004d2f1e4ae8876976b0f3c3d844798e961b02158cbc70f6100161588239027e06e407f805d131200bc015800113020014084899d13822ed4145887b10fa207c40a897311362f5c4d0817106aa2f3442f83b10a9e201c2278479106e272404582ff0f9d2f5e5d48bd1979626625dec33f06e52ed611c899d176a0bc45d4899900ba2624000898117a2022c41b880710be05c419f8baf177a2f561fb8bd3903e22e25e8c54f179d2f361aa8bcd07612f3e4c58983079e0ebc236846b013d2f364c5898308ee11d404f43f58fde1f02002c2b1047204fc0dc80ff00ba00bc0158001130200144ce811710962134403880b10be20e40b889c1175226645e5889b102a21f41fa828a97970cfc5e4c02f005a0dca5ddc3cf0f650fd611c8ba913320cfc4c4898105e2022c5d78bbd103e0fd45dac44f079e0eba5d7c31b03b6106c21089c5079e1fe425543f58636076c45c897307ee106c1e783f509552e9e28d88db87e2220a002c2b1027e06e41c98395048608fc5da89c1000a26921b6c5db0d960f6c3da40058636076c02e8989006200bc016802b000a00044c0836d011620dc41c88071016217c46d81730a06146c46f88e1103e20544b9889b0ca62ebc5dd436d8636076c017802d174e237c470881f102a22e44b9889b17920fdc1b689a113320fd421683db09552f2618d81db005e00b420d83f509562f1e1ed8bbb86e626625dbc6cb0f5d0fd63f987fd139226f43a087ce87e7146c1f8c81b11cd0ac611c82f707e62edc121899d03720ac41f883f5027e03fc017802d00560a2c43e881511362eea5e1c4fd0b7e156c3534bb787e606e417b805f000626045e18bb6978b24044af8978978704fc0848bb497830f6c5dcc7fd0f612ed64c48031005e00ac00289810516220c40d88e7134a2e9c28d808b0a062ece41c8bab92ba236a1f9c1b905ee0ac41f883f5047204fc07f805f00ba2624001800113022eac0b983f3133a2ed44d68bb9177a207c47e863101162ecc41b4bbf934a13e428d46318b2a18c427e85be977b00bc016889917770db44cc8ba913812ee617b805f000626045dbc24f176621d25dac2f700be000c00089810b6e045c4258bb3900e222415943f380ba06e400082f7175605cc09f810904860fcc4e04bb18a362692311c58f0b510fce18d82b107e20fd41f981db131200c4017802d005600144c089a50c46022c41c880b11b6140c28d88df11c2207c40a897311360db44cc8653175d188e18d81db005e00b45d388df11c2207c40a897311360db44cc8623175d2e9e018802b174d2ebe1ed87d10c0a27244e287f3175b110c2554bab85ee017c001888b90c6203c44582b297530d341e483ac974f146c2a8851e8563017c02e8003000205c41588863174b25044454ba3867e10841b74ba1867a0ed412183730d5622645cfc97512592e7626886829737196c3404b998e161c340324b97887e01e25cac5db0ba92e4e09b839897231a7434d854b0e5a01e25c7c69d0d36152c2714b858ada2e125c6c7690ada027a5c5c2c10e012e2612a86d30d892e1e3a58700970b0c5c04f4b838fe21f7a5c0c5450bf92dfe2a287c096fb10142fc4b7b89da130c2604b798cda1e925bbc10f021a2cc25bac8ab16e725344994b7181921e925b7c47d0c8a1fa25b6c41303ae17e25b5c1870bf12da640c892696cf04241cc4b6584860e5a5b1c7ef0f892d8637587d70f852d7e20487a496bb205444d837096b719bc3d24b59900e0354402801296af1a7c34c86d9045d2d0e009821716852d561ad835d004d2d4e37d870105d2151403c4b518eca1d8c04f4b4f906e2d360328b4b900e20aa400c80100252d2633a85310dfd2d1e33a8677004d2d160098b4380ca20044b08828968325d44524b3f925a1a9a59ec7270e4a01e259dc52f0c7e17d259cc34f085a104a59bc7a316452cd622a87ce966714ac2604b31848e0924597c013011620144b18836965b201c595c83701152ca640b896a964f12ec25c86f8964b048c2eb4b2384b61b12590c189002a01e258fc0350186068c0c4808d00f1) (q (ReplayFast.packedGroup 6 0x1f32630c031005e00b4015815110a6215c40a88191136220447282b1050e269462fc9950a3e1b6c62448c3918610aa62bc3db0f652fbe5f789c0980b25a444d4bef80ba2624016802b000226043f989c908b611540b8885f100e20dc045862d17de25cc40f885102a10e4e001802d0056315c602838d072605444298857102a206444d88e51382269462a82b1805e00b41584c55806200ac62a851f189316044de4c0598ae000c0b480ff006200bc0158c4907660ee44ca89c10f62309c36c86db137226944da89bd0b02196c6024c5d91c2248e4b48922989300b4015815110a2207c4528397067a0d144cc89a1189230544e44c5b8e6201e262bc0ff18ae27243f989c090b3247442c4c5793821fe44e28c5718b318444d44c57806200ac2ed8b950bae187c27687d1134a0fcc4be4c49806200b4015815110a2214c40f8815114a25cc4798c4890bb258442e4c558d9e1b6c4dc82431329314e3e8855b0f9d31263e883970c3e1e7c4e085a9172a26a2622c08b02e620dc5a8c96310bd00163f087e30c8a2d42001c0ff027e000c00281091889310e1aa8c42988b26740ed8c45089e11bc23584631392268431489c1189227143e88973103e21ec44c88df124230bc628c031005e00ac14389a5132a146c27c8c27137130be1e7846313421ff424489bd005e00ac5d18999069a2ea41bf8c2f005e096c11589b9136a313e3828b9a989300bc0168c4913320cfc6258372989b236c28f4c4b987a2262624c3cf0ff21ec44c5802908860d345d4837f095607e414782df06721b541184c45933a05a44e083cf07560ebc1ab8bd7188a311e4e28605136214c42fe4c459316260c3fc84a509521ec4222830705220ce43678266988710cc2094c418e9a1f8261fc7410f9930f640f89730fa130ee22183c3094930e61aa83aa986700c40168c32986f146c4ca84f904b626e261ac7630fbd30ce2c685a898630d341e483aa984320644404c0b8c722ec629785fe9673136c2d648fb8e6a01e2002c005089e26b409f81b901fe0174018802f005a00ac0008981138223ec4ce8117079e203c42583ab1332201c19d837310be226c4508173102a206c47088f9184226a42ed8bb10bad23ee2278003027e06e40b480ff00ba2624017802d005600044c08391181626e447d89c908aa116c4d081711672217c4cc880706e620dc44c889b0116207c40a862d12e621f45f78c27185f0a1c4ca4bef8ffa1f343a089bc91f7076c017802d00562fbc4d888fb185b1fcc613c6d307ca1ec2605c44f02d201744c4802f005a00044c08c0b1392115422d89a102e2217c403883701161d143168b3913320dcc44c881f12e61f32605c1db005e00b401587f317de26c460588fb932a23ec613899891f71fcc017802b07b61ecc2ed828713522214610881d11f5302e0ed83e509520cdc4de87b10db2269460589b49853217c4b1884a981b1d4c3f04bef9316260c31d81d916a21fa259bc96912cd202e30289c4800b26b44e08003027e06e40b480ff00ba00044c08bef133a045c424884b109a200c403880b1122217c41c8171000a05ca02fc5db0f690016017802d00562cdc4ca805f137200144e48625185200144e4898b13062624017802b13022ea4407826308da027c2a7850b0116175c2ed89a9184223c4479881f102a25cc43e87d505ea0a02002c3cf0fe611bc1d782630009017e4ca813500be2624017802d00561a8460689c90c4a30b44cc833f06e6226444d881f102a25cc43e87d505021cec3a38324985b0f3c4c18029069a2ea4407831304ce00840fc837f0706110424480f91857176c3d94c2993320cfc613c373182f226c40a887d050d30360ed8983079e1fcc23783ab075e12a41ab830704cd2cde1e98c0d1372096c36983ad17ae142459b4c0d931200bc0168981182e27243128c2713320cfc1b98899103e25cc3ea87451819309e4c58983131226045d4880f04ae11b404f854f01161d1c3ea8973103e23c461089a9172a176c2b585d6984300c40168622982f0f4c0ed87f308de0ebc25482910f612fe62ed87ae97df305c4cc8bef132a2fe44dc8c21072e1e743cf83db006200bc016802b050e21f440a88f3124616a434189a9136a30962ed8c238d961ed2610c02f0056307e452881f183b21ec1434c1b8fe630661ed87b097f300c4017802d00560a1c43d887d103e2054452892d11e60e5c3ce879f0d5616a427689a90bb6175a5f7cc1713322fbc4dc86d307be2fe260bc02f005a0cf41b98397180f2d0444c4bfd8fe61ec25f7c3e517fa272460b833b0f3a0cf41a28999134210b41bf8bef04561b6c4da89a5180e26f260bc3971152205c4bc86530fa12ff65fe833d068a26644d08c1588d22ce25fecbfd0bb626a430089b10c7617e2609c9230d52304640a892e97fb00bc0168397114a207c44c837313322fa436c89a5136a196c5fe48778c3e1752407c34d07860eaa3f3c63d0bb100164c58983000a190c322809e800b262c4c185d90a161af404f84730fcd000e09f81b901fe00144078109133a265411c802f005a27041e98ba9075a0ebc4cc833b06aa113c4d0887706ee226c40a88e11822000c4dc4c11806200ac3698b37176313b45d84877883610844e286318ff21f12001c05d131200bc0168003000226041bb8899103e22e447e83f705ee) (ReplayFast.packedGroup 6 0x26441f087b101fe17844d489a5027e317a47ec97511f9188e5e7800313220f8407f898b130600a43fc87f3138a27243148c370f6a188c4ce8c1d17eb01540b180f317e930de2f08c58827f23cc47b88151032315409f899c983b1b6436989b5137226941f6892318a92f3e4d6800313220f842ef87b301fe1fe43f987fd138a27244de8bcf1901304e36c86d3183a26d44dc83950cb61cec60983ec985f2e7c4904bf78d9e1b545fb89b8983b1b6436989b513720fb439d89270f9e20644bd4c0183b60592001c00313812fde1f689b488bf022c22f88c79076250446348c592c623125dfc7190f812ebe27c86a691cf19a43d248b98cd2220638b869a8aab154c2aa485f869e2d6a41fc32b0941206e1a7842d06fd204e1eb833709410ac60458813107d04fe44088e5186d000e1588109133a03fc00183b3027e206c42f899907762654018802f0f6231c461386d911c226e44da88150cb6300242fc0ff056204244ce8003027e206c639881f12e630c423789c9089e2622429c42107f1206e1d9802f005a206c4cc87f90fe61ff461c89c5139226f44d08629067e10841ba889b102a269448a85810cad206e618844f0fe61ff463689c887e700c401586d3134a0fcc4dc4817925a25d446f4003805600b407f82b1021226740018817079e30e44d0885302a2206c4cc83cf1872268419f802f005a00ac1b988991136207c40a88b910fa23846288c71047226541d7828b089e2ebc1fc481b856204244ce80ff0006205c1e7802b005e203c5d48bbf089e11bc11c881f139224b463d8995050e206c4d24853805e00b44298857102a206444d888111ca30dc42f481b806200ac43d8883103e206c4b988e70fa216f428d4817933a2fdc3d587f90fe630e44e289c9134218a440b8999101e2ea42278239131225cc40f887b113224846174bf7933a1fe43f983cf138a272461c86291342205c4cc86230f69205e017833f08422e8c44c889d103e205c45c897312d60fe41fe87cd0f7a113c15587390e060eac5f6c7a30df5188e3f989c9079e00bc015880f17520d34227848904721f441bf8973051e207c60e8994856326b407f82b1027e188c4d283b3006200ac3d88bf713320eec4ca8c270db61b645f689b897ef2f442ed89a90c2222144e24bed937a26d42c083ed18ba147a5e8c3b30f65188e5fb862291f300c40158bec8c471fe43fe89c5137a3164018802b172a175c30f84ed134a160428d86570c46238a158c9ad000603fc6418c870bb626a44d28c8b089e317c47988f9102a206c45082b1133a0f3c61c8c3117a2268262fc98b006200bc01680290c2227143e287c10836110c22384450e06266403c83770e6616a444f89b50f3620644938684856331543d882b107b6323262ac8e110fa00c4017802b18aa0a1c62f4c8d867a2662645c5db135200bc0168611138a1f1420d8443086626644d08377067e322644e83f9102e22f2643cc83006200bc016802b18ae2eec4cc899d067a0dcc44d881510a623840a889a50cab195428f4c85896e143a641c9ad17ee320c4d680ff0ff227145e7cc590fe627243fc89c51316260c5ca85d70ad618142d689b1096e18f4287809f190a26741318bce990b260c014845513422d545ad4c83935a03fc3fc87f30ffa27144e489bd1902176c62c4c81934a31642c0803100562e542eb861f09da145c61e88de97c72f8c4d24c7f88721f1a63ec187083131de3958078910b110c3e2481d903a2212637c7170f25316e3a287cc90ff257c43f4c4797ca24825ebcbfb1739000e00189c087db00c40178bdc82e31cbc62d405d88de203a001c00302e204244ce816901fe01742278c3113320f3c61c83ab075e26845eb8c4707da1ec41c883bb18e6265440f892d18ed311e3fc8c4687df2ca444e405d82e204244ce800301fe0fbc1d9805d13921fcc2378c7318620ebc40f8999125a0eec3d88c7713290fce63b84f907e624d202ec0ff000605c4084899d07de0ecc6378c73103e24b44b9805d13320eec4ca8c7b8f62309c36d86d9137226944de89b509f231e639d8ba78cb61a9a02ec0ff175208e43d88c77132a26940dc8031005e00ac3e8805d0b7a2e9c1424c778472096c36c89b9134a26d427c8c758cb61aaa639c3b311be2efc4cc83bb18e226525dfc92111be21ec018802f00562ea411c87b118e226541428bbf13721b2c36789a5136a26f428f87710d0d2efe018802b177d31c6018802b184e2efc4dc4c6f8ffa31b64de86290fa225cc40f89130cae16044d24c6b986626a2634c65b0e761aa21f7c02b005a054442b88191102239461b89990722214c40a889b005e0f3c61c89a107de0dca61cc4631871319e12d86c0986f00c4017802b175208e41438c371349262631487d080bb01744c4800113021f443e786350c660bd46224c65924621f2630c643177b1d9c3ef485f977a2662405c7cd100f2f944894391805e00b4015815106ee0e2e602885282e3270402e81b9000226041c58389022e212c403885f02e605c44d6800307220ecc40587b30bb618044d44bcb8626027a311c817122d0e46018802d005605444298815113623cc5e5899910160e442ed86231351202e3fc880a97df0bbc15943938d9e1eba1c8c3c90f650e2e4d68003037226741c9838b072a0e445f78c611381318e32b85558aaa))) (q (ReplayFast.packedGroup 6 0x35445254cf599ea1ec2652c98f13a632926eac75d1b8531be05880af0e9631ba47ac95f11e9374e20787a49ba32ca43404dcf92be24926e6c4430709372e4af88549b6f36dc4bd4dc98fe61f8a6e3c7f30f6537163fe83929b871fcc3ef4dc18ffa315a68dc65b1a3536fe4b58dbd92be238a6ddc0ed070122be46588ae9b7319a434c4db796e61a9a6dac98f13a6009c5e68b789b671fd43ef46f78dee10626d8c73b1a2136be115829e9b5b02340338dab819606226d4c7a5179b263c4e98bcc965b196c3828b2c9b4f0d543d24da5931e274c65287a49b470cec5ad4da18256321c0638412968f2d1c3d24d9f842a0dca6cec4f91b3716fc3538d9996e6240a669c7af0f660f9436f4cbb815e02b42278cbb19a612a266dc0b1015e336a65dc0af015a32ea6cbc5330df1365605880af0e061d2c3c94d93869a1e92472c94d11ca146a6c8c44f0751363e1a788e69b1b0d544734d8b8d961b026c4c97b1b0f1dec6c2c94d1295360e27c8d818b0214526bfc34f0f4935f61a987a49af71ca405880af0fee35e636a87989aef199c11586cd0d3935d627c8ba69ae71cec27c8d71979e1f326b7ccf107312eb605780ad07b62eb26b6c6cd0d3135ae1cc8b77072d20e641c808a9ad31d343f24d678d921a626b2c75d0fbd336e39c8cda9ac7022c41d894110d607826b0c7390f29357e22a83450fa2340c1cc4d5d8fde315248dc91d1235356e04689d301e603b40954d598a622d2420785fe9aaf0b0420c4d5593a6263c5a34d33815a02ac1f085e11a65354e07f85c69a9f0f6c6a74d518fe602bc056846f079e12a26a7c0af015a12843ed84aa9a8f02c40578d469a9b23f44894d4b84860e6a6a4c7030e9a1e526a3c74d0f2d3516048808d0c9d350e39d87cc9a83196c6564d3f811a274c0aa80c1025534f63b98d3b92e634e64ba89449a6f1dac37c4d35869e104a699c0f302cd34c62318a229a5f0f3c3da4d2d815a02ac0918d2b87aa0592694c6d3142d349e22787e099b313b466c4d1f819e347a692c7390fc1348e07683848fdb1fb466e4d21824630da68fc4c30b61347610a8b9a9a3708543414d198de6106268bc5df07e5345636787969a2709b43ba4d118cde28ea687c6cb0ed53436381867e97672ecc0454d0b81b20dca684c2430d51341e1f28a169823090c3d086a91822254a682c3971a0725e4680c95f115133fe4bc8cfd92be24c267dc21506de2f9c5ce4cf982460f340b24cf78cde1be267ac3e70bc933ce034898f03fa08ba678c905123a22b2677c8ff12d2254a676c243142d33ae1a68ce98cce1e92673c3db143533963ae87e099c704242e14ce189f2289a66accd506e1337e24287b299bb02c4057874d19b71c643ca4cd98e721a9a603cc070731335e05780ab07a6320266ac8fd1131334e1e78a1e99a30f7c3d84ccf84c21b1a666c2610d89332e3f687c2999318a43e64cc7868a0e62594cb29124933161e4834d06fd330e2c08772998316043be4cbf815e02ac1e982a8997b13e43554cbb889e11542538433144532e61e184aa996f133c33f4cb5899213c428d4cb38b2e2002658c4c30b6532be38187c6995b090c3554cab8b5232a63098ca78b22164c5a24ca586a20d4c01348a5914a25d44284ca38bb6289c2688a2a900b258c4024b4f969e022a650c1090b89327e27c8b3f8b021dcc4a28975167d32761ef82a8993716345174c9981ae0dc264bc2390d51325630f85f8992720a40324c9188d2129a596c4d10cfd200e596882a9003200c4004c8f89f216fa646c0bf02e513a625c854309d10e8e0fc83a307051cbe3fd872e9917196c3a58b0c990f03240954c838796320612d82a690f3111c43c4c7b8a92151c34c4c738eae097c3604c7187960ea2636c7df0fc611cc5c24be38a162f8a635c7570f2d1cd63e087330e6a31aa398c6670d391cbe3e087310e5e31ae03c8c5f888e1f1262ec3bb009e054262ccaf30bb62b9262ac46f0fc5312622183809137312444d4c378bba175a609c74b0d7d303e39c87cc97ef0cc41544bf5929a23925f1c7550d7d2f463818698924f08e436348f388aa262240cc73b175d20561f387b287e70f843d9413f8cde1afa000c9c1027e0004001899107e62f44018802b0bc2177c4d489a5135a206461943f387661ec2000c13f138200041d980ff006200bc016802b07e61fe43f987fd138a27244de88f3133a30e44d0833f08420dd444d881511c22f8a479c3b5182626521f9c3b311e50ef65f28964822b177c3da4001933204fc1d989c10006264407f898b130600a447987a70002249c4ce8c3117520fcc249805502c900064e0813f076626644798003000226044938115077a21244b088b0924f1ff44de87f313921e9c1d98003132203fc4c589830052304c5fa48f3800626443da87f9186e271209fc9c1027e23ca40fc81f125a1aaa479c0031322303c4d683e7006200ac3d887b318aa269440cc8f311ee205440c88e1124e2fdc28f4c558bc231aa628c74d1705303e00189910bbe31443d9413f9382314409f89990006264407f87f90ffa27144de8c37006200bc01587b5134a303c2c0899d0a3e30e447089a1102a226c5d14c4992d221f2607c02f005a0cf46078c5497ef2fdc6244c5180060f9c4c84c1d8c5226245e7cbc50b7d188e4af8900827f2f3c3118c570006) (q (ReplayFast.packedGroup 6 0x19bc3634b4781ae10a41b84b3f833a0dc2418c065122220c20a3c6330b2a16fa002c3e5028e00143d849738b0234f4664492d8946129418d81db0efa195c469c94b129a2462415c1cb095100161f2814710aa2b8c0028ad7158a1b6436986db15b62b7456f84f910562b9463c892f125a25a44ba8967128a3682415c4f90cb6215457187050fc21ce459f4549925a25d424dc9451985051e5a38a9f000a2b5c1f28ac504d628a44d489ed0fe61ff43fc8ae515be2b8c2c0849b199225e44bd895f129a2274471894b0ee61c0c38286170f762b6c5cc86691c821b6434d869910562a2410584c312c60cf41ba851f10460dbc0a3805089371fcc572800515ae18a456287fd15be2d1c54f83e504d61ce43a1873b0e822b74369866f0d7e1b04276823904b235fc544883514ae152424d4835867a04241db839b19e2171a2a4ca2b135610c45a984030f49126e33787fd15be16044f78a29135227b451589ab1c7e04d4276866f0a0e12f404f86f9035e0794381808b094220d418d89610efa20844a4805106d7257c471851c800b0f9424d8e3b07ca126c3d88b47153e2b142a4849b000a2b941f2885515c638dc56d88d314ae1b4c5aa8add151216041b5485588661f121b5c3b70cb61c143b98949128e25144af896912ea249442a893112ce25cc3408c690f7a1f3c3e6836b0ca60e540a54b5587ca10b440d82990945234e1f288a98bbe1eca002c49b13de28ac00248379c4a1dca24dc54907ca2b145a38a9f0fe61ff43fc8ae515be2b8c2c08e6d151222a42ef87a714ae0edc41b849b15b922a646987b50da62b7224dc9ef145626ac0298b47153e2a2419e8ac50b02126c20d8431085e126403c82a705520954105823506de199c44f87a5129a2d544a584dd17a21dca24dc9ef145626ac0298ac50b022d1c54f849b06361dec4a4894512be25d445489730f9a187c5ad87a316aa142436285d9047203fc1cd449b854e391425082590f462d5424d85090d7e17640e58e46906f2a2454f8ac50b0227bc51589ab0d42234c2ef87a714ae014c41b877b0ee60c6c3818705054e0aa456d866903f2239c1148b5704d22d5418a8b26906f0cf451489a913da25244a2895f12ea2274454893112e61f3c3e6845b08ba18b4045883712c639ac4158239054a082c1b9836f01ae39c6213861500c9234e4698adb1cdf1b643da48d38e0a1dcc4a4894512be25d4498897318f213b44694e6d8ff22b8c3fe8adf07ca0d3c720881b15b6082c38287731292257c49286810cb21e922a4c3e5145626ac39c8e6d1cde2b7c36d83370f22128c3cb8431085e152403c4e6f8e721f84572873b184e2b72736c73913de26ac3f987fd15ca2b7c39d8add0da619bc35f85091c7f2d543d248d39c7e1f3229bc4ad0a6d201640280128a6f1dd43b983230a6e225c26a891111a539ae1cd86ad01fe13b43e68e698c3e1762733c323169701945a5889297db2fb420848d192ba2342732c2f305e20e5a731c0cf06e1233e4b188ce9cc31c0c3828ae308661f0a72fc0c3034603ea72ec1fb0469396e10182010821396639c84ed0d7d395e69d87749cab1c0c7274e538ebe1afa728cbc519c50ef61de87bc9c9f25a44b387bc9c9b1d743f44e4b8e7204fa463c2470cc61aa2230c73d0e7e022c46384609c930b042084e478ade027a722c4131c5a1282721c34f08213906115881a9b431cec38287750f7a0c6c20d84a28937071c24d8da09c7f187c2e94e3d8c761fa271ac60515b138b60e281a103d138a60ed86569c3738a43534b47968e2b5c1aa83cb18722b8451589ef0752095c7168ae504b62b7411c80ff1c3638dc71a8e3b95be38e636d87b09c6f1b643d84e3586aa0f2c61c80ff075208e412d8add15c228ac4f782571c5a2b945a38ad71c362b6c634892f12d2259c3d88adb07960d541d482910946106c2198ae31c671c143de4e1b87961ff470d8adf12f21cec314895f120224c42e1879b0d5138c63b98d399a7224b2716c7f31c5938be29684c0968f27bc1e583551872049c4d58b469c5b1f843f1856f03aa027a499c94d0e7224cc3564e2b8b2a2b62714c79b0b89389e3ba8e258f7a388e59b89469c4308e407f83ae9c3f106420881a516a531de38186fa8e5b1cb463b48d792c2235a70ec6810d0e197426a4e1b8ffa1fcc56f8ae51992262439d844f15ba386612d83a89c2f0d1422a83f89c2b09841d84e138f8a38462fc85f505d206945bf80789c1f117431b87d09c1b34f459a4ccd8ce63332705c50d0abe15b43c94e098c4e195c2a885be9c0f125424483a89c0b0e0c1bf81ab01f1380e236811f07552e3e5c78e0180721a726ffc5490b0931063f88c409bfb1b6c668495392a61e8266ec2210d352f2e0248bca99971c643a68cdd199537ee3ad847b0fc137d601a80390b61337666e87f10fbe1f8432186451be90e2e1c583709bf30cfc19e8a9a9bef176c2d74df588e2111c04f898702e21f0266ec7f119b937ae10a8deb1a3937ce503809e9be3074c2ec4def834a17f2632cc65050d37b64b088349bd72f9c1b74de98d4e30bc33f4cef8f4233bc2df4de7806a00e42d9493d8ea636ca414c0650e9220a44b0893c9bcb022c088883b1282213a6f1c33f06dd37866cc85be96eb2dd41cb4ddf8fd61f7a6eec0b1015e1c5c6edc7fd0f31376611c86aa9baf) (ReplayFast.packedGroup 6 0x3a2c4c149878cd21be42b389869d1b049c1d54e8b8f7a1084744c60515193a1e19c82e31d0b0b5c37d4e838c0a2442740c4b909b6282a4f7c02106a627ba739c6e50d813986210870513ee0fbc3de4e5f86be011c02483ae9c9717f450580750311365e01b8035070d310e02580490d8d283e2dd839a94171be416e8736940f2aac4ac82010751280e3d285af0b5a0cec06280cf09be0dc44a983571505261e33489870df627fe34f89d383f6274a4fdc6690df61a6c10389d293ef08545d149f399fa188c27c85bf0b8e1e6c07f86ab0472090c1d78aa893df03b44f5c38307020b9411849e7836637b24f1c5310a52277e27285ac93b719a426f89d78a62130216ec6f905ba1c024e9c2d9045d274637d86f90f4a14c410383591281261e593866909c2365a4c1c605156d25d61098b9a804f26fc0134961935e25824afc9ab12bd25764cf895c92b7271c4ad4959938625624abc9cb12ad25564d3895492a7266c4a94951932625424a6c9bb129925064db8940923f265c48f491d93462472488c9b3122125a62318c42813f263c04f490b931e242a484c98d1211011601980448077261401d48c9805223224b1c0371c950156019805480a700cc0294051814600f4028409f930e027a00fc01f013d007600e809e8037006c04f40279406009a4b0c9f3004d257e4f7802692bb278c013495b9416009a4acca07004d255e507802692ab27ac013495393be009a4a8c9d7004d25364ff8026928327ec013491f93b6009a48ec9e7004d24464fb80269217274c013490993a2009a04ac095004d024e04980268097012c01340498092009a022c045004d00ee01d80269193260c0134097812e009a023c047004d019646480648117244404540139222004a413c911104d20be4a0882e90232504408480d92822032404c95d101121be4ae886e909b2574426484592ba2112412c95d104919964b18664920b258c48548eb92c623aa444c9631111210e4b1884290672584419488792c2221a439c96110e521264b0884890cb257c43248ef92d2254a465c969121122ee4b488ba907b25d441e41c39196070a460c8cb1181216e465885a91db24744824303929a0c0a3d0c95b0f41223e4ac87a090cb25543d0483d92a21e8241dc9570f41199648f86648b3f23bc2cf483391da167a181c88f0605070e43281c2811720f4045482f9076022a032c83300c920b64168064902320bc03240139022004a406c80d002520264048012971719dc5c544618e7611826f4c65b1bd12dde01f8b76966301045984e0b8096382a636c04b18d939763348e7287470d5c1d14e538fd61f0270ac3571c29380e1e68e0298e719cc6394b8d80962e32089c03f02250c960538324970f19bc5c34327814e0c9a0f0c0a503c1037e01680de81c300b40704323814e0c8a10cc02f0431086e017821a822f00fc08b4111807e0442126c0410499092e020824a849f010412744ff808613fa281c0430a051406021850089af00c426b44d58062135226cc03109b12e263398b8880a300ac02840dd805a0372725c2d91cb939061ed881a9c7f0f5c7204bad8ff22eb26ffc0b11bfd34b62ef8d2c98df1b246374c858096321266bc6d319ad321e0238c868b1302c42c4450d80961432288c04b0a21143e025850e89cf00e42734055808a01522c5c0b10b15161605885848b0f02c42c340f7806a03da07cc03501f103ee01a80fa867302bc19c4053808a014a0f4c0ad03d12e160258b848257011c095412d808e04b2098c047026104be023812e84cb01241324133808e04ca271c03909c503f601a80fc846f00dc11b4269809209a2133c04904cd139601c84e489d700e42754235806e08d2118c037046108ce01b8232845f00dc1174e2d815a38b271cc0351cbd13a601c84e892cf0d5470c494b8a5e17d229bc50b0d8d001657080050a6e309a498c3e51c71001600283e515c100160028ae0924b079c2554005800a14dc71c45618ade15843cb45638f22158c3cc400595ba2b7c5708ac50a6e0f9471b8adb1cc2196c002846915ca1cec22787cf12f225ec4af894d124a24c44a5867f18f2240628987728a6f14dc57048e38a5e19bc3af86f88a6f14dc00289ef14561194233809f1356238c33389010a0e38fa480c6d31ca5238e002846915ca1ff456f87f915c614dc36989ef14561194233809f089e2b6c3828ac50b02238c4af890112ce34f43e749678e72392c27685650a1615ac3378ad70e0218a420685bf0b2a17ec56c48e3929225e43b989891c96142c56b453795c22b74002848d0922118c54f846915ca1194227826b13de28a44d487fd0ff22b7c571873b0f9e25e44bb897b12be25a44a6892511c624c44b3894b0a6e2b6c36c8ac50b0219a43b987030d321a6c26182210a3e09a402682a69cff0edc5b345378e7631a432d8705173631e412487730cfe1ef416985810a6d201e40386569cfb08a41544e7b87ca38da73cc6ef0bf922764af889c9cef06842524e758c5220d2739c7210df2150c34c4e7183a2104a736c0d1029538ee38d871d00f12e6615c841090071d043a18b991b42200c71d4ded9bda022a5cccda10c2e2e62735c61f0fc5391e27c8e1a800b00145704e458a3a147c25684d89c771ef42148e709c4b0c0417f83969b4311745e8c62f0fa12e664018b9896ab)))) (q (q (ReplayFast.packedGroup 6 0x3c5a7d3c6130c1e2d327b9c33f1ee5169e1b9879b0b4e1a0a7d2c60316993e8e3cd868091530f3c4544fa18af6147a7cfc73b16693e761068211194d3e6e5fa88569f332f9c1b94f958bae175428485050c9a02641334f9381b2194c62e4f878d961cc27b6c5910b26200240ac5df10293cf636a8a609e63187c07f8b9482db05b479b4f198b3a20220b6cf871eda05b478c8f308a7b1a0c595853d16993c966028373019e16ba78ccf3d1e4a189478c4f25842a0cfc7928b190bb61ecc1e783b3155a3afc4bc889d1f253c967878215067e176c3d98f951e493e5e25685029f2b0ecc6028f9386e63e460678df69f1b3d747c68b19155a3e3e2ed8bba9f1b3c3c32d8215067e176c3d983b31a3e3c964bb87d1079e3c927c5ca3913fa2d3a7c4c2151a3d3e1e7908b1c9a3f248c60286831a3e0dca7c2c5dd1f07048c2ea4f81848208f45974f7f8bba16b27b6cf6d1eae2c627bec69d0d323dee173822e9ef331ec2c24f77879a3dd609183aa9ee71074108836e9edb05b42ed87af0f661b2c7b68afd152e29fc58e8b0f0c4a3dc67ae8f6f879e2ab27b6c5db0f5e16b434887c09ec30f3c54e4f538d961b547a98581161505b60b68f611eae3dae5718f698c022bf27b3cebf176a2ab27b2cebf176a2a0a7b1cbc50f993d860b68eed1e6a3d5c57e8af1163a16547afcf5b176a2ab475f89790c46338c3d785e114c93d7675f8455076a090c7aa4f5b8daa1b2c58a8b0f1eb335cc5694f578e3e1f027aacd031dd53d4e3658acc9ea30f9c3db4f4f88aa0e627a6c8ef1e9725dc3e64f498ada14327a3c6670d961afa7a2c4df09813d0e33386989e83157c2c2416d82da3cf679e8b069e7f0c7c3bd4f3d936e28dc789416d9e2e05b479acf0f16313cb622c8457169d3c3e3e287c11386290c787416d9dda05b44d78af1145e3c4a77bcaed079e24b4575416d82da3c625a5cb4b064924b636787b082db16540b6844f125a2a5c5048a45138a29fc58e833f042a26244bc889d0c4621942e1865d0cbe181c3018ef71e062992496cf35089e165419f8f2d111e3c8410a865f0cba113c2ca898912f225f444e86231236181c30185bf0b863c8c02180011dee24b279dc5e11e730f543d9492d9e0624b20b6c16d1e6f2a5c79aca1b13363c4a799c16f168905b60b68f3194fe223e4cb8a171e2505b6447816c9e5b23bc4bb87d11e4105b619f859502da20f4477892112ee1f44796416d8c06181c10a85950cba197c0b68a09148a271458e898912f23c0c44e862314ca170c77bc3bb02063bdc6f1416d9e42197c32e8215067e16544c4897912ee227431188bb0b7e170c02180010f8a106c1ba8de307f202d41da83bb02da201442581109e07178440a492d9426264c789488f842a0cfc2ca85a1125a20f444788ef19de2484489889911da25dc2e180011e063cb658e82151e593cbe422882c9e5b3bfc3404f03837a3c8c02184570f9a15644178ded108e0cfc3038603192610741ba8de3016a0eec06f492d842a0cfc32d865d0cbe3c0c5048a45138a2c745878455155a0f3c3d987b10bc21b3c5698a65162a16041dd804f1e5630146f1837308361074068892d1002107c29f8c929e5721f448a828b0cae3c9e18d81db09513c0e7818c051e4208547928cbb079e1ecc2f08f130f8a264c20d8f269e53160428e4f278776378a781c59511fe170c2df8f031e423c9622a899f143e3c4a5d9c04308ae1f342ac8bb30a013c8e05480a50cad3c0e27689771e063c864e58a4b1e253c0e32d86590f9a1ce478189bb14763c4a781c0ff1c2a32ec1e783ab06b2379c3e28c431e0621e2519ca33003e006c00e89109e3f378c78ec41b0f893c6e19f88ee9e2f3c5c3008f19936628cc7898afc9e2f2b8c78ac9ab14563c4e3e08f118f8a3c3e2238b3c9bcb115c6f24f0d909a20e2785c5e50f653c261ab82669e0f3afc782c8ef12ed3c0e5bf84c10a961f02780c1e1102221aa77fc7030f813bf619f8c0511de0dcc6f1865d0cbe036c06a841d1002183c6494efb951a18845454ef995ca180457f4ef7883a2d1277acae11de7180457d4ef18c022ada777c60115453bb677686250c522b9a776caf30c422bfa775c345072d3ba615a86fc9dcf181457d4ee58582387a771c57f0af22d3a770c0f51dbf11041c04edd8212171a76dc60515fd3b660e581e89daf1cb403c84e10d3d3b56188831504113b4e12f86c69da32aac55f8ebf16353b3e1608e3b0df53b3671d86f89d9702742b38ec98e020b741614ec78ad6159c2604ec58096011c2eb413183aa04c2761c1d103113b0626f85ac9c0300dc7004ebd92d625946de8be51d763af475f8a6b14a23ae454e4ebf88aa1f4275eca6d15623ae45294ebb94ce2a0456a8eb98b02013c28e4d4196122a045888d41155d3ade323856f0c9a02640ea876b0d6e175a75ac56f0ed63ace04c864e9d6300dc01a83829d5f19dc325c3510f49191e325809b0c8d3ab604b80930c9d3aae3c087890df13aa633a87a49d4f07540964ea599e20e6a751c1d502653a8633886be9d3f0e041c383510461015605580549d3b01540b34db58f4a16b46f3835909be36d403c4e9b8cd2137c29885b30df20b742fe8721163d3a2e7458e998e0a181457a4e9780420c34161806900353a5652d810915453a4e3028ae69d2319d433b80269d1f) (q (ReplayFast.packedGroup 6 0x3eaa39ac33f169a201420e873498bf09842858faa98670ac441c88dd109a044406a850109a216a25ecc0a3014e0a2a58fc83d0cbe196c127874906420a0a447c2f505fe0a0a258c4b111dd1cbe7d38b2a8e530cfc5028a410e5222645a08bd307321cbc39ac0bb07f11ca619f8f3506e203545028a410e5e1ca4453472f8732389478681128e5322ec1fc8c4507ed144e261869e8217223c39483b50776317c085862909ae3edc59e87c08217223c0858cbb0f821f443818b1f12f2289c10a8dcf1895042e19f888f02160eec5ec87c1163e3e34490892911fa2f94604891b0fa2116422b85130b1a30cc2df8f23107a010c2ac86a3096a197c5958bb3100a134406a85a88a27317c289410b98be0eec1da87c1021618a426b85139f6e2cf226bca1f142634b4517410b876a0eec3e0870307661f344bc897b12fa373c44e86231b0a246c3e2841b02160dd406784d7015602b450f8a1302be34b407f8fad145d135e3818f8d1f6a2ed45dd8fbb0b1a16fc26b89b7134e1b2c27c89ba89af1cd43978b030ee61604565410b87760ed40178215041a084413c83690eea042c51b8d7b147d042e31188f51f6a2eec7dd8f230b1a16fc309860f1f4e21942e185a9008612d4649806510d2200446a810b09ae078428986569f1b1c0c62f868709a2269c59e4729911e1ca45ec8f8d0c3e1f2c19f87c50836378c44c8bd307f23ece0b485f89f1b1f0458f8f8d19761f143e8841b12f222746f14f8d8f821c0c3e2841b1bc6227c5b48f131896269a78fc41f083a3e32788c66f0df5312e268868697b308543e08b1f9f722c7c7884729911e0cfc5ec861f0c521ca47d987cf166a32ec78f8fb5079e2ed43d98fbb01b20dcc44f8d850f821c0c6258015002e00644db86d51f813c7e3e087031e3e227c5b48d851a3a3c4c00a80170032267c4dd8bb50d9e3f064df8cc312a93efe1f383cf14a13ece4bc889d1e3d1ca65ec86290c5e187c447833f005e08541088fb30f9e2cd465d8fb5079e1ecc3e087c508363eec06c8371113e22846c288591896005400b80190e52077c62e89549f773eec39a89af0bbe264a7dec6690d3d3ece4478211042a00bc5ec862f0c3e0cfc4bc897712f6227445d8d851e6a1f043948c5f1f661f1420d85f902d232ec1fc47298e0626144c689b70e523ec44df4fb7935e20544c94bd9911e1f344bc889d1ee63edc5ec8f1e9f77297440a8ae897b311643e6808700f625e444e8f731e6a0cfc5e48977117608343e2841b07ee183c5ec8c929f6f223c3e68979113a3cd419f8fb719763c7c3e68979113a2f244bd8d85042a1f043e284471f663ee638f89b69f6f17ac44787cd12f225dc45d889d1e6a0cfc3e2841b1bc60dc41fc821501aa05cc43184471f6e3d5c51b4fb7842a25e444e8f35067e2f244bd8d851f6e25e444e8f35067e2f244c6860f10213ede7d987c09f6b2a944cf87349f671c0c0b8873513f228d45818fb18eea1dcc18f8ee29f5f19dc15b86fa9f5b16342e14f35867e107c06d83708a7314e479a4fab803e006c0244f8d9656022c5a689430e921c1c29d86869ef7249c1434f718d3a1a640fc8f7a9edf2d4444482b307fa3d9e05b81729ebf1a5c2d94e138cce1c5c7094f2b8cd21c8c34f4f158af63a76027851e9c271b2434d4e118e3e2c225c9c7070afe1dca29ec2150cb634743a3853c963f1c7c51b4819842a1a1a29cc16d0bd62c7c5718a7f163a2e4c29c861f0c5e18b43148af10bb62fe45ca87b301fe20647088b070daa1b2c58a8b0f0e762cd47b74e118f662e4c4e28a4514120cfc10a8f03079e29945568455166a0e644538c051a3e0dcc32e865f0cb603444028b0f16561b3c3a18b1490330cfc4bc8d01079e3d3c556453995c629fc5c98539160e20646f7c7cd1ece1b543658b150e762c3a40ccae3067e25e46808cfd1bde2bc47af879b10322ed4556845507323c0c0848a6490331b543658b1515a620645874def8bb62fe43d986cb1ee22c3a29ccae314fe14e45c9c3b507762ab479d8a648a7329fc5718b9315e2085419f8def131223cc2278aad079e3c0c5328ad3009e14e41b9889f1142308442c82871c42053229ccae317262bc44798aad1e0629941e78ad3009e3d9c4c48459089e08544e28a451412035c06885390836378c44f8c0518422fd47958287196a15542c08f81162a1b3c5874539894a128c0ed831b051621f44418c051236378c20e85389bdf29fc5718215067e25e44be887f113a340448d8de306e6106c20f841d0a72076c6f7844f08aa3dbc2524def819e29fc52381db1bde29942f083e71d3914e64e28a450cae14e4487c065121e18726f7c33f03b6050c09b8399155a0f3c255831b05152e4e10a833f0bb62fe478187b31f1a29941d983cf161e2ab43678ebf08aa2c54569897912fa160444e8d011236195c5c98372963f0fac58f8a4b16fe2b9258fcb1f1e29311617d8c4498971f1470887c0963f0cfc1f587c50f820ba45bf806b1bde37dc6258b1f19292dfe3e0871f16fd37be3e2841b145e35142fc8cbb02d226247d483f896ff1f143e082e91bce384c6f781ab00f22dfc2fe80c31d8537be1748de70b66152c2728079097237ba625c2e90836379c2ed8df70b5a1ecc06781ab0a960ecc03c83711976312a7d4c8c112fd3c5e38f869e9dfb085477e416d82da) (ReplayFast.packedGroup 6 0x195c7f1810315522a9c33786cf0df21e3c29485848207115c22a84590842040c10882d11f1e3bdc2e381f5827a0a2a081c33f192620c4416885d10e6225c49c83250e2608540fa8ef70b8e16fc081813d0b2e05cc140880903e60ff20fac5db0b5a130c14181f50d051a9622b8459105e2cac43186a49fc71ce42a78c5b0e822b7456f866f0d9e1e3c37c8e6d8a82161208bc45708aa116419f862d0c52194c4178b2b0722218c4278b4d05960ff40b981171cd93f167e28fd593da3c0c4ea4fc58bd613bc44f8c21113225ac30a84210f7a185c4bc88bd08ae11647e18fd51f821f347e286a51e062642352c61508421ef430b8459067e2d3410882cb0e220b441fe8173017e0034007883d0cca1a941414fc58bd626a452b8fc51fc3205456b4fd588ae116419f84210c3e18b43148b2b1faa264440a89ac9fbf2a7c52b8fb515ad13be19f8bc91fa5093e127896b113a188c6de84ee9fbb048c0b144ef8c2e1854277424f8c2e1854520824f113a36f431184ee9fb716bc57044ef94820cfc5e48f731022211c2108371019e2d3422b845915c22814595862d0b5e16cc2618ad10aea3f64068804f1fa213bc28b4fd995c2037c53180b9016a17742e18aee9f9f147c512424f867e093c7e7802d0056000c5e48fd7914221640a64fcf940a3f3a7dccfcb1f713f3e2f58fd3113e30844bc88bd08421ef438186150c2e11541f58ae113862aac7eb87cd0e723f3c1628711160a19a474d87a50df60d5c1ac809505853f3e4bc87cd0e7222f4381845708aa11642f5833f169a2cac62d8b0d0cde1bec1558fcf07f93f5e22b8459067e108430f862d16563f565a682cb1f660ff27e9c8bd0c2a185c22b8459067e10846f18f731f9608347dcc8311f720ff2127cfd3049e298a7e9ca051382185421087bd0c2e17ac7e24fd19bc63dcc1068b449f8b18a445e845708b20cfc7e18fc1169a3dcc165889907fa23f40b98c8d8b3202ec2e1424f95de270450285eb191a3f120fac1f5049d3f3e5a68831102221d44498b2b1272218c62d874102e60c94389800d042a3f3612782829f970cfc7b98371102202dc7e4c86302e53f1622a8aab08b2115c30b8fc312f222f421087bd0e06185422785eb067e0fac0918fc50f9a3f0439c8b4d1ee60b2c388889907fa20f40b9865901662b844e18b050bba0f3437d8e9b1d8a08041d74c8d8c2a10843de861708aa32345554fc7801a00442cf4c8d917a115c22c833f1f863f147e08b4d059632341fe4fc192f2245c4348fc116553f1630f8f8515c13f0e4bc891710c6217441788670c5a3f062aa81e10cad3eee0f08e089f7322341594bd59ee60b2c5ea88989f6b177c7c14f378c22042e0858f369f3b2a4c39d8a909f1b13b428a4f2789a2146a6f7c65b1739361e16583fc8d47197c32e88048a7318a47d6416d8cd23e32085c539021629fc58e816d14ca2c6406c83bb138a2914504833f0d460dc444c8bd317ca361c10a8211160e37bc317862d1f4e2cac22b83f705f61f3a78fc5910b2620126c3c0d9067e0eec58c86a306e2228442c889917ca227c6108d870fa2194c62e8ad2822f02ec08b4d87889e115455683cf07762b4c0278c5d1e4e0a2a45cc8a110b2227c5fa80d9009e134432ac65518b91a8e06c83bb0836107c3518215160e361c78f8aad11722bc4314858d1ca2262245cc215160e3d5410589c5148a28242d0833f1eb622e43e7897911ea21942d4865909861a7245cc7391f3a2c3c39d88b916293e763338f470a122e3a7adc60f1f393d5636a86cb162a2c3c39d82431eaa1f3a78fc3cf176a1b543658ad3162a2c3c2c0873b0f9e25e44bd8dcb1b0a317478f877a9b0f113c22a8aad079e2ed425184a50daa1b2c18d81db15a62c545878c5d0b021cec6c388568d470eec06c833f06e6228442c889917ca2d0444f8c21083a106c4e28a4514121a8c3e887cf0c5e18b47ad8aad1c4a1cba7adc3bb079e2b4c0278c5d05163c7e0ed831b09551a8e2278455155a0f3c25184a50636076c1418e2102950d9e10082c282db29fc0b683b516320d9c5568135148a282419f88150d462ed457886290b1a2b4c7ad8b07042a0dd406d80d51e3e23fc4bb85bf0b8613d44c48de588b2379278fc4d1138a2914504892311de1a1c32f865b0cba183c58788090d9e20b43848b1486cf29fc0b68b19076a2ab41b38365138a2914504833f102a2ed457886290b1a2b4c7ad8b0709a216a447888f711fa2f9441e8b690b7e170c4c487cd0cb613d40de84571e3d3c8644c8c0517ca26243e88af10c3e177c2ea887702462ab20b6ca7f16320f9c0b68215160e205457886290b1a3d6c3d8416d9e4205b46f14f2196321a8e4508c0911322f9447e8135148a282419f881515e218a42c689890b7e23cc2e18def0f9a20f422c8457096a2c1c2ac86a3186505b653f816d163121de453897707321f4407f887682db107420f841b138a2914504833f102a2bc4314858d02da1f444bc89771a02188c4328efd0b8616fc58384b51eb6183c5da8c93155a0e5c11d810d100105b640a8af10b1a18a41f389c5148a2824227845509461294556831b17762ed40ac8f5b075e2c1c11c8efd10fa0a0a085c53902da042c7904f8d8e3e1a6a787c58d15e53c3641e89210d0135ee1ab835912ad042e0858f0e9a5b317c13085d90c72))) (q (q (ReplayFast.packedGroup 6 0x1c01f803d13e2218c7c2817313aa0fe40a78dcb1179222e2f5833f08420bec2f5833f08421ef430a8bd51482222c7fb4fed9f9622347f9488b93823fb217dc96b12ca22745e98be51bc63dcc1b883f907ee1f3c3e8820d016e0bec317888a9fef1f444bc8977113a22ec5e48de307f20fdc649820d1f96221c7f9c08705653fc61c889ad1f0a26427f6ca051e5d04e62f5833f084226a451489ed15c204e41da83bb153e295c40a8ad70c5226244bc8977113a188c59b88bb0c2e1ef41fc86151fda3fbe6498811105a217442384b3991a037c0b98375037208342e385c3096620227f0ca29135217ac19f84211fc21f444bc8977113a340445d839907f206e430a8fca9fc327b451489a90bd60cfc3148f2f188a2b5c59b8a570bbe21da09cc9ed145226a42f5833f084204e430b8c450fa225e44bb8dcb113a22ec1fc86151f9606e40d8814f009e2b12622c62d0c5e0cfc2108f2f12d6259444e8bd317ca0dc41fc83f70f9e03446224f2f8c5a18bc19f84210f7a18545ea8b4d10622cac49c8f2f0f9e25e44bb889d11763f2c1fc4f2f867e108417d874307ee1c4c45e889d13ed2f5619f8bd4827328a44d4833f084204e4314898912f222743118f7306e2185c05a86151e5e037a09ccfe114ad040e79b85eb0216116422a8457020629c45358a7d079e2ed43d98f030bb629345398a6f0272185c4ec8a151fde022c4a18b2b0c52265419f84211fe625ac4b6896512de22743118d8517ca246c3e68615169a3fc47fb8375042e0b3453b8cc10daa29ea7fbc13b028a171c32b84f90b021d227f7c62909ea15d47f787cd12f236f4311851d0282171a09cc9d9142a0cfc2108139105e022c5958863111a185c19f84211fe625ac4b2889d17a6378c1b880d102e60ff47fac1ef058e0aca7f9c995142a10843de86151fe22d3209cc62909ea15d47f787cd12f222746de862306e2147409c85c69fe31c343888a7b0daa29da7f7c7410e8a212e53d86cf14f115464258869165607842a84fe98bba3f0a7e0c84b1f822cac31185591fc7171c2df80bd0221382630f86291f0a29ca405c35706b2397a081cf370216040c7f48e0908aa0eec1d9880b1e0629427e2c0cf06e9202e7ea845708b20cfc2108bbb0f62178445f8a1113222954314880b12d625944b7889d0c462f9448d86150c2e1e3c7f2821110863cf61ba80b501bd202e31489911422115c22c833f0842185c3de86151e7a2d347e0889d0c463f144058fe49f8b20c449c8b4d165618a43a08fc50e253cf6388870d1e7a2972704c1030776295c40a8e0915ad2ca659487bc9c1318a451489a908aa3f5422b8459067e1084704896b12ca25bc44e862317ca246c3e686150c2e1e3c1088375016a037c42088491bda04442ac85c6816b02d42cc85c28f1f2d343c78b2a9c1318a422a8a9f145226a47ea845708b2108430b87bd0c2a1c0c7f68b4d109621a47e08b2b03c2188c7f1897d1236154632b8e090aa2166408885c69fc73f8c3e64fed8e221c3456d8adf1fd71b545da4fe982163cdc0818ae108aa2aac1dd8a630502290450289c10766115c22c833f0842388444e8dbd0c463e3c4b7891b0c2a185c7f44f8f87660eec5708e210c4636f444e84551556298c140845708b20cfc21086170c2a3fac48a891311762f947c787cc9fd70eec5208a0513823fa613e8ad11fca210c5a68fd91fcf08441ba4fe590d22cac0f08fdb8aea195a13ecae1148228144e08fdb019e16b456883750986084413e8b4d0a3e15d45954fc382460eac61b83af06ae0d642d684b700913e3e1f584210f7a1c0c30a861715c23884311889d08aa2aac53182811482281452189c31382115c22c844f067e1ce47c78aef1f8a2c147e186690df61be402a82ab13a614bc1fe869f02d216ac2fc864f03aa07940af4fc5842a1c441ba8b4d10222cac423855901be02d42e34fc395c2290c4e18b051fb619a474d80f101ce16b437d895909c20adc03c4f8f9f0a048c31e863907560ebc3d183570df60c347d54e2188aa2aac53182811482281452189c108ae116422785eb067e10841f588bd12d625e430b8fc10f7a1f347e186150e061ce45a682cb0e220ff4582816902e619a474d85f90bfa02cc37d856712b2080415e83af023e0072140c61f0c523e145774103849e11542278103014a028c0538a29143a0f3c3d98f030bb6284451686291e46245c6e5887f029e3884144410388aa113c2f581031b9621fc1408ef7007e00f402089e1029e0f3c0ed84a906360a2277bc421067e22745a38de3041a3dcc5e4845708b23bdc4b28bd30c2a3ee277bc421067e22745a389f71ee6378c5e4845708b21ef430a8fcb192620c46f689390c5a3bdc1fe88c112fe1f343a087129def22745e48b470c2a324c4438c63841a0aca140c5eb050122fe2ed85e114b11e3e31685550c2a3c0432b4281884222746f1820d067e0dc47b98bc908ae116430b86151f96324c5a68811110e21a442381e101be001c6f6862d05660ff445f88c1123625fc63141038bd622f448b896b12f213bc44f889911422da461088fd10b23f140818043007e00f44f6814d029e033c3298df70b8e27c2081c0030c2a10843de86170bd6045c0814003805a00ac001814c82071f3439c88fd08421ef438186150c2e11542f586a50a9e155462d85590e82) (ReplayFast.packedGroup 6 0x2f4c42c81170ef11ca657085eb1d1229043944f3989da1472394c6290c5a18bc58c89c1140a2aac22a83b5166a1ca420e8fa70ff62cac3a18b129d1318a430f83eb1386290c5318aef024617d42fc85d91c7212f42b280550a1e326609183cd02be124c085497f9486270c1f5844f079a042a4bac33f083e32623f3c6fb04eb1c7c58241c384ea1ab2085c12307560ebc70a835904c6397c69685090fcd040e08581031d12040c0858a990c222a2450c899914d217ac7ca897512f225dc4bd897f1b9634046de862319fa2cdc45d8d850c2a185c7cd81c315060d1422a8f65192621744438f3907720e6477580bb047608fc15983fe9ecb108c3de82cb07ed070e5448a1913ba266479d8a4f079e1ec43d985db15162a1c0278fff1eca2d3441688451f3a3fcc595810703ba070c0a48c8d01c13fce7f98a930b023cfe3a18f3e9fe71b543678a8f152213e43a38ba69f3b116422b8b2a9ecb108c3de87110e1a2a3c36a8a929e733c0c52749758206042c54c861115123e5450c89dd133229a430a86171f363afc3e887cd1eca2a0c227845908ae3cec52783cf1e721ecc54785db150e013c7f98f9d0f7a25ac4b68dcf1b7a36142aa8b2b01162d344a189750e920c8466045558aaa156428e4f9d943227744cc87110e0a3e727f9c41b084612945a68e2d165617e42a781cb0c9d3e6e30f86290ca6194454585db172a37dc2e987b30b5a03fc06784ed076605542618a4f150e052c7cd85149f971c444ba4f4f868a3d3a7cecb4d15262cac3678c5b15213e560818a949f0f26243e88a8b0c3e3ed279ccbb50daa1b2c7ce4f379f6a177c541834510ed3c5650d801b003e00744a94ef783660782081c10b02063b6c081810b1e2a3bdc1dd83b50206042c32a8f370c0a2a8c79d8a5a9e6f042c0818ee69e5f048c1d783ab06ae0d647ca8e5e9def040c0858ef71e2b181453a4ef78206042c77b86170c0a26c44fa8a3115f63c5444c88a317ca25c479787d09e2b181451889f51362185c32a833f08420fac6f18f73041a3c0c52d8c450fa225dc59b88bb1d1e0fe41fb853f07153bde32a83eb08b2115422b8ee71dee227c4518bf512e23a3c30b853f0c0a26c44fa8a3115463cec1e78a5b0f66176c5648ae7009e04e45a690009def1954773860508aa27d45188aa309de3cec77b8a5a8cab184471a41039e6e040c5408ae50caa0ed41dd8aaf16363cec53346559e6e040c5728a81149227242f5833f0216108432a861716363c5444c88a111462d045e9885912e20fe41fb87bd05961854408886301760e645578f3b14ce2b54027814f029a07747b340bb837202ec0b94f1595ca2c6c44dc421067e0dc40678617149228344e486151bee16bc2d98af30bc2130c5338ad501a2013c7e8859709e2226c7b98831111a378c106833f07f20fdc7f98fca8cab3cdc0818ae5150217ac19f810b08422c6c32a896b12ca22746de8bd31bc60dc44fb8b091e06299c78a8617067e22745408de3041a3dcc52489c9109620c41fe888d05f53c56067820b15ca3c5462c8ad5009e15ec79c84c30a3d3ce628e84f91f0e2c4278ac5b109863c5456a465595ca2a0458d85eb0842185c3de86150e063fec44f88a118422fd442c8655058a1c343888b17161219a436a869b045e07f43d2465595ca292450689c9169a3ce4533865518b22b540278ffd20020bf41798288a0032cac7ffc57509ea14727fec1bd036a053a28bc57509ea145a32ac5af0b5a033c2618ad5009e195279cca49141a17842d684c315aa3ce45578453102a2bcc2288b2b09ea15d428a4ffb949228344e4833f1bc63dcc1b8820d1062033c4468df70b5e16cc57985e10986299c56a80d1009e3f442cb84f105f6212c1fe889b917a36f431185170ca216fa425c1bb1f950bee17c82b2858f065c1fc413984223dcc168889b0515040e79b85eb067e042c2108103027229c450a8995058e0ecc17d87d112f225dc4be8623166e22ec48d86170f7a0fe41fb8615059620444318a7d1ff629341db8a6b176a1ecc2ed8a7314de32340b981b90362171c32b84f90b02212a7fdc5e10f652f5600e891e85f70ecc3148a73185629f2163c995142a0cfc210861705f61f444bc8977113a22ec6f1837107f20fdc16381ef016e18544188811111a218c7f9817285f718a4539861f067e10843288a7d0bb637dc2d685d3019e130c276837114de227c5fa851482730cfc210813905f60ecc1da83bb17aa1f444bc897712fa227431188bb12360fe41fb8b370bd60cfc21086170f7a185416584b31faa1ecc7f7c5e1117e3c8c4c88fee896717ac55589c1140a2904531882d102221144318ff709662bba7fcc375016e037a7fbca4313863e147f48fed8c7a18e42358df2980f00744ac4bd58c520a0445f87b285032aac1408a6285f704e42f5833f0842185c44582fb16bb185c19f84210f7a18545ea80010fa225e44bb897d113a22ec48d8bc91bc60fe41fb820d1e460e2e4188fec80030cfc2108629071600047f88a1d145a176c6fb8877019e2d72000c0011792301c4ce4ff18c5e10843de8bd50c2a185c19f8f2f1022001c01f89e110c60e640b988a711760fe21c5c6530c52187c19f84211fe23fdc0518a2d1f0a37dc5ca8a11019e03fc1c5814e9fef194c314862f0c3e10843de8bd50c2a185c19f8f2f1022)) (q (ReplayFast.packedGroup 6 0x187c3128a7d16322bec6198c890bf21fec09a8fcd162616cc2618ad102df160474e4111822e25ec6c2833f02060e8453e8b1915f6243c0888b0d1eba2aac3fd8b1302de1cec190877b0b022b420b7ca63148228144e08b1912f636144bb88bb12f233f4589873b04e223bc303865b0cc619843018b05192620c458f880112721c5420d816f1f6211641fc42718f3616543538aef09da3482088c1030ff6243c53189c314fa25ec6c289791b7a340444e833f02060fac589811115de1774424805515a2160439a8aab08aa0e5c1cc80ff0baa175c276856b0a1219340e58161019e039c1b989590416085413682710ce62c143be85190e06144a39ac5dd079a048c39a8f2e909317744e18a7d07660ed455581231e5e015439ac49302c9044657d8977067e165447786a1148228144e0897d123622ec4bc86230b8616fc25a8943076a2b442c08603033213d432b81b303c2219c43488491bda044422b800d0e69250e4bc86230b2a16fc2e1897d123622747b989430c062d3443488d9186e14042c08ef70cad30de4be891b12f2188c0448fba921f040c3fd8b1314fa25e444e83bb1ee625d457d8a4113820cfc56887bf877616844bc8dbd113a013c2c086031d3a20b426188d10b663914394c0cf1b3d0e8658c85eb0b42045c4bc8dbd1a02227419f810314fa27045028a410f7e298c3fd8b1307422aac22a83b507320e5c07f823f15a216043948aef0bba30dc2d785ad09da033c261851904e20dca394c979113a0ed47b9897d123625ec6c2810f12862de44bf874120190e86081811714fa1fec58987bf14c625f448d897b1b0a25e467e83eb0e522bbc1d08b0d0e76243c568858109f21dec13986ac921f290450289c10bd61684568858109f225e444e8f7312fa246c4bd8d850c46250c5bc86570366171a1d0ca41138229f42f585a116260e8456885810ef61dcc190853f121e06662c081990cad2de67d885218a7e243a1d0c3cd0e52290c6f38739074211b433785210c9e1e941ab8eca928725e444e8b3e8743290c6f3873907411efe08b8979113a373c53e8de70bd60eec7b989750f7d23ae22a8b668f7f290452189c10b42243c29a853b0a7e21e440c827584ea1f1a394c5dd0b5e039c2d68de70246175c25b900b009514862fa90150a521ba47cd41f586ae2de208bc1170b42040c1f58f1f0fa21f34227873914fa2c644e089c3148628145208ed10ff62c4c39d8b0d03ea298c1e683a115f63cbc577800f8c0e1f4422c84570f9a1d04417886b03c216547ce88eb10860cfc4a1872900c61074108837501be003c0b780b50a4223fc46585f0874319bc08590150f4a0d641ab900f188507d61f58ed10f9a040c3e887fb16261cec586866f138629f439c844f0742405457d81f50f4a0d641ab87bf188507d61dd8b1314820cfc57785951f4a39cc10883211ee6227c44c8729184223f40fa85c29f4b0cfc0ef872912e939ce3e88a0514821f3458987411f3a27047d243a18cde1fec73986470f4a0d641ab83a1188539ce33787a506b20d5c7398c42a02b19bc3d2835906ae310c809c5310be94046027851aa01f3b2c298864f130f07442fe47bf8a1217641d286c687433b2c284864d0d7e1b1c04c81cb07423a1c25086e50f7e261a739c5311d361c0416e82c304c639ca797c5dd1e5d4036417886aa0170d5c804c6770f49401e29d8e9ca00b098c363500389863a72800c4b50b7d3fce12e83a89f9b068c06180f68af72d340f0857b0cad3c7e08b861f0c4a2c6457d89c3148617d42fc85290a6221e43e38b1f167a13946c3c1a30b6532263128afb0c522bbc30f828114c60ed42ee8c8918bb301443b4c338c3e189457d85f902d218a45778a41140a18b4317845508ae1f2c7ce828115560eec3fd8b1318660cfc20e83211ee6227c44c8d8517a6361c3ba4c339482281452189c313823c7c44f88a11b0a216461980d703be31745684c33969a3ec429a8c329f3721e43e34f1f877604d42fc8a41140a290c4e189c112ea2d34771853515a221e402787c70e063ec44a48dbd1e3d3e5e10a8b069f2b013c28e8f970a3d3ca6021803d1e5227a278fc51d0a3e13b426185d90b66049c0d180f69913379c2d785f9019e068c061818906e2023420d8b3d0f8d2cfe19f8b3e98c7318c1fe4c3390f232ba5d9caa91f0a2bb2332cc33001a199208bc1171de9250e7d28f9c8fcf189457d41178206045c53e87e712862b8258fc71f0f8d250e1dd87d108ae11643e68ebf0bd60cfc3098b191382281452087fb16261d0439d8b2b1072022c5868b511f4e2f1c4a1866f083a08441908f73113e22646108bd3163e0ff40b9800d1f992c7e50289c10e720aac15786fb1e3e1c7c58f8b048fcf1f9c5704b3f883e2cfa4bfc1e11dc6195a3f3c7cd0e721f4422b84591d7e17ac19f8613163227045028a411556298c3fd8b130e821cec595882f161a19bc5a88fa710d625fc20e821103c22bbc2c6872906ea03540b98de50b8623fc45d88ef07fa1a8c15587e68e531f3439d87d108b2226445088fd107a246c2df8657096a16045d9411794fa1ca45708a41077618b4317861f0bd60cfc58c89c1140a17e40b481170f9e1fec589874316563e9c20e8c891ee5045e50289c10c1e184c1dd86510c5a1f2c7ce8fa70ff610747b98b13113e226445083211b0a) (ReplayFast.packedGroup 6 0x131e74e851d098e140a20fc3bb1ee63e9a163c2c70b0225243bd83211f4d04e62c0804f07761f343a08f9d02720b1e44e8dbd0fce133474e41398b0225247d3832102721df2007c2c711162bf431289c70222040c1f587fd162a107c53285e107ce003c4bc897d113a188c48d805515a616043df8af10e6a1ed45568455076a3d547cb857a8f7f16542e1865701fe30022bdca65067e0dcc067857a801f0444163888b02062bf420f8a6507ce1ff458a8625138a271c5228a090b420fac75f87d1155a113c797800f15e1107e3fe8b15138a291419f83bb083e25e444e89751ee61efc569441f87761ff458a8625138a291450485a10fa21f3422c84570e721d0439d82b11f3a2c3c33788d515a6013c2c086030fce227c6108bf50a3a107c72247e7877625d47b98b4c8e53196c432457b9c52059a29ac6570c0614860ee8b4e883f13b410a8f7a858f044419f81030af6222c4c3897912ee25ec44e8d011b7a36143fe853514ca17841f382c7155a0ed41cc80ff0f6a01547aa81630e522c1a163cb151176271452285eb0b420cfc3f38b5115a616043b98521083e0b1a3f3c5e10f6a2c544e387390e762c3c33786cb0f4a0d641ab8c431d0216b229ac5eb067e0eec4ba8f730a6a2c544e28a450b421f9c5694535962a27145228a090e721d0c3a0873b161e19bc59f8aad07320e5c084810504722bc459586c10bb62d347aa853513c6282a59fc66f0f4a2c544e3835906ae310c5698531009e160474e8b7b0a39261e4e28a4514120cfc3e889890f9e314c30f862f15e2176c4c38a651f0a2ab41da88771e4222ec7b987fd07ce2c543da87431eaa2cac5838889042a347c1b9865f0d460acc05b83fe930f262457885db0fa2187c2e98b950f9e0cfc1dd89870ffa2c524c3c4ed01fe1cec587866f0a121e9456980c9009e160428e895b11be0d5c5a083991559222e08887f902051f9e2c085210ee515ee088810308b21f9c4bc897b12fa22746c2891b11160eec3fc87fd162a15ec4c349438c3e18a44a14987967e0cfc4c3841f033a0dd259fc279167d261e1dd8a650bc227145228a09130d2d461908b3f967e1dea4c3c5eb0b422de42d780cf121d15ee4e28a45141217ac2d087cb0e8215ec7ce806100c6241430e490f867e10747f3488b820604443f3897d123625ec6c289791b7a227422a87f9155a1ff458a890f0c3e18a4578888b1f0a2992487ca4514123dcc19f8bc908b217ac2d0890f0af6261a59fc58115a5261e7b9833f17922cfc5bc457b948a282422b84590e823e746f6886715a606642bd490f948a28247b9833f179211642d0897516f22914504845708b23b8c3a08f9d169a401c56947e788aa0fac48787e70c3e18a43fc8aad14ca250e7da8af0921f11541f587e70c3e18a4445c1350ff22bc4424cdf71f9a17e23f3c7cd0e721ff43fc8b15155a1cec587866f0f4a0d641ab895b09673a6c2988e4b055f261c2fa427d879e045e3fc8aac822304441578111022e3b9a108c7170d31045e53e8111022e0ed41dd82810b420ecc210833f042225e44bb889d0c462cdc45d86170c2a09f47b284b307f109f60888a7d022e08444bb8b370b423e3a108c11114fa045c1da8aab0776298c1d98ff715de185c30a82810fa2115c22c87cd0b42290450289c108420cfc7108fc1113a36f43118843169a08441ba8fd904f9045e08b82af8c222b8208bca7d022e3b9a13ac8051f39093e3088a70822f185c2d0824f1115044608b8103022229f458c827507660ed41dd8aab0ff60abc74487e6855f2c4c57082af14c63bcc5898b0d0e7625e467e8623121e2bbc2c685e38b7e13e4568451393a61bfa157cae11de61a8453183eb0bd6144c5708613055d144e52189c312863fb408542af94c62b845208a05138229f44be891b12ee22ec4bc8623113a0cfc577858d0b7e3eb447784b501fe144c4248b5101763e9c20e821107fa0dd41578b588a27160402a85e31802195a13ac11115c23bcc081811702220cfc53e8b1915c225e444e8f731e6a1fec58982750c5e18b42898a41140a27046198e891555250e09183cd1486270c4a1810b0bb2380c1d6846b18bd30ce316862f113a3dcc680833f08aa0e5c11f872e9287048c1ac83570bb214244ac4513948228144e0897b1b0a25e467e889d11ea03642898373161a082c10a83a10e762c147d384c31f622cac38182410d3e1964354427594fa2b842f587fb162625e467e833f12862c347ae873b155609d4531890f18662bba487c3cd161a048c48786590cb62c1438f87a506b20d5c4ac8b4913a61b8c34d490f94861a9c35484ed047217641d683af0c7a18e41ac835708d6243a619c33f12f2227479a8f73148228144e089771176188c2c685bf1f5a3bf427e8b050c1e3e9c58f8c931f3a106c42e80bb07f109d64bc889d01b20dc41b9841b042a09d24a1ca7d15c21fec5898979113a3cd419f851314c62b8453e8979113a3cd47b98a411486270c4e0897d1236188c680833f07d6015456885811f4e195c43481e1035e11640d9839915560f347d68aef02163264091846b1c7234b42fc83ad0c720d641ab890f803e2562424c86911b230dc2804513948228144e08979113a23d406c83730416085458286670742130c78b43a19eb616a2138c3590f49044608b89791b7a0cfc08183eb0222))))) (q (q (q (ReplayFast.packedGroup 6 0x2c08180030a3225bc48d845708b21814518882f159221ac266451987d6185c74786150c0a1c344d88a311e590e861f3860514b50b1e0818111001e002c3fe813880071ff4210833f0776185c09c800312f2227431183711792033c06886150c0a37dc4fa8a311d263f442cb900110c9000e3e887cd0e82000c13ac60513e9000e1dd82751b962274001860514620e8213ac605058d04e63028af88017044408187fd0b42003c21085eb027209d44bc897712f625f444e8dbd0c4633f459b88bb1b0a246c30b87bd0c2a202c3868705109e15440218981139a002c01e882d11a227a426c85810a31154621087bd0e0a1c3438186150c2e17ac2d0833f0aa22d741fc83f71fde16bc0678375005e09bc13c820d0aaa1cec35686a90ef6198405485790b0220b45d58809191a13fa2aac5af019e0dd4106802f0f6a1554398877a8aab0aac39c8743056622344188f111471154621087bd0e1a379c30a8617067e113c22c845508ae154445f86650b5e22f4067837106ea09e43bd87410e761a922a8c45708aa1164210833f0aa216bc067837106ea00bc13c88bd0ef61ce43a0873b0aa922f60548ee28aa31784791855113222d32427c3b31f7e11545ae480b867e26f451e8a610bc216bc067890f06ea20c410a871392721c4a13ac7fd07d61f4475f87cd089e3efc13a8043130a273c01f803d13aa28044f0873b13fa042c4f489f10b0214742e3851791fa237a13acebf1f7e1f4422b8459089e1f343fe83eb04ea1d0439d8517117e135c6fa86a512d622744058a11143a28e40858a2c9017113c7ce86170edf37d430a85af0cca033c4878b4c8e6316047a98aca8d4b22fc3da8df50842185c3de86150e1a1c143328f8b0d9629745528fe915d119964ce89ad1fd2264228bcebf1f7e1ff413a87d10f9a1d0439d85170c46227439c845708b215542f087a71422297c417866f109e1afc2d1c4ed1fc5155621087b50b46185c2aa45a394721b2c51a8f230e0a393c48a455588ae11642278421067e0fac7ce8ded105e210c433884f0b423f8c2768555042a3cf22aac7b50aaa2a943658aa68aab1ed42aa86df1596133433789151caa27422aacdf513b619a440587a48a2f1f343a087d108ae1164210891712d6185c3de876f09df3c8c6b18656898b26d436589b884eb1f442278ebf137e2aa453082751fd22bb213acebf155229842f087b50fa2115c22c844f08420cfc02a8acf04ea373c44e862313e62c2c3658b03042a0dd406781630b6203fc26185c30f361a0a13aca61147a26f4210891712d6185c7f286150f7a2d3416287110b5e16b458180f109c21a2c6da41398bd604440078421067e0eec30b813912f225dc4be889d166e22ec48d8ba317923dcc5ae820d0c2a116422b8f231f7104e61dd85eb0222040c3fe800f1d7e1f3413a8139140227844f88e610e760f3c2ed89f9184627f209cc111001e040c3fe85eb04ea1f3439c8ebf077604d421083eb0272398439d84c5154a2a9c33486cb1e8e1e9427689fb0e063af43de44c58f9a04e439d8741077639843e883cf058e372c44e8003074228e45168c25146904e63e687d1067e0eec21089bd147a2b3c0278139113a36f45d183710aaa08340688f9d100a1f9c2628fa084eb1f3475f87d104ea2aa44ce8a1d13c21d041d0889d058d09d61e78275008600fc50084c78b8e12d6481841d97ea3ca213ac3bb0fa21f3439c82751cc21d0439d82c71b9622746de8003074202a40518a39144a28d479c8f4687433e7430a87e6858f115c22c83bb0c2e108448b896b1e461ef46f684ef0c2a1c344508c9310b2000a13ac3bb067e1f443e68739089e10844de8a3d159e013c16383a1113a36f431189f3174627dc1b88b0b0416083458180d11e8e1cc427684c30b7e145c2cb8274874328f44de8138858f28f44de87d1089e1f3409c889d13e627dc58586cb160504e645e896b1fa6227c44c8c2117ea1554352400f8222040c00787f914fd003e0888103001e1fe45718f690ffa2c544e28a45141204e44bc8dcb058e2b4c7c98a6512862ab41da8c32858f25f448d897b1b0a25dc45d89790c4634044e28a4514120cfc1638a6507ce0e8402a8ad30b02183c3bd86570c260c7c19081db169a3f9422c81b31f5a2bc42ef81650246222c55643a194ca27145228a09067e1ce43a087430e762c3c33783a100aa2b4c2c0860f0cae184c0ed8d63036606c47d683f907fe2bc420e82ab0bbe20c43808165111a14c408e82b303d6256a20fc58d0b7d0e863a18741148a282422c8ded10ce133456942c792f636144bc889d11ea27145228a09067e0eec06c897506e6082c10a83a1160e130c2d188650cb21a7c34e87030d962b4c587827d8b021cec3b941398ffa2c544e28a4514120cfc09c862f0c5a09f45328943155a11541da8b351e421d0c7b9872e84fb18a4316862f0ffa2c544e28a45141209f43e787430e762cac15888dd15a6160416388e1180a107a163c04f098d09f631687fd162a27145228a090f963e745698581058d04e63fe8b15148e27144e38a4514120cfc1f587d11d7e1f34227845908ae2ab413e87410e762cac4178b0f10d62b4c09c8a6502162bc42c684cd122e23d431188651f5a16fc6f284b50cc9222e1da83988f7f048c2ef81648af7048c2ef8d2a899b160432b819903c1) (q (ReplayFast.packedGroup 6 0x15562d684b389720fbe2a184e4849f17e47e685b282df040c19f80011502093c2108b1b02de0eec53387fd162e0fbc58482150e0a1ef44b58dcf113a20641ba80cf09662b9428cc4d115a912ce2f085ae87df2a0458d816f0c222b941d983bb14ce17843da83b5155e16b426f868b1af61e920b7ca81163605bc5848e61096505be58d842107de227c44c88a111462fd45e98859123625c430b87bd0c222b9456a870308422a0452589cb067e146453385e10b5e16b407380f10986137c270895700f219b4111869b0daa1b2c58b8b110b0205bc28a861f09da13e42e98af28a3318442108a81067e146462c8ad51502013c09a816f0ffa194c58b814f0b7a3aea28cc61115ca1464259416f8c222b943818615149227243fe8b170e1a2044418886b111a19a40b78a670bc216bc2d680e709be2b544ab858103d6195c0f08087036a0acc1fb416f8a321e9c0b786988a3305bc2d643ef87de13363088ae489671ff458b43ef87de2a0458d8421067e0dc406785a10b5e178462c8a670c420cfc5a384210c2a3fec44d43ef95022c6c3fe8b171636108419f8371019e2b542d08a49141a272430a86170b5e178462c85b314ce05bc06888df1fa223f4001424f8002040c58e87f9049d0e8628b8514849f000458d400389e2000a0fbc0cf0b6505be261816f15a9044e2ee85ae822314ec40c410b83ee0aca007c70b0ee500060078001049e000400781110206042c08987fd14f5044e30289d9132a285419f81130fa2262462987cf0c3e18bc53987430e76176c2e98b95107229e428480ff178e19bc3d280c9123e07ac1ab824d14d60e7c4018b37114d044e53a8995142a108419f897912ee227459b88bb0c2e1ef41fc83f71eca1854381870502d20aac4168811106229dc4378863111a19a437d85f90bfa15a40898173001a02dc10d8374822706bc043864f056637dc0f78fc482170444000800f0842040c22a8a6b079e1ff40898a4d1c12042a089c0010222040c3fe800f026a044c30f86250c5229d44248a728227115453583cf0842042e53d845514d6115c22c844f13b2265450a87b907d6185430b860514ea042c4bb897b166e36143de870d1e5a22f44188741112e0c8c3bd410b94f6265c3e687390e7629e433787a506b20d5c2598e5e8003003c08881030002042c3fe861102260e84314861f0c0a2b647ef83b50c2e3f821d0c421067e1f444bc8977113a2cdc45d85c90c2e1ef41fc83f71eca131430a86110caa1c0c155882d15be21143828adb0cd22d2437f85290716082c7fc438b89c61a7a089c60502261f4430883bb098a185c30289a913da3112089c3bb098a0cfc30b842112f225dc44e88bb0b922e8c7b983f907ee083430a838a821711543fe810b0c3e18a408986111fbd044e262851902250b1e1f783708227185c3e5862d0c2a184432889a9099a2b7a085c45502263efc28c82c7098a25945f287cd12d6188c44e83a100c2243c22a844f07d6184432a8a2b13562a7c56f8a570e821cec7ce8add1086042c06f80b515ad0e8616384c512ca2f943e6833f084225ac44e85c90c2e0e8228cc61113d913163088a28874318543088f2d0e822b7a163c45708b2108430b87bd0c2a18444d48a2913da2b7c3868f2d10221d0443587cd12fa246c4bf411388ae1164210833f0776185c089896b12ca22745e98be50b922e8c1b88f730f9a083406c8a2913da2b7c3a08f9d1e5a182c7b74113867e0eec30b845708421ef430a86110c0a26a451489ed15be1c3479688310e8222343e6897912ee227445d8ba31096318a005c74509ee36dc62d40038b2e16fa000c111001e108419f81030ffa000c30f862500023bb457c85db0016296c7c285af1546033c22a83b518ba0dc2005c625146227d44d8862d0c5e0eec30b8c450f9614647ce896b12da22746c287e71ee61c2c7d840018c5218bc31287fd08420cfc00583a1058e13141da80010c2e25ac4b2889d1a022f4c1b8839907f202dc0898c29017513167df8629117e187c2bc85550c5a18bc210833f0c2a185c32885af019e13143e7897912f622746c2837106ea09e43bd44c588420cfc3a1873b16561ed426287bd12d625944b7889d17ca246c2e4890f0f1d13163868705098a2d32163c629117e189430f833f137a28f45308aed058e3e141da8ff1166e21da1d0c629117e187c22a8fbf058e15e41d0466586421c343ba45c9805a00bc1ba457993aa27847c289f08743115422786291bea199432886170c2a187c2aa87cb0c5a3e7479683a10edd15565088a1d1f0a28b2163cbb314c1002e31786250ffa108419f83bb0c2e002c163800112d6259444e8bd306e22e8c7b983f907ee0344106817310c62e945f287cf0e860aca1c8c0a70ef50b1e3e583bb0c2e04d4314862d0c3e108430a86530ca20e4416384cd109227c2266cf9d1e5a1f9c1d0c3210e1a227c6c28778858f2124516400b826a18a430f884915d9000e007842102220cfc08183eb0016000c16383a1099a25e44bb897d1a02188c59b88bb1236185c7478e8b0c2a181438689b11462296c649885d0aaa0fe405d857911162a8a2bcc5e10c0a26cc3da805515921b2c39a8af71d2613e42e345558c2a181451889b1169a21a44fa845908ae25fa266c00f001609d426645518c461722266c2c70f9a1d043e88111001e) (ReplayFast.packedGroup 6 0x269c0378c77135616dc7db80d909a2005400b80191b72256c19d8e3911ba08544cb86d3129a196c77f867e91bb13445ce83730f36237268dc019002e005436786db129a346c48f4e39867624ac4518e299e3a0dc2710c3e90f65382639d8e269beb1f84322864308e2027a6f2c03500663f726e4c65d0cbe2d126e1c3e70f6936e60378c771b6f18444d54db59fae0dca6cfc6bf1b231b143b0826499ab163406c8cd519c50e2e4db871f071536263b1809e9ae31dcc39c8dc29acf11a46e44d3987ca0a92695c6ab020e3e02646c4710fc101be00c8017002a379c4d5806f164318444ad41598e0a009a037c06f0ff23232037cde70ff22eec2f283cf02b20d546f389ab002e005400c898f00de01b40388c99164234ac2fc8601122134b63af89fa9a57191c3278d138ace17f264cc0350066079408f815e82b3379c3f58c991aba0f3c2378bbb0fc215bc2f28d13023e056404f830b0951344e01a8033075e057c18a81e5013d32663f58c8d8f8a005c00a844308660d7a644c7650fc131de2ed8df498c7263c00c8017002a04241cc88ad11da338c7d6859512be2dfc48849bb8eba26ea62fc7230e4201e262ec2430cc20e6c0868808988b03cc1c04c378b8a30ce6cc86aa902f205c28e4c2989f2013c65085170a39304e27d84fd165d1126224844b00f11e8645787a0980305fc2fe4bc98c4e3b725d5c41305b61062230c33d0cb634741218921173e2d04354839b072e06f42304ba584561a6a5bdc659138e19fa5a1c923128d24066e7889d0d021e741b748d984561c8c390837f070606ac03c4735841e2d0a27fcc690f9e08e46c843ed8cde304a1c7c4270e221ef21b1c65f068223ba0cfc7050cb61cec39a87cd033e1a9c67e89491755067e39d87350f9e2e9422787cd0cb61c1402189010aae2f244a489471b9e33f459b8b9b0cfe0fb463487bd095a08e429d819f05a62dec1c788d909fe16e41b1438f8a7608e40f6844f119e201426a859306c72194520833b071e0d8c50e8a1917e30f241d44b7b80862dea5e4c73b0e6a1f343828bab8ca21dca39ac73b0cb61c144bc897712f6373c67e8b371b0a2e6c33f83ed18d21cd43de83910eea0b4c29d82f1033e399a480c73b0cb61c145d587cd12f225ec6e78d85120219fa5d5c4f909da1cec30f8bab072228b44a48dcf165a28a45208bb38bb6174a5d5c73b0e0a330c021873b0cb61c144a48947128a373c59b8be5173619fc1f687bd0f9e0b4c267819f174a2dee5a68b7a974b1cec38282fd05e631a469c877490370f6440d4b97839a04aa5bdc55703822caa5bcc39905fa0e6a5aec59709e217125acc25b07a60a925a8c0d106860dc259fc7fd1fd5280e7708b9693f71e8c76449f3803a007c02349d18bae15ac64249cd8ada32124e3c4c30b5926fe2708d66936702a40518fce933318cc57449918e8213d46b8498783e2086a4bfc7050ef925c6170833892871c143b9471390621c4a460c8c112e1243e2c68a7091f712dc27248f5897a159428648dd97e216a244dcd850ee5222e01e804113f20854143439181520e42427c457109b1d0c3e747338e6623ea3dfcbd9042a28d201cc6690071168e42685a28c17251c3b94039806e00e478b4579808600fc2e2432585160a1c178832489a7134c383881884e7040c2bc87fd04e5172627c83a58d4e1e6c2df42778d9e1ed2139c5790c1605bc54c8a1913ba26645348103152609dc30f862f0c5a18a45458a870b020e942e48ded0562212c46e896b12da259459b8d011b7a36145f287cf0e721cec548866f1f2a293c7c38f370bbe2a0c2e985d5068a142428580ff024204741cf8f1512a609cc15e8c770ef917263a1831f0b910e962c08629151618b4317861f143227744cc845508ae1f2c5418ded1f6a293c027884b12d625b46de8d851d3a14743b984c309da1c0c38285d3151e1e9c6dc427f86ae3fca13bc60b02de2a4c2bc8a9914d22a1c2c08055109e1f444bc897712f625f444e8dbd166e22ec6c2891b0fce09dc3bd87731332286438587051116293c5478669063e16044ee81990cae20b45a686110f7623447f28a891c8a06c42f0827f1c2e280a13bca930fa225dc59b87e712fa246c4bc86231b7a34045438581143227744cc87390e861cec3a08a91074a21dc52783e7149e177c50c89dd0cae185c30881db1ac62a243df81b3150616b41a28399073e130c13b851e90ef160430a86570c2e14821d2c66f0b0228644ee89991516066430a8657192618440ed8ded151206bc0ee81b3149e171c3d283e70bc213b40b286c701920e94099484f82de2a64534860b0af22a4c54380550b0228644ee89991336113c22a8a83079e213c3e6897912ee25ec4be8dbd166e361448d87e70ee61c2c38288771516222c52785df02461efc1d5816303ce0d647e180fa911716040278e9d0a3a12b430b861109b22344416487788ae11640cc8f2d169a3ffc0278fe4909f05bc54c8a690c162a4c54387410b0228644ee8999109e25b44b78d851236066430a8f2d0e1a21ae190877c909f115c22c89dd14321d046f6899910971f9c401480b8c2e3cb2401c6170c2a324a3f3c4230edf1c343de473598d21c146898b9a8e63184454446a588461ef2305c16f02062a5c3fc85788b9336243e745bd84863baa11ec663047a1aa22bcc16f1529))) (q (q (ReplayFast.packedGroup 6 0xe44db8019002e00543fc87f312b6067c4e54037813e004a014c3b3007226dc009806f0032005c00a89c31ac2254c014892f12ee00dc4e5806d12a20eec4cb80330ede2534013873b09fd01b601b89cb005225dc47f89c30766004c00c8017002a01b4227898912c2027e2ef8de480db0ecc009806f075603fc0918539135d00de01488ff0766270c009806f08de1fcc1d580ff00da048c01b89ae80db004c1d9806f08de0ea41d587f3002e005400c8d6112a601b44a883bb132e261414884a9038e07a2014c017002a00641d989c31ac2254c009806f0052272c23787f3075626344a883bb132e027c0ea87e2931b004c1d9806f08de0ea43f98c99013e1f8400b8df51e39027e00983b300de11bc1d487f304ae1f8c3f0856f013d00a64c68017002a00644e1801308c6268c59087c9002e005400c83b31ac2254c3fc87b1005205ba4c6c7c9002e005400c83b3138635844a9898d00022474308895b10ab1fe442a498d8026270c1d9806f007226dc00c8017002a3864014894d131a009c0cf895b19571fe43d8498d8766365a4c2c3b317f900de7358fac805300e44db8019002a005c019894d0cb62fcc49183b300de26344c280290db6009c4d384d1173a19fc16a87071d62254c1078369195500ce0098033006e2d663698b589eab16342e24f538bea3cf62b786f89e731d8c31f87e8836f06d40db87d09e6f1d743634f2f8fd21e043f14f21879a048c61c4f1f8626099a78ec31504cd3c5e3f98e369dfb0b0c3804ee38fea3b8a77bc41b0866378c4d140398032005c00a803911b93b8e23787e09da32f1c44a4ea388720e12361c66f0d8539562c0877a9c7317742d845578aae1a9a6fac7671c7137365e3824c98ef0afc3804c63857e11ec20c4b7f8c6a13d42df49ab8c3e1f7a4cfc6d30f69264e15f841880e3188467140138026005400b801900e2256c21986311385164e06c8592914b0534452839a931f090c406c4f910690b1e16387bc8edf1b6c6cb472984ca1b020dfc45d073206fc3e841118e1e0442243c4270edd00d622e81050731004e72a8015002e0064038895b090e272c4cf87f91b9a254c0098035076e20344b0860118ee257a01ac015002e0064038895b00261fe44c980350bc218044d54013933e121c4e58015002e0064038895b1b9a254c3fc89a3068a263c4888b7f1356004c1db83b51f6e265c314858d184e25344d384f919de39ec32d89b68027005400b801900e2256c3fc899f090e272c4c7891116fe26ac6e68953134611541a2801301b2264c7db83e70b1a1ec413989890db2309c4bc89b70e5225324ddc65b19dd20364d18455068a18a46314035806a00cc00a83e7102a125e0b3810382c6079409940138ff2005c00a80191b9a254c1a289cb0026264c08188a7180a38a2081c9cb07ce1fe46e68455068a00cc01b8399072e03fc11c8ee30c62125c14f810280271fe400b8015003237344a983451c521fe422a834500de22645a08bd307320e5c08087a50cb220f478e8591130a00a41fc83f703e60bdc406801310c6223405d80610565121e00a80170032121c46e499b915e0e6a247c7f30fc1121e4dd87ef0fc23b4400a89bb1bea3a8c4cf84871386005c00c8dcd12a60edc4c98ee30fde266c4cb8c27076600cc01b847104d2123c14f4487933e26ec7688df5002a3a8c00c801712b2005c00a80191b9a254c19e8df5135e1fbc30f87e1089e11a463189931dc6121c3e24df58fde37d2768c9bb1da21f7a75dc10f0b85379e6f3895e9b13143c2ec49bb933e362475d89ba9de719043f14ebd8c8217d24ddc9bb1cab006400b801512b126ee2398019002e00543f987e30c3e19140ea81cb135e3b8c4a88ce31206241c5b988af02121fcc39c8019002e005475e8953067a0edc1cd89bb132e309c73d894d136e395435384f9134d26ee12189ba9dc700d401983e702bd3af60378035006e3af275dcd891d7611cc76887e29d77006400b80150c82191475d4ed18032005c00a87f312b136263b28d889d9310cc2084dcd80de00d401b8dcc933701bc1d983b51d62266a75ec3db07053aee4888595135d3a2e21684109d130c2c19c4bd188b22f42739ce650ef5395632d89ba9c9f100c16149918c6a2642725c25906560c6271cc769013d344e68985f89c03095c23583ae9b930afc37d46198c32324a6cbc033006e365a037c019002e005403789589b73075c0e884149b6f074c0af4d97866e0aa26b0c019002e00546cb844311bb256c038cde71b6d01be038899b11ba365c0378c771356006400b801508862c82436c4d10b022cd470689790e12373c67e88650d06231c10ccf6d10da086246ec07107b6266a45cc65b04863bac45388ab124630845fa8b730cfe0a2428f86a90e060c6c2b98d6089a708544c689850052134c6e48b9c8e6b197432f880080e3005400b80191b72256c3fc80708b27085445c837280e3005400b80191b72256c0378c7713561e8c0388e010f5e1ec44db85df0766254406c8e390b260f944cb4593934e0cec1c5c21511b901c600a8017003236e44ad806f18ee1e8c03880370716269c00a8017003236e44ad806f18ee26ac2db833b131a261401484d11f6e036472583bb132e1b4c4a6865b0c26183c3e087c50e06106c33f89291256302445185a906ea164c2c887349c97) (ReplayFast.packedGroup 6 0x273c050898b00d619dc33a890b0166289c7f88c09197e291c3828f87189e19fc10b820f0992202430b882c997f1fe43e04c09947613e433b8675121601a41b08679046a0e4c3d18659011e023404887030dda19fc68e84d1142e28ac76b85e10b6608e41348fcd01821aac65f83d3075617f45b98549089e28cc4bd809f149503f6513806b072619e407e8c9b145624a41f884d11812284c2ef8a2f0b02145427c8d10981301ac33c80fd193628ac268892907e230244908b9f06c2023c046809101b216a42c6858f145e28cc2c085151d3a13b450b866f147619e41c9808f00d219dc33a890b046a3b5c11c826918d2049c5f08a4a99373fc42d940fd92520fc46048921173e0d8433c83930cb201a43378677147608d451380fd0bb617845178a1309f21604355851d0472013c76b8a1681fb019c1b08a27019e28ac07e84d10bbe326c2d443938cde19a451b8d49147e0e4c51d87f31496067c6834d498ffa0e4a683c7f9148d339e0c385fc872719a403586750726277c5154393946e339c51f8d07148e1f043818393149636c432c8a27168716042688773168619fa683c3931496339c51f8a37033e3442673c06b1fe216b45158bbf090b184452343938f5e19640358485147e0e4c36a8a3b146e289c7f885ad145613443088a470f82332c381877f145e19fc3ef858d1242187c47e8c8e8d6302c40578d48890b19a43d98ce7146e1ac42428a470f660ecc7f78d069fe312ec2724fef9cc2337e5118c91815e02b464846b1890a291c3d987af139e0284047808d00d2019c0488cdf0fc21ac43348a3b146e1c141ed8f15089a35441f283eb143e118450b4fed8cd228da242c7c50f661f0437384850fc13fae25d8de49fd312a4234844c9fcf02bc05582390486285c1f286db054d3f9619e833f1a62287a7f1ce5b04c93f6605680ab011a3f627f0c45b0e861f4a7efcbe5187d3f7611c86c49fb3059c0b280c1026531be6378a3e9faf1c7c5234fd381e616ba7e8c25505453f3e523819f147d3f161e183809f870cdc3c84f138d9a3c4a7e0c44716793efe36d83d30f61390e21c8e42941f1e7c50743ef964e0fba78fc3ad1e3e0eaa7ddc2c10dfd3ed61c1837f03563ed27dcc34f06fe10de21a843700f13ede1a8866d07060dfc34d869d0356152c7dac2e900f13eae1ad835d12b92136179884c9f4b1b4c5f44d2b973e23f41d285bf0b8e1d143cd85970b3234aa1d2cb9f11fa0e927d0c6690cde2a940cf8aa69f3718f47cbc1830bf13e562ed85ac9e33166c78c4f93967a112c3e24f8f84b21b027c3c70f196d3dee3228f7388e61f8a7b7c7ef1ebb1da46464f5b943e007400d801f12b93cde1a883531a353c761a9866f06a2310c1a6834f13f6151425c84bd0d7e1b1c1328d771e271b4439b4031806200bc343492788aa2cd41cb8739124d3bde509801d003e006c4a849bb867a26ea772c5bd072e0e64121810914bd16f657585bd1569152611c86d9146e1b4c51d8a270db628fc2a487a70da6023c3f0846f04d2080c80445498e06196c39c85490d513b5e05780ab05461eb414f4ecf84720a7c50b4a038eba1afa009c01314051126009844893e7004c4f9473380261cca62fc01318bd236600988d89d9b004c7f44ec580263eaa758c0131dad3ab60098f129cd7004c7674e5f80263b9204ac0130129393e0098eac9c77004c76640938026024a023c013008d38a60098e5e812f004c04b40498026012270fc0131d89012e009804a9887004c621472d80261cb2702c0131c3d37d60098e3a9bcf004c7024171802605c243cc01310f12e460098b9096af004c5ab4079802601e25a9c01316a52cf60098b3c82bb12f425b8023011a02443d185090c9217f46d68405081e102c0ae8a470f8a1f5c380415d869e02bc05680670c2228ac2d985ad01ee05742504daf8b663c0c07b4461876a118264cc7a31e6d268e4d18013193236bc6f285b3121606ac59e4de58a9613926d7c71f1931365e31987cc9a37004c68d4c998f8232643e34d618a8614ca16dc2db1c9d346e2ed8ec49933004c2218489092a10cc72f4bfb834a0622590c7390d8d272e16c82c2935f004c4d749c38886269c3e349b787ae36ba4d3c0131216269c59e49af8e721cec621894c934f112c4d1c63112b1223e120888f0d51265e1e5846312cd2376107834106e51e361e583ae829704240a5402981b200a23b7c6db0f6d13fe33787611b91134e3688c66805313445fd838a803313e400bc5950c4216fa00ac63d0ba9004e01480130032005c00a83cf12b10dde21480d706ed036e3e4827280db18d462d4039833e009a014c019002e00540148958806f1294250878d0ffd00ce2ca84fe805323744d380290032005c00a8de7007226dc00b8015003235844a98033123e085401b892b114618444ad87f91dee1f1201bc039136e134400c8017002a346c1c58819004e036c06a870909a500ce01c89b709a2005c00a801900661dbc4a680270cb601b42c08037165a19fc77f895a806f00e44db84d1002e005400c8d6112a624a44958c0907e2228c28a84f912c200dc4a880d90b5218443cf8e2912b50e2e10a838b0f3a2e7246ec9c3002a005c00c8cab11b92636264865d0d05261611c82a489ff18cc2e1409f8c661f42037c5950c42170a014c019002e00540148de680db)) (q (ReplayFast.packedGroup 6 0x197c0f6868082bb28fc6948949144e160411c80171a621b1c27686c10da6285c027851d11c2248c0ae80fd14961c0c6ca8e53148d057607e8a4b0472005c36086d3142e289c2c086c70cf202443be826d18961fcc5158eff0fbe14340ae8ea89a53289c2c08239002e34c436384ed0d8236f428e804f1a52290a698c0fd0eba292a67cca4301fa375a4fbc21501fa292c4fb8de3148e106c5b14cbb8772285c6168a42987b10cc3e342fd8e8e1f3c17e903096eb0cec7f2833d1eee287a2fbc1fd0469145e00b8da481fb03f452142798906128207ecb75145619e4033806b0bee03f44ef85af1f9e1fe413c8a4701ee365428b85b70122023c0468f150f920f9c3da8fd90da605bc7f68a228a2f0244047808d1e2a01ac33c89df015a02ac0338a2f1bee3e5406780f7098604d467c84d71a7e0cf450b821510320ed47cc4279944e1ff451f85810bee1fe45238d9500d619e45ba8a2b01fa277c1ed8d330f6a284c3698a17009e145c5178df71f2a033c26184e51d3a142447088e91b7a175c491885b129203fc3438cc104f2053228bca1307b61fe452387fd147e273c05780ad014202344c585b70c5225cc09687410e86145c250844f131225dc4bd897d166e361448d87bd19820b3c43b45178ff2291c20d8489085a1ef46188a2312ca287c5f28ebe81fb17dc5ba8a2b0bb628bc28b8bad07b6291c6ca80fd015e02b425484ab089e106c1de898881fb2dd451585db145e17dc28b8bad148e3654513808f011a02443fe8cbb147e14344b98739205203f228bcb751456176c51786290bc2284c2fb8a27002e02bc056808f011a024478a851709da32ec6138a17042a0eec0278d31143e042419e8c1f04721b143d684a90956113c20d8c3d11320dba60fcc1f073532ee5ba8a2b0bb628bc51380170ff21ff43d38a47147e1afc6ca873912e5145e5ba8a2b0bb628bc2fb8a27002e023c04680910a2e1fe43fe87a7148e28fc6ca89730c0a1ce451986bf2052143228bcb751456176c51786290bc2284c2fb8a27184e285c0278cbb147e34c42c08a1f0a3a145c76e4cbb816202bc367900e8bef2dd45158679002e01ac51d865b19763f9c2fb802309ca16cc676c0c50f4917de51d8eff145e289c27c85e1011a04b42fb87c9015e02b4047808d07b612a4255844f085a26242418979175233f46ec45f78bc23bfc046812d147628bc3148a2709f2284c3e480910c9e02bc056808f00d2019c0358f1501ee16cc2728025097208d467683cf187212a40c48fe50bee33bc2ca8a3299db28ec0478a1f04d220d476b8cec9cff0cf473f4fe7944e19e45ba8a2b19763bfc51784f90c521f24048808d0c9e196c05780ad011e019c0358bbb143e277c7f384e5097217d45198595137633bc50d834507b6288c21684aa9fcf16d47e7cf0318ae03da4efc02313bd3bfe033806b1bee176c7ca881518ae139467dc02301ed32ee3fc87fd1f9d2dd62428b7514761fe46138a170122023c0468bad1e2a1f2405780ad197612ac21982731445336e1dd84d699770ecc1e783e7143e284c19e8593144d2dd65ba8a3f0c22291c3fc8cdb0cb6289c77f8b4296eb0244047808d0c22291c5d68f150ff232ec66d865b0f9202bc0568b75095212ac7f2841b0866120c1c48fbf142e289c10a8cfb173a0eec49084d70b1a20f25bac3b3079e287c7f3833d16ea40c266dccdb090909de2f082769fb718b47ed50318cb61aa2817c34d17e136563828a3f0d9e3652816c1f9046140ae3848c9299b71cec51f87f719b540a600b8067004614c42fa87010bfa374c761502785520a9c0fc82349ab712f42874d3f815e02ac047806900d63e542ed8df709ca009425b85d71a7e356c3da8235204b1b4c811c269053d40863148b6719e23b726d4c01709be36a280fc5950c66323a740c4df1d01117e4e780a108bd4076161901b8ed61bea80cc0210311405e00b87a4a02b02b4055806702ce059406080fa9e130eac78483aea01f1d2c3cb4d15816202bc3a98d14a01b1b2c3d850078d9e0fb2698c7c9015e02b466b83cf04e634c425450018e86116c3e74ffb879638627fcc22507093fde10582869fe7005c2fa8da58a6236926d6c0cb1b5a3fbe1ad890a8ab703e41c245538aa6156c3b94b238d9a2c8a7f6cda7002f005c5214db18ff62efa6aac3830182379a6a4c6011465344625f850e9937061c20b4c09824e176238cc7a307960eaa1c9c611145503f63028a32802f3fb41c987a30cb2023c046809100d619e407e8a3f0cde28ec38c85db193628bc51380cf09f219dc33a890b01da030478a80171a221eb436d8a171e3e08545d08a1e802f0244047808d0e3201ac1c98679193619dc33a890b01da3c54061866f1476289c2ed8a2f09f23fc43768c090bfa248451988fd002d344605880af0f261ce43a686a714962cb65b9897b19911c6651580fd147e2cb41c987a7016202bc68887190f29344607e8a3f165a0e4c3d3877f0f821212683c58d1b392cb607e8a3f016202bc59687930e331c642424b2d81fa28fc05880af0dce376a07ec67900d603f450d8ff1165a28ac2d980ed1aa92cb624280fd175a286a07ec6790726196405780ab00d20d8407e866f0cee341c51d82350bb6328c5138a2b0cfe1a0c5968703042a291c50b87c10f561e9c1544d07945e28ec07e86790cb2) (ReplayFast.packedGroup 6 0x19c25085b307c603da5f3c0fd146e292c80b8091011e02340508b751e2a2e2426f802300ce18142d685b3146603dc2fc85dd1a892e265e68dad143e2e24511835d1fdd2e26047808d0122273c22a89650c0a2f945198c950fa12dd607e8a37194a137c6bb4a47845632724e7c4210f7926ae07e8a37012226ac2d984df121614345c449ab81fa28dc03389ab0bc216ac6bb80f6935703f451b86cd00ce308c5f483e901ed1ac62f083e90f690dae1ae87a481430284521420d84060992050ca1701fa28dc00b808f041a028451d86cb06d613b436286b11bae09924c5ca0f19c51ac607e8a370d96005c35f87391aa2292c5f38b3f147d0dae50b820d014228ec07e8a3718de285c10680a1147603f451b86cb0bb6289c3588a13009e005c04780910b0214746de89490ee61ce47a386c10a1a009426f82651b263df2050c5db145e289c3588a13009e13e44c58a3f0b020dac050498b81fa28dc51385db145e13e43588a13016202bc047808d01221b543fe8b3f0f621e5c50f83b307b61ce412181091e2a1ab419e84ad933624da106c0fd146e285c1068c23147612b451f86d50ffa1eda3d7cbc51db912b651386b11426013c2c080a11b7a3a7428e84c319c23e5451740a18b02245c4a48cc10ee60c7c1908739139e02844c5873b0e7a292c43b87f31355083650b86b1142603f451b8a27139e0284047808d131602441d987af0daa1b2c3d48a3f147616041ed83cf1e2a287c0828917129233043b9831f06421ce439d873d10ee26ac525410584860cf42c0804f10fe34046de8289050e0e6c74e851d063e083425684f702091ebe52387f30f5d291e04783db079e285c5238a3f002e292c1398a2316ea12542468be70e721cec51d8fe30d812f9e51385810d62284c3b98973129228bc6de90031f292dd607e8a37144e2edc5fc8a3b145e1cec4b94a4781fa377451b46b181fa28dc2f086b1147e1b5447bc7fd1ea11ac6048808f011a34cc78a85e1026a03f451b8a27015a02ac2c0854907ce292c0b280ff0f6a1b2c51d873b0ee625cc4a48a2f09ae34045ba83b51a9515263f98f0281fb03f480b415d88de0ea207eca4301fa292c2a48be706f2057438187c7148e1c1435887f1147d05762a480fd1496290c0ae8a1311ee1fcc1f948f78a920d440478cf917ce0dec66f8265019e05745098a431a6628ac652834f01fa292c2ef8a2f144e163426885a911ee2da433f865b14761d7464c8d4f897a27ea5f3c15d1426290c2a483e106a633e405680ab011a057c0b385f78bbe04ca2a4ccf9143e03f45258a4302ba284c33c808f011a01a40488f151a9e1fac3e087c50e06106c78183e7086628ac5118a2709a22f9c50b85f70a912f9e1da821510322f9c6f14d4f948603f452587f31486057450980fd14960f9c28b4cdf9486057450980af0156023c1f490250551277e0fd82308fdb0b0437d4517815e02b403480671fd212aa137c2530751057628b815d148e290c07e8a4b011e0234048826f0836181451987ed1e2a108466f47ed9a9e3fca137c51702ba291c3588b2904dd1ac607e8a4b0e0a1ac451f44618e0a11820aeca4301fa292c28b87c10f8a365420d870304de24ac451815d1476023c0468091088610cc6a88f15144637e46f18deb0416285c1f285488a2f03f452587f3148509be0ae8a3b0cb603f4525826f147e145c3fa80fd14961ac4340451784de28fc07e8a4b011e023404887f513be145c78a8215142e1b6c521451782ba28ec32d826f147e03f452587f50d6219fc26187ed1bb2290c3a68017011a019c0488f95170635f43248ec30a2e17f26ecc42d19212f2627e8bc89a8f1d343fa8ca388d21f823f6c26f147e03f452587ed0726291a4efc0fd1a8e292a137c26f01fa292c3f9815d1476196c7298a470e0a19fc2618135011e023404886110c0a28ac51985ad0b66179c00b80670c761e947f980c501ed09be521815d1476196c7298a470e0a19fc2618c4f041604d400b808f011a019c048826f1e2a347450b89df1bb21ecc65185e50f4a16cc0628dae84df057451d865b1ca6291c382867f189e03f4525820b015e02b40558d5107b6390462b84a9143e12ac5118ca3089e0d1420d8a2f0f7a04244b58d0107320e7c1378ece9ca703f45258a430fd61f0468a870302ba28ec32d813501fa292c047808d01223c5468e8b9b0cfe285c105854913be37661e98dd893bf19e4033806b1dae289c2688a2b0b5e277c07b4dd982ba005c04782691baf080c3d24549815e02ac3d887b30a920a7a65dc02119753656047808d012235442218a1f076e3c5268ac44316c505760ae8a26997707e46f34a1b867a0e6a0aeca4301fa292c50d846902ba288c6ca8dd7148d286e07e8a4b13ef1fcc672415d9486394c50b80fd1496354450f8cbb0fe6057405780ad089e11a45118dd7148e37644fb8a1b07b612ac20d87bd12d636f43ae8d149ca703f46168a4a9a2b288c6eb867900d234540358737147e160400b808f009e147427686c706ce1bea6ecc89916823baa6ebc0fd1496290c6a88a1f19760574047808d01222eb46168f15142e013c10a8c1713ed345607e8a4b1a2a290a6d2c20316b534fe2378ce49a630d345ad4d158fe234520aec239002e34c4360815d0d9e290a082c9cf0142262c0828101165d05760ae8a429a53)))) (q (q (ReplayFast.packedGroup 6 0x21e25c6c01717192e4600b8b9080a7005c0294b85802e2e1203cc01700f12d4e00b8b52967b005c59e4e81802e023c00d801f003a012c3614e71802e014c14f4c07802e007c6034df3802e18fc3208df29ca7152c2d94e01802e08ac5d2869d0a963ed221bc017086d37ae17482e7070d377607783d91d3d376e00b8b3d0df52f5600b801f17a928be00b83ad0d8a28bc3604c65818204aa461c1d71ce1223e6328bdc8aeb13dc2ba851c83370ed4121865b042a1a0c490892b173e2d0440e88a320621aac1cb839b111e0a0c1b783730ab206f4167819b1bda230a6ecc7a30d8a3a8418a82649baf1f4c6d6ccff206132363b28c8c9b531bfc37c83110585365600b801d0036007c48e4d798df235e437e4d81802e1d3471d86fd0fc235e633b8d6f861e0b0a6b1c0170ff23ab26adcb7312f61cec664476f87ca1ff43b74d558aca12f42994d518da61b026a5c127076135161108ed49a670d741ad895299f3008c0964cf38ed21fa2676c317061e1bea670c6c90d81337e0bf841699b715f426785148eb31d643ef4cd7847240c266ac5670df115762ae8e6c994b25dc59a4c9d88aa0d146b74c9988aa0d141cf4c95833e2a4a648c1d7075531c612b8c7099130b3c3bc4c6f8a62143260bca85068a2a0a609cabd157229b455d8a21153627942304bcd957208545364bcb959a2eb62688d8093e7005c00d89f2972f196c33f4a4b8ada1be22c3c5f50aba15042c34a4789d217d2521c257075128fe23f8c889477190c61a43a18b1a13e426885810742323a51bc017003a007c00d895a945f074c5c24a2b862a023e00b808e924f0d144934a2784d6036a2c9c3bb0b2500061b08000937f0cf44df4a2386b23a3250fc017034601e250bc0431825284e1b0827280031f2400049cb80823e024dfc3b719a926ae0528d62921712ec740485793723e2a395c72b137d1a3e2b78eca8a2f19cc76944d78cee3eea1b3c75d16a90b6e1e58e0082170b2c08542798cd63d120fdc30d06cd070e2b28d5a82bb1a3c7f540fd83f6272a058c0c7172d02be00b801d0036007c4a640ad802e006c00f801d188502ae53e825b1619028607380cc8123005c5e5408f803a3b12046cae3163a14e45784017802e289a035c34d07860572034c4551dd5019e01082251bcd005e0508a4301fa28dc05880af002e1b546ed4017815601ac00b808f00d20244033876b202e1bec103890b06ba0b0a033c0ab00d603f451b8a43002e1b2c34d87a5197e02bc056808f011a01a40338ca5179a07f4117890b07ca0d742268278815701ac07e8a37148602ac00b80af015a023c0348091004a12e405081c3202e1ff459386ff0ed60b0c16d86cb069e102434d822f07ca12820e1c02500d603f451b8a430156005c04780690122070c593876b0d961ec434d83db184e08ba0e1c0fd146e02c40578d7880d7290c055801700d6009425c87a50fe6070c05080170dfd070e047806905860b6c648406b948603f451b87f31cf602ac033806b09c6070c80b8cf309ae1a441fa85170f5a16bc0628fce89af03f451b801701421a6a0e1c7f301fa28dc1ed8c57194a1ec42d58695070505be2218b1e815702ac07e8a37002e028434c40ab81fa28dc00b80ab145e290c36a86d90d9628fc50b8a3b09f205bc050869f044a135c0e185bf0b1a28ac2d9837b0f49070e07e8a37011e01a448188fd16e6215c0e144d7811e0234048861f0c423fcc519416f948603f451b801709ae03f451b86d902dd070e27c858111be14744a280170df61ce40e1877a90af363c16144d78d3e028607e80a1146d121631485c7178a2622055c0fd146e02ac51f86d514850a8e1a68123078e0eb20b7ccf3202d02ae2db80fd146e023c046809114861b643658f95142e28ec51580ab129225e42428f15135605bc51d82430122023c0468f15067a0e2407e8a370546028638180a11fad0a8e048808f011a3c5451580fd146e005c0348b570d3e0084105845f14260f9c151445f809e305c685416f8b6e285c048808f011a3c542c08a1f09ae05bc027885717ea147427b8d5114961cec00087cd0f9e1dec0e082f308bd12167ca84848e5f1cfc39740ab94863e5407e8a370d961b64055848594562eb42424105869a379c6aa80211e3d02ae6808dcb145628ec50b85b7015a02ac047808d00ce024478a89ab02de0cf412181050736284c07f85df02c203ec2eb80230a1d05be50b8091011e023478a89ab143e135c06c804f029a03fc6a883cf187205bc51149ab876a336a1c9c9d30df5028605083928bef1b545e042c788420b1a151c06701f602b4055808d202a17dc0af40f789be16ca050c0fd146e290c07b80a1135616cc04786d9002e02bc05587a51b520a8c13483e5054d0a8e07e8a37015e02ac1108203054503de52180a118de291c00b806719da03da637c0fd146e2f9e36c86b0948f03f451b86d9015e02ac5234b898c5a316a5baccb10a29280e07985e69357028407e8a371406008c26f8a431f2a26aa501cb75014203f451b86cd002e02445c4850d14052e260508b891216005c5218ced1bed2e2607e8a370d9a02bc05582211fa12dd652580a1011e0234048901716ea3c545c48023004a2f9c1af8cd714852f9e07e8a371496405c048808f011a02845ba8f151712137c0118be7080a102c05080af015a) (q (ReplayFast.packedGroup 6 0x1bea3eec7db0fba2d7c37d47db8bf2102c47342f7a086075c16483ef0d1633b4687903d21ae1f6c2b7801f05ee252a821d0d70be9102620488e69fe310dc1c243ef9a1e0fbc16490e11fe240f485a90dd0c3e113c25987db0bfa1ce42b79043081a007c37f89551296196433780af0faa25e467e8baf1a3640527f8c2c9062e12cc3ed4ee9a11a2c5a687c46905910fbe164903d09d242ac67385f507de1f6c2b7801f09cd1f6e37e840d0bf90fbe18b8b2701290b261f78ee909c2427c1f78ee909be40f485a868b19da130c34a84e105921a3c00d8d9512b61f6c241895721b63c544a586d90001252e00d89588fb73ba485a83ef0d1633b481e84c30d2a137c27082c90d1e365400d8955009600ec48488c90122187c22787db0fba18ec1b386fb12c21e9485f80af05560b0c27c833b058a0b5c3ca80270b02145447088df17ea22ec47e83a512320ffc2e3873d0e7e18540cc81b9169d0b26676844f0bf217d44a58169031214bc48e819100e606946b787c70df6256c39c82c90906255c86d8f15214622ec4bb87ce85ef1b5468742c98e72252c4aa80470092012c01d8909119217d4297844f17c20d9c3a68961015e009c3d284f90676160428a88e111be36f445d8b9f074a25241ff83f90d5a189c315877305ee0b246f6870b19253ba61f7868b19da40f477481d70d1e007c6bc4ee987de1a2c81e90131af1252e4a5801a9af3435c86f84e287df3ba485a90e11af2008c00d856f07dd35e681e90b5096617f40c4807500e63fc46d443ef87de35e427250e1896617d2774c31707de3ba285dcb0516362c6485d8b0c9af301dc6bc50df80ee36a2774c3171dd235e286ec01b0ace339a691cfd906a6348a86dc34d0786004c1bf50d9867e41722c5c5d90ba6177c05845718b1615c286ad0d51581435e2a184b909c543565138a7e8b7b2a842de8a72a1a73f641c250d1957e2a5419f83f8a19f2ad40008a8aa19b18444af50cba0a6175a864c34d07052f365e68a84a18f0f0c4f550c58ffa2eea861c639003e006c70f50c1896e143285fc5470b0942f61a68c48a14b030c85250bb833e2c4a859c7950a8e139281ed03d216a42cc00e50b9961629ec5678aa914c2263c57650b78b96143285ac1d7039e17e2859c67719d90aee15d8208a16311ec23e801ca15f09cc55f50ad8fa21f3c845873b211d214e45d8852a157075c0e785faa07b19dc29786f9207a17d2853d0a7215309cc56050a784e62b0c55c8abb033e2af2852c1a303113cf62b38f3c997b2bcc5888cbd15a9428e19f885281f7058c0b281a701f5428656f858d15d9427e43c87c6a13b3f6484dc3c306fd42663088adaa12f0f646225095899a2c727e7c3df1f9d066e5838a09148a2c3c53f8aad152e0cf40cd5093963a18a457850918c522ba2847c62915d542365248a0d15022c245888a9908c22aba845cb170c522bb2844c62915dd421e19882eaa10b19cc3d250838a86135a4d7c9af0e7619bc4a65081869e3f3201cc039128141fe03c85291c7541f61a786fb0e3637d466fc43719bd04ce0e680c7026541ee03a8077089941e627684f9200e2c4283bc80508a2114c595507584560f5c1c34d118cce175c2ea856b1a21410600e90409d470d3c751498b91fe229c4c54fe580f23f647f25073830a17e2838c7a506a20d4c025506f8f460e0a836c6670d9a08845c7506b8bba3f4a834c227070d419e0798e389e67199c36686c082d705ac799506586260992831c11d019924ee032893b0e2941861ac83571345417e5328eb91629417621089cf11820fe282dc357012511fe23f8481003d41662d981570b59415e08f83aea0ab14c437c50538a12012a821d03d20852c8e3338b22a0a319cc36387550eae007281cc50b08da11ac81c504f9236195a826c5090d8d412e1e58fe2a093118c2095047824e3fca822ca2f1ff5410e0eb856f062e410600d801f12ad40fe0ea9034a07b15bc0eb8317003940de81b83aca07711b4048834d078611ac4f983aca073007480b50378d8e40d63b0875f13e540ce3aa875713e521be437882ca05314c46d45025869a0f1470c50178a12142c00d804aa02b007c00d801d12c1403e1a683c51fc5400e74080ad0d661762291c5230ae2151c2604a43869a0f145214ff38ce619c40234de79bce03e403982309fdf0b7c19c455f8abe14327f6c35306a2255a7f5c58d19dd3fa618383389fcf11cc3f04fe581de0e027f1c25b07593f66220843f00f13f5e6fb8f950356152c03c4fd18bf217d40bf8b458a5201e21fdc2dd03f50d2e21d8b9886930ffc1fd8349069610942118b449f9f087c1bf4f498d823d243624fc18e06330a7ddc76500393ee615e801c9f6f1fbc7464fb58c921fa27ccc50d0d8d3e4e232801c9f1710c421780789f0310f421d80789eef0b041044f5188c60ea27a2c8bb1c2d3bfe59e87c69daf10346b74ed58e9e1d4400d4ed39da619d433b891e9da71be437f83110e9e2f5200bc0171f813b3e00b8fb49d97005c7dc4ec5802e3e4a758c0171f6d004e00b80128893005c2244733802e1cca62fc01718bd236600b88d89d5b005c7584e8d802e3ab2735c0171cd5397e00b8e5e9c77005c71d401d802e007200dc0170035007e00b801e8e5b005c3964e05802e38126fac0171be905c600b817098db005c6364879802e) (ReplayFast.packedGroup 6 0xb2434587f30fc6190431f9148a2bb456456e514ba2962bc28adc611162945663088b0ea2af17f41578daaa273348c869835112b143d687a8e3d0ada143a623cb0f15e22c546c18ad2823f047c4f94037988e00dc3e3868b213e11142a18da9225f44ec37f5061a0c21e9288ec08f13e60eba80ecabd00022a4a063c0c7008d3c3e2288ac08bf707542fd4d79a1122c6a2fdc1cd0bf52fbe7878ae4809b44e43e64037809a311c34a80370dae2fbc270911c97df311c01b868b21ae35e437c86ff0e9e0abc7dc4037809a311c34a868b05922fbc01b86cd11c6407427086cd223b42bc6919156a03b435c6bc91490df2447474487ff094e072c0e285fa806f013480e8bef188e1a2c16486e3227e138489787ff006e076c3d2829d0bf2187c55f8ad1161a2c6c5898aab0b021cec4038b34853b06846d54037806e0a7425351579d5e2562897cf53013244bc3b587ff0bf21bec3d281cb040e0b0c19884a6a29b03c42d74f538a5e3d4a75ecfb91d7940765f7804d188e1a2c164914d0dc644fc1e584e10ffe00dc251832b066201e473b81e31a2640728aac04700921e328a6c04d188e1a2c3668ceb1af544ae89790a4a1b70d341e2837e97df0134623868b17de1b3447190db09c23f6485750dba1ae0abc8a4504385c211325f7d043009a311c345913f09c244ac30f8fd9182e106c4e08a41157e2b4458c8b0d16362c4c55585810e76115475f8e0d21b625e44bb897b0e1a212c67e88bb1b0a221c46383f717de1dea895c5f50bf214bc897912b0f4944fe86b84e31af21be437f913d00ea008489f809b0ed544ae0d28daaa22f026c89790d18c7a17e2821c04d188e1a2c16490430d9a35ec7ec834d0786150c1d486b90df135ee6bd87a4a087311c34582c90dc61e947e4c35722b135ee6bd8f2f86ae0d6448e800112a53af637d8a2b20861daa74bca2b075d26de1fb81bb02e50136623903d00990b463bd82d10ee50bee1fe82fb07f1114e0bc807888a31844559404d88a619042fc8183012605e475e854300f20b2462389b7222a1bd439c81cd02d239340d7809b0d2a1a2c26187a50fc643a482d86e30a1e2f848958331009a0bac20d8b19162627045028a41157e2b445868aef1556160427c851f11c2237c59b88bb074a212c868862708a237b24dbc6411e5d0ad600d817d056a01e2229d117229a2cec62384e10d2a1a2c16484c30bd61e9419d915522ae18ec3eb90c1223e1be437d91250be60aac3719159136e02cc062801b1d2e16bc15a83050bce01e41f1819103ce0a7c0d6804d08362c4c58c89c114822afc5688aab0b02147c4708b3711761f9c3de83fd07ee14fc22988111f9126de0248095008a0d7c1618331136d45666c98359079638a28abcb3b0bf21fa472690a5019628ac3b286e3003a27cc855878d06bd45563f187e10eca37ca88bc74d0592445a73bc1a51ced0a4614884a0a2a700748a8d0cd146d453e56e8ad7191e2b128a6cc470d162cec8a4514b8c222b5a8a4d0d71af244f400e5147868a2aaa8a2c0ad0a2e310a50bc10d142d450e259911aa2830304023513f83123ee42b785faa27b1be418886fea24f2ae459a8aa4988f311c89386dca277081c3d25139a26e1cec5548ebf157944de55d8ebf154d00e600d8a37015e007401c9040a03b007480e51358dfa44ce04e82c296f71c145bd5131843a0822897c0990ed64452896c0990ed50ad63b282b50df544ae1988207043a080c1758495053d416e1ac905aa2531c144e7512791c619bc25984e521c21be42fe80750ec2074488451259c9a19bc4718ce50c821f5c1b386fb061a02b288cc76904b21b1a7d4c22706fd3b56552819f155136061a89084988f36c462384b3055d311e6c082c909864464880833700ea01dc2a184e721c217f488d861f1d86031c2d780211daa36a437e86590e320aac0fd82c3013a193c2ee8053188e082c14f83d7182e2afc58c8aab16362a5422a8ebf08423ea41fb512388420ff2623cb1b157e2c145558683188e3afa890c5d70182387a88fc6771f721bea88ec677056e1bfa88ac1790306445403c511b8bea443c2fe511989661b843a58cf69e5f0b2479751178fea1f8288acfaf0125444e85283849b0312cc272807500ee1fd46c04df995e22c3c6478ad2982f37e460b425d87560ea4023825d13e5444622a8a9ea21f0744852510d97ca303a0b3cac108aa2ab2081c16713de040a885c215152d442600d8188a20f0f6c1c050ff976643fc2eb51058daa13925afc4bb09721bfc6768b27081a17fc0eb8b5ea2070ae437f51018dae139287fc63913e543f63d2835d06b6387a87dc68b0f4943e65788a97155a39fc53250f78e9a1bea87ac63b0ba53fc61a78ff0901b09cc54d8a6d15862a145588abb156a294c12186291019433e8678af2a1e715bc3b550f1808a0a7a877c2731b2943b63f98c56a1d72ec400d50e98f4a3abc1a98092a1cf1fe47ab50e584e62b0a871cae30b1a2bc286fcab315ca000454450db92ca2f943e78b1a87df026c1f750c7878a432285fcab50212294a855cfd920e942761a6909ca087082404a503d8fde3d5a687c3c721912d7e2b7801e8fbb0d3486347db9fb20e02204c25b0d8d0fbe04e848285ef1fe440a42c9a07a0b241f7868b19da0bdc26f90b50fba1f6c86e809712961b54365876b0812))) (q (q (ReplayFast.packedGroup 6 0x18f400f46f18bb643fa274cad315c629fc583859314c9123e3088a9e887b0d3c21683db0877104418284a2880f0cdc1e584a087632fec8894037806e12ec25c829a8633446437242c98b1a323a14dc2af1ea644f400f42838656094212fc7f11bf500de14d803705920ec41418b6b0bea17e47e8907b16fa061420382e504be1bc43f4425f8a8644142978037063219dc12f8ebc8633150c882852f012a13a437d868b17d90a0e1d8829b006e0b2483f8283087a10ec3e080790fd61e9c2a18ce710350a0e164803720fe0a0c30f83b108360a6c261848f1da618ec18c894d12c2009c4ad8bdd1282196c3828b290cfd123e164803720fe123c3798ce7101a2fb633791608de712cc247c2c9006e41fc14d868b0d963d4c80d88e685070ec414d80370daa12cc2fe84070dfa1d3414143b1853600dc1648e4907621f1c2478b6b0bea3f4404a809705722fb46b384e98ed61b2c259448f8c3e0ec416480371c920a6c2748ed30c760c644a68961004e2f7425985fd12ae1e8c20886f3091d310620786fe97bb130c34586d911ce369c48f89551f56160427c82430a2a237c5cf88fd210e1aaa274c3b1059200dc72484e90966339c2fe91610cde255e6e986fe89d30ec416480371c920a6c34586cb1ea634dc86b85f308260d7468d80930c9d0ec616480371c920a6c620828385361b5401b84b319ce250436d891f0d9e253426184e912a608545ee892b103a24845f28097012a011c02490e10c3e0abc882807700ea0b244ab8ec30f9a1e8c39c83b112ba090c1da87fd05060c6c859429b9fe200dc164829b20fe31fc87a910b0dee3eea87ac2c9006e0a6c83f8fbb059200dc14d907f21e931fe1648037053631fc83fc4d70be6355a37bc7a30be61bda63fcc7f2202150c7dd4ec39d8641fc60790409c930d6c7244c7f9fe231fc370510b901a150c40685f31aae442c3c1c80d0be6355c7a9901b08320ae415f8079035625643c190dca0370d7420180952035442e18c8958a1f732fc87ac5f31732104a843c79b191d203640685fc9aaf0d6c6ab478383aa033218cc64106ba061c63190dc8537438401b8fd105721a5418c829b210d0c6601b8fd105721a2c37d86951fe20c6417587830dc50c6601b829b885e3f42128c2510631082612983a905360822867cb4114353fc601b82c911c613fc7f8835b058200740c28418a0f700dc7e8843b0f8d3fc663f803709663eee67389589da7238c16491250eba38f42864c7f806e31fc6f4c35b11cd31fe01b88e717330d744ac4b7b8ad615bc363425f8ce60aec12f801c8bf7442c53f455ba2b62b7a274c4e9006e0d3c16484c318fe2e647dd855b0b56176c3d387ad0966139487083830f4a339c157807703fe08c44aa80951282256c04b89611c9e1b4c36d80af0fc2009c27c87390e0a37a22adc037069e2d6c27485af01da3f4c01b8b991f760d3c16484b321c217f45bd855b0bf6393a2adc6390a1e156c05885d696f7187c15785af01da3f4c63f834f21ea18fc3d2855b0cb2135c4aa894112b625344a8896112ba13e476e88ff1206248c5b98b7b195a009c36d8ed2973300dc2748b990b563fc42598ce720f5420e1a7842d212d41ee26b89589fe31a542708ff09f770d3c87d4b9989d216bc07685fb12b1206e70f8e4e8bf700dc27482c90b5e03d4841834f086e2e6403c44e989d2139a2adcc31079217ec12e42bb85760072274c695006e0b242748ce709c601d41a7842d1036156a761c74d20fd32fe37c913d0ed5203620386fe89d30d3c2a184e9086e1a542088d351fe20ae450f4037806e32fc40680370592433c76186cf0da612cc272807500ee3eec83d91650f4e17843d684a3094a0ce404c81e89f7712cc272807522ae1b4c8b285ab0f5a42144f54ec3806e433c4068fbb226a4414259807500ee45942ed85f50bfa0abc761864f004202743a791669d670274759513f868a44fa89ac037219e20347dd84b309ca01d403b9134a2d3054c2505135a2ca176c2fa85fd055e3ad4761864f004244d28b3c2c30df9459688d85aea2c3025404b8093007145260cf8ab8a257098c1d45109a2823c7a867c80d09cd427660b8ac1161e2c5453f8a97155a059c121873b166a0ed46824a6980022a4c5488a69149e2a0c121873b07723cde22a8d05166935ee87290cf04e62ac45368abb157a2a6c691c4f91ab6090c39d86ac901b442427080370db21b2c36a868b1f760b246918d7b1e6e17842ed880c9e6f35ec2d78f53225617e430f80cf0a1e3cdc88b85d7224243fc6328153223e0c2c1f387390942106c60b90e50f9a25e444e827314da2a1454d83b506e13cde7a9912b0bf2015432781cb03aa20340b2c3e702c9348e88484e1006e1b6436586951f760f6c691909d1fb20e1c1bf80f306763fb479b8351123a25544a6891f12c225744a884f908aa44fe1dc90209a6f44f47a98d36a21300dc36586d50d1644fc7ddc2c9006e45247dd91089827304c54246f18de21e92884c4b309ca438403a85fd0c8218fc88d91090b5e1d943d387e0a2bf0d341e490c90f4a07fc4f54fbb806e4524164868b0d2a13843d287f30fc61f84320863f22c2457c5dd8fbaa2c742e45494fbb8b5e03147dd835ea2c3315c1ed8fd90b560e1a8afc7a70f5a1f8c3f086410c7e1d9488e801b003a0d7a8a4c4e7006e) (ReplayFast.packedGroup 6 0x281c175426f86ae09ba15dc923166e3e1c15e41eb95a2094458c8b0d02762c1432d800b148228144e0917b078a25e44bb8dcf0c4633f459b8a071f0e214c15d8aef140617246478003152a1d1c2cc8617071e20b464988091bda07ac0d7895920f63acc5b542bb961a04ec582865b078a25e467e8dcf140e214c15d916b12b21dfc82a42bb85761d3c3a88c0703ae41ca15dc13b078a2c34582865b12f233f46e78a0710a60aec4ac81871816408a1e2d17b04a204ec3e687d10e72113c82a818706ba2dac8b58eb320f60f140ea80a10bce16b282ace5f20aa25646fa853118013ebe63a80ff04721e323bfcd570efe061466c42bb8cee0b045c5835b1cd61bec29780730e063f445cd863d0416024415d48538a623004175480b8152028c51684f90a3910d627c8edc878b00dc2598c011be90b167c58e1a857b1a9440542519632187c37083c5152a10d455f833f058a17e480985f502d214a4297807902f205f460389590ea20cb415e825119b2113c381905c858b2c3416288529da7039c83148538c5a2a5455f833f148228144e0861f0c2a17e44058ed302d2214c4bb44358c3e3f4438e83331f5e45da1e2d17b0c3e04ec1e285f521c214a47e443c58dc2187c8bd8435157e2c6409d8b05161a0b1438e8333044e00dc6bc906700a6185430b862f0c5a290450289c11da6324c4bc8ded19fa1d1c818823904920a7c1e28aaa886b10d47e85177885e45da8bdcae122f3184458c44358e3a10d2769c62d0c5e185c4058c931da61f3a8bbc2b9173208744ac46a58e221a928bac4b30b6545ce4e78f0ea2e30e3c6494cd98cee3eac66c801ca053009433a902899b31d4488f42eb8cea14c42608cd91c75087610e82b705d545be028851ea2db19d429882dc89af14a426b5131a1322c1a7d7c6750a623eac6e48e8899bf0d3c66f807899af3ebc898873919ad10d621a83330572089c17550559cbe256433a9054a2d7061c1ae8b6b1816106431e82bf0035397e33b835b1cbd456e26b8e490a523e2a880c74509fa1a9a83ac34d07860ea2811c46508ce301a370c13b0dc13f26889807897ab006c5ea4edf88921f1a767c437069e386e209841102fe386a4ebc67513ad090612087472061391e29f867e9c370ae403c4e09808601043554d0d8a521532503c4c31a1a00da4efc2d913bd14f63a2853c916b40ec1d5478381da16ca12ec25d163d04ee86e813b0e3e19a434f878322b608841148da90c3314a484f425d85ca1c7c3348225089214a46d44209957a2cd4554413b82762c6a0cbc61b0c3104ee86e90231d9e04ec1a6916a82773b3c5689023161a4404589873b0f060f2c1048aef09f204ec4bc89770c4633f459b88bb175e1ab43318239032e113c1d780ff1c8d04ee7678ad1161a43748808b190f062afc589873b20462a541e5820915de13e41358389148228144e087cf109e01b422c8f9d105e022c45a889704ba108419f873b0f7a38244b58323113a188c67e82cd17460dd470d813b077d097633487030e1a1c2c34f8b4d044208a40c88b451b5108268118a950cd21e0c55f8b19220243741048977166e273c381901b1a6e3d4c2949117180e33b413f8a231c520972104d0231d9e19a41c48b0d22022c4c39d87830f9e1f34227861f1446404c7e48a0704124552767d0230f062afc0008a950786408c8808783157e000454a834d0cd24374767901b221208b41128da912b214a403c80e91dbd408e586910116261cec3c18abf163229044e090dd1556115459a897912ee25ec67e8b3711763614463915b04d62b440cb822b0cd21a7c3818c5f1c1a1dd40c8857d06361f9c3de88310836225c1eb90750646236407782ed06a2014c8114197957e2c645898a4113822a543f38669139e428c87d853f0e06065c15586fb0dfe20c4297888d0ed60bb4159516b878a2366115866911b21a7a8add1010dc544d608d8046a2130d3434f83830cd619b48844ecf8d261c84767512581de0e1a880c7170cd21e0c86e91010d3e08b41128da90a6235f44ac51198cd2364a889c0f50b65442e0be85f8a20b35f44ae51018f061b5c85750ff81a2272a87dc421067e0fda62ec66318b943d61398abaa1bb1a4401b50b3877605324a5cf8b20911e0e3c18c5f0e461c844a5489b8b02226a4a5c17f1f163f442fe86ef0a5e14c45fd84171b7211941ad894aa0930d54824508789f2323c355858d19cd41fe3088ac4a0f743745b547598c7e1d627decad309f22bc264dc40b0a5617fa5ccc35d19351e0e3348b991f7a3cf465f85310f0633b40eb801d12951e0e79e8cbf0a6217cc2948d570f0643ea7dec03717323ef43348b6b20f6088c7e8507b806e406c04b80950ed61bec15c8fd0a03714c426086f90ada32fa75ec9d31d7a08ba7f2c3d91fc92e6636b80371b1e19a47d58dc9180e1a7c0c289d316922e6411784671aad2e6617282231732105a603c01b180d37263a88dc89fe3070c2ec4fbb803e27cc6c44fab8a5e1d3c37c4a038b5a280c2d94ed38e8e37b2761c52b003d3af617284149d13007c0c285fe9bf72b5472a8b169ba716045624ce794e2090c54f44eb8d9613aa63fc6d509d52fee7c5841497db129c3d484a097bb0c4418686c696fb2b045698b0f15e22ab457184f90c520d147f544e989d22a5a406c7f3094e3a243f046f38c72)) (q (ReplayFast.packedGroup 6 0x2b041b08c47155a0d144364ff1a1e246943d387e30fbe3fc451d83171f7542668a089ea988f43c47578013069a1e9433a91611812049c0e1850f175217fc04d828f214a431a1cec39d15851cbe00987af0c4f2c1c5718af10cb62c545228a09138a2b4c26883a1188e189c31588e111be248c5cf8b9d0cfe35d416a872e9dcb1fcc3f187df0ec646526ccc0ff04722ea455647af8f5e43c468f84cc9a83006c8c04d1f8fe61f8c3ef847108e61d8c00d801d003e433262ac0130dbd29de3f98c5493df082c06790c88f5f004c081439da2922af2081d0990c2239b2009d0f10daa1b6c02a8c5100262aec53c8b11073a16f48478273235a2a9c081913708aa0d1452f897907723404772439da2ba004e8788c510db6015436a801315aa2b0c1ce85bd15e613e48728af3150246b455781031a820d141218a67126e0ee4084899a873b43c46289095002743c462886db0daa004c5608ad3073a16f457884f9160e196c53f8273235a46ec556439d802643c436a8b070cb62b0462886db04e643c436a86db234646dc5be410381e60f842f08102802743c48d785bd18a21b6c36a87fd00262b2c55c8a7715d213e413991ad1e062a9452e8455227d004e87887fd235e16f462886db0daa004c5378ab1158e09cc8d68f03153a295422a824302120ee44798d03073916f62ed91a48027196c87887fd235e1b6c36a876d002626845108ab514da27948d584f90c521d1c2de8a85179a1ebc52985e11e76305c54d83b5195a22e668f892e8f5f18a427c865b009e0eec695892110f63e1c7e5861716960a2a2dec4f914da46b47818a9b14a609066568d991db9004e87887fd235e314436d86d504e60f6c8d68f03002629cc4d68aa114b2115445c83b9099e16f445388ab1a02248c5b989791f96185c120401393de13e40098a6b149a167e31487af11e5004e27c865b237a004c22a8243195a04241dc859e8027404c2fc91770bea257471681cf0a520d4400984a4a37b13e48dd8a50a373134445c4bd789a20e041bf80cf04162f5a8dac1f9009146be8788c510db63c3c8d78272983b13e460e51afa1e246bc8da8f0f236e243e83f865b0db6243c47f892f2296421e3149086921f196c36d91b9121e452c24784f9237723cc8d8ccff1959243e4878a7284832f441208a6b11e629ca120c65b1c1209048d884f909ee28b45a751b991de0d1424751b78db61b548d6c3c9235946d687886d518a21b6c8d191b384e63c3a8d1c3db235a162e8d1858b0bf146c67048cad0d4e28743a28b4ea35f43c436a9098a35b3abc1a6915f0f4a3c7c33a9140a3572ad4596cb2d175d22e60278455077222e28d4c96b0f79469e011812aa223444455951a58ba6468e0e185f496ef2ddc63a51a1876a2a528ccc10907720e6a878d19921ba04ec8098b3b0bf217d429490f10eca301c0c1817912b201e41118f2aa33f11c42398c06a33708b434f518d8456431a6b5cadd13da28a456b8d6b153d062604d80230a5606242ff513b963e17e417281a500f1391e29d8e4685b30b645a44f979f2e024a878d19921ba04ec6b4913b233614444eb90f10dc5447e334918c856b447c15a8094a33b00748c7c01b219943c63ef87e908e611c4248848d231e024400e801b0d2643c28cdd19d027544ee334809d0a5e466c380913b0585467671e8ff108e23eea8cdc52f05b946666b486dc941714bc5054159803600740ac8940a32f0f5c10f83868fb70f5c3ed519588e211cc51b519396d6024a7d5c6691f5546462fc85b3039e42928c7c66919da463637d918b81fa1a7a811c52f2045461e23984710eb2301a6b4c13b0fea461c6b48df302761fd48c4c75b0fc1461e09d847308e2301c3fa8758a30b16643158b30a30737d47d54a399472202c5125181803a007c4a04ff18c76074c0e78ff10bfd45fe1f184a8a2fb11ec72f8094a2ef43848aac5f9214a16ca14dc6750a620a6a83dc63b0fbd41ce23e90b1003e006c4af5067823a011a831d11b0b6541762c68f4aa0ab0c3410082689e973c6c7a54e7999fe31e266fc187012d06e6221837f070e0d4422187c70e4a2cf439381b901d2446c29889c2837305fc73c8cde827704ec0dc86dca0470b747e84ed3830e0d747694faf944609bc8b04eab834e06a41c04e6d95be067c5714cd795da067c5784ca98172037a429c7951cda1bf20dcc1b9163520f638d84d68eff0d6c20b46e1861e104a2d3c33f1079167e49b88af07390f164918c050b4e23ba175c3d7044e0a7a15dc33f041e32a447741b99b6206e2128c3cb03d709bc51191548373094409d86e122f627045028a41161a2c145688b190cb6002c0f58abf05d62bbc27c83c512f225dc6e7862319fa2cdc45d82bb140e3e1c2e485c70d4a185c5018747169a2a5459581b921450f1627c865b0016290450289c10fa23afc22782bb155623fc4978faf0b8d0bae0f58abf0dc22b441288b19161a04ec582865b0016290450289c122f616842f585b7078a25e44bb8dcf19fa2cdc45d82bb140e3e1c352861710622044446859f152a16cc3c180f522360bac29480791bea256415b867706a2335a2cfc863067e428c87d8865017e05cc2cf808700220aca1e2cad1161a196c0058a41140a27043e88ebf089e2aac1e58a23057624bc30a82bd12d6373c13789590cea14c475585fd1cee) (ReplayFast.packedGroup 6 0x32457085a7157d2f0e0f284a88b4f2bbc2c68b0d148227043088b190b4e248486d8f1b125e3d2c81e8b051aba2f0a7a5cb1b1af21cec7a54d5da1e23e9a5e1c58d140a290447f89771f562f0c6ae8b2aa1e31c2410b8b9a9abb213c39f8b1b0d5235741248aaaa1b7184458c8db11625433658c90c396622c12856c7c921591ebe01087ae8d131a2c344507b8c7a430a6eec4411bb9352e1ac8d4a98c31d7483d866f19ca31843ef864501221b1c056830f0e0233b42a28d549f630e447d84d6b935235aa70ec0311c3936261e18d8888bf0eec22f4fdf8c6a3f7a3d7c3590f5d1a263338688843300bc10c443b88ca10ea01cc01f0071400e4f990029bbb01cc6ee4a2786c2289a0acc01f02b110f6232843ca0db00948364dd9804a3762163c33f058d42f63b2917c85d70cc417550b7867e448a7e7c3511f9d3f5e1748fd6999f19cc6674d458cda3512852c493110939ae33b8e6aa0bb0f0c85e4ff18ad642da395c6670e550a760e2829c9a670d3c6994d61897235827d5c97711fe18ac5e88fad1636043c6ae8aaa9e5f1c5c7d548f9816e0bea064cd6301910aee39d865b16861c1c38484d10f9e23e44bc89771b9e36f45ce89b31e520aea598c6690e3e161634c856396621a6a266c6690e3e097434d41038f32158c2c240c981920f3c2c584cc8193133408180c92232162a6c4c22b21b612641544d1f9d6208ac605c2a9054a0cac13440c9899a040c0c487b117fa1ed42ef80530cd2404c3d28b8f03fa03241af91b51c5212441538f2e8193032c0648c0b1b11315651582a6899b062426683db17fa315468f8189099a315430883db17fa2b9456e8adf0e762b5c3148ee58f9a17264bc85c9158932ce2cc8cb29d63089475845c98e76172262ac189178213360818189099a2cfc5da87f318aa347e5878ae315e22c5458e90930b1a3d6262ac189020613345da87f323660624334827120262e3c11090cc899b13345878ae315e216347f88b151dca2c748498f58899b11448a58d1f099a18445448a9f084231544794faf9f5e2b927f8c1030312329a7d7ca89153e444452b88f31a0639fa7a2c8a71cfd329e6538e6d8cd21c5c34c869b21ae144a6b8c3e90f6d348e38187729a1b19a438b86990d36435c11682251b51329e33487170d321a6c86b8229044236a2609c225171d302634c8b31a1ae261689e8d2280530eec01449758cfa0dd22c3c65b114e22ac68088ef16e625e42cb8599220231d47078b3089d3082c4c2410382063b940818a7709d2161c1d983db07ca304c3088adb15122b7c7308a708b0f040c3f9897489d33144081c4e90b0e040a4bac1890f61161e1ed83e5214d040e8ae84e91812429c0818ac1138a28245228ae3160e2c7458a90a1152e196c19f8d991ae2299406c8587155a0edc59a897912ee25ec44e8865078a361446e8975042e2e4c653458795c613a45608d99162a2c1c5698b43148e161c38190130bea34347d7852f222e11ac51b4d99963a2bc4849905c9ae3062408a4c0989d230240818ac115c62c1c58e8af121262c54850865b0b1a1f344bc862319fa21940468c69068a3662604c58b069a3022081c4e9020530a67368ada89d330a46b883e5079e0f9c60b90df0c2213a26b8c189177103e606181a301f1348e07e86fe985306245e04bf1a12637e23d7c1271e3d06260c48d6321e11cbe2c68c1c8c4f090c6eb4189a1e21ebc397818921ba3d120c4c72f21e2189c587801316162aec580870503122a444e7896d1b0a2b342c08d7083131ebc0c4872fa1e2189c55d8b110e5e1b645f8800115212fc639790dd1a461eba397c7af21e21cbc5f887afa2ba189e87886270f5e43746148f458fe646443f14d7b876a0eec5284c29a1e21ebc772862718521ebe87887af0b7a3d123d7d0f10c4e1b643d780131af63cbe872866920263cbc3d24f458f5e43c431386d9236536be27c8d5b18f131562fc897702d23d12313d0f10c4e1ebc397c5f922ee0abc0bc8183096616b43d38dae8c4f189c7f8872e8c4f315400990f10b16189a62ad013002631543138c09a02617d43d281c30cee176460480468c4f189c081c1030999428658a873b163941fe581873b161131b604d912c98ab0d5c1ac91608f5f43c43d78c5521ba31b483f4f2b845a3caa83fc7af18aa4374691d1130026348a325c66d0c95348e86e8c5f188d31b62d691910f4e1f8a62ac7af18aa06268708eaf1fe2444c3c181890126455262ac7af17e3438487885bd0026444c0c4878317e106264eb81890a212fc675791608d131a34344910890db0d3404c846d04ce2fc23d7d0f110da3b9443687af185343c486e87f318da1f8c3ef89d708e611c43b1919c902f205c353486da1e21ebc36c8013223230a44368b1515e22b4c53f8b1d1a462ab2614c669234a404c87487a50bbe41c464385d880cf0d44033486d8f5e004c87890dd188e1a4c62f872122321b644368b1717de2bcc56a8a81155e16041ed8fd918520e1c0778a6690db4464436873b21ba311c381907f18aa25cc55a4c558e061cec88c866920263abc88285811c19311e334869f203608b41128da90a5e311c6be8094988f1dac88f45c999fa188c56b86290b9121b655e8aed21422b3c554845518391ebe39787af15c63154569826b160e196c0098b151fe22c7439d8a09138a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x452a0adcd050f9d0466046811902b6097c1a78e41085a0b14234843713be1042162c15b1b62457412f808d069e10b47208119058a001456d8a7115ca277c32d8411089e118c4c48a9f158a25e427c8cfd19590b1612f808d02b604642c683db069e10b46d88611160e2b4c32d8bd684bf056c6d887fd011a0b1412f8fa70eb21dc43088a36858b056c6d8915d02b60b1408c8db1011a10f40028a8915b62b8c5388ae5153e0cf431483b50cb627b451489a9158a13ec27c800b0b0e32b46b5892f16e61174491897b0c2e3f2c29e8cc8887b056c16281191b6202341f586110879135e3fe8930887b16343fe8b072126196c5698bf109a223fc0cd8d0712460cdc36d87390c3219fa162c08d06aa118c162871b09ae0f3c1d58f4b0ffa3efc5dd8ea904ce025408d85e4847b2c2483f8cc882b702346b18a170232358c12e8611023209745878b0721262c541d08ad282330234873823d1c82056c59f87fd087a08b41128f2f18521c5c41e87990c22257c08c87948f33256c08c8a3682b708f41ed808d069e10b41c08e41045a38fc3cc87f321da11a4406815b1e151e6611e83db011a0d3c21683811c8208b4873842d069e41cc70d8a1f08ce11946898ee4847b08f436a86691e5e1c5c73687fd0daa0cdc7bc8798847b439c046823d142f1fcc2348c630ee23ce476a8a37003e463a11ec08d16be396c56e89a9145200145448adf14e22b9454f8ce70e760ed419e8cc920fa25e422e845b1a0233f450d823d142e1ab272dd0e71cb6457283ecd0521593d660bf8c5e9cb718442c690e7163a424c7ac4b5f8cd2118c1aa83cf1d5209c461c83a9008e396c8ad88c38862317a41ec4dd16be3b3a21bc7f11bf904c61a78677058242c483e874f003a061420b883d086d04660c3834f023204c41be88c31fa104c60c380cd02622daa08cc0e502320332858c751057e41f276acc63003a42c476a425d84ba2b725c0cb810e6d42f62988d36a10f01cc1168b90a0e719a439085291a6d3ebe34f80370d353eae6318f391daa40527a5c35507513ae627c8eb89e0f130c28d4ef3898630a636a82108ee3190423e87e284bf097c3f8875918523bcc3ca42f385e61dc459581b50cad366623e8ed498c736641ae818718c53b560c28d57013219048c98ea58a623a226ccc765057e42f433a8d0d8a621c02614c47b20e5243e3e887cd089e1ce472f45a799ae2ba2266ced5155909766148ae4811b169c0468ae1161a2a5426686590cb62c1412e9178899b02344878b1b157e169c54a8d7902763434266917a9a1b2bbc570858d161a2c145be8aab069a0f0c3088b191b62110c589837f0e76082c5cdc7cd12f2373c6578b9a96fb0d14783490f811a169c54a8ae11a2a45e22e4cfb722f511463fa84510eb237cc8cf918888a31fd48c387e284bb1c7c12e84cd21ba1a7a108c669042102366b1915d0b4e3d2c0468d630192187c32d8fab08a22bc4583872f21b511462d38f4b1f56243c5be84511f5618442e48ad6921f169c0468f4b1f56196c32c80c90ffa34344878b3f069a3efc5dd85e51bba380c8c1864e9a1b17dc55c490f8b4e02347a58fab0cb61e6c2fb890e992f0424752490f95d22a945848455183a2b2a397c6d51a1902366cc8f4b1ac63c3c6b18fab121e032430f872f16fa2c7485087cd12f2188c67e808d01fe325c5d44b7d8c22358c572911918511cbe6b18fab16fa2bc45718b1d02ce1cba5becd6322963eac48786110b932b9456f8a9f0b9223ca487cd631e1e1ff48438d631f562df4308890e96fb2df458e490f8ffa3eac6b180c915ca3ebc327890f210f2cfc7df91ac921f2b94064861f22221f444bc8623229e03244878f2f15b5243e571861f15ca44443e8897919fa340454f834515ae243c4158ce7073e16ec3554faf95ae1ff41ed861f03ae07540e58c310952444419b87d112f2188c67e908715893eae6b180c90c7e19047d54f4b9ac63cf65448611152d329e1a88094937f44648d6472f8e5e2b4a30cc7030f21169e4df8b0d15c2169c65386590cb62c147a591790e3e36c479e8619197d3d2e582903d22f1329e4df8abf15c22bbc2c68b0d194e45e46d88f4b1625329e7db9178937f169c4df8d6322ba358c8a5879b1f5e196c65390c30c3e184486dc79b163a3d667ac8b14a187187c5728adf0e761f344bc8623229d329e6d8836122621b54653482b8ffa0f9419b85610c9e075c4154feb81fa1bea7d7c63f0c82358c7d5c7f3191a3b9600d801f22a51e5e3cb8dff9bfe1e424dfc9bf1b332b746b19158937f169c4df8bc39ac63c3a4dfcee5178626fc6b1861121423662772cbc3137e187c56f8ae50e763b925e1c63f0c822f0c3f9861f1f56323480a4fab9ac616343f98611232a1f8439c8faf1b352f0e3f98c8d0f2926fe6d88f0f06c236c430f89bf1786452c19f8fea97870f9c3fe8fab04e60cdc36d85610c9e075c5e14fab8c7e19047d38794937f0d846d889bf1f56452c19f861f1fd718447f58faf89f22b4a7d5c7fd15ae3ebc7df8272937f187c31f86411f4e405477b8795137e3d6c1e7846f223926fe4df84211b6228da7d3c4711f4d1e5600d801f0f293e9e3f891889e37006c00f801d12a91e5600e895e85c30b843ca4d5d804600941af44fb8b2e13ec67745a781922b8458681890b4e196c86191788b4f) (q (ReplayFast.packedGroup 6 0x17cc69b8d6b9936007269bc08d01d2358c68586cb0be63b946b186cb0be61b4c5bd8da704c9342e5cc8c470c9e14242e590fc911f0c444474b998ad615bc35f44eb8a9613aa30cc531055d17ce27f8761057e1c042f985310c322e62683c64f20a6311a185c64f202e311a183c30b060e1b02188c30d06221b02547ca8f15d22a9473f8a5c9a0b2bcc54c8aaf1cfe299a673c2b90e3a1bea07dc35b210903a6046866f01f602340748c9b8a5e1d7c5c54c558ad2159466740e981d203ec1b587a51936025a07dc08d0cde03a407d84671f2503ee0468d630bf206140c3901301f6315266bcc4701222e143604c778092012c36240e9811a2dac66b8c7701d2026c28585d30bb2177c6d3812a81d331dc5b5808d01d217d480986e91cbe03ea599c507166532563fc8c2698ef023466b8c771929335e337808c992b17e40c2885516d602348098c5481d32dac07484ff18ff007c00e80fa98fb027404d8ec30be931de5b5875f2026397c04b4c558a1a45143b08ee492cf0f4c4b34c478d8a28ac35f4c0b8ad2159435f4bd78d8215b436249bb89f226ea15dc2bb14c92e663708b9906b602525abc33d1e09223e1ae8c7c90a7090c39d815a877b0ef43e8479585ce08d2398c0251ef9189e02982a88b4f01dc2a28b56899b169c57542bb94be29840cf8a5c84331a741738698840b2abc2668aa681d303a40c28b6b1aae024a074c09901363a92064c4690fc502360028b3b011a001431d80c901d2318c7dd40e98136366201cc7fd07ca1dbc19b86db0bbe1e5c0298c54800b358c0468005019218f431c8039040a08643fe84d7102a46cc1ed8eaf178237042e5825d01d21e8c1a980950a62275c89e854b18fd03a675480e913d5097612e879481d31d44197809501d237d476c8853061e12a212ecd951e363d6c8208bd51dee02bc8dc8d408433358c1028039000a032430f825d05763abc39882190c222c3c58e8a7f155a2c1c85081670c4d1cc63d18353111e458210cc26b06c2187c3d286590c222c3c58e8ac114122ab45838b1515a642840b3804d16fa2d0c6eb89790e12091c6e7821918ed0aee1028d630072001415d872f95222a6454b8c95151d0aee12e8611161e2c745608b07162a2b4c0b382ba840b001410284d70e5e1b547364205811a19a43d280391ac60014064863d0c7208148d983db1d5e0d4c39890dd188e317c3498441070e446c29880950906341a398c08d000a03246b180390cd21e9410291b306a63abc1ed86390f6a172c67380950a62275c65f84dd0d2e3f6488d8386840b358c19d8669000a032430f808d07ca39bc36c85df00a62034102832b054e0aa411c830d062a082c37d870317ae302c78784210e61302e3de896b12ca22745f2804d15ca299c54c80d906e92f5e5878b1d152e2ab453290a102ce0edc0ad42058c7a18e424186f3003a006c71440399ac6023400280c90c7a18e41e7820500721ff426b8815235a10f46ca8f15067e09fa21ec32f08d610f213fcf1b0f2a2f5477b8f150b26350201cc03908d6288c13f91611d5219d4447c531217a455c2e6c07500e61cda102c3cf011a0014064863d0c72446433487a504e20d5c10285cd21ba43bc04a846b0a62275c2e8888e8b9b081404686690f4a0d5c1388d6322320f3c00280c90f6a3df42e690d719ce11ac447c3af061a162e18a8700840b023433487a506ae09c46b183cf000a032473785cd05b6339a08cc9b513f228d45a740fb8096011c2ec4005800a081404680fb02321ff42c58bd71816223a40dc81b0bbe24c2447c957102a257c48f8955128225344ae89511262090c1dc84d1009e3904105888e981718f431c916b08ca006a498c95f123e25544a0895d12a22e044a941199ac603ec046825d19ae18e431e8957181503ee04682051262239c2c5863d01f60f9c64380051a0a1eb42eb81c3023103ee04682051bd224c4473835d0b1618f431c834f0676001402a80fb1a16113c2328f5b20822f5400f8f15015e35ec1218027135e056a685c08d040a37a4498907311ce0d742c5863d0c723e2c33480051a0a341c04a85310231341e3b5801f1d0e206c3d384a29a0b239c1a786691bd23df486b811881f7177c08a80fb1c3e43742e889d68b17162c0464005800a335a3c3ca97155a0cf454b8aad14ca0edc6854005811a135c31e863910aa00144ab8787181700e423282bf22d6458433a853116921c04381873922ba18445838b1515a6196c5a14787811a255c1f28855040a239c73786d90f0e0d742ef907300a63e2c605822900f205fc6738465057e1052673c63d0c721bcc8a84cd7811a162c102c46306aa0f3c0468f4b1446369c1028ea904bd161e09183d50b0e3dd2196c32d04ae0a9a63bcb0f1bde2c1a5f8c6db10791b86370841697af19d429886f30ea231da5c0c33d0b2500a63cf802896bf04742eb4a17825227ca4abc35b201124c63348c290e2e435c4ab85fc8f0f38dc36d883d00a619a4614871711ce435c6e4835b0df209a43c382a6907b0fa408a480d8db20f7c68f479987a638da3b8c6390c7a007483d42e585ca08da30cc2e91701161e04883ac84bf011c02483ac823319a469b8f590bf90236046811904be11a47d5443d8952128c0d481e884bf046412f8db12295097e08c825f058b2ba45798aeb1ac6335a12fc11921ce) (ReplayFast.packedGroup 6 0x2c1239ec4ed175919063338ce08c7f2e4411480788c7718ac75d41ff83fe08d226cc66f2216376a228c0ad0c7e19042288d0b011e006c00e804b09b20d9c04645c98d96199c62344d99be611461d880ad011a11444fb44538cde1b4c6794451815a023433787650c7e18ec189830f06ce31bc38043b1815a17220d4c4a309523e2c7ec82e903521132197c34519dd0ad66e98ade848328643df8a148447114c2fc4219818a268a0c1c219157502b61208451015904f623887650fc902b612089e7015a04f40c482b5065e404c2fa85f90a5205e40c1807918be088c4ac432f815a09045868b050cb60ad404d8ad1162616044f38abf027a17d439e90e115de280c27c8a95067e0cbc39c86e9193e35d4382892f126a2c6460283f10b661f1c28a80cf083625d2197c13d0fd217e215acb3b16de09045688b130b0202b45868c0709b22bbc28884f913b602b409e89e70312090460387651cba0cbc58c8669157e2b442fc9155056a130c1d887030a2a2a546df89ce96df2dbc4f3c24118c6279c6cc8c06876319a415a8c5f0d2e05f465383b09717404c2fa85f90a5205e46fa91148fd3073c3f44b6f827a45da4f3c7630a5e2e2c66f473da02617e428781cd17c113663b284711c790cbe8aa90e109c244ec0b6413d8c7e02b41208df3027a2c4c6b4832e827b09045688581015a2c346f98c63157e18ec57784f905da3edc58c8a41140a270430f85a109b2145409e84c314062a5226cc8e111be2fd459b88fd074a246442585c70e7a279c32b413d867e13ec2c086170c2a13e428a851d09b225ac4b2896f0c460e9448d85c70e7a04f226cc7e7139e20b438288d109b113ee33084fa827b195c0d9813d1355151e25984e50dfa151c18287928ed30cc473e447b8fea1f8a111c66d04461a6a199c0f3070d0cbe3ad87f5065e1e5a18cc33305520b9c3c942199522108458740ad815a086431d83191c9a19bc59d85f92322073c86e8cd6863302b431d831904331d74337863b08f6408c5b79002815b02b462182191c9a404c3ae866f1676464428690dd0d7d08665ad875d0cde310c31f864104323a6c286914521ba03142d940ad988602b418cd0e123223932056c75d0cde02b43b4863f0c8219bc3ae80ad188609046b58319188d35ae28684b71b2a16b23b4c7f51eb9086631f86410ed2199c10c84df1ad536567f884b7097a418a056c63f0c8202b2599c6711666007a194c42f065212825c6c66709be37a43d2835d18ed0866320863f0482199c10c869d1ad6311c501822f1a162e3412c8f3298872d6c3ae866f12ae318c1ae8cdf1886342c7524d6b8c7e190464d492d8fe224b26b3c753170535061ab90849a1718fc320801e99bf18fc3b1852f204617fc33a8cde9173196c19e8cad042a22e261ac023004a0d7c7544bbd81ce16c25d8c5e11fa525864b58b370c46262c76e495d8cb6327a4aac4b30dfa2546259815d0e0125362f08e208eb3057401b42418fe6342c1208f5d0eb2206e00f801b011e007440d47598c7e2ef2305c9230b02182a120c7f31762090468587f3191a006a120c9610cb2090468585490fe63a3433486770cea3a44646895b1282012c464803b1212025c4a8894d0e0a1bc43ac901512ba30d43ef87e10c3e11a448e895518fb13e464f8edd0e7e1cf447f8623166e245c3f38876986b090474886750cee19a44a087f31d1a256c3828097191a196439c8d0b00961bc480a8c9f12a925863f98d0b12c2323400e8bb18c7e30d24b0c7a51a161fcc4b080cb191a006c31f8bb092c3258431f8c7d012d25863d282411a1615243f987591d1a323400f80af146e346c01389611ace023c022891f1cf635040ac865b1e3616046b587390fc211a41af89fb05d614a42598fc89ad738c45d74d679eb6152477b801f1a362584084833b0772090c1cd88ad11da3c6c4a9c4ad09f21e6c65047599a161fcc53b846f079e18ec3f08ea71d2d090668585490fe61d647d384d7003a2f544f9801f00363c6c77b804b0de225843b380af09f209043d2833b12a61b544a08d370cb612b44ae4d3788de0f3c78444ad89f2090c1dc8109095a32b24a9c7f3176a2f044ae835f12a6090c6b3861f10691d9e3678766848319647d3801b003e0074337874d18a202bc771861f09f209044ae4d0b8fe619047b94cf38ec23e3a505c75f1415326e2868c4689c72e3c7be822f00ee138a639c25b07a64112523cc0b097a311a275c08d09d600da447cde713d511f63b087008617023401c830b0c8211f472647678ea63a02185c039011a0c2c31d863f0ed21d9c4474769804a007428687690a2d223e01c830b011a18fc631801f011e206e02583668ecf318c00d4729803e17ce3378c76861700e4046847b0be60c2c6b5808d0d9619bc2f9808d007211ec394875d01591ca60468097148e2cca2f9c08d007211ec0c390ea88f711ec679430b8616007464d808c861700e4046866f18ee0c2c66b8cf3003d0c2e3b385070d7d00e6046866f007103a63fe8bb4807303a401c808d0be61b3c31e882b03ae061404c8da70e96355c3944039811a03a42f986cf173200e4639801c807302342f986cf0ffa03a45cc8c470c9e172c3db83cf176e00e42848cd717820c2c447881a8be703a42f981d7030a355c31e87a506ba186472745f39ac603a40468d0b0d96))) (q (ReplayFast.packedGroup 6 0x3a0c4ad87eb1bbe1f0439c8d228077007400d801f0076247c36985f28077007400d801f0096023c01d8367208100ee0ac804f003a006c00f8045004e012c2e489410b02097480a8909119200ec31489af04be09fc74e84cf199225ec4be8d8512360b443bd81990cae0c7c290427f8c52160446f8bf51b7a2f9448c89490fa606641688b930ef61dcc5a682f284bf3f7c46f8ffe82b3007400f801b008a009c02585c91282160412e90151212232440d90410c5226bc0ac80891fbe13d4489894511be336c0cc8fdb05a23c020acc25d202a18a400e801f0036097c02585c9008a009c4d787cd003a006c00f8045004e25042c0825d202a2424464803b12f225ec4be86231b0a246c1688b930ee606644348159102200cc486861c84bf007400d801f008a009c02585c91282160412e90151212232401d858d09a2180448880ad208218a44d789910f9a25e44bd897d1b7a188c6c2891b0c1e3a74434853884bb007400d801f008a009c025808f1a36257c12e85df1e363bdc2c0825f1eb609fc39487670b921b4c4a0893117aa13444478e9d069e237c1b38975123a2f94820861f1d7d1d9e00e801b003e346c3b3895e8e53007400f801b1a36257c3948767811a3522394c01b003a1ca213fc25d0f5a097c2ef801b003a007c68d83e507b63e9c498425f93e6023c5d4825d0bbe007400f801b1a36012c1e7825f075e0cec4ba846f0c9a02342f985c90da609fa12ec01f0036007470f4045803a007c00d87fd04ba02b45198a37008a40545fc8ccb131d011678d825d146e2f0478a8dff1eb61d9c057808f003e007400d804517d62f543fe89531dee0f9c3d84a37811e007c00e801b008a2fac5ea8dff1eb609743b380af048602b451986d51e36250451b901509f234ce63a893511da006251bc25d003e007400d80ad1466332c68d898f946e18244af425d811e007c00e801b008a2fac5ea87fd1bfe3d6c4c78f1507b63c2c76a86d51e3625047cc90151a2e346c12e8d33111d3e66057865b0486410400f801d003613e463a893511da407c488808d1e063bdc256879f19413b56047801f003a006c0228beb131e2f0478a4beb8db62faa4c7d0411daa263c01c8f9914653e9e33484e29f33007400f801b0c02257a4a9c243076a0cf4084895319e333c450d498f9e361ff47818ef70036007400f8d1b202a2f546ff8f5b009618a44c79007015d3b561b090ee91031b544404dff89ae27cc04783cf075e11bc61c8ba921dd343681a8d0c96772cec1544c6b869a3802183cc6b060e1d5c6ff4d918ba207546234261869a0f6c817880f04c20302643c34d06a2321c8298ed498e71b4c1a6900f208e31ca6a5c6671b223d1a6a2cb230a12096c366866717ae25646a58c7706ae38546a28a1691730f4c73742778ffa17841f3881504ee1edc3b78af315aa2c4436a8a8109f222e45844f93815a2a8c57c874d1dc53e3e51880ad14913e363148621155e02b45514f799afa192c7608e1e9ee7176c7ca85af13a2026c632863d0ba53a167428eb89ed71cec59686290f3635ca7b4c90123513d7658e862515f93d6676d8b1c9eab3a4c57840c193d603044474f398c3e404a797c4ed204138ae3148989178a107a5f7cbef015a386e7158e1b15ad3a5674a8ae69e1f2b4c2688b069c57386c7154c6b860e31aa785c6cf178132162f28c2297d31b6c5f4409b93a2321404d8c649e0b2c7485087cc9dcb18945514ed583aa174a768c22102d93a962ed8ea49d2f3a5c4e84ebb8ff23aea765cf8d17653b0e7d4807893a3176c4e84ebb8bb62fe43d9894d0da60f4c752c5ad1d2e27464e88b949d2f176c74b8e9b813607546428bb29d2f31942d74bbd8bc22ef25dfc70720551fde3fb8bbe9d0f006457f4e8591be23f400c4e8183f23d2273fc2150e0a240227bc4ed1e8d13ce27984f7165d21a62c081990cae06cc4d581e110d22d34384831d0ef939f632a8f6a9ceb18045714e6d8da61ec272dc66f0da631ca4f7c9ef0b51393e5618ab515362a1473a8a528b1707ec2c54e3f83aa192271ec9790fa138c615382a5066208d2714c66718ce2c8c2368b849c431e8c26049c381ca270a324c649015a193a09dc0ad0275386e2c7858d15cd37ce12c832b054d37be32a8f689bd3027404c832b054e02442504de79fb241a403c44cd899a2bca6edc54b1b51375610589850cb21a0a6e9c0f507b63b8407b8fec9b9335342e14dbf87b63b823e1c4430ff21f0a6ccc3e9133d36561f2899f011935be5728af318b23e5486e87b49ad70d3c1c08ecb01ea0b9c03c41ed83da0bc4166824d1da20c8a204c7a3081135a60568ab68fb312cc8b2420384061e8c5eb86c10ec21ba4157801c80e3165403842c7957e0b1c54a47d78fae1f640ec4207815a1c0410389fb1ade027404c8fb49a17189455b42d985b240a2677c0ad027643747ca808c873306d40d983988a332b9428c8b0899c31f945704cdf8e3a3a143c84ccd845a1a6a653c17305f531fe3668ba488a3199c83843b183ca45fa056c0ad08a20ec46ea808c98df098466687a90751318e25e850c97972c2c5e58b0092eb006c63f41978fce065a39fc73f12e9310e100826497c3090c1444b6f84723e6259dc1f904d1279e0b983fc93b719cc4f54975849240c24acc25b1e651fa6021803f1eaa27c23f2cad109a2) (q (ReplayFast.packedGroup 6 0x19cc7a44143876e2c6c55787fd1f7d05064b7891b12da36145338b1b15aa2c5c2c0805306c2050c1d983b7155e05043698c8104b6350418d8e311e661ce46fd41418c4636f45338b1109f2147428a81410986171c30f824e8287299c58d8dbd1a0222745618421067e0d845248a0d13922e8c1b88b510416033c2d984c30a3e14540a184f109ea13e432b8b110b722d644328aaf1a0a07c483b42239586317c390872306c21c0c2fc90130bea088c0b4817d0dd21bbc297804521b2024c227828321c922e65618a130cd222e4523c6990d36138426f8229044201e404980eb0b5d22e645c8aaf15860cfc33c87031c22317c58e8421139e25ac44e85af019e03c41b883b714cd28de1f287b494670d8458483e5145719a44ab88e71efa0d7426f80928e632f5c3628f4921821cc2505c74f0ea201124f9c6cb19ea2eda265c80509962d323d0c3450f423baa2b4c6fb0ad21bfa29bc75f0a6d151637d87010a8a14ca4e1c3cb1871264e23a899282c717841f080f302c526be2858b991765269e2f08dc29347242c7ca498f9ade3b6a4bacacf15a62b2c0cf8acc92bf1cec6cb495b96c236e2322c6450089250607580928f5f404c5b580928f5b3c14587422d8bbe1eb42ed80670d961e9c1a686890f5e04144368f1f012608b434a85cf098225444a0902f1fd212a24a8ceab03d12506296903a8eff0b043bf447188e611c402249318bae36442e9491f98be1f6e34d8699045a138403c423185ce08c2198c6cd06611e0e337875d0d260d9a104c209162d1ca6337809d0ebe3bf226cc66f0a8a35544a0437b86f63f3c26c80ef009239f226cc6d318321fcc229866f009200e46be87a50126186435e437b8cde03bc02484411fb210b42a2837b1cf9120e584862515e90dee8ab87a485d7119c208428f8ebe1d8402241b988ce0112077c3d7088606e41478725167a1c9c0f380ef1fca0e1c8cb905d069e0d4c04982eb0fde06b41bd84a11dae073c241818f0a6211f21bdc32b05320a5c35e81cd02bd0bae25584a506560a6414b8db70d79024682986c70fb60242147c7a30ce219cc4e18c4883733b14175804907ae0dec2f481b9051e1364010802306a631243d286b32241136622183d709b21ca41bf821f21951ca61a890ca89b3110c1eb812b03a6071c2508299190e0dfa147c34d201e049c7f987a483730bac0248ef506f61fbc1eb81b9043e0a3c39485f50a621bbc37484d9134d1ca6759866f0f4a2dec1a980450c32024a1bdc7290cde1e943c182eb00920f5c1bd81b91de91f6e0eb8df08f0719bc6798b3d08860f5c1c38381232e0d3c1a989a720a61af436281e3051a24c2394c7ef05d6110c1eb866f167a33cc3948381232e41741a78353134e1af40f181ad02f21f6a394c2eb0fde0f5c5ad834f069a0dec0dc87da8d7b19bc0228a471a590cc63338e0085d71b4c0e4c7f9183102562ca87288093012404b854b0f06421404a40fda076409204ac0fd0127024c04a415992f223ca07ec0490ce21e9204bc3d71dc23f6476140498d7a012404b815901f9025e366854b09ca1b44789890b01fa1ae4079805305d50126369835306a21e8c02480770a8a16cc079837b00a607241988e2121d2025604b809500890cc61eb86bb0d6e0a7c1958f1c83930d4c1a887a3134613048298a0280933f6436986d106a60d441eb80fd01ea03cc59e807900a60cc417582590d760124710852d008a07243ff84731c9a3b6425041c9895607240d447db9636298c57d8aab157e2bbc31985951ca23afa35ec0fd06f60d4407a8b3d01e603b433783d718ee247c35e87da92831ba435f491f8a961f6e03c805317ed1af63378cf300ee151478e84c10d7a014c15240fd8cde247c67980fd1ca60f5c6f590ab0fb61cdc3a58f1c81fb247c1eb866f0e3e2cf400b872518920e1c8cb8d6b06a6268c07e85b3096e2544362875f051a28ac0f18931835a073c250491f87ae24c448f89411f6e2cf400b872520ba0e1c0d68d6b053212840e7848292631b3436883d71bd61d8412c89310cde1c9436388fb0b65247e48f83d7008a1d7c4a08b3d002e429462481a1232e34d41a989a30a5a27ea4a0c6cd0da20f5c6f589319ca61cda48fc3d703c6394c6f345418da20cdc2a0874b0cde1e4c7a086be8a831d2c337871b0f26150437c491d82f217f2488c25b0da211e23dbc3e70bbe1eda486c6db0bc23efc0298b3b054d2426570860915f51d5e3ab87550089232629786390be90fee33787550fea35946a3856716f60fec5c344798cde11e2447c4a5095239dc82148698fe62ed216bc2d7067112ee25d802500ee376a40dc4b30bea0abc3248f530a96282a407d11b210217f23b3c3c71ee9027e04f8bc500651ca63198bcf013d1a4e0fd87008be725646a2825b16462e140e983ad0a12416a2e4c5f5055e341a290c03f0082286c4f043018f9a0c043e844398da60002179c3db17fd09fe2a585ac84bf0f241c0425d8b5a16bc2a58a1e837f10e4318415981ea2cf2057c7330d264492047c7f3191a28ec7bd801a80db06fc62e806d1071012e4078272808b006c603403b9bc21ab200fc0330c663d8a00ec5950c6635ca00dcf1b04ba405400e801b003e0114013803b015e012c7b590408097007400d801f008a009c01d80af0b0209743249015015a28cc00c89031b0a) (ReplayFast.packedGroup 6 0x1cec4e7896517ca1f3459a87cf0c3e2aac22785f90796068444741418282176c3b88848828302b40a08abb161e2c445488183211e00041de844f08aa0f94553826f04e2024a0a0c0ad1a1e43945618b1d15e62a644e7814112d5343e0568baf1b6e36ea5d7c73b21262eba111ca1f174202b438f87170e420274687850f1b723acc1118d5b963a424c58790a1175f2bc456990db1ab62eba111ca1f1742317c2fc817d012607d40b480ad0e06088c55d8b1115222a9c22a90d88447287c5d08c5f015a1c0c6dd8db704462a626ddcac315623dac55a4db98bb637dc7b9900b224136de39d8db712ee25ec59b8d85139e330c5434db78f9a2cd430f85f9109205f469181f50125343e38187ff16322c6c55f8b0d215e2a5439d89cf12ca0cac5f28b350f9e2aac22783cb035134365d086691afa192c0494c61909e0c7c72b4bbd82fa024a5d0c53109be418a511cb19152a2c6c55f8aab08aa10841de48b991722a6250fcc5f02fe17f429889cd91ce0c661ad8318937703d477f47838b6e18844dd908a8aa319bc16e8782892f0c247f7411d809231fa036cb13007300e40368adf011a180457c406d892e15445548bb115260cf401c8b0b0bc22b3c51e8a01137a0f9c2a48b170f6a028436c84df21ba29ec80e8af9076a01b4576811d12ae387a036c625048613e42ca8019007630cc48386230e8e22bc4bc806c892f3c0c4e680a11762015401c8bbd0aa2178456789a70f52152424b80cf01e23e545858aa914f6090c5498aed211613e47488c5f0d3e082c4e98ba10df61e6c39c803a892f38e424b49cd97ce02824ddc0ad15f115462f0855113762a4c07985b093770d842a88bbd0bc20f543da89bb162e028436c8a23203926ee1ea85e11b8d15462f083d51b8e17841ea87b501421a542ad8a930db22c5c00085511579156e0798d0e8aa300e42f083d50f6a028436c835518c2288a1aec12313a10ca62a88978814317846b189a7229a02820c6c5e10f69054e2598328814317847e980a0823700dc4858de48143028408d815315f21e9474887591779054e5498549162e2c0c5678039161618940a98aed0b2a26ea0a9c0390ab6047608e89d11779046e01c85e10a922a4c050818d0f46046c2d684b302a60ca64858de50df1054e75b89cd0ba5046e01c85e10a922a4c050818d02360f9c2f0895706ba387c29891a50b5e16b42fe86f313a2136c50f840b02a60ca20c6cb1716162c0c32d8acf15da422c59689bb0e72165457c811b12ae0d740c680928237278c8ab40a18072152458b8b0b1606196c56785e1155202841ab8359004e046c5768b2d0e72063648585ac82370d541ab86df0a9217840918f83164a0b6c83d8eb71a9d028655487a51d22380c1f38bbd023602843ac8c390319335619e865b076a3e22630c02102363c7a511c3550ab73a443d240398ab60f9c3fc8a230bc200e466a80e70b5d00e62f08c2300722c543028af9170b206c2d64a239446156e7818e8d0ab52d7e19e82151e1900e601c8c610fe600e62ef803907e62ec4511c7f90ab500e62af85df07ce2ffc58a8b17203a00e409c80fb8bbe0f9c3da85d1002a3b4c07d90fd20a6175c3788bdd1a1900e658a8adf0072182457c45d199aa1acc5af4587804a14246a5409187aa177c7c18b250a1617440eb80910f46161a2e8ca230ba102462ef8b250a163e0c0eb8587170a0d5c1ac80909b23110425045d1a0a6174470a4cd783ae335a6b7c08d002a232422980448f2f1b6c1f2876f0ffa0cdc486809d0f2d2fa62ed8be89ad713d443b4a378bb628da594cb290d0d35263d18dbb19a935166408491204934b60f88e30846b1e5411a807702050b7e36983d305bd348e7c68aa09a1317846cc40158bbe048400a4b598da60f4c6a0805305bf2d6464082df0469341e3d1835386a20d4a682c3d3133d33563388673012531ee2848ea0945f0fa473645b98fee39f2289c4d704e50aee15d8a6684331d8c3b28044837f174c2eb81d51d6e3354326416d945e05b42dc81bf0bb6239c0fe82190b5d06fe334871f0d3205b459890d7037e144a517c6d9145e16e6335871f02da1a6426e84b90b7128be36c8d050cd21b641b58ed10125169e75d86671a0e0dac2d3906d0125169e68381bf1d761b640128667145e1c7c26e8c7b0b4e1532683c6d91a0b3aec5984353869a0d4c8298d9e99eb143425e802513f63aa2668c4f50a29332e6e5814e986713e46198c8e993b11543d04c8787560ea4753802104cd272e08389ca97071e7c3cd8595159229d452d8aa3095a2bda3adcaf30b2a2bfa066c0cd0125049602286490eb62e0a023c125008d31de575863315ed26664cc8af498bb1fcc6514c498fc611cc022443d813210f261dc34d075630ec0e3895086730d5419c830508210da61b485a895970d4456543dd87ba4492609c24302b5301e5458efb0c5202b454c4bf782120ee464e8ce297ab33fc68444518a1211425e7c0250cda304a5e2c6d919a12ede1a8835301252dae07f801e96c30eec0a7814d03ba43fa59dc56f0c912b2e1a783531b5212e404948818cd222022dcc6690b722612517c6cb166216e638f8f810f8d157e369883c89e334ec3e6431986ba024a152c25b0da238647f181d3145e40cc7f986730d86049c08d855f00a60c6411a82a485070f4482b41f1804a)))) (q (q (ReplayFast.packedGroup 6 0x171c0018b76820f2b0c55d839d0fee2b0455c8bcd156a196c59687470e7218a400584f901c22a6c5d789a1144227944bc86170c2a36843cb8b2b14da2d346568c2f1f9503865e68ab515720e743fb8ac115762b0c5d785a10cb6268451089e50ffa135c78183cf14da294c21e8ab10c52013c27c8b2d001634ac3a3892110a2237c7c38fcb196a02f44bc8617100626244168ded089e06d442281af020e3ff47848149077633e409680b301c102f63118cfd0b7e171c63a80bd13952f361ce8baf0bb643141ce84d714da2aec54d8243175e176c1ce8ab9179a03fc2eb84ed18ea24bc66a8dc115092f361ce8abb175e2a6c1218ab104d6176c3fe881518ae1ecc5298c17179a0ecc0278c1e873b2aec1ce8c139ac62b02604c08f15692ee63fe87b296e30f9c5b886d517712dc65b88baf956602347784b71957a0f9c55d85491b760bdc08a8983958233bc4c14aff930a3eba530c0ed11cd0f1610783c506c528ce5f28da094471b2c6048fae8aa71604661877d0aa60bd46f64a1f976e0e12109c7090426312a4c9c5271b510f163cd879f0789132e35186810cfe083c26548c1939e230487d496180922e920bac04702ea0332475c5db0c911ad635a87a49173196c61948538b022c523f1c5a11bdd1af601286bc8a8f1d442a347ad815a406a3b3c35718dd1ca65db90988aa31d742a84721868a23aa349cd5906311a461aa899286b30d343b3418b8eba33da076c3570315024e076809282f705ec049417582ea024a0c0c1810125049e093809281c7038c04940e781ce024a072c0e50125061e0c380928197032c04940c5818a024a061c0c30125062e1ac8092816702cc04940238046062a0c7c023031d04be011812e804300840c5412b804204aa096c0210259193e1eb8d908b932ebc58e44f195fa1884578449b9eba1eb224bc71f000a39f423fc1610db228dc38b871f000a05841f28f1703ea181419ccaf915fe2bdc5648f6b15cd080e1f28e6e838328cc45c41a1951a000455b41618e2e1c8462f81610382080c1b584970e460f3c0d083390bb616b434887b4867309cc87a8dbb203906861e7846312963e2c0d0833909410e9601c8a6086d7058438f827d800a3d62104ca7510a62bda0e0c1c102c21c7c24b871704122c7454b8b0f155a29fc850847e8413058438f87170382001424b870304e63d6473e82090fa225ec6c2860515f22bdc13e8ac88413001477685db0b5a1a445158d0a8383080c0b0871f000a125c62f81910e2e1c0c1b590e5213a3a3c4b689651b0a2f940268ee503821f2c1118455041219944d089e51f610dae38b8721089e0584002871f0e0619a47c58e4906d62c5458e8b0f15fa42841d28ad286d70dac7ac43a58c4a13c4661436b82720dac3028ac886d7181457b8f6b15ce0dac2ed83a488ff0cf41da8c1282c31c7c00281611cf9081e3f98c8d0fbe1f8c3b18473003505863348161040e1e942ed835706b20e962d684df1a35081e1d28161092e1c8c3348da70f4a402c1ac809309be3df43d382070ec61ba42888278840f081c3f0852d08fd0e960b087f3177505863f9816086bf2dc40974161892e001462f871f0e2e1c0c1af80550b921f8c3f0861f0e721d8c37586e91676144471f81d1039609e4327816122c63a4c1d2831908310e961d28acd150e29545588a9d14de10841da824312c21ef21d2c3a50c0a2bda1d2c4f9074a126a0b0c0f10bc20582327cb0f15fa2ab453f8af115a613e41218595007517261af87230cd211a46468473008a1d8c3ef8567040e1e92277c08f0bca43b224bcc5f0e42080c07a83db1fb23d7c1c3435f8bb62fe434885ac8447189453a42038e3e001473e41f5962a2c745788b0f15fa0074569417d963a2b045568af114fe2fdc53241418956125c2524005815a287c013814102fa3434002417d8282009c50f80ad0e4619a43658d7d09de0f6c75880930a6217220a0c141004e287c62f87210c222b845d0911301ea1a5c89c41418e3e2c62075cbdd08f9009e0fa8669004e05043918a1f174209c40568c5f0d961e94277820306be05f407585f90b5e37dc111864e83eb1c7c3348141143e2e8413880ad18be1c0c0fa914d0bba2c6c8448a2283eb02b450f90af0e46009c390871f1e2607d41018ce883eb1c8c50f81411742009c62f866903ea024c0be80eb0bf216bc2f38ff11f36311a138c2712016024a0a0c71f22f61c7c0568a1f2366287c01381410cd21c8c36584ef18be114c00d8179030643442f2418387ca267a0a0c1410e3e287c0c144ef8a5e1d7c3498bd6830702b48d94141804e02b438f8a1f0e461c843348f131e7a060c58e8b1915c60fa483687b508a61e940fa801b02823574111cc5f02f224742fc86e91fe23d1a0fac52f0e51060e38f80ad212a1c0c38f8a1f0e2e45cc4b7891b12ca2f9409a8c5f032218445708ab315be27b46b78ad7056a2f4442786291fbe13ba0a0cb2309da096c1e885f315e238ac2278282804f02b438f8717143e1c0c3348141162a2c5c5898abd152600144e780011742259436c8a3717ca422c02681f504e2009a0a0c71f18be05040c180ad229a17842ee8ad116362c347b58aee82830504111488f82ce43e2111c71f030702348bd4141815a1c7c38b8a1f18be1c0c3348ba1044605043ff8b1916362afc58690af152a) (q (ReplayFast.packedGroup 6 0x356618c87a493d7024c4f54c3b86421c3466049ef92462fcc4f7868282830d3461d814108da25426a6c92116d22f944b689890c2a0af26a0c96d12de361448d8cc1064221da29ac621033214d269cc07115591bb65bb868b8d1616c21cec39d22bd093e348900b0072093c7548675202614c434782af101e37dc324424f81da1e9412786ed223632462d98e5309c9093e68d80ed201602b458b80391f2a16cc88d8093228214bc80e824f0c920f4c6484d1b94a6402c05684b309ca438460480771d6a3acc8b3469186aa3aa434846f7a1422c3a348cda720161ebc0c386910bfa344c02290b50ded161e36585869a1f1b2c7a14b6d8bb6177c370865506160384046835304e51b8632a8b6d011a1b84029865506160234369866f08a61e9460985f91aba032c0fe82551a712db604686d300a60f7c6f98c1309d7404c3378aba86a719bc3d28bb706a614c428484eb1c412ace3a586fa8dc32ac4559462b87a635047368d4505be199c5fe437f86fe1b842fc85fd0ace01121bfc18516d90506221814106fd0bd607b8382859b1dcc3be82cd05ea399a2a9c58112da25bc6c2891b0ee61df416682f51cce0c8c0cc88910c56154a47cc0df001a23e267fc95f19fe31a2098cecf026214a438d85fd0536061a225c10909da3f7464c425f869a097a07bc0f7176d0df61be873301ea112c2d9869709be287a1becd1b1a1e2ddc34f837d0f8d2dde3368b769a3716cc687c4e11dbd290e3d18bb70d67137c34f430984e60c2c07042578d663432113cc65234e13942d8421f84ae290c184829f044e087c03c84db024d34362848aba9a0719bc87e4cf58356105266fc60d105932e66bd8a4f07722a0a651c4b71ef9322611c8d8a81b7036c0704c878cde369a639cd3b1b2d29de36787fd079e10f469b8a771dc615bc71f4c6f869a2bcc58883cf205e30c4643823904ce07e407f8e41186e06243ad4c458c3e2eca353c4c31f290bfe35582ff0d4d0f1e1e38c448c8b176c6e046438c861912269c6d109a60cdc61786711c1530fe2b585650be90e9e6678127074e19c43634c2f8da2096c3614c138c7a18e40224bdf8e422f0e68188f2975f11ac2368044916b0d3445a43358ffa0d3421f833512a232e20e6c7f50ea6328a010cbaf039a00825d7c0c7039a008a5b8cc93177e085c343455798b61d142ab4b6f8d9a04ea55ec74517bd07ee23c8cdf03f52ade3688337156b15743c94ab398e62d62558c3d30be52a160028a5305b21a6a536c7fd13e5294e337827093431b3c23c48e3983e212611c84788ee31fcc69f465387920d341d48ba903a633e21cec34d1a821e943388092872b074c09641519d5e024a070cb71156603840a88abd0fee3c2c5608605156e02b41ca86530bb60e72329c151157a3714070439d81c21b3c2f083ed175e11e21cac151157a1fdc5608605156e038478586cf16e22acc1ca85db012221243b8826308f10e560708151157a0e743fb8ac10c0a0e5455b439d8cde03821cac6cf17f909162f08cfa82a30e74561824502a2185460942458c2e304a0a8cc1316e22acc0708605156e05442f083e70b5e30bc2d6415194a62dc45598605156e238c53680e1134228844f28ab1009e2a1454d83b902a22ad485f82450e7219bc3d2833b072a16cc067911b114a14c42978b6e872b2dc455980e10c0a2adc33787a50e721ee43b6890b10362edc3658bc282a30ee402785811bee3e5406784c31d3a237c4748bf517ca216c40e891902a205343298fe10f9a1f443a0839510ee0c841444a8596e22acc3028ab701c20f3c54285db1bee3e54617cc2322852a163028ab701c219bc138900b202614c43478a8497fb09c4809853117322a16157864891c72dc455980e107ca1b4c6138d09146e32ac0298ac10c0a2adc4718d451906096c2488d2d07522e8407648e381c21b4c1f28d0900a637cc6558ac1156228dc55a8a53134228844f28a9b217e2a1402482450e7219bc4718cf50d7d09162c08629199225e44bb897b12fa34043118b371b0a246c00185c70b8613d43cf859917fa20b443b880908b609141cf4bfd8e1a32243de4a85953642fc55a862914a6268451089e5150a305c1db8bc3199225e44bb897d1a02188c59b891b16f2171c2438d6a97871f2407087390cde1afc3608baf89da08e47274b718b422f0a598c6cb16612aee5db87a4930718d461f410784162202070cbaf01c22aec6178a6d020e0f3c59f8abd16e2294c5fe8c6f0bb6260a637cd0d15612ff60708107167e2af41e78abb00be2ff46dd4c09824e2742083cab118de294c0838abd185e29b455d8c090bb6343655a8dbb1d0a35a2604c0e118120f6c0838abd157643b46dd805f13072ffc4c14c09957630bc5368a9b020e2af45428c0918de294c1da8243156236ec685c5810bb616b426189d11d3a03fc86788de98df2dc40704c098a922ac46178a6d15362a1455d8a5312a63022083c107150a17dc070410781c21b5455d8c2f14da2a6c3fe8bf9156a041c619c5e111ed30be1f28c2f0ffa038436c805f156a038478b85b7157a36ec55d4c2f9c6e03825e6cc6b231a3ac45bbc66b01252ae66a6801893971fc47df40e181c20e760568ab71f6e1814560410794a6254c55840e195622f3455a8ac30c52038454d8abb1572196c4d08a2109f2002c083862319fa) (ReplayFast.packedGroup 6 0x2a0445d8af5160226d4581907f090e212c14d885d110e02ec68d89751f2a3dac26640bb88420fac55291271c2e11544bc80bb21f6340464c824704920aca2b1cb37139e1c0c0fd83610c0a158c57a829b14a62a9422a84390002269c51b8a8f17862ba22b1c42107d62cdc30289cf0e0607ec60283610d96199c34d89a70416014c6f183b3184a158c57c83a5203a18ac1db8aa88ac707ec2108c050cce2cdc4e787030d961a6c1058de307663094611833f06ea00b430b83eb0c0a14fc2d08a811176121c4258811110e211c47c83bb076e05143658d0f09be199c7a484e10ac62a8c5358d23153a194c2c08ff10cae3d1c88689128ac7199c12d8a8514e907ee3088655011a2cdc1f589cf0e06158c8948adf0cde1d2c3fe86cf03f61bea2b1cb37139e1c0c04683eb15b6343c36586670ac52cc63da85af0766398a572c66f15652a063088a29148230145728a8116622e8a313c76f0db60f9419b85e10c4d2cc610584d7142a08544408a3495cb2cdc51e8ae5143a28f43088a291482301459b89cf0e061c1451a866916622e8c1058faf14d12cc61da83b7142a2f9c5084ae58c0a273c51887030e0a28d4334829b04e12a063fe8a81149200047df876f143a17841db8a109503152426b8a1107762852534c605146127be3148a2c930f033c1ba820b0cd23eba258c67b130d12be25784b093b7061c20b491d815a04ec48e809a9333135c04d491d8db204ea329c6690a323eba2dfc2af0c9217d22d8c669000a3eba2bdc1ab123a14c4066411fa256047c1d5457381ce16c228cc221045201e45de85f8890713344cc8c770c66067c57e433589060cd43128f5d033e2bda130c44f04c10cd63128af885ef305c53440a19976030204dca8115aa026c0508a6705ee2a641ed85bf1612276c588865b18e60cd446f8b9f197a08e45d4902f0ca611b40968728866b0bdc54c8a8115aa026c05085bf14ce276c5888c73069a0f6c28c8dbf1612196c57984f9009e3ae428e851b162e15cc26187fd01d210f46378baf08da37d419a80790a4a153228ccb091622196c56a8af315ca2fbc28c857b13de23fa4edc59311433c2c3378d631eb21e946bf8bb70a62206c88991568b7f0f6c5338ad51142199c3658c230b7e1792450cb11223231ca2dfcdd3123d0e4e1858b3101190bde17b8d6316390bde2df86691502028453383bb06c22b54027809b07261c0c45088e9103a276c58882f718e5276e36587310d3608e47fb48a18142299c56a809b15e62a044ed8b170b023ae44508e9c93b72a0456a80a114ce013c04d8b4b15e50e4e3dc85bf15022b540508a67009e026c579839307e2276c5a5d0791e0e30a24edcb170b023d6475c8e9d000a22866b58b1087271ee42df866906c22b544a788a113b62c5c7ac8cc3000a1ce41c98fae93b716fc3348a810142299c1dd836101362b5438b88810416274c5d180e10df61d2c5888da718e516fe54080a114ce0eec56a804f01362bcc52489c9161208546b18b1d18ca1db42df892911062284145828706ee08e43ad8d1d13422c423adc2f10e1e1c445a545bf91da2b5404d8af3150202845338b091ac6319483c89db1dda1d6c2df49db95aa2a040508a6701362bcc5848d6318ca0d844ed8b1118e61a4487249db950208540508a6707760d8456a804f013619bc36787a508f20cec11c828710f62d044ed835521c9319658e83bb009e29244e48a0d162e16047308f5901c22e141f88eb90a3e147458884c309da19bc5dcc9d71ab12e163828215077624a44a788a1131a1a0440c8c3b0c2e1e7432f84cf105a0dcc068880892671b7c69740a18b2602842f083e717710dae26f89cc814302842c98bb10bc2026c6b18b1d21ca0fac1b58ee91eb219bc5c2436b8142164c5d88aaf15322a041da809b21ca0f9c56a833d0bc22bcc6118b1106d6090c27c8669139a137c2d8869f019e082c4e983730df624cc44f40a18142164e6b190948af72c440468e8686bb3dc4398427784e60382050c2770cde028217bcda721c909de79d87fd031a1b7c33480a18bc2369c7e990e48137015404d85df0b262b94050809106ba0f54690857b02463e0c0e181cb0ad6193461c90628143026c05082f71639028604d859315ca2ec454c8a81155e0ed42ef80a107ce09dc6118b171612398407080fb1db5028604d859315ca2ec454c8a81155e0ed41398c65211a09dc0504c658136164c5728bb121ca2b942ef898f9d822732379c08d1cf9164e2d0909505ee026e6b1809b212900a6014859283830d4c046409b813607045d985db0bae04a42d08bbb079e43143fc805f163a263c81a866f199e401409386f31eb1263e2db898e8383026c2ed85a10b6e07045dd83cf218a1fe402f8b1d131f263c36f41c181363e5425b8a528137176c2d68e97013619e42ed8c2307b6070204dc5db01362ecc2eb81d518ca37da04dc5db1f2a37dc259809b096e19bc87e911b1ac63d62113c5db1766175c0ea822683832a6458486cb0382308a6bec0e70b5d31ce5578af318e61e6c256c79f095931ce5798aaf021213e41218ca1186e241c3ce88af13b511de639877a88eb104423b8475008935ee1ef8e6e9adf1fe41ed8443094642942554d6b8986343a0c6c3d5031935a63338ba49abb024c1c049db95e6466455746738f4619cc338809313b5))) (q (q (ReplayFast.packedGroup 6 0xb60678b170b022dd2008c4f902120edc5a088fd143632845ae843517924612006c3171219002605d81391636001e30b8b37139e108429f801105aa00bc54088bb067e20444188863111a000413582ab11de001c0168009001a07bc1fb83fd08b205ca004c011166e273c16a84210a7e2a040178831111a204443188bb067e0bec05f8173010e06ec5974007800e02040048605194d02de5f28bd0808f13e440b402d80222cdc4e782d50a7e00bc54081fb19bd0046602833f08420dd4016810b15022cdc4e7853f033a004433c87130c22301419f842106ea22ec59b89cf05960ff405b8f65033a378c09c80bb16362b8422a804701be210c4598a27077d011e10d8b37139e1c0c00880bb0cd20cfc45d8f6502722c6c22a8aab08ae3014210837505960ff405b8169037602e40678de307662a0409a83bb00a629f425886d71222088434c832d161a137c47786630cc203b454780cd0a9e011c02240b98022301419f842106ea2cdc0ce89cf1bc6042c05d8a8111760fac2d280b9032e0b2c7b283fd037617bc0b98861108a037c1db8ae115f62aac3348ba104e1065e33c819d0a7e00b43894011980a0cfc2108375166e06744e7853f0e06086c0168de3027202ec54088bb05f2169405c836301be0edc1dd8a0516362c145558a7d071e24444188b0d111a158c1fc90b705f63cb400881f3032e1d14649879b10662e2427e897919fa1aba2b1c81110c605a42f7817315f606bc14d85f91a2633643248045024e0b6a1b1cb370842273c29f8139150222ec19f8841108e2174408838f05963d9458483fd08b217bc0b942f9980a0cfc2108375166e06744e7853f005a02ec54088ef05f203445028b050e6a45c217cc33f180a10841ba80bb160a2cdc210819d139e14fc0168a8111760cfc1c78363102220c44318847111a23e417d86090ac5086e08580bb1625042e05d810b032f17ac773410b87d60d8459b80bb0272273c38187050842042c2d0853f090e2a0445d8c05067e270457d8b05215e0a6c3348b6f0d36082c6f18375033a20444188847111a23e41db82711555042e59b8a810176270409c8ae1032e221c42e861b1636183421089cf1176301419f8a2704360dd42d280d50ac623bc08583f8843700bc59b89cf0e0a108429f8487150222ec19f881110620aac4318871111a23bc10d82f9017e07bc4db4563966e186c4e788bb067e169406a88ef02e606ec2b1410b88ae116408589e68ac743ec85185630215183605d85eb121107ee59b860d139e14fc54088bb067e07ec5814b2f9fea43ea17cc421067e0fe485b82f91fe92c0e15588ee95d3196c5744a8f940a27045974a3f8cd243da437c6d71f851f662b38d610d3d12c636b833707960aa20fdc5ef1e3207bc85b4139815a02ec77341258b02391205dc65301762cdc4e78143117607ec38181251d3204e2155c2d510de12c2092c7f118a21d343f0844f03ae43ec15586fd12aa159c7ca81248ca7050c0598eda828702ec0598b37015a026c3ec81431b2a28fc3298b08947f02b404d84530da61d2c1f68c3f20820abc5c585311fe1050e05980ad01361f643698c0508420cfc0a18b308fb302ec05683eb011a050c3ec85ac828702ec0598b09180a2cdc0a18653a2522c5a0a1c5e114ce050c04d40bb8166301405d8653147e2a3a0a1c1431746082c3134a8f815a02342f08a6701361b6421084970cd23ebc34c867b04162abc1db8de2947f194c05680b301762db404d86d9180a1ee433390950bc2014c5338a3f155e0edc5d1820b000a1a6a51fc0ad0c56026a329c6050ca62a8c05980bb1db61ee473e85db0bc22b247aa8a5b0fe639ec53a895315ee26d6365866719ca081c415cb9919ad194e05987b91eb2194c05d467b89be09c2329c3cf0fe63c5c806846f0fe61ee473e85db040e28fc159c7e11a6e1d8c71f40bb980a108419f80b30406026c6e383b306e2033c05687b90b5e39f2059c0bb0166041c05d80b30daa07ec2108c051bc60ecc02f833f06ea00b433c8b37139e14fc30b86050eda16843e48a8111761c4c7b282cb08b211541fe8169016e05cc430884501be0eec1598547967e2a8a159cc2909be1b542fc8a61105629aa059cb370842273c29f87030c2e181405d876d03f62a0445d8c05067e02cc57a89b50ffa1c4c16a8f6506ea11540678aa50b6600dc5da40b3966e273c29f86170c0a02ec0fd8a81071e02cc4d8883110221ff444688470566082c10a862714e90ace2d088bb180a108419f8de306ea23e41db83bb15463efc53a40b3966e273c2108703017607ec602833f07d60a6c0598375019e16cc6fb803709ca12cc2a390e100ea01dc2df85fd055e15bc80c82c312a902ce59b89cf0e06108414d81fb071e14fc30b8605150222ec19f820b005e0854107867b10622044446886305f605a42fc861f0ca62a3c80580b302e6021c22c82b321f5194e22a8b7d21f602fc3294a8f8c4e29aa4c3c3b71abd02ee0fd8a811176301459b8421139e14fc05d867922520e3c1d289bd0c0a185c57c88311022093c44688631552385c22a83b721f62e8c5a886539fea158e04381728177158c59b84210f92273c38181fb180a0cfc1f586050176000436c8a370672261c2d984e109be19a4329869b1d6a3acc7f540bb966e1ee43e4861707d618144e7870303f6) (ReplayFast.packedGroup 6 0x1f402c807f00ae016c0a788570232196c0098a1d04861ff4512823718ae023c5b640138ffa1ee403d807d00b201fc02b805b029e215c5da8b3f218a0464512865b0142118c2378a4916da28b4405823709f2237c11c88fd1752051c07f8a310b8e187c00940a180f601f402c807f00ae016c0a78857167e046432d8a25069a0f6c135902f186208e411b83590c8a028211bca2d101613e440f88de84030d3c662902f03f2099c04e830d08e9053e13e8a45029e080452080a701520f6c60d8f0b0f6a28f41198917123236f46c2877d0e061c1451a8d0f098626ca119ca491e4618a45b68a2c840309f452280a700fe01f403d805b00ae02a402c8201147a08cc08c87050efa09f45228a1900b2016c03d807d00fe015c1198119042a053c33780a7014625244a3887f15021efc1428a2107660ed411c8a1d17ae2ebc7a54233846609f4522814f0cde1a6c0028a68840308cc1008e131469080611b8a19029e19bc135847906220804132827d148a053c23c8239051a21f45408c87144108de3a58a1904fa29140a7866f00fe01f403d805b00ae0164155811905aa08dc172884905190b9643e8a81144210c45a942d580b2016c03d807d00fe015c0a782ab023209f452283ed08f22e1c25e823906320a34510800910f908de02c805b00f601f403f8057029e0aac08c874b143209f4522866f046e08e4146887d1502288420b8b870df637d40bf84d8851b085405380a3050908de0a7847884672864337826b00fe01f403d805b00ae01644e9828d023208cc11b82e503fa07e417382d5156628f216ac27d148a053c33780a701521c1452086c117ae1ce43b087770036251c05d82eb14410aae38b8ae4851b09ac4e98a19029e0a34155821114790aae50c826b13a60a3413e8a45029e19bc05380a914823df46878f7103fa1c0c3608bd70e721d8400d8779128e2cdc05d87bd1442106c175428d8d2e19bc13582ab015a07bc5a48d5905190aae33786fb0dfe1d7c6b0428d8002288213ecd631481090622187c6829f053c52041d3888618c20a7cd63029e016402d807b00fa01fc02b827d023219bc0538a4514821b3c51e8a250e0a33044a3894f1236181451887a503a628641da80bb143a0d5451041d3976e3ce4791414f94821b3c51e805900b601ec03e807f00ae09f408c826b029e090443f8949051a055e6b18a44829f29043678a3d00b2016c03d807d00fe015c13e8119014e028c054814f04720a2443f89491ac625fc522414f948228943678a3d0cde028c054814f110621fc1f889490a3a13b4155414f9482289402c805b00f601f403f805704fa04645ec820b029e28740ab8b5b0d9e28f45db81d317ea36f448c8949051a29143e287eb0f4e3c8c00682cb13dd0a3605380a912fd074e1a78a21144a19bc05180a91366147433e84ed0d8e0d9c00687391c19055e51286cf147a2d6c1bc81571366130c26885b31451055e20d88e1166e110c7198a44829f028c05280a9069a331481783c91752074c1c180ff051a13b428e88e910b6053c50881571c0e2eea165c66f0a121b1c2e9903f0bad0aae5908390851b19bc81b427d8d96290211acca31bb1086e426832283f72bf40a38af083df003458d41bb8b66130c6ea419d85362aea0cbc6691999046e1a68fc481bf2edc04b409b830e17f2006c09b001a060c2c9800d0136037c58486d908fe19a452340df9ac6266458b8b1d0e0a2c4432d80df15e6164c00685ad098619fc49483f11b062b5206fcb110b26266458b800d013628dc75d86d9163a2c2456a87050cb6037c2d6811b140e1ce430540df8136164c75d8f58801b026c00686d30b26176c33780df1532258445040df81be0c6c006809b07ca1b4c6558b1d0b26266458b8ad50bc2014c53385a118b2176c1b08197161234b43828cc10472096c4a48aaf1a02042419e83b70735065e06f800d0b2619bc04d83e50da632ac2ed827d1a1e1a6c26f828d1e91037e0068593133219bc04d83e50da632ac58e85e100a6299c2d08c590bb6320415482a7155e082c11c810901be2a6419e83b70736229c602800906e62b0c7ac80cf0b662e3440d40df801a164c2ed809b04562282006c5930bc2014c04d83e5001a1ff419b8beb0f2e0c54486400d8b26168462c8ad5162217840298a67013609ac4e48a49162e16046b18b1d01be2abc0068a99101a2c243828f59032e187c21a88ff1206185430b89231b0a0b346274197a02617d45db8529012d037e2c98d6301360f9406f8a99069a025c0858f590d223aa42948eaf0126418c7298d1a82171b645e640df8b26358c58e8b1115aa2c5c2c085a118b213e404d80df16121b6423f86690d32130c28a8da711c2002456140df8b26358c58e8b1115aa2c5c2d08c5909f2026c13589c9141a29243828f590d222b0c05d89cf11c225ac66d8dcf0aa6313a05ccd891a3e02061bd8d68805b0f943fe83370db62fac6fe82a903f208d2006cb1114ce2abc4e48a490b42316456a80111132237c0068aaf041613e453383b7067a0d8404d8627162e00b42c08d630a2a2c742618371083610845618f590b663f342fe802f86fe14c418c400d955e00bc2d08c59001a2b52017c08d1df100362db8b1114ce0edc04d83e5067a272452484f90bca004444c88df06e60dbc20d802d0ffa0cdc3cb800d0945)) (q (ReplayFast.packedGroup 6 0x163401e803f01b20534428807f91fa15e2014c07b13fa0284613809113aa01ec4fe89e900fe27e44ec80a30bb627b401489dd06a618044fa40a3814227a403f89f90122275462b89dd0776222c43e8923014627841e78c2b13da03641c540a380fe02444ea83bb111621ec5a08041007e286a048c07b13fa028403f89f9008200f401f80910bbe345c4f089dd067a02944ec83b5014502963698d708147085460f40a18ff2028c4f48a0900fe27e4382876d00f627f47948dbd1292184466189ed0e723e54337815280ff01fc1e7807f076601ec4fe86cb0cce010401e80a114121fdc2d38a0113b2161c0528bf9171e082c79488db050d029605380a184ea01fc1ed807b13fa1b2c333816d141201fc1d989dd0a42229c05d80e10f4a0c2c18c835b014208d203fc07b13fa1b2c020803f00be01fc4fa80ad061628344f280a513ba3c2c500811513c2326420e88aa822b01ec4fe86cb00be01fc4fa81058616199c54240a580f627f4365805f00fe27d418589e5022a27544f6866701b20cfc0528a8513c10296020803d007e0edc452407f80f627f4365805f0c0227b203dc07f13e2281405286a10082010c03d86590cb627e424b81310d5a1ce41198a0d0e76280436a88810f221ec414a85f7020908ce3f087df19da190a082cbf90d321a6c86b89d30df901ee50280a500fe27c4704892f126e248c40e8131020a08cc4ec807b11160eec3db89d484670414704813113f224dc457893507e2281411b823313d108de1d983d30a4108ce03f89f1140a029401e804304650416704813113f224d41f8807f13e22814052803d0086277408283df13d208ce6158f2713d9041650289dd1c1204c44fc892f124624dc052807f13e21a844ec823313c20f240828c2b041627b45ce89e88467029403f89f1140a345c4ea88af103a010401e803f07720e6c1438345041608da098c937115e207403f89f1140a02943508041007a00fc09889dd178a27641198287041604144f0839b068a08de72080e0820b345c1e48c2b020908ce052807f13e2281468b89d5178a27641d983b90f621ecc4f086d5045904c649b88af126a216450280a5026227b411989e10a420ecc1da8e3713b108ce50280a500fe27c401e803f11521e644ea89d901b242ca098c8af140a029403f89f118560ecc1e7852081cb1d3451d84710fc102ce216834f019210ec32140a987ae1b5c115833705523ac42208b910cd641bc0728052814b2814052807f13e21a8402080430ffa280439d86ad16e625ec3e6861f0c4a27d42de808c814f1fe450440a58fe62832051c7fd140102862ed820280ff01fc4fa80a10c0a2822050ca0501421fdc500807f13ea16542db803f00861fac5068eed0652257a050c07f13ea1654020803f00863d5c4fc865b186d01fe50286a1011a02b4506807f0c5202844838623115e25e46a18a01186627544c4844f014603a44f040a3815a2834020803f008620d464c89dd02620382050c0ad141a18a401f80430b8d01fe020803f008601fc4fc8c75126a23b405089f5015a283431485c6814327a4021804100fe34cc4fc407f940a010402186d514023ca446f8b9f11fa1aac3cd857880fb16dc3f4407b80f61a8436f407b93f2196c36d89e913b2222c1dd8215173a1ff47ea405b85820ae40c081770a4e01e202ccaf90fee2bea02bc0e100ae25e44bb8d010176223a02bcb351a461f32016c9630f2a1bea015c013005600f45a740139482028c0508a31011a3e3c0168a2d00f601f402c807f00ae016c42b8013142a08dc791891317ca332439c873b0f2e28f2050c02d145a01ec03e805900fe015c02d80a310ae289455c8284805b29040098a1507ca00b45248f8f0fe630ac050402d84fa29140098a1514820f940528a3d0db61ff43db8e7b00a600b2052c7c9148201ec03e805900fe015c02d80a310ae004c50a80a7033e1cec51a8e6f144a08cc4698e5481470b940098a1505d628b40518a190152113c8128a1d08aa19bc6bf8a20814729040098a150146287468282eb145a0b941738a450f9208cc0548915089e02cc4b38a2081470bac51682e7148a0b943e48013142a290405180a507ca0be4684899f142208cc08483b71996245a17cc2eb145a0b9c52282e5148228a417c8a310616288405d897711e50be6173860914890bae1738a450026285452086d307ca017c26242e78026285452086d305ce32aa054c0a5015208dc403898885cf004c50a83e514810b965248a41002630b450a42d58b66138426f8449143d0a360bd8078850b188479142378c4218a47c7415780a6320207ec75501f9053e6a780ec8027004c520414786aa3d4208cc34d0886426a050c6011451004e0ab80a1145a004c51e807b00fa016403f805700b6053c42b8a251ed60462050c0a11b7a004c51e807b00fa016403f805700b6053c42b80a30152051c524873b072225145f28a250f9a181428e861f146213b45d9808c828f1f2408cc6051f1d02860098a3d00f601f402c807f00ae016c0a78857014e02a44a4877b0e76023c5244013829e004c4d98a3909863e54514808d0c1228c2009c07b00fa016403f805700b6004c50c88e111d2002440e8a21014228741e78b3f08c63d2c08c82390519028603d807d00b201fc02b805b029e215c05380a3076a2f82009c5f700f6) (ReplayFast.packedGroup 6 0x344d381610f56176c57383390cce019c2bc8eb1123e35fc22080f501c2097c5518e951a9604be22a84ed0909019e01d87fd0fe605842ed833915ce3bb4546806702c604bc070416380761fcc00687f915fa194c4bb87cd11e61ce44ac8aa2825f00ec3fe87f302c2176c19c80670f56269c0298df3151a199c3238ae714b600344cb88e7139a2a8c19d812f09be0edc34c8c5f09b21b04276850720420114227817703c60762033c03b0fe6019c006416180761fcc00682030f6a0f6c033ca2b034100ee73d8a7500ce2b243448af70e2619a40b0808f15ce13e41598aa30a8e090c546803b1fce1be42b386488077187c02a87390ec600ec71f8b8302c6386a159c08f191a11bc1594713840e019a344c9b500cd151e7ab8ac900ce39ec53a8af7011e2b9c4a9827194b608b62a48e7c80cf08b457c86d50f620f9c52d8bc1151a151c3aa8af71cf629d4564806712a62fe4573422d8eaa2bdc0068e7b14ea26c456480671e06296c11683db18562b9c77684f91d720c1446f422d80ce3c0c3b68755001a39ec39a8afd045a2a8c5dd8b6d067108b673d876d151a29d452d83bb0eaa2bdc12183391592342c033c0670eb62bda033cac915f6003473d8a750d421ddc52d87131832315c2fb8af900ce08b455183b91b1e0384104c34508aa0822033c3db00ce296c3508a751c362b9c2408aa3069a21b43448f1f19f209c23bbc00d07ce20543d88e1b15ce1b547768d7315f11c4e57d8e7b04ee1c4c73e475b95f61d5673d86cb183209cc0708e7b001a1b2c60c8bb5201a0ecc1f38a5b15462a34333875517f22b9c7768e950e6208e441a8a1b09da34047a38979181d1d5673d86cb176a27cc2c389cc8e6b0684389c85515f51b0671083188d5b0d3c74546ab813a026432445518ace15ac2a8424b829a2f1c12546a38cce3a0434d466387722d9214cc3e51e2d05063fb83c902321fe46b78299028119860fc80a08c671fe478146319d7e3cc47a746199d3a237c5f2860509350d5e67e8d8518d20b4430c8e5481430d5c0504627812621b467c461b9d36274230cc2f106911836334800515fd0f1e1a683c68c17024c2d746098cde17ce3af87008be3027404c8c9a8bdf453459e45c18f062bb2106c09d0f4a08345eb413f89da04fa2dec10919e201c22d3c879163d169626f8aba827b192409e80448b27187c31285f515f515ee28482788af32f9c0298e7b0aa6362440645638cd21be20f8c25503e1154e1158fa507be35dc2d582f48a8b025c1eb84e111b114fe07a8b77233601e229ec0f1035914d639c8f108a4302741e58baf107d13f630c81850bf20c640eb81d5055e06142098bab0a52355c2bd807889e72bbc6bc8621015a2bea268c5f10622181c05d44cb94fa468455542b7856e01e2263caf70cb62b245d884f914b63b7459689030e722dcc3cb8cad14e9131654585951519117e5748aea820f041c22f42f785ee038225ac6d912e912c609880a4890711d453f448189f2090c08483b9194230dc483879d133511d65788ad314ca254c54b4111842a248c602811106e602ec068823288e32bac57b8a5f0212007a009c4cd0c66120c57c401180260042230c013151d11660098f00859b004c166445780262dc2014c01300523532224c0130eb510ee01480131a81107601480130a690ff6014801317090e560098029099502f600980bc8723004c5b0438b80262efa1bfc029002613ca1bcc013005231f21b1c02919650d260098e66865b004c49d42bd802600a415e4329802600a41a4416b8052004c0b5431580521cd2188c0291e310c1600980291a550be6009880285d7004c42542e78052004c23042e58052004c43b42d780523db2158c0290d450aa600980290a790a5601480131f390a1600980291e5909f601480130f1d09d601489aa846f00a445e423580522012119c02910110736014880082db00a40098b2a829b00a400988388263004c0148dec825b00a400982b0822b00a4009882e811700a4009808a81b3004c41840658026019205dc0131059029e0098b4c814b004c64940a392f233f431184351aea2972050c3ad072a0ea2048c5950c662fda042c1d11675020e5d4902f090204b203fd147157d01f658d8abf161a2c14555865b16f901ee55f8b13161a2c1453e8b1b15561cec12184551bad010e0218bdd1885010e38085670c9a151404c802504c9008601085d680830c1416b403f88863bfc58f8ddc805300a4502403d879617ca014c9e9005227c40208a0d007a00fc0218629098d010601e802913e200fc02180ad13ea165431084b50b8100f601489f100f627f401f804314021fdc504803d141a02b449689f50b2a18842e088ff07b607344ee80bb13c900f6009802913e200f403d89fd14021fdc50486cf010a020c01f8981008618a42e388ff0c462cdc4bc8615186633244ea804113f23c2c30b89dd071e20a2020c7f7141200a44f8807b13fa010402186671e16277405d883501c2369c4f0403d805227c401e804313da01fc4fc84d100fa2394481407f80fe27541f3807b13fa1b2c4f68cab0c22282203fc02900f627f409a8091076632144fc89ed09a200a44f8858d007a010c03f4091805227c44f6858d007a010c04889f909a201fe28d807f11bd024609a89ed005227c403d89fd012227741ed8c848123))))) (q (q (q (ReplayFast.packedGroup 6 0x434c1c385b30b5e2edc1eb849d096e179c0d6807b016239a20a0c241003904ee1ec8332805f30f41a78e8d0e3e2cf43928ee101ea025c2468ea313be390a00ecd631b62082400e8433005e2c4c5688b0d15f61cec31287cd12f636147e08c3c805f3bfc0bf802f18010076104801d1d1a3edc6b18db102760502036c06d0f8d050602987b913822c4c5688b0d15f618942c0873b0f9a181c301897b1b0a330c168877b0e06036418d87c71272111424a87150cf21b7481390ae8277082400e80531ac636c409d8b1f1dfe1f1c0c8870313822c4c5688a95161a2c1455f873b0cb6330c4a489451b9e33f45f290f1172e2af43e784cf050904ee7468fb71ac604ec0a090af00db111424c8495204d00767db8d631b6201b458d81631ac6087c12f8ad11ac62bbc582801d028204ec57d425f9ac62c3210fcd63161a358c5688d631b5e2bba104cfb71ac62c6a100cd551496143a0b1c5dd0bde058c3e385ad0b5e21e426d8543225e039a0d0c5051c5d058e33a86771af903be22180ef0f8d0506334871f0d3213842d3413987a244d41d6411184d241543a886fa816f19dc2b9403b95f60046014801115fa1fac74640118f7239f401482070fe602dc57c801114ea00ec57a8f0314b602cc54683bb1cc2038462e875d15ee0acc1738aa28167081c3f98c1b21da02cc36f8ce508e6154447540b387b61fcc60a80c90166021462e40b7816e2a343fb8afd00521fc43b6811114b605045738f931a8e1d3407087e10272113c7a24141811e00a2088c0290a9216e205bc7f7005209c40148c1b15923c2c57b801114ea04d405b8ae714ee2e0c2408aa2816f00a43f880e480b31d0c630402980220444070827302822b640148bb114b500a6006803b15ea02dc02c8afd15f23c2c57b801114ea196c08880e102822b644d8864515922b9c776804f09f2002c182802911be3f2c7c38617196a0a1405e8e3c822302dc57c814115b200440888a8d1e1619142168ae702c62a8c23182008223050456c80b715f22b240088a750ffa3c0c52d804f00762bd402c8afd136208541dd81111b9e21fc44e828705160ddc11c84491a3a268457b4111801a050456c80b715f21ff47818a5b002229d41dd803b15ea0854564804f00b22bf44d8896b12f20e3c30b8615014e224c49f832510fa220c491885907e22634088868309863e545738eed131233247ff83011ffa0aa43a4411187761e7432f8110816f003400880b70342004453a803b15ea02dc5468215001a358c57e819f15ee1c140a08ad913622b242c0866f1b4e356455183b51ed2109c1048a5b07fa013c1f8891b1d3a130c7ca8ae71dda25cc7ff874305c90826006803b15ea2bf40cf8af70cde2b24382801102822b642f089a702a62b9c28482cb1766060e35c804282a71db44b9873902a616b205bc00d00762bd46b18afd033e2bdc0a08ad900220f6c3398d7f15921604008800d00762bd46b18afd0e0a050456c8a75136203840c18ae71dda25cc033874103c62ec452d843b05ca0bac48980b70261078e61d8e230d49060e2c0803b15ea1c140088a751362176c5d88a5b009e060c59b87e70c2e185405380670b5a130c28f88df1b7a2f944a48bd11986077e3a0816c8307013c2c088e1122a251c28e8cc318763cfc2768559188a0b920a0c7e303a605020a5c73d124d050600687e300221cd209fc3c9028232aa097cbe511fa1f4c72c841e8023358c73e801114b61ac436d8af91a122bdc564803b15ea04bc0068daf033e2b9c75d8afc825f004452d87f31299020e0288825029900460418ac9025e2bdc00883df1bfa30ac57c8ae70306003409f814b0e7234944428afd0fbe187c01d8af50cb626c4237846915460de4070414b95f200ec4ae8af4802300ec57a812f15ee196c0418ac900220f4c7df8c2b15f22b9c0c1800d08de349464f813f80762bd438187050f822bf2008c03b151a2bd4564812f15ee196c09a826b13622a8c26b8af90b023a9457380111242251444c885111be391c6c184c303ee0edc19e814b06e6077c33e82cc825f309c041c135027e2a341ef8053025e020c3698d44810704bc09f8a8d159204d4029803b15ea2bdc32d81e315ce13e404190c7041616cc2618683124224a45cf88fd07e231d428a82390ca2354c5d440838ffa04fc546813500a604bc0f1834d06723aa404982530105078e01d8af507be2b2457b8ebb17d23e546fb89d115fa2be426180f50b021c140cf8b97043e0034494864307e23b2a097c135025e078c7528ae683c704fc546812f15461fcc0b1c5b700762bd40068eed098e0ce2097caa3026a04fc54683df15921b4c02f8ae71d2a078c01d8af51e162be43698705185a00344b987390cde35fc35f812f01c104fe3fe803b026a0d841048af716b22a8c369816315ce2bd457c83e50fe61fe4564800d1dda2bf402987051a5a25cc11c8739027e20d2104c16315ce1ff457c8209030700ec57a8daf1591058e75d85db15fa060c57b816300762bd40cf82098fe600320f1c7f915f9058e3fe8af882c336b43e740b987b61b6441e80530171019e79f8d3b109d00ee01d87f91cfa00ec3f9800d00ce1b643d3898f01c205840008a8c82c300ec3fe87f300ce1b2c3d38bb114b61bb400686d915f203840b08d931545058653a83b90411019e01d87fd0fe6) (q (ReplayFast.packedGroup 6 0x10c2f090c5010202cc0838bb1214d041e58785e1218a2c541ea8081160e02cc58e81471e4208e45788cff0d222bf2021ca7f0bc2020458380b3163a2ab40218b0f04863c0c3fe8b1518d224bc5d88cd5152d041613a865680872ab45d88a97067a29fc1da8081160e17ec2f08f25176202cc58e8aad04e62b044d386cf15a6214c54b833d14fe0ed458a85e1026a229c4708915128e25dc79f81050ba203ec7ae87cd0e7243f410685090086174a082caf12126066432b83990b5a09d42618cd08103041c0598081161e04140df8b3f09ae1ff45e08aad14fe1ec41f3847481030a1c53f8141155a199c36580b3010200a40838af105162f045368c33152e1cc465c8a65047216f2145c10715e22b4c1438a7f02822ab436580b3010200a458e8e7d134e299403881091206007c5fa873909ee417a143c141155a199c36580b3010200a458e810715e239f44d3857914ca2a5c03883b70212241c00f88af0e72322450d41418cce1b2c05980810052041c5788b1d079e05047148c6704b6080e39c8b6b075d050636587b50282178473e41418d961ed433381070bca19ec33386cb1a1e16cc62f80f506b902060828203161e199c0408da71509020604080b304062c3c3338105134e2994029810721262bc458e8aad021205042bc83e51be62a5c4c38ac1045b1e9427e8319171a2cca0a0caad04062c3c0408105134e29940838af101662c7453f83b9045a0f6c0a08eb101c2059c6a583451e5d08b60598667020a041c3988f712152137c6ac4203810204144d38107016606fc59f84d7178208b20dfc5c91629041608380b30daa1b2c6ad8b1481030234365830b01662b8c58e810715e206fc54b8bcf020a059c71584ed0102352a082c08d0d9604120dfcad3020e02345368853162a02cc849830b01c2199c36590e315c62c7400082030bca04d454280e115a6041c57880b3163a264433386cb138a2ab40b388f31c5604bc4bc897b09da244c311860f0c261b147a386570c7608e439c827508b20c741568302820f06fc36a8287020e199c7858b3f1b8a161c2ed8b8f09c607f46744107837e1b5408385df11ed041e569828714fe2c3c0df86d514ca2cfc3fe8bc1155a2fe454b824315c60cf4083428789ae06fe0df86f3050e2ac40598b1d05160c2c0b380e10d9620f4029906d15c6309c05c83e50ed237cc161829712f21f3c0028534852f29945568a97076e2274680878709d23baa145c1bf1cf90a1e0df8e7d061602cc1a990a8840300a43538618837f2b4c2ed8203037e017c4d383cf07b619a43d282011d820c62100caad00be0ecc0598a7f0bb62c7407082f7135e24c4276905f11be2f945a08630837f176c0df866b0cda34448a0868a837f1b2c05985db092e3e5426f84e1006e08040df42718bb6263a133c30d188508263f982078566081a0fcc1f904cd02ce0478af1015a00442ca84f101661fc41048271053210dc5838287161e37e47de865b0f62272c4838d9b07d222bc39c8d2721f10a1e6168271841202cc3f882711ace3034496919509161582138cc1b011e02cc3f88b0f0f6203a41f3822d89062ab2104cad3011e2bc405680110b2a13c405986db0daa1b3c53f8b07161e196c7de88b91b36090c39c8ee3155904ae09591a70e5102ce04787f3045a082458380b30cb62b4c056801109e22bc47de85951b3a1ce46928c5d08de03841978aac816702cc587426992e21292059c241045a08245328ad3015a004405989030fe6023c5788d3f1a7102ce6168a7f009e2c1c4298c2117ea14742768367047202cc12fca7f152e17ec1dd8286848302b473e422d815a08b2106d04d21f908265698a65053229fc58a80ad002208245878e85011e2bc2104c0ad002239d414c8a7f15a6214c10486cb0cce02b4008820d15e21cc47b884c30a92299474e88df11fa01c44348aac841b1b2c3f98bf884131b2c60d415f86a23fe20a0c34f085a35fc5bb910682671b2c0c48e410d1a35fa013c61f040e3bb40068027026600142d8866902820b644c287a501c214a45db851904e5009e30f82071dda023418580e1004e3c2c28940278c3e081c776830b011a19bc104815f004e1b2c2c2415f8c3e081c0068eed061603841048c070b8202348489013225225945e98a531a46187c1038eed011a003418580e10842057a104c61f040e3bb48098bb711ce0822099d09102661f24776861f048219bc3d2820d20262eda106d0910266090410685c10e0a03846038421139e25945e980db1a122d64691815f88aa057a106c66f1e16135c36783ed01d230d4106850c848303843e48eed0c3e423c0c4819f21162f0428941338f923bb430f8fd105720904847819f21161ff409942418cde356429885f308fa3a2210fc3db0ce635fa104c0ad001a42442e0819f211e187c275418f8aba1bf20afc7c91dda187c7d98da307f105763148621001a02b400841418d26239a099c4fd1fa2255c505871d057245b434986fd13b6157417040b1871a31d200ecdb11ac63a347db801d088600bc0a0871f167a1c9439380f520ba02c401f83dd07b241ac0f3853d01be04cc2d9815f09720a5c32783ef039e16fc0c740b181ea1b7402982090b66057427284b70972009411885af07ae025c2f380b1093e0a9c2c58268816306b46f480b113f643cc2ec420981ea) (ReplayFast.packedGroup 6 0x1c604785e480871094142402b8cb63042014c181082500560fd8015016600a4021802b0611010e185808d14a6096c3698e5b0cde114c80986bd03aa20ac3c6402b80520d3400a8b5b011900a6040801515c63c3c56980b3160e2c745568029008629fc03885df15e2438c0fd808d0616038406e8f0b00562c5206ec01503f60c2c0708043016609ca038c081160e2b4c00a8ae3155a010c53f8a6517022a5c01485e5038207ea021c0151cfa005402180290bca041c02988c908a6011460980150cde1e940598b1d0616059c07086d3155a2b8c1f29013176e0a5c4bc8b350e72354412a8f968087005437980290166177c849801521c62bc409a8aad01022b8c7878ad3160e2c744e286d309ae2c54300866f15fa0c2c070816702fa2df4097810d124223c448983150b52183c0cc884108ae0372014c043005201c46cc8a7e80e30054038830b03f7005473e407180e209ac059819b94260382038c26b00522ab400a8a9700e22bf40cd835321c5066e00a830b01c202cc7858b1504d62c740408ae31e1e2b4c583835315e200ae4c88af1162a2c74429909311e6019c4bc897d1b9e36f4311891b0426183c28f863b033200aa038c0150bd639f2014c02900e229fa083c0150de500a600a8ae301660234014858f01022c1c587865b00862c745568f0f04d6090c0838a9703360ed464e410781020f841f987b50ffa1b7a021caad00862992074c743047e056a021c04300e30f9400a899f0de5010e5698081160e010c00a8ae31e1e02cc58e8a7f009e2e0454b86f310a6147c46f8be51cfa0c2c1a980e111e62bc2021c01515c60204583876f1b8229fc5c08a96802b2b4c0748015008601c475240e980862ab40408b0700e22c3c32d801514ca2bc40748a7f095a1202021c043020e2bc42ed90c4820f02045838071161e196c0598043002a299458e89c50b6e18a45698fbd00161ff426b83cf14fe10f4027830510a2237c65a80bd12f226242278f0901fe171c4818b7318ea08e41c8902f152d01c6074807114fd03a626b804280e3010c367807101d22ab2038c0430d9e2f0454b8081160e085419e801514ca0ee402186cf0ffa2fe45698af1009e04244714043808601c408381f58da628da083c0710086041c1e7805f03ea142481c86bb01da0ea20fac081002a010c0388107073a176c5dd8a6515a6214c58385d30bae07540fa8767024e07ec0228263059507ee3388a7f009e2dec76382390986313412f41f5874e07a63af8bae820f02040388043002a176c08383db00be06fe12b812b8ba6175c0ea812a820f2ab454b833d010202cc58e90d5160e17ec53f801514ca0ee403885db0086041c07f85d70a12340a083ca7f00e200545328ad3009e3e446da407181662c745788043162a005453285a101022c1c849810714fe1b4c61383e515a6014c0f88141155a04240be81bf152e34b419e83b7047220d44c5839b09ea248c4568d0111da246c4bc80710b8606646d083010f36391c30e890502d906fe2168d491afd05f655686d301662c74070816711e612144bc84ed1a0232643378fdc82830f943698d4505bd041e13580b321262bc4021801514ca020458e81070e7219bc0a0817d155a0ee4084818d158213f46ac853112161c0415f8b32831b2f0c7a7417d9b4e0e7406d4141808602cc58e8af12126041c3378b150e821d0c39c826b002a29940408b07138a00a43238141155a0f3c5698853028e07ec03784ed01fe333c61c80db0fba22d4049852d0a4615c20a3c9030c46361448b841d0e1221aa0a0caf1016600a42ca866f04d600545329093163a020458389c507120ee4084807102fa027c47f845d180a05b43d28d7f06762a5c2fd88ef06e603441584107802a29940838aad02120ee458a8081160e09ac0598b1d008616844e2814112f225ec6e78d010c46361439085c70b862e4c5608a0f0f361e7c2cc8597047e08ec01a8235039a087c0b688cd0bf613d426a8682828302cc3e68b1c820f2c5400a8a6501662c7402189c515a6214c05b87cd10a629944bc8dbd1d3a417c26184ed13ae294a05bc0291b2e165423b899112fa0c8418f891b0839010e0598b1d010225d405b8a7f0166010c00a8a6503ea214c10040b784d602cc021802901022c1c58a8b0f0dee2c744e28ad310a6126c4bc897b0c0e180c1ab4043961e005404080b3037e176c0218933006f28dc8058f95181200dc30d84db11f63f5c2e681e90a421bc2021c0b3161e06fc75280158bc2010c13586b11a122b4c36d8107155a00547e98a9702823aa43d28759016d050619e8081160e2c3c32d80b30dee2c544e28029093625e44bd8dcf19fa21946c290f10e7e231c18881411ca900560838aad01022c1c0218d09161e196c05986b10db61bdc58a8ad304d6271419d8853002a00a424d897912f633f44328d850e7e231c1888e5505a2050644a8322802b010c35886db15a63424040885301662c3c0df87a3020e2ab4583865b0dee2c542f08b1d002a05045d384ed0de2278c89e87031c1a330c56089490d82373c5034141961e196c58a892f16e633f4491897b1292281c59a8cc315821c0c3d68d58820f010c68480b30d621b6c37b8b15161e17840408b07163a06fc7c18b250c3e13b473c87cc8087010c1ea818d01662c740838bb101b60d5435a8146820f))) (q (q (ReplayFast.packedGroup 6 0xa3475480c308310a3606380130f460d3c18c8701097216b42f08cfb1f9a33d2063c5b306d62552009c28d0816255c3d2866f0cb23aa40c388e7018e030c2068401051200440c18469220e004c4aa85b28027358c006803b089e1ce40cd874f172a004c266872f0faa16545ab429780760a4e6b182918c0a0052146cd63002a0a1c689818285131a44144428b9a122d6205ec67701790a26143885500290a1e302803a84e321541858e7c84c716b412285b284bf038455f425797260292125c34d075a32ec78f423f8b660b5427086971dbd08ce33b87ec845b14ec26a421f8cd61aca109c343046507560ea816c841b10cc58f42058a121b1c63d8293052108067b7864283f71fbc6b241f78cde096c29b8baf1ff61e340768129206a4132064c4330fde11a406487e112b62cea0eac615014d071e55a86f8801f15fc00740e58fea03920dcc56f18da19320dbc3cd06aa047a0cdc31703ae15bc022405b857e0ae402d80450a4a14b4146418388ca06e20a9c70f014d05261e1834d175e12844a881c7116904be86486611672182a095ce2d080d045e6e6814c81f734a41a3839681f334a412640bd86b63dda05bc3d701f101c627e829b0632061c20c8d13057e011202bc74d1b65011e32d8c7505fe092a008c011008e2aba008c153153a02dc0cd8011154e2a9402b8a6b01f629444ce8071009e196c27c815d165a0c1400587471242214446f8fcb196a404405e84c312f20be44c48131036e06f40fb8148816f0044553805714d603ec528899d008e2abc54e80b7154213e408b8a831a463dac85c830511be3bcc8084117822e17dc55441178022011c54e80b715422abc7b58aa6816f00440cd80fb1d49011e0238aad015a060a023c19b00222a9c07d805714d629443fb8aa9153a011c0568aa31d0a01c67528aa0808f1fdc5548011154e2abc39d805714d6066c07d8a51153a013c2c080711d4a1e6c0238aa080e303ec54e87f715522abc0cd8011154e3a945508d231ae50046095807100ae29ac07d8a51153a013c05b87f90fe61ff45568aa90c22160454f85db022e2a0c00889c70a3d0046470865301c2181427e8010816f01c405b87f70d9e2ab45fc848e816f01c402b80b7154a1b2c333858717f230645c784e303fa239a05bc071016e045c54f861103a62ab205bc12b00ae29ac07d8a8319722aa40a98e6101c213f40c1407180e204ac23989f680e3054c55780711a462a8409580b7154a1c1454e81af00ae29ac07d8a51133a25cc30287410e86004421d813109fa0bac54d40b78c222a7c0388aaf154204ac04c805714d603ec528899d0d96199c54e858103aa0f6c48f8eb11b7e352c132834f025e362c3068739016d075602b8611153e199c365812b013209cc39880e11ee2099423384e11f163922038c071155104ae095819b953e18440a9412b80e22a74095815300ae29ac07d8cb915062aa40cd8aa51cc20384528804f133a16041fe83f11d3a147426184ed0c0a19bc5dc8010833701c454e812b02a62a0c554805714d603ec528804f0d96199c2c0819b0bb6161c4d7893109da147447080091ab203820cdc07115522a74095858101f6294433386cb02a6015c5358cb91506013c4ce8d230e6208e47b884c309be147c64d88e111d22fd42a78b37103a24642438289063e0b92095c15300e22aa408b8aa11a46160407d8a5107b6015c535804f133a04ac36586671d62306c6cf8aaf09da147446f8bf51b7a2f947ef891912920c0461d82e482570f6c02b80fb0ce618140088d7f0f4a36045db853101d7203c075411787b6015c07d85db184a04ac3398d0c80e3015c3fb8aad0c222a7c367847904ce0fb43378dc50bb604bc5c3405783aa01c408b819b154201c43698057154a1c1454e8c2d155e18144b980110e723e8410086be80af184454f80710aa62a0c07d819b0da6014c0fd8aaf07ca37cc33387b90c0a0044102822d00ad081633387391e8e08060978c3f0b7d07ee616807083ab135c554419b80e21b4c51b8a9f0c22045e64a8aac80e32a9c26b807115522a8454e811702a7358c55641178c0a3dac00880ad155d01c61f280710bb6045c02f4071953e03ec3088aad07ca2ffc6558071153a1b6c55486d9154a2a9c55781fb1b5e3aec55041178db61b641f28dc717fe081207dc1170bc2075410087a917fe15243fe80fb0db2267c10240fb841a2a0c08b8549033607543fe8aa904021ea408b85e117fe2ab410986cb154a1c1454e8549155e3e8407d81531541060e3028aa281f715242f090fd01f6142416581830ba5084e08b820d150607543fe8aa90a922abc10087a90bc22ffc553820500022a740708f6b04e22a82106cbb1022d08064d3811683ab3c0c08bca9f0c222ab43fb8aa907ce080455281170f66177c54e8d2315420e845538a2f153e18445568601002207544428a82822f2a7c308811684032a7c3088aad07263bba0fdca9f011a3bba0eac0ad06162abc0008a9a81d714c433790130b661a3c25b80eb008903e61158ba518d6380434e854b176e42ac26f84b901f2014c68f85fd01de0dec4848b1883831d94321419d867a2de20c0c08b112d05f61f1892482cf12843c584a4825f302c631408181020042083cda520c90206046866701010376046835301670234337837b0339020618580051445) (ReplayFast.packedGroup 6 0x2bc3e1407381120014039808d8fee3c2c3794073800a01cc27781ee80e7031c71a8001056a2b7c52b89a9000a004c070808d00e625e44bb897b12fa36f459b8d8512360bac047802715ae179432b8fa503ba29c40278fff1e7e04c2047c0dd000901ce046800501ba00141ed801301c2009c2f28ebf0fa23e946118261002100160028143011e32540394005811e003400281430026038400a8611151200244bb80db004e38d421c8ebf002219bc5fe40db802a00140a180db0abe1b8206dc005002a18440a0808f800a02b473e814303f603ac0478c2d0fe619bc3ae8ce51fce041c5bd813c811f1fcc69f8142803709b40f64005811e00140a180db1a121b4c616828b192a003400880150cde006a0a2c2690951036e0098d63002a036c0ae40eb840207ea047c08f0286004c07081f504e500160a1801301c21b2c00287f301d628dc13940eb82861b2c33389a7000a1fe400a87f3001a006c008818b050d006e01381430026038475f897912ee340431180091516293c2258edc800b050c36589a717f240341d98bb50022004c60b8e7b0cce1cc411c8005003603ac0a186cb17f240341d98bb50022004c73d86670e6208e4002803b01c201a40f7903d052103ae00980eb01c1006e5458c07098a293c64b8ce2800b050c3658bb51cf62fe433387311ee2137c002801a82870a5c0a184d7015a01ca0a1c297028a05cc6778145052e004c056800d011a05cc0c48c1302ee358c00a80e10e5e01cc0a18977009a00dc09182da828b0a5c0568d63002a00340008027028a2a2c5488f6b152505160568d63002a003404680010026038419f8143084224544a38977144e0c043e88bd1009a062c266824f033216047b5898313722c04098870510ce185432b82bd059a07844b58f69113a05141ba418b802616c400282d914c105ce14b80ad001a0234009817282ef0a5c056800d1ac6005404680130c3e009c0c48173934e017c51b83cf05ed050600990de81d703ac453400180022b14044c611018d00060448ac7011e022456385db001a000432282f3028225d40b2c5db07b6017c3768f788267187c3128133007505060448ac7001a0004085c3db00be176c1b686d302ca0e740df400181122b1c543810b0ff21ff40a0805f0026038400084390969050600980e1150e042c3fc8015001225dc4538089158e0ecc3188f608217004c0708a8701122b1c61583e5000102266b1808902161dc40068173001a0f3c2db8d090da639b412d81f100a6320c0a0862b09222564101803a82e7042c044801301c200045438ceb0739059600980e10a922ec4139410b8216022410480890216004c070800d000226fc543410b959a005404483cf0026038426b8acf02ca0a64085800d150e1cec0b5c00912ee33220b2c01512ea05760f78155815a0a1a044c15d0026038400880890a9218cc006801508aa1f444bb800917622a1a044c0110112004c070834502ba29bc52a81090772055401d859500de2fdc48381ef115e1fcc5b3839b089e090c6728acc82ab004c07080ad031a0032044c01301c20d140ae84d714aa2b3c4d28109052600ec0568d63001a005422a87d1090a25e44bb8d010c462cdc45d8c990b8616642cb82eb0c2e217446b8363048e07cc28083ff011205ca075c009018f358c00a40a382d6028a061c0ad0075028e30184d0813714c415780ea80e7004c13b407189da205a02ac62d0015008e0568d63011e3d52010c009114d006e33386a30e6217c4132401384e2255c009801b030e0a5a009c01b1d5219d420780130dfe12e46c3801b1d52103c33a80130dfe12e41a7826280273aa41a7801b002616cc2d681a30489004e00d8ea9080a0d3c4ab8021018e004c26d84df00aa01e417180710b5e33ec4d38bed038a01cc01140719d52006c20280130bc238b403884a680e72cec3d740718f56128202ac0c7003601cc0bb8a0b1ac61cda00dc0c700260594754834f00361bac20a805509b62fea02ac5b30b5a06ac122401b8026031c0b28ea9003601542d984db04fe01e202ac013018e059400d8ea9069e33ec2f0805505720afc37a807909b61b042a4856d134e3c0c3c086b70ed5015633a86ff097216b200dc013018e059433a895700420a2404d81ab01e2069c20a80710f8e0d7c15f86f50186137c2d58055002a009c39c8011001a191c0ec8a0b00361d7c3e68471099a028c4ba40c38026031c0b28ea900421b042b68511008a1d7414d409b8026031c0b2809b097216ca04dc013018e059433a89570dfe026c01d8ea908061f1c1484055831608643a687d719a5008606380130512255c010805502f6059202ac5db0b5a01d426f84b7229a089a010c15512ae031c009802100f237dc061805502cb0c6468c8d5880ab255c0aa802100f237dc06185db018e3aa433a84db0a4e0d3c36081a1227a17f467d8509008a04845ca81c1039606e45f8805502c9030e0618ea90cea149c620427f8f460c6425c91028043004c2ed8155085e0ae420884150f460c648818b49097a00820aac5db018e004c373827f0dd63f5c6bf8d59082a0aa403c82e30bb616b46fb84b71f9a175c0aa9168855301cc12e429b8c8e0762063cd63018d0a361438014818f00540098e5f018e0a1c04dc2bf057213f47e880450ace344c04d840f1d51031e0098e5f018e)) (q (ReplayFast.packedGroup 6 0x4fe1e8813e80b70b0402d41658ea619020aec723032d050e3338c7e82671d5c099413f824604fa0a0c5f5007504fe12d8fe3075e1e8c0768509209a066c2ec413d8bfe00ea099c6d104b630bc7998c67097e1e8c152412780e6395402b410b8cd619b409340079d7e001c4bb40018002132a083c00109e50396000859280f7000403d407f800201fa070c00108c101f6000807c81bb000416340db80023382063c0010fc902e600090cc8167000450140af800242ea056c001215d02ae00080aa81370004140408f8002322a046c00114f9022600089c081030004555407380022c4a033c0010ffd017e0008b1880af0004568404f8002179a026c00115dd012e00085e880870004570403980022a5201bc00114c500a600086e2804f0004586402380021b7200ac0011609004e00086e480230b6c235804a801b00040068b0500222c3432d80ad00760394577859509e61d347718d4700fe23bc47f85e2802303943fa874d127a0fec7f38648801b0044006874d0e2e08cc33486f900b602b423487f510de305423d8ebd0fb1004602b80e50cd21d3438b86f9001a02b42b386ab1ac2462a006c717147d002e18c8028800b1bec02d86f88003358c00a8287007200140098001176219bc3d28d8101362eda000c2930076002c0118aeb000a00e400980e1015a2ec40068a5f000202bc53c9119011a0042000c00b008602b46b18015000200340118aeb161600140098b010e0a25cc39c8eaf006e009c2598955226616fa01bc039000a0f6c03b916d01be2edc4f54027807200148898013168a418a011c00b0086001401c83db0002004c07085db00be43b4179800d002a008c5858581004e2ec40b28b010dbe1c1401b8eaf002237dc0498e0d0e72268a013c0050072176c179828c8047001408580388017010c00286a1001609ac04786df004604cc01c8043001609ac350808f0dbe00140b280430002002c6b18023004e0054044804f00cd008e013802303dd009e0218001001609ac350808f0dbe022401381ef123a00ec3f985950902081c0084027800a00e42db80430002002c13586a1011e1b7c6b18015004e13e4044804f01020f6c0098f6b137a0c1446f851b098602cc5bb807312f242b4026844f08fe0d341d5869f044a189a039c001001609ac3508d63002a00142db802700e60222059c0010112002c02784f9007216dc0218d63002a009c7b589bd060a237c658851a811f001401c81c9002a0f6c02f802718361a84006800b04d6010c009808f12f226fc026408f8002023c0028039039200541ed805f004e0224005826b0d4201ce311843500e5023e0028039039200541ed805f004e306c006800b00020224027804300cf004c0708aed135a1cec2c087cd00ce25e44bd897d1b7a361448d85750cca0b92044cd63008600043508089001a0e940408f6b011e2962040c03917620012005c6a1000a00e40058089010222fc1798bb1008600e40028a4d015e0aea047c043007200145d88165057502060058089001a010c1d28f6b0001002e01c800507b60204059800b015a00ec3f98595185629ca005c0010166010c53d8581132a02043cd86a1001a023c39d87cd001625e44bd897d19fa361448d86a91ac61dec168801505e20b92059c081026a1a840028039015e02cc0638d630172005414380050072010c05786a1006e3a92063c005007202bc059800d0086000400980e10b2a13e401d8f6b049e167c00840b980860b12059c00500720f6c056803b0fe6358c2ca8c2b1ea90206040802301021a84021800500720f6c6b180b300be02e40b286de817300141ed80390d42020409a8d63016630ac02180150172031c01b8286818f04d43508ea5007102ce0218039000a29cc26680af8db215e2047cd630c3e0034021800500720f6c0098015004e176c02f8189066a35ec1114081826a00141ed8001002603842db84f901120034040844f08aa00441a6902f075608e407f85c50c4625e40578015004e000445c808e815f04fc002408f801a010c002803900023dac11e854514f502260568296810330740004043800a00e4000801301c21ff43228dfd008602b4006808108aa023c04480b3015e307453940b3811e022402180ad00720004006801301c2020422a80051762191460e8a58815f020404782430112000402180ad000a17dc01c80130c8a003407084551e160ee4240845f0f41023e0408043015a00e400680051e162ec43fe8dfd0c8a004c0708a5f14f22bac046c3b917bd022602180ad00720004006801301c2020422a800517621ff46fe8645011229cc52684f902121212044c79b008602b401c8001001a004c070808108aa00145d886450112296427c91b1131102263cf8043015a00e4006801301c2020422a80050c8a1fdc00a80270cc6340471e4081800a3c2c3fe8dfd00e726fc008404380761fdc1484039800a023400281d3007209040f74039802a18440448ad7004e0004039803901022b6c38282b51352001400980e112e61d0c3a0808f016629c40f180af0f7a0bac30a8043110e04c44c4897912ee25f46e786231176246c0018657036206cc19485c31fea3e8a057c001002603844b2896f17ca246c3e881990c2a0a12047c6550029022600a800501ba1952040c073011200543028080811300141ed81c90886) (ReplayFast.packedGroup 6 0x22430b861503a6029c0b480050e1a436412f41af80e6017c04486170c2218543028043035e029c21384870e1a25941de8be508aa1f3412f87390e76009c33784ff000a08220d7c07300ae160402f819712ee25ec0048d8504be044c39c873b034a009c0d7866f09fe089c02241138bba250c3bd801506363b047bf811309c203c407380791f1608720d2c74303bd065e8008da103be1f32043c07300ae022409a826b0c52185c2c080870cae24544898b3717ca3f7c519848720020752043c581032e25944a288df090e185405380bb0c221164411889311a2021c02883231c8a1c14660419797ca3f7c519900104e905e6337875f044d038e37c81b700f1020e55b8cf6802f006c00b800d0002006c00b808300be038c0b8c6110085038e000801b002e020c0f7817100be00e41d98179066e1c0c040871b1bea079c0788263032e0ef420d842104be181407141978c3e18940a084b30b6905f622d845d04f905c6000801b002e020c02f8337010200e40b887f503de184402185dd0e060ecc38d8df503ce098c302826082e3000400d80170106017c19b870301020ecc006871b1bea07bc0f3817d034a098c20d83bd0c0a187c0e940b58386050204ec4f50b8d020e19b81710ff609a200dc081032e00e200bc01b0b6e005c0f7817900ae01cc09a80150e060004135809d0f36020c2c081630086036c2c88b430cfe1cec3a0892907e22eb428f850300a2235c41040838036005c0f7817900ae020400083b30105027600d801703de05e402b808100020ecc04e808380be020c30885dd0085027602b8073000202040bc801703de006c2c081350e0609ac069809d11c2251c4bb8cc31b421d0409881631042036c8b7409d803605e402b8039002a1c0c0b1804301b602d2041c0730b0200e409a826b00be02bc033866f05120274022827f05da09643b081db05961b1c27680830012340c12f408391c224544bb851d1fb63684041409d813a142c12685d284ff017c01c8703008a0cac13f897705010a2604c81210baa0936302820081c301147dc8172816b248c5f9836918950186087810d01c1006e00b81ef000209ac0408179002a00e40268057067a01cc044870301a60a44030845d0c6e383c087897912f6373c44e8d010c4636141cf8d2905261cec126887510e60a24448877d0646006c167868106ea02d4158429380e61c0c1448772852315dc3a08d3d1305034e38187432002226c4bd4061802e07bc000826b010205e400a8039009a034c19e8073011204d4381813102da21044488289051a0a442c685970b3208d41078681124224ac4918be51146251c3be81e3059e01846548374852320ec4328b691b0a25e4340877d042e078a146c13502da0134044879b05622cf4086819104ea0a2e02681071b92195a144c0570b0201ca069c057067a01cc044870300be067c1448be5168223f47078983200204c40a6816d11222f1c0698365041e085c3de824d03c625ac713828b10ca165c2cc80e085171e6c158810d073e1f2c2e140d380e6260c098889102da017c02b80890e06034c5948687084e10a449181e3014e251c2be877c81a7017c02b8073026a1c0c26784c901a601841c7827512de1604314904e81a704c404480a508521ef44b58dcf113a1a041ba865f011204c407080d301490a264908965128a0e3c3de836508521a1c26780a712e6330444987430645005e0618017050f181402f4017802e2d8a138c61100bd09b632d873b1e99038e0bf877f035a038c10cc1b90075059e39681e70862059a0bcc717010200e41db803702f2079c62f41798e3e09c4033805f007209b438183b302f225dc59b80090f7a097c20d821882f31c7c138806700be01cc0f7808100720cf4136800107663684140832b008a0a1c252817908aa230c12f41798fa2187c3128c5f02f2074a143c703089e060c3e887cf18a6097c3128743022a05b421089cf21b2230462f8863111225ac7fa8191113a3d9c1ba4281895612a4174844f03061f44226861f0c4a06940e9427f966e00243de825f08361194250426d84da09c6138827782aa017a138c733088e2d8a136c7170766317c38f805f00ce18140e0822500760fbc73b4105809a18ec0824269888e05f2131c44f08aa12847c5825e84c3041c1de841b0842184412f82410085093e3338be2848b2c7c0a081b710f10606317862d0f961dec168884d0302078a120c17f0a7908fe100823d836e0502113c1c10df108960bf803a8447199c59186cd21821a6210dc25b0f1908660c184a4832f0edc01b41299b3e311c0948196841308040e942078cda3372102c66b09be1a62101c0f3047d012e02585d2840307140df804483eb0eec01b41f38282443c01d41f185460c4c1ac41ed838205020f1c21b064d0016119800483c317ac32641dd8bd614ca01dc5fd0075074e2fc803a830f061c01d41cb977a00ea0e4c52b007505e60bc803a82ff05fc01d4185830a00ea0e2c63d00750706297803a837f18e401d41b98a6200ea0dbc5290075009633880250a12367a0d9c671040903a622d80e8806300c41ca41b1813a0c1a0d5c6150579069e36b863e827303b409c417581da05d20d1c46b18e106865d781b6823b199c08e419b8ce241320cbc3c31169062e3d18aca8313150c25d41778cde33ca0b9c66f08f9)))) (q (q (ReplayFast.packedGroup 6 0x18940398581067a0224031879b0b3a166c0f2803504be3afc4c3897d1236195c09b85ed06e20dcc46e82d3014500d619e81ef00e610cc61e8eff0e06064401a819500610526337891512ee195c3e687d11d7e076c39c844f04be10cc0d98d5880c707bc312833d00e6022460288ef00c6097c4c3860702020c54158838b0069018e19e81ef00e602243dc83eb086630f477f8703032200d446282b102922d44031842a806b065c4bc897b1a02361401a81a51985052615880a701a2085c1b940eb8fde28ec6468643189103260fd80eb1ede1fbc3ae866f01923f9c022856b03fe1a3a08fc3c3069a047c0a441ed8276425c0fe823083d3180411e40ed81da2d6c236846b051e053a0e8c04f04650316825840903d2086a03ac225003a08cc3378075009e21e40e887c71dfe08042e587a5186a03143b08516804b004c00e80250cde3562071c71f03f219a458f81eb10f2111422381b701c632fc6368b3b03d907ae3348da707961c7c7468b1f10f2111424481eb04de264a0fcc95903ee1d7c11141398e3e04e400e41f183ee00720d7c1f103f20a8a08fc1af175e047a125c443137503061258eaf018105261e1834d035e2ebc0a4912b1fdd06be33789df0ad206bc118425382462dcc5fa85d909da094a12ac25b0fa21f34227873904361b1c07f84ed1f5a2eb456340ed9ff6096c10d80ed050640d420484b720b108f6219846312d20d54724834b1d920afc02d818502fe061c0228b3d00f219d437c856f0479094e63c8bcb15b9053e337814e849b321c00e421d87b2110c84b80f3027603dc00e8221176e3a7c4ef80131bb21c9c37f8d0711e9074e2c081808197080406541ad80260872065c1ed03a60614022406d80da3a32062c0cb018a074c01d81ad04021bbc37484931c95089621987c71dfe08940dc81c10dde0c640c18ec884930ac433f42338b5a16bc113c4b303e50886077801c81ab16a422b80d5062908763378d070f49084e0e581d281c72cf40714029805228aa101c3410425053e0a7840883bb15940ee41ff86ce1d7412a80130d7d07963838cb6829f402c0a787a483a307440e981410bba3f348ba41df836e00ec00bc017030a282a0eac6671b4d07462aa8140835f315430441519d5205441c2417d836e00ea050c2530141027631a809c827306bc270909e8243048403ac07700ea3bfc59e866f0866021a090c1211b6201d47468eff167a3edc2448495086607bc056825f02720754040413984d619bc3508077015609bc4c98138824301dc101844307b203cc0778e9e8207187c11e40f78f4619dc33a8d5c816326140f98386811f08ac5218544810b03dc1c04083807605040e88daa803710b40bc84ff030601140c28d34802f05fc0ec8e6b030d002e39c80730e76002c0134001811e048408381df018607bc02680850102015c00087390e96009c3e684f912f2188c67e81e50b8d000604280170002006c04180268037077c06180851b62017c02b8121020e07bc02680390112005c00d8135010200041d986a109f2040c36b80150c2a02c448b896b12f2185c1c7817d131102c63118cfd0162171a047c0850002023c0ff86d7043907fe0ef80c300ae1e6c090810703de013404287390f9a25e43118c8f03fd0876042801700020cdc3c9855d0cb21be2047c659010a005c00080150cb6023c0138209956e1be20ffc74b004d07961c686ae83bf02143028db100bd0486042800d0766000400d8017010a15040138db100be07bc02b80390112020409081030dae005432d80550c2a0a1c30b816103be36840b680a7071e1c4410b8dd083bf005c0ec80851b62017c01c801b12ee002412f82330632419c0c380cd01ce05c20ecc1b90cea1be20b0c45b0e8e09240b04195842e1a02081c33702061e4a090cdb100be1ce4505874f03120794090825f030606540ec86050309065602f86050389040e6d8805f066e00e42ae810300ea01dc2c181df04be062439c819483bf0cdc0c1819514161e141d841958dfa38ec82a866903fe0a82081c55d02061e1437e90550542158c4b1418980123292089c58f04d903863d18675030e105a043c179036e36a401d814103a20382042c195010e005c00d81890086044c3e3887902c619bc0db86f9007602140a04113822607bc04380170312010c61e825f0102006c0eac0730c4a3afc4be891b12ee22ec4bc862308aa015c2c08039067a022409a81630f8e013420d81990b2a18ec5bf86570c060fdc08282ad08b106263008195010e005c00085a10cde30f40bc85890f8e21e422281b70a9a36a40c4906d09cd065608981ef010e01cc00b8195187a097a0e1c1c10305065602b8581004e1cec3dc808100720cf4044800104d611547cf8e0d12f225dc4bd8cfd1176361400e88c71caa0b440e1804307fe0fdc0ca860f06921cfc19641c38ef60b441778bdb064506be3338d6c8227021c00b83f4810f09dc04340bd8442095405e408783de017c03980810072005c00d8001010e01340d7862f0c5a070c0ea816d200225dc4bd80091b0a097c03980570b021844089804283ab005c01c805f03de0004040801b010e01340d781c300e6015c2c080890c2e185405384270e1a20da005c4ff0cde08cc37c81c1037206dc0c180451f16002a0e1c62f0c4a187c03987390e761f2c0d280270cde) (q (ReplayFast.packedGroup 6 0x23fc4bb808117a2213c3e6898304b605b40a6873916aa00c42d1408b807e041c0f7801500be00ac04580b981720306037825e817307bc01c805f000e09cc00f80808117017c2d08027011601be302807480871814021403f802a01bc04f803900be00fc12f866f0c0a02e415f81730372356205cc605019500fe02f807322520024730896b114e25dc0468dcf03ee07bc02f819f0e0a02045e8884f007d02be02f800912ee1f44003844f04a20202051c3551386068c50b406f80be005c015801500de009c0f7803900be097c00488a704e61b4400f8479010208e4034401d803a06a204fc01d015d026600e890a80cf0074033405f803a017a037c01d03de017c2d0808b002f181400b4063803a0a1a00bc06f002e060c0df80628117007432d803900be022412f833f0012108449789770aae0bf45e8814d011605b4422888d006202643de80dd1ed225ac4b28ff510ca2f4c85b81931951026630b807a8063007402f803904be1084044861700f61ef406e8f6912d6034410b8dcf006101ee388815280eb005c03781c3007501be03680171f16104c10c831880db1c6c0ef4043802e010a031c1c10279010e0be894a807f11540348c5301f6045a01ac1b90e0100ae00e802a8067109c10b8900805f007402f9129190e097a015c2710085007e1e5801e804b04ac824401f803e014c12d813308da0a0a011c33f067a097c7908080802f05fc6fa8016803f0cdc3688c82803b007401180251a2a0df40f7802b006e007c312810301ca092c76f81b9192100ae1be8db10439007e01180251a2a36c40f7802f04be00740408ebf12f234041be801f00f61154046807f07722d9c0d6804c804b008c2218b1f0086007c046801d0102008c22180151b6201cc5b181ef00da01fc12f80330056009c0128107006900ae39d802a806b007401180431b62110c5b1806d04be007c0f7803300f600fc0468081006e06b45fb804c8067110c6d88b6303de007c039808d01021e6c2c6804d004a009c39d8bd51f3d009600f81ac80473edc00f80230e3e30f4056402383de00e400e8081067a007c0468001002a36c40398023015a0134112859501d2009432e865f009a1654083808900ae16044c880610066027c1458623028e117413a8917033100962198caf16bd00766d8802502de0072012c01d207a007c056820d003b3edc0f78025069a007c08c820b0786110c00a8073023e009c39d8035009a00740d780c0806b110c3148b9a804b0094011804c804b16dc00f80ad06aa005411e80350cde18040218ea920c1007e6d8801f004a40f40f7402580ea010c00f86790f72009401386cd00c602e2012c025020e01d4021804d0132020403782c900ad02663e4801f00ea010c30080e280eb04e400fc015003e009401ac027009a01cc02b801d0086041c1d0401f806a3edc0f78997004a013403a80ed004a0f2c337899704b6014c05081d120c22d6c6988e31014603fc67c801f01321ce40a740a3932e0b6c06286b7029d01d601280350cde3edc0f7899704be041c00a804d011201cc02180db0b1a01d45f985a9019e417401c833f014501d647088ff12ee0952037c02500860134311897911e6018c12f403580ae020400a8025009a022403980c903de00d409a806f0242088443c800100ea08943e38eff04be1c0c06980f111e6063414885b312f2043c08684c31b9e09240b64075826a01bc1108039067a01cc02b8581004a041c0268595132201d406388ef11fe24540cc8104818f01cc012804d00ae160409a806f044200e419e80750b2a264400a865f0cba018404f828b036a0a343e3407588b61d0c23b82f102b501be03980570b0200940838015009a0224135804301b6031c2c68601021a089412f88f316fa25e418a8dbd104245ba01ac0c901de020402b81ef004a013401b8109018e3a3400a8039000201d4037803511fd031e012804d0086180429c82250c46056412f40259b620092038c3cb027e055a012c02502de00941108025008601c400a80270cb601cc2218b6303de1cec02b8caf168501c6077802581d6008e01180ad041a008c0128071008607a40564071804a008c12680ac804b008c056802500db010c031c6010449008e06381eb00e607bc06381f7004e1cec1c48063008609ac00a865b0c0208f412f806d004604d409183bf00ae004445b85810402209c2ec805100e101b60f780c70072018c02181f7004e0054300823d04be196c039873b0112008c091805700222d0c02a82010e0e1c24129889f12f63cd414287ce8047018c02181ef018e07dc01380150cb601cc39d80570046014c5a1870300d9031e031804303de00e403980010102031c01380d50cf21804112825f1f3e25e44bd889d1b0a3cd402b80730e7602243dc858119860b44307832c81ab01cc0f780270e760cf404480150cb60354112825f08aa3e7c0ad897912f6091c6e7889d10ca36148788f3505ae095a06ac6250225031e00080630072031c366817701aa080412240d58c02010a063c66f01020cf402181ef00e6022400a8057018e1804112825f01aa248c60283c501463cd43cd82d7071619fa06ac8a711c225dc0a540a392462fcc477860f0c260352031c01d02c607c40408001006e04e400a8e8d03de00e4039805700ea16043128149006b232c602892303de) (ReplayFast.packedGroup 6 0x4d402b829112e619bc39c8743001e004c05686bf08c630e40d08e5f0a0e44d2007c3890112017c135825b077e2d542768030800f002c0018001001e0044003400f8016000c000813f1e4202b2005c033004e001404f800500e607bc39d8003000200e402f8d8d04be0024513894712ee015c3e681d30f9d000e0198002800f07dc046400380be05c40178679000a07bc03980390112017c2d080570b02001c0468017009a041c0058cc912e625e44bd870b0e1a22746de86231b0a000c30b877b01761eec468820306de09ec092400b800e0014017800f03de005c08380ad0cce1ce40ea808100320084027805f0c0a002c011872304ba1dfa00cc4311f162d4c62f84e113fd005e017800f000e02b400c805e800f0014039802f001e015c2c081ef0072022402f8017009a041c00f8081067a001c664897912ee25f46808623166e246c30b84870cae18541cc8459021202740ce82e4800f00e4002802f001e005c083805f03de013400f8081000e097c3668739017a39747c58021009e008e02f86050b5e3b04005894118bd008601c800500be07bc003825f00be18140058c5f03ce090200fc05f132e256412f873902d5005e0f7805f007a020400b818904be0066302801e802f1b3402f873918f63ccc4e6823904be0084034400f801e02b4017805f003205c2007c1ef000a01cc013800f009a3dac02b400f80be05c402f8605004e001403980570b0209ac0f7873b0072022402f801704be185c004894712ee049c168800f109e0d2200bc02f004600dc02f800500e6009c02b858104d607bc39d80390112005c040833d005236848008b890f9a1f3c09881811292251c44e8b37168e121c012402383de001403980270e7600e402f81350046097c004818912ee026c3e640238072008c09a805f000a01cc013802f00ae16042d0826b03de1cec33c80891b1a02040148da120022e243e687cf025a04c40c088d5104225240288dbd0c2a0492014c07300ae1604044805f12f225dc4bd8d01166e36140148617090e049c007834880533894739401f99d20c640dc857a80330014014401788c6028c12881bf0392141413c804a802307d401c4005801a07bc00b80050002007c04680390776017c1c4802b013602e2002c00d0022005c02f803903de01340838005006e0eec046801902e21b5c19b805f007e0024030825e807f01340f7897700b5006601c801707760234013805f000200ac00a801909f20104004803e808323fc49789770b8e31d43e880ff0472113c3c64019802a1684044805f0182196c19f8009084213ec4bb87d118b60a540d588cf12d608b46e7889d10ca166411a820f0d0a0dd406b807a800b01040088107009a009c0f7801700020064139825f00be00140b8401980be00640b84041826a0044083804d004e07bc01c808900be005432d805709f2015459687470062017c00b800107120efc1358273007f010c12f4031916222cc098803112d625943118be50b8e06f43e8401980821b5c19b86690e2e0844102869b007e138489a80e70452069c16d82c302ea282c0c78074802307bc023801100c6005c0008039006e0eec046805f0032097c03281708023005c000806300220112023c02703de005c000802b002a022c0318039002e00dc1dd808d0b42022402f85b700020e2402b804704be118c0518251037e07240a040478cb6015419f8009084224bc4bb82fd17a205b408a8889006225ac4b2889d10ca2f4c7e3804706fe034405f8375042e0bea045c3b31f0a34842b5808b03c2075c766408b9f0a0804008c1231e42004412f401988c6006203ac71714161e4a022c123040202d42ec4017801a005a01fc6d7040d005e022803f002e0aac4e98e12808b0cdc00b803f0d92199c3a58044802f005c01540258c2a029200cc9c301460064128810b1f16072428284dd098100662318f210049005e01f8039011609cc12f802703de005c0268107000b00144bc80570c46006403a401784be005c02f40058e2e19a43e680050fa1022e0f78061066e1b5c02f825f001225dc045804d00b7016c664408b84be019636b86690e2e0844103820509c202bc0d3861f0c4a084a002c90f089e1ce46738005045e087c75683190862104a030c6d70e2e239c102831880b71ce433480458e2e071a020c35508c60f2c36b8167040e081489a80e70e32033434c817b09c2069a01fc02f0067018c0614031871e185430b80a6805f00fc01c80150056022c04f803100be01cc3828067009a041c0f78089005e25ac4b6896512de373c44e8623006636145f2891b0fa20c043e68983089e1ce40208081067a065c7078045042a39fc340837308521e6c158823701a20412022c9831c1e04c4448870503c61df430b8236808319bc039805f132e0d540468e051cfe010420d84a3094e41241e68e2c805f017c039819f0e0a02242d0838f0c2a185c3de8605014a029c032841b10e62354017897912ee25ec6e78d010c4636140228081067a016c10a881901d21a0470e84af0f36197c14880610b85016e449805b0eea3994191405b8e86069407c845d072d0116337846306aa41247248411030a016c0c382bf051e01140a0402f80be01cc1c780890c2a185c0538197005e0202022c04501323b1a018c073009a041c0f7803900be097c0568009000e))) (q (q (ReplayFast.packedGroup 5 0x5c40f78027000e01c4032808b0082001401a4041802a015c1c4865b026a002c04b809b009a021c10584f90986300c020404580d60284396808e80370184022866705561b2438b874b04ce084400d86f90d86397459381dc8093012400d405d80c2017405b80b313be02d2054c0cb08ca0afc054406d80c201b404540b780c21e9205ac67701c100060f680008037006c00040b382a20002058cabb000102be83a8000815b217c00040ab9e560002054c6ad0001029e08d80008147057c00040a196ee000204ec3c7000102666838000812f156c0004093976e0002047c7db0001012602480008117025c000408781660002042d0830001020e3ee800080f73f6400040799fca000203bceaf000101d6409800080e30f0c000406b81ea0002033c0f3000101961a680008007000c1e04061869e000202ec42d0001016e21f800080ab0f5c000405187b20002027cd8f000100860108000803f0004024801e807b0004024803c806b00041a68097009e02cc113812e803b00045db81b90f460cdc4fd80350df20b742c5830f0e3600743c482a6808b00041eb8330807b1b4419b8071007900a60008c5f01ea16942d94011800200a402280510c960042028c0010a7e16ca022c0010cce1a640ae818b19d1008e02386c90cce1fd40b280230089012e00080470d92199c2288128808f00043648667028602dc11580a907ba1cb2022c1b104c9010e000872b1fb21b24012807901ea057c08e86670b6602142d784df07b22edc0e5804f019a2f8c2e78128807f00040798ddd212e16cc2598082807b000407e84d2803f00041eb866f00523f6400f80de8073000433780290df607644ef8bb721a603d415b8092806300043a5866f00920822017c0010e9619bc0168abb033631ec0dc86d104ce2e1a016cd31000100a63378077010d00960008667210d008e3a98ee2804301ac02e800101e60e8c3ee40178cd2005a00fc001037202c2008c00109c2137c34a8010803300041eb822b05ea03d462f808e802f364c0004011976e024c869400f800206dc0f981bb0705002e8358000801300041eb80f7066e1e947578bb7022206e44c2813b1ce1001e000834d20163aa404987dc800b068c11f400386c200060198009000600040058005076601cc01c81ef00ce001c026801f011a02b4008846306aa30e40d0912b01fe05140ed81e700ae1604145859518be05e2004c03300be001403980150e0a000c000800b0d420ecc01c8007001e004404680ab132e028412f8009128e015c0298cc3198219bc39c831b005a0a7a007c007020e01340f7805f000a01cc00a87050006000400583b30072) (ReplayFast.packedGroup 4 0x114395807b0146093c0254007810201e4042800b0126376412f804d09da115404a4005801a017c0378007011a097c0f78005006e0054004808100fe0ee400e800f17be013200ec05f01120ee422a86251d7e25e44bb8d01166e0e5c66386150d4a185c11d8101014a02ec188831516f9003e0178002801300b40014005801a017c302805f000e0014040808504be07bc22a80090016041c1de841b007d002600187030e9600e2003c0310005001602880670006019404e8097007a020c701805b205a00840059051015e0eb40f7804d09da113c07f8484800700340318005009e000a002c02b00061c5c33480770162137c0dc80ab1b51000e02f860500be05c4001805d00da000e015800500fe020412f801503de009c001808d0486001c01b800b009a041c479807d12f2340467e8c990b7631d2003c05f011200540b0824308aa0ee4331815b114e34043a2892312f23f2c30a861717a212c2001c05f0112001403f808104be00540f7802704d6001c026810711e613ec03e897912ee16646808b370c2a1a9430b80a501b2073445b824700d232640848002800f07bc005805300aa001c0498077037200745058751038a08fc09e807b053a073c03a400780aa020412f8015011606dc38d803b0012003c0b4841b12422f4c70b400580be)) (q (ReplayFast.packedGroup 3 0x60198001015a001a000c05f02e2018c00180090026015c0f7800b000e017c0028089002a1c14004804d0522097c0468059005a020422a810712e623cc1de873912fa106c21180391236000417280368017001c004809916b50026031802b000e0124015801f000f017c0aa8063000a009c02b81ef00120014013800f011a0034040824303de1cec0158081001600dc1dc80a9000d003e001809f003200aa006c003002e027a004cf6b0099001e040825f00fe3cda002c0730007017c0b88003000a1b24022872b00f6028c01181ef014e02040128047011a010c003803700120134048801b04bd002600180050d92) (ReplayFast.packedGroup 0 0x380ad00be181402f8171000e000433780290021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470805 : (runProg 6 (evenMask 217) (s2470805,get4 s2470805 0) p2470805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h58 h59 h61 h64 h96 h100 h105 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470805 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3971,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,(R u48 (R u46 Z2330 46) 48)⟩,⟨⟨(R u7 Z292 7),Z3512,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z972,Z4047,Z972,Z972⟩,Z1579,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z477,Z3719,Z477,Z477⟩,⟨(R u7 Z1130 7),Z4147,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1769,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z618,Z3895,Z618,Z618⟩,(R Z1318 u122 122),(R u48 Z2028 48),Z2890⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3987,Z875,Z875⟩,Z1488,(R u48 Z2383 48)⟩,⟨⟨Z315,Z3569,Z315,Z315⟩,⟨Z999,Z4067,Z999,Z999⟩,(R u96 Z1634 96),Z2594⟩,⟨⟨Z507,Z3775,Z507,Z507⟩,Z1176,(R (R Z1875 u5 5) u53 53),(R u117 Z2785 117)⟩,⟨⟨(R u70 Z661 70),Z3911,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1350,Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3412,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,(R Z4009 u60 60),Z905,Z905⟩,(R u96 Z1519 96),Z2424⟩,⟨⟨(R u65 Z396 65),Z3596,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u117 Z1048 117),Z4088,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R Z1687 u105 105),(R Z2642 u123 123)⟩,⟨⟨Z535,Z3823,Z535,Z535⟩,(R u57 Z1225 57),(R u70 Z1935 70),Z2814⟩,⟨⟨(R u7 Z706 7),(R Z3933 u60 60),(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1401 u32 32) u60 60),(R Z2192 u44 44),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3445,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z939,Z4028,Z939,Z939⟩,(R Z1558 u32 32),(R u57 Z2502 57)⟩,⟨⟨Z446,Z3653,Z446,Z446⟩,⟨(R u70 Z1097 70),(R Z4120 u60 60),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,(R Z2697 u100 100)⟩,⟨⟨Z575,Z3866,Z575,Z575⟩,Z1269,(R u71 Z1993 71),(R u117 Z2845 117)⟩,⟨⟨(R Z760 u32 32),Z3949,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1417,Z2265,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3321,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z840,Z3975,Z840,Z840⟩,Z1465,(R u46 Z2335 46)⟩,⟨⟨(R u7 Z296 7),Z3519,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z976 u52 52),Z4052,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1617 96),Z2568⟩,⟨⟨Z484,Z3735,Z484,Z484⟩,⟨(R u71 Z1144 71),Z4152,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,Z2766⟩,⟨⟨(R Z627 u69 69),Z3899,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1322,(R (R Z2062 u100 100) u112 112),Z2896⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨Z884,Z3993,Z884,Z884⟩,Z1500,(R u48 Z2388 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3575,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z4073,Z1003,Z1003⟩,(R u96 Z1638 96),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z519,Z3782,Z519,Z519⟩,(R u96 Z1191 96),(R u117 Z1886 117),Z2790⟩,⟨⟨(R u70 Z673 70),Z3917,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1370 u123 123),(R (R Z2141 u44 44) u58 58),Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z4013,Z916,Z916⟩,Z1525,(R Z2430 u112 112)⟩,⟨⟨(R u65 Z408 65),Z3613,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1065 6),(R Z4104 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1696,Z2674⟩,⟨⟨(R Z549 u44 44),Z3828,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u57 Z1234 57),(R u70 Z1947 70),(R Z2829 u53 53)⟩,⟨⟨(R u71 Z720 71),Z3937,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1405,(R Z2196 u59 59),Z3211⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3470,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z950,Z4032,Z950,Z950⟩,(R u96 Z1564 96),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z453,Z3660,Z453,Z453⟩,⟨(R u70 Z1103 70),Z4125,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1744,(R u117 Z2729 117)⟩,⟨⟨Z580,Z3875,Z580,Z580⟩,Z1283,(R u71 Z2000 71),Z2850⟩,⟨⟨(R Z787 u112 112),(R Z3955 u100 100),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1421,(R (R Z2275 u100 100) u112 112),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3325,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3979,Z856,Z856⟩,(R Z1476 u125 125),(R u48 (R u46 Z2341 46) 48)⟩,⟨⟨(R u71 Z303 71),Z3545,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z984,Z4057,Z984,Z984⟩,(R u96 Z1622 96),Z2579⟩,⟨⟨Z495,Z3756,Z495,Z495⟩,⟨(R u71 Z1152 71),Z4157,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1797 u100 100),Z2771⟩,⟨⟨Z633,Z3903,Z633,Z633⟩,Z1334,(R u57 Z2072 57),Z2907⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3378,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z3997,Z894,Z894⟩,(R u96 Z1510 96),Z2393⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3581,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),(R Z4078 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1650 1),Z2621⟩,⟨⟨Z525,Z3787,Z525,Z525⟩,(R u96 Z1200 96),(R u117 Z1895 117),Z2794⟩,⟨⟨(R u7 Z688 7),Z3921,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1374 u123 123),(R (R Z2167 u105 105) u122 122),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z162,Z3432,Z162,Z162⟩,⟨Z925,Z4017,Z925,Z925⟩,Z1545,(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨Z424,Z3635,Z424,Z424⟩,⟨(R u6 Z1073 6),(R (R Z4110 u60 60) u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1707,Z2680⟩,⟨⟨(R Z553 u44 44),Z3833,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1251 121),(R u7 Z1965 7),(R u117 Z2836 117)⟩,⟨⟨(R u71 Z727 71),Z3941,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1409,Z2214,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3495,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z954,Z4037,Z954,Z954⟩,(R u96 Z1569 96),(R u121 Z2528 121)⟩,⟨⟨Z460,Z3707,Z460,Z460⟩,⟨(R u7 Z1116 7),Z4130,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,(R u117 Z2738 117)⟩,⟨⟨(R Z601 u5 5),Z3879,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1292 u58 58),Z2005,Z2875⟩,⟨⟨(R u1 Z802 1),Z3959,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1436,(R Z2302 u61 61),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3983,Z866,Z866⟩,(R Z1480 u125 125),(R u46 Z2346 46)⟩,⟨⟨(R u71 Z311 71),Z3563,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z990,Z4062,Z990,Z990⟩,(R u96 Z1628 96),(R Z2588 u122 122)⟩,⟨⟨Z501,Z3761,Z501,Z501⟩,⟨Z1158,(R Z4165 u60 60),Z1158,Z1158⟩,(R Z1822 u52 52),(R u117 Z2781 117)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3907,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1345 u59 59),(R u57 Z2080 57),Z2911⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3385,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z4003,Z898,Z898⟩,Z1514,Z2419⟩,⟨⟨(R u1 Z377 1),Z3589,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1039 117),Z4083,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1673 65),Z2627⟩,⟨⟨Z529,Z3816,Z529,Z529⟩,Z1212,(R u46 (R u6 Z1920 6) 46),Z2806⟩,⟨⟨(R u7 Z697 7),Z3927,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1383,Z2181,Z3158⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3437,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z4022,Z931,Z931⟩,Z1550,Z2488⟩,⟨⟨Z437,Z3644,Z437,Z437⟩,⟨(R u70 Z1089 70),Z4114,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1718,Z2688⟩,⟨⟨Z560,Z3840,Z560,Z560⟩,(R u121 Z1258 121),(R u7 Z1977 7),Z2840⟩,⟨⟨Z735,Z3945,Z735,Z735⟩,(R u96 Z1413 96),(R (R Z2222 u105 105) u123 123),Z3246⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3503,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z962,Z4042,Z962,Z962⟩,Z1573,Z2541⟩,⟨⟨Z469,Z3713,Z469,Z469⟩,⟨(R u7 Z1124 7),Z4136,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1754,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z610,Z3883,Z610,Z610⟩,Z1301,(R u48 Z2019 48),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z821 65),Z3965,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1451 u61 61),(R (R (R Z2325 u105 105) u110 110) u125 125),(R u96 Z3303 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z832 65),Z3972,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1459,(R u48 (R u46 Z2331 46) 48)⟩,⟨⟨(R u7 Z293 7),Z3514,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z973 u52 52),Z4048,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1586,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z478,Z3721,Z478,Z478⟩,⟨Z1132,Z4149,Z1132,Z1132⟩,Z1772,Z2753⟩,⟨⟨Z619,Z3896,Z619,Z619⟩,(R Z1319 u122 122),Z2040,Z2892⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3988,Z878,Z878⟩,Z1490,(R u48 Z2384 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3570,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z4068,Z1000,Z1000⟩,(R u96 Z1635 96),Z2606⟩,⟨⟨Z510,Z3776,Z510,Z510⟩,(R Z1184 u32 32),Z1879,(R u117 Z2786 117)⟩,⟨⟨(R u70 Z664 70),Z3912,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1356,(R u46 Z2122 46),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3413,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,(R Z4010 u60 60),Z907,Z907⟩,(R u96 Z1520 96),Z2425⟩,⟨⟨(R u65 Z399 65),Z3598,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4089,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,Z2643⟩,⟨⟨Z538,Z3824,Z538,Z538⟩,(R u57 Z1226 57),(R u70 Z1938 70),Z2815⟩,⟨⟨Z709,(R Z3934 u60 60),Z709,Z709⟩,(R u96 Z1402 96),(R (R Z2193 u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3446,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,(R Z4029 u60 60),Z942,Z942⟩,(R u96 Z1561 96),(R u57 Z2503 57)⟩,⟨⟨Z448,Z3654,Z448,Z448⟩,⟨(R u70 Z1099 70),Z4121,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1741 u100 100),(R Z2698 u100 100)⟩,⟨⟨Z577,Z3868,Z577,Z577⟩,Z1274,(R u71 Z1994 71),(R u117 Z2846 117)⟩,⟨⟨(R u96 Z768 96),Z3950,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1418 96),(R (R Z2270 u100 100) u112 112),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3322,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3976,Z845,Z845⟩,Z1466,(R u46 Z2337 46)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3522,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z977 u52 52),Z4053,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1618 96),Z2570⟩,⟨⟨Z487,Z3743,Z487,Z487⟩,⟨(R u71 Z1146 71),Z4154,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,Z2767⟩,⟨⟨(R Z628 u69 69),Z3900,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1328,(R (R Z2063 u100 100) u112 112),Z2900⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3373,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z3994,Z886,Z886⟩,(R Z1505 u32 32),(R u48 Z2389 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3577,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,(R Z4074 u60 60),Z1004,Z1004⟩,(R u96 Z1639 96),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z521,Z3783,Z521,Z521⟩,(R u96 Z1194 96),Z1889,Z2791⟩,⟨⟨(R u70 Z676 70),Z3918,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1371 u123 123),Z2158,Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3424,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z4014,Z919,Z919⟩,Z1526,(R Z2431 u112 112)⟩,⟨⟨(R u65 Z411 65),Z3620,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1067 6),(R Z4106 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1699,Z2675⟩,⟨⟨(R Z550 u44 44),Z3829,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1235 57),(R u70 Z1950 70),(R u117 Z2833 117)⟩,⟨⟨(R u71 Z721 71),Z3938,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1406 96),Z2201,Z3231⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3472,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z4033,Z951,Z951⟩,(R u96 Z1565 96),(R u121 Z2522 121)⟩,⟨⟨Z454,Z3663,Z454,Z454⟩,⟨Z1105,Z4126,Z1105,Z1105⟩,(R Z1745 u100 100),(R u117 Z2730 117)⟩,⟨⟨Z590,Z3876,Z590,Z590⟩,Z1286,(R u71 Z2002 71),Z2857⟩,⟨⟨Z792,(R Z3956 u100 100),Z792,Z792⟩,Z1428,Z2276,Z3291⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3328,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3980,Z858,Z858⟩,(R Z1477 u125 125),(R u48 (R u46 Z2342 46) 48)⟩,⟨⟨(R u71 Z308 71),Z3546,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z4059,Z986,Z986⟩,(R u96 Z1623 96),Z2580⟩,⟨⟨Z496,Z3758,Z496,Z496⟩,⟨(R u71 Z1153 71),(R Z4162 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1800,(R Z2776 u53 53)⟩,⟨⟨(R u6 Z638 6),Z3904,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1336,(R u57 Z2074 57),Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3380,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z895,Z3998,Z895,Z895⟩,(R u96 Z1511 96),Z2394⟩,⟨⟨Z368,Z3582,Z368,Z368⟩,⟨(R (R Z1027 u5 5) u53 53),Z4079,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1655 1),Z2623⟩,⟨⟨Z526,Z3789,Z526,Z526⟩,Z1202,(R Z1900 u69 69),Z2796⟩,⟨⟨(R u7 Z691 7),Z3922,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1375,(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3433,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z926,Z4018,Z926,Z926⟩,Z1546,(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨Z427,Z3639,Z427,Z427⟩,⟨(R u6 Z1074 6),(R Z4111 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,Z2682⟩,⟨⟨Z554,Z3835,Z554,Z554⟩,(R u121 Z1252 121),(R u7 Z1967 7),Z2837⟩,⟨⟨(R u71 Z729 71),Z3942,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1410,(R (R Z2217 u105 105) u123 123),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3498,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z956,Z4038,Z956,Z956⟩,(R u96 Z1570 96),(R u121 Z2529 121)⟩,⟨⟨Z463,Z3708,Z463,Z463⟩,⟨(R u7 Z1118 7),Z4131,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,(R u117 Z2739 117)⟩,⟨⟨(R Z602 u5 5),Z3880,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1293 u58 58),Z2011,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3960,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1442,Z2317,(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3984,Z868,Z868⟩,Z1481,(R u46 Z2348 46)⟩,⟨⟨(R u71 Z312 71),Z3564,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z4063,Z992,Z992⟩,(R u96 Z1629 96),(R Z2589 u122 122)⟩,⟨⟨Z503,Z3762,Z503,Z503⟩,⟨Z1163,(R Z4166 u60 60),Z1163,Z1163⟩,(R (R Z1823 u44 44) u52 52),(R u117 Z2782 117)⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1346 u59 59),(R u57 Z2081 57),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z88,Z3386,Z88,Z88⟩,⟨Z900,Z4004,Z900,Z900⟩,Z1516,Z2420⟩,⟨⟨(R u1 Z379 1),Z3591,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4084,Z1041,Z1041⟩,(R u65 Z1676 65),Z2630⟩,⟨⟨Z530,Z3817,Z530,Z530⟩,Z1216,(R u46 (R u6 Z1923 6) 46),Z2811⟩,⟨⟨(R u7 Z700 7),Z3928,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1389,Z2185,(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3439,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z933,Z4023,Z933,Z933⟩,Z1552,(R u57 Z2490 57)⟩,⟨⟨Z440,Z3645,Z440,Z440⟩,⟨(R u70 Z1091 70),Z4116,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,Z2691⟩,⟨⟨Z566,Z3841,Z566,Z566⟩,(R u121 Z1260 121),(R u7 Z1978 7),Z2841⟩,⟨⟨Z739,Z3946,Z739,Z739⟩,(R u96 Z1414 96),Z2252,Z3247⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3508,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,Z4044,Z963,Z963⟩,Z1575,Z2548⟩,⟨⟨Z472,Z3715,Z472,Z472⟩,⟨(R u7 Z1126 7),(R Z4137 u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1760,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z612,Z3884,Z612,Z612⟩,Z1303,(R u48 Z2022 48),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3966,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1452 u61 61),(R (R Z2326 u110 110) u125 125),(R u96 Z3305 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z834 65),(R Z3973 u60 60),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1460,(R u48 (R u46 Z2332 46) 48)⟩,⟨⟨(R u7 Z294 7),Z3515,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z974 u52 52),Z4049,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1614 96),(R Z2566 u58 58)⟩,⟨⟨Z480,Z3722,Z480,Z480⟩,⟨(R u71 Z1139 71),(R Z4150 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,Z2764⟩,⟨⟨Z622,Z3897,Z622,Z622⟩,(R Z1320 u122 122),(R (R Z2059 u100 100) u112 112),Z2893⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3353,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,(R Z3991 u100 100),Z880,Z880⟩,Z1491,(R u48 Z2385 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3572,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z4070,Z1001,Z1001⟩,(R u96 Z1636 96),Z2607⟩,⟨⟨Z512,Z3778,Z512,Z512⟩,(R Z1187 u32 32),(R u117 Z1881 117),(R u117 Z2787 117)⟩,⟨⟨(R u70 Z667 70),(R Z3915 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1362,(R u46 Z2124 46),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3415,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z4011,Z909,Z909⟩,(R u96 Z1522 96),Z2427⟩,⟨⟨(R u65 Z402 65),Z3599,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1057,(R Z4102 u100 100),Z1057,Z1057⟩,Z1694,(R Z2644 u123 123)⟩,⟨⟨Z539,Z3826,Z539,Z539⟩,(R u57 Z1229 57),(R u70 Z1941 70),Z2823⟩,⟨⟨(R u71 Z714 71),Z3935,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1403,(R (R Z2194 u44 44) u59 59),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3467,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z945,Z4030,Z945,Z945⟩,(R u96 Z1562 96),(R Z2511 u53 53)⟩,⟨⟨Z450,Z3656,Z450,Z450⟩,⟨(R u70 Z1100 70),Z4122,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1742 u100 100),(R Z2699 u100 100)⟩,⟨⟨Z578,Z3873,Z578,Z578⟩,Z1280,(R u71 Z1997 71),(R u117 Z2847 117)⟩,⟨⟨(R u96 Z771 96),Z3951,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1419 96),(R (R Z2271 u100 100) u112 112),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3977,Z847,Z847⟩,Z1468,(R u46 Z2339 46)⟩,⟨⟨(R u71 Z301 71),Z3524,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,Z4054,Z978,Z978⟩,(R u96 Z1620 96),Z2571⟩,⟨⟨Z490,Z3746,Z490,Z490⟩,⟨(R u71 Z1148 71),(R Z4155 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1794 u100 100),Z2768⟩,⟨⟨(R Z630 u69 69),Z3901,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1330,(R u57 Z2067 57),Z2903⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3375,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z3995,Z889,Z889⟩,(R u96 Z1508 96),(R u48 Z2390 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3578,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1006,Z4075,Z1006,Z1006⟩,(R u1 Z1644 1),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z522,Z3784,Z522,Z522⟩,Z1196,(R u117 Z1890 117),Z2792⟩,⟨⟨(R Z682 u110 110),Z3919,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1372 u123 123),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3098⟩⟩,⟨⟨⟨Z141,Z3425,Z141,Z141⟩,⟨Z921,Z4015,Z921,Z921⟩,Z1532,(R Z2432 u112 112)⟩,⟨⟨(R Z417 u105 105),Z3632,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1069 6),(R Z4107 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1704,Z2677⟩,⟨⟨(R Z551 u44 44),Z3830,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1246 121),(R Z1952 u110 110),(R u117 Z2834 117)⟩,⟨⟨(R u71 Z723 71),Z3939,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1407 96),Z2203,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3488,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z4034,Z952,Z952⟩,(R u96 Z1566 96),(R u121 Z2523 121)⟩,⟨⟨Z457,Z3697,Z457,Z457⟩,⟨Z1110,Z4128,Z1110,Z1110⟩,Z1746,(R u117 Z2732 117)⟩,⟨⟨Z596,Z3877,Z596,Z596⟩,Z1290,(R u71 Z2003 71),Z2859⟩,⟨⟨(R u1 Z795 1),Z3957,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1431,(R u46 Z2281 46),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3981,Z860,Z860⟩,(R Z1478 u125 125),(R u48 (R u46 Z2343 46) 48)⟩,⟨⟨(R u71 Z309 71),Z3547,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z988,(R Z4060 u60 60),Z988,Z988⟩,(R u96 Z1626 96),Z2583⟩,⟨⟨Z498,Z3759,Z498,Z498⟩,⟨(R u71 Z1155 71),Z4163,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1820 u44 44) u52 52),(R Z2778 u53 53)⟩,⟨⟨(R u6 Z641 6),Z3905,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1339,(R u57 Z2076 57),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3382,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z4001,Z896,Z896⟩,Z1512,Z2399⟩,⟨⟨(R u1 Z370 1),Z3585,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1034 117),Z4080,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u1 Z1656 1),Z2624⟩,⟨⟨Z527,Z3791,Z527,Z527⟩,(R u96 Z1204 96),Z1905,Z2797⟩,⟨⟨(R u7 Z694 7),Z3925,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1377,(R (R Z2169 u110 110) u122 122),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3434,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z928,(R Z4020 u100 100),Z928,Z928⟩,Z1547,(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨Z431,Z3641,Z431,Z431⟩,⟨(R u6 Z1076 6),(R Z4112 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1715,Z2684⟩,⟨⟨Z556,Z3837,Z556,Z556⟩,(R u121 Z1255 121),(R u7 Z1968 7),Z2838⟩,⟨⟨(R u71 Z730 71),Z3943,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1411,(R (R Z2219 u105 105) u123 123),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3500,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,Z4039,Z957,Z957⟩,Z1571,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z466,Z3710,Z466,Z466⟩,⟨(R u7 Z1120 7),Z4133,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,(R u117 Z2742 117)⟩,⟨⟨Z607,Z3881,Z607,Z607⟩,(R Z1294 u58 58),(R u48 Z2016 48),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z808 1),Z3961,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1445,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3985,Z872,Z872⟩,Z1486,(R u46 Z2354 46)⟩,⟨⟨(R u71 Z313 71),Z3566,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,(R Z4065 u100 100),Z995,Z995⟩,(R u96 Z1632 96),(R Z2591 u122 122)⟩,⟨⟨Z504,Z3763,Z504,Z504⟩,⟨Z1167,Z4167,Z1167,Z1167⟩,(R (R Z1824 u44 44) u52 52),(R u117 Z2783 117)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3909,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1347 u59 59),(R u57 Z2083 57),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3388,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z4007,Z902,Z902⟩,Z1517,Z2421⟩,⟨⟨(R u1 Z383 1),Z3593,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u117 Z1043 117),Z4086,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u65 Z1679 65),Z2639⟩,⟨⟨Z532,Z3818,Z532,Z532⟩,(R u57 Z1220 57),(R u6 Z1924 6),Z2812⟩,⟨⟨(R u7 Z703 7),Z3931,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1398 u32 32) u60 60),Z2188,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3441,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z935,Z4025,Z935,Z935⟩,Z1553,(R u57 Z2496 57)⟩,⟨⟨Z442,Z3651,Z442,Z442⟩,⟨(R u70 Z1093 70),Z4117,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,(R Z2694 u100 100)⟩,⟨⟨Z569,Z3854,Z569,Z569⟩,(R u121 Z1261 121),(R u71 Z1988 71),(R u117 Z2843 117)⟩,⟨⟨(R u48 Z746 48),Z3947,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1415,Z2253,Z3257⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3509,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z965,(R Z4045 u60 60),Z965,Z965⟩,Z1576,Z2560⟩,⟨⟨Z473,Z3716,Z473,Z473⟩,⟨(R u7 Z1127 7),Z4138,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1763,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z613,Z3885,Z613,Z613⟩,Z1312,Z2023,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z826 65),Z3967,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1453 u61 61),(R (R (R Z2327 u105 105) u110 110) u125 125),(R u96 Z3308 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z835 65),(R Z3974 u60 60),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1462,(R u48 (R u46 Z2333 46) 48)⟩,⟨⟨(R u7 Z295 7),Z3517,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z975 u52 52),(R Z4051 u100 100),(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1616 96),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z481,Z3724,Z481,Z481⟩,⟨(R u71 Z1142 71),Z4151,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,Z2765⟩,⟨⟨Z625,Z3898,Z625,Z625⟩,(R Z1321 u122 122),(R Z2060 u100 100),Z2894⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3357,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,(R Z3992 u100 100),Z882,Z882⟩,Z1499,(R u48 Z2387 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3574,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z4071,Z1002,Z1002⟩,(R u96 Z1637 96),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z516,Z3780,Z516,Z516⟩,(R Z1189 u32 32),(R u117 Z1884 117),(R u117 Z2788 117)⟩,⟨⟨(R u70 Z670 70),(R Z3916 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1365,Z2126,Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3417,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z4012,Z913,Z913⟩,(R u96 Z1523 96),(R Z2429 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3610,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),(R Z4103 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1695,(R Z2646 u123 123)⟩,⟨⟨Z541,Z3827,Z541,Z541⟩,(R u57 Z1231 57),(R u70 Z1944 70),Z2824⟩,⟨⟨(R u71 Z717 71),Z3936,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1404,(R (R Z2195 u44 44) u59 59),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3469,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z947,Z4031,Z947,Z947⟩,(R u96 Z1563 96),(R u121 Z2516 121)⟩,⟨⟨Z451,Z3658,Z451,Z451⟩,⟨(R u70 Z1102 70),Z4123,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1743 u100 100),(R u117 Z2727 117)⟩,⟨⟨Z579,Z3874,Z579,Z579⟩,Z1281,(R u71 Z1999 71),Z2849⟩,⟨⟨(R u96 Z777 96),Z3952,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1420 96),(R (R Z2274 u100 100) u112 112),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3324,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3978,Z854,Z854⟩,Z1471,(R u48 (R u46 Z2340 46) 48)⟩,⟨⟨(R u71 Z302 71),Z3540,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z981,Z4056,Z981,Z981⟩,(R u96 Z1621 96),Z2573⟩,⟨⟨Z493,Z3749,Z493,Z493⟩,⟨(R u71 Z1150 71),Z4156,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1795 u100 100),Z2770⟩,⟨⟨(R Z632 u69 69),Z3902,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1333,(R u57 Z2070 57),Z2906⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3376,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z3996,Z892,Z892⟩,(R u96 Z1509 96),(R u48 Z2392 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3579,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1009,Z4076,Z1009,Z1009⟩,(R u1 Z1649 1),(R Z2620 u59 59)⟩,⟨⟨Z524,Z3786,Z524,Z524⟩,(R u96 Z1198 96),(R u117 Z1892 117),Z2793⟩,⟨⟨Z686,Z3920,Z686,Z686⟩,(R Z1373 u123 123),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z161,Z3427,Z161,Z161⟩,⟨Z924,Z4016,Z924,Z924⟩,Z1534,(R Z2433 u112 112)⟩,⟨⟨Z421,Z3633,Z421,Z421⟩,⟨(R u6 Z1071 6),(R Z4109 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1705,Z2678⟩,⟨⟨(R Z552 u44 44),Z3831,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1249 121),Z1958,(R u117 Z2835 117)⟩,⟨⟨(R u71 Z726 71),Z3940,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1408 96),Z2205,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3491,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z953,(R Z4036 u100 100),Z953,Z953⟩,(R u96 Z1567 96),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z459,Z3703,Z459,Z459⟩,⟨(R u7 Z1113 7),(R Z4129 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1747,(R u117 Z2736 117)⟩,⟨⟨Z599,Z3878,Z599,Z599⟩,(R Z1291 u58 58),(R u71 Z2004 71),Z2862⟩,⟨⟨(R u1 Z798 1),Z3958,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1434,(R u46 Z2283 46),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3982,Z863,Z863⟩,(R Z1479 u125 125),(R u48 (R u46 Z2345 46) 48)⟩,⟨⟨(R u71 Z310 71),Z3550,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z989,Z4061,Z989,Z989⟩,(R u96 Z1627 96),Z2586⟩,⟨⟨Z500,Z3760,Z500,Z500⟩,⟨(R u71 Z1156 71),Z4164,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1821 u44 44),(R u117 Z2780 117)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3906,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R Z1344 u59 59),(R u57 Z2078 57),Z2910⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3384,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,Z4002,Z897,Z897⟩,Z1513,Z2401⟩,⟨⟨(R u1 Z373 1),Z3586,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1037 117),Z4081,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u65 Z1670 65),Z2626⟩,⟨⟨Z528,Z3792,Z528,Z528⟩,(R u96 Z1207 96),(R u6 Z1918 6),Z2805⟩,⟨⟨(R u7 Z695 7),Z3926,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1378,Z2170,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3436,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z929,Z4021,Z929,Z929⟩,Z1549,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z433,Z3642,Z433,Z433⟩,⟨(R u70 Z1086 70),Z4113,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1716,Z2686⟩,⟨⟨Z557,Z3839,Z557,Z557⟩,(R u121 Z1257 121),(R u7 Z1976 7),Z2839⟩,⟨⟨(R u71 Z732 71),Z3944,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1412 96),(R (R Z2220 u105 105) u123 123),Z3245⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3501,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z959,Z4041,Z959,Z959⟩,Z1572,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z468,Z3712,Z468,Z468⟩,⟨(R u7 Z1122 7),Z4134,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,(R u117 Z2745 117)⟩,⟨⟨Z609,Z3882,Z609,Z609⟩,(R Z1295 u58 58),Z2017,(R Z2882 u52 52)⟩,⟨⟨(R u1 Z811 1),Z3962,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1450 u61 61),(R (R Z2324 u105 105) u110 110),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3986,Z873,Z873⟩,Z1487,Z2382⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3568,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z4066,Z998,Z998⟩,(R u96 Z1633 96),(R Z2592 u122 122)⟩,⟨⟨Z506,Z3767,Z506,Z506⟩,Z1170,(R (R Z1825 u44 44) u52 52),(R u117 Z2784 117)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3910,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1348 u59 59),Z2086,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3390,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z4008,Z903,Z903⟩,(R u96 Z1518 96),Z2422⟩,⟨⟨(R u1 Z386 1),Z3595,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u117 Z1045 117),(R Z4087 u60 60),(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u65 Z1682 65),(R Z2641 u123 123)⟩,⟨⟨Z533,Z3820,Z533,Z533⟩,(R u57 Z1223 57),(R u46 (R u6 Z1925 6) 46),Z2813⟩,⟨⟨(R u7 Z704 7),Z3932,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1400 u32 32) u60 60),(R (R Z2191 u44 44) u59 59),Z3199⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3443,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z4026,Z937,Z937⟩,(R Z1555 u32 32),(R u57 Z2497 57)⟩,⟨⟨Z443,Z3652,Z443,Z443⟩,⟨(R u70 Z1095 70),Z4119,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,(R Z2696 u100 100)⟩,⟨⟨Z574,Z3861,Z574,Z574⟩,Z1263,(R u71 Z1991 71),(R u117 Z2844 117)⟩,⟨⟨(R u48 Z752 48),Z3948,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1416,Z2259,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3510,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z968,Z4046,Z968,Z968⟩,Z1578,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z474,Z3718,Z474,Z474⟩,⟨(R u7 Z1129 7),Z4139,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1768,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z616,Z3886,Z616,Z616⟩,(R Z1317 u122 122),(R u48 Z2025 48),Z2886⟩,⟨⟨(R u65 Z828 65),Z3968,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1454 u61 61),(R (R Z2328 u105 105) u125 125),(R Z3311 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470805 ok2470805)
