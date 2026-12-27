import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2470730 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 15436226662) (lf 29139809902627) (lf 29139809902627)) (lf 4228341815) (lf 69825364451359)) (node (node (lf 1302663) (lf 3473729) (lf 1302663) (lf 1302663)) (node (lf 10920940892388331913224) (lf 119861129461846) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 125908377247941) (lf 130857454854310)) (node (node (lf 30238650343447) (lf 3506535) (lf 30238650343447) (lf 30238650343447)) (lf 16040452263) (lf 7449862223) (lf 8523735119)) (node (node (lf 4093911069) (lf 14227767301) (lf 4093911069) (lf 4093911069)) (lf 105015777091763) (lf 122610110882003) (lf 140754468831452))) (node (node (node (lf 73733) (lf 3522847) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 136349643374616) (lf 125905692598437) (lf 125905692598437)) (lf 96114251522628260181950494) (lf 2883678)) (node (node (lf 1543675923) (lf 3424585) (lf 1543675923) (lf 1543675923)) (node (lf 32438613270563) (lf 138553901154406) (lf 32438613270563) (lf 32438613270563)) (lf 98531217821735768159698950) (lf 8121032805)) (node (node (lf 118209782210711) (lf 3506547) (lf 118209782210711) (lf 118209782210711)) (lf 3691421747) (lf 6107619411) (lf 1657385143260479536)) (node (node (lf 2214846487) (lf 1187847) (lf 2214846487) (lf 2214846487)) (lf 136901614297269) (lf 136903762026649) (lf 141304358756543))) (node (node (node (lf 1630343) (lf 3506473) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 116560312827956) (lf 56628540203047) (lf 56628540203047)) (lf 175925887369248) (lf 55531981545509)) (node (node (lf 14161207443) (lf 3539285) (lf 14161207443) (lf 14161207443)) (lf 7315365933) (lf 1663051) (lf 136355080093864)) (node (node (lf 119307280507029) (lf 3375485) (lf 119307280507029) (lf 119307280507029)) (lf 33538661834773) (lf 1744981) (lf 25233924200)) (node (node (lf 12819095703) (lf 14362402902) (lf 12819095703) (lf 12819095703)) (lf 67624193450027) (lf 122610245001371) (lf 3260675))) (node (node (node (lf 1679505) (lf 3424567) (lf 1679505) (lf 1679505)) (node (lf 8486322024707362447494) (lf 139650191573046) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14161633475) (lf 1892455)) (node (node (lf 99516071190675) (lf 3440993) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 7315497035) (lf 8389500973)) (node (node (lf 50031738724379) (lf 1089543) (lf 50031738724379) (lf 50031738724379)) (lf 101716973625493) (lf 121510330671253) (lf 8523833435)) (node (node (lf 2885984291) (lf 11275477032) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 1135028616763703452) (lf 3178765)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 16912621692) (lf 29140078370853) (lf 29140078370853)) (lf 4228309039) (lf 122610245099727)) (node (node (lf 1695903) (lf 3391811) (lf 1695903) (lf 1695903)) (node (lf 128105521160359) (lf 138552827412566) (lf 128105521160359) (lf 128105521160359)) (lf 8412670172895966150788) (lf 130857387475110)) (node (node (lf 47832447049751) (lf 3342703) (lf 47832447049751) (lf 47832447049751)) (lf 3288719401) (lf 16040714443) (lf 13503584176538181550126)) (node (node (lf 10537361557) (lf 14630469637) (lf 10537361557) (lf 10537361557)) (lf 105015777091735) (lf 122610110881943) (lf 1153060608667254972))) (node (node (node (lf 1122437) (lf 3195173) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 100066832859176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139650796011694) (lf 23623090208)) (node (node (lf 1812127763) (lf 3162443) (lf 1812127763) (lf 1812127763)) (node (lf 11611234467) (lf 139654889193596) (lf 11611234467) (lf 11611234467)) (lf 127008023109831) (lf 66527500738601)) (node (node (lf 7896026205551489900678) (lf 3408249) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959873587) (lf 6107586579) (lf 202317388120112)) (node (node (lf 6375596059) (lf 10201653272) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 136354006204568) (lf 140754602934462))) (node (node (node (lf 684626317392527492) (lf 3244331) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 100616656707747) (lf 126455917625396) (lf 100616656707747) (lf 100616656707747)) (lf 5570601027) (lf 13134550210374361710628)) (node (node (lf 29138736029715) (lf 3473751) (lf 29138736029715) (lf 29138736029715)) (lf 12684992683) (lf 1486230763086635074) (lf 15906463915)) (node (node (lf 119307817394325) (lf 3473789) (lf 119307817394325) (lf 119307817394325)) (lf 1387141674136125460) (lf 1531270608053633044) (lf 141303956185305)) (node (node (lf 1318945) (lf 15301927012) (lf 1318945) (lf 1318945)) (lf 94905178124558541550600218) (lf 999920078253801626) (lf 3350935))) (node (node (node (lf 1417373) (lf 3359035) (lf 1417373) (lf 1417373)) (node (lf 22542605918217) (lf 15301640250) (lf 22542605918217) (lf 22542605918217)) (lf 6778560579) (lf 56631493189671)) (node (node (lf 117110136283283) (lf 3539297) (lf 117110136283283) (lf 117110136283283)) (lf 7449468971) (lf 14832738507) (lf 16980484325)) (node (node (lf 10404368998033204142098) (lf 1089553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 828761849185206420) (lf 990909030104334484) (lf 2072701)) (node (node (lf 3422871587) (lf 12215001142) (lf 3422871587) (lf 3422871587)) (lf 8389107757) (lf 6376087639) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3473689) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 98966247473176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341855) (lf 140202699612319)) (node (node (lf 139273) (lf 3227973) (lf 139273) (lf 139273)) (node (lf 128105521160329) (lf 136354072559706) (lf 128105521160329) (lf 128105521160329)) (lf 6912794691) (lf 7047274597)) (node (node (lf 100615582834835) (lf 3457393) (lf 100615582834835) (lf 100615582834835)) (lf 3288703017) (lf 8781650092566125297862) (lf 17114718415)) (node (node (lf 12684894365) (lf 15435874309) (lf 12684894365) (lf 12684894365)) (lf 105015642742935) (lf 999917878962176198) (lf 69826438225983))) (node (node (node (lf 1105927) (lf 3211559) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 119858042454056) (lf 30239321546787) (lf 30239321546787)) (lf 4228358177) (lf 6778806307)) (node (node (lf 5570256915) (lf 3391821) (lf 5570256915) (lf 5570256915)) (lf 3288703019) (lf 1035945575865442438) (lf 860201)) (node (node (lf 13745439023113) (lf 3506553) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 14295916739) (lf 811091)) (node (node (lf 86441664369572614550798358) (lf 12080701492) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 833265998702641304) (lf 12765570287405265141786) (lf 17249059068))) (node (node (node (lf 630801) (lf 3375413) (lf 630801) (lf 630801)) (node (lf 127005875314855) (lf 12214288438) (lf 127005875314855) (lf 127005875314855)) (lf 6644359235) (lf 130307766132901)) (node (node (lf 46732801122323) (lf 3391835) (lf 46732801122323) (lf 46732801122323)) (lf 15906250925) (lf 14698520779) (lf 130857723052202)) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447603) (lf 119311307530437) (lf 140754200363224)) (node (node (lf 2214830105) (lf 16644104312) (lf 2214830105) (lf 2214830105)) (lf 4094124085) (lf 139103053766869) (lf 3514795))) (node (node (node (lf 253969) (lf 3195197) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 17046683706) (lf 26940786647049) (lf 26940786647049)) (lf 5704884293) (lf 108202919607636519910162470)) (node (node (lf 117110136348821) (lf 3424613) (lf 117110136348821) (lf 117110136348821)) (lf 11879702699) (lf 15906611405) (lf 16980484269)) (node (node (lf 86871888846994) (lf 11274616837) (lf 86871888846994) (lf 86871888846994)) (lf 30239992635415) (lf 52232641470487) (lf 208915598884924)) (node (node (lf 11208532131) (lf 14228267092) (lf 11208532131) (lf 11208532131)) (lf 95509714816837451367415836) (lf 6376054863) (lf 3244303)))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 117657945423896) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 1004422578034032798)) (node (node (lf 1319057) (lf 3260743) (lf 1319057) (lf 1319057)) (node (lf 8560118005452542083208) (lf 136354743648356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47834057990211) (lf 7047274537)) (node (node (lf 118209782161559) (lf 3359091) (lf 118209782161559) (lf 118209782161559)) (lf 97318457409680) (lf 5839167571) (lf 1144045712428351662)) (node (node (lf 14832607389) (lf 16912449541) (lf 14832607389) (lf 14832607389)) (lf 855785096552431766) (lf 999917328870719638) (lf 14093884496544365527102))) (node (node (node (lf 581639) (lf 3375401) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 138549740404776) (lf 56628540153895) (lf 56628540153895)) (lf 175926021685296) (lf 1876069)) (node (node (lf 12013707411) (lf 3391829) (lf 12013707411) (lf 12013707411)) (lf 4094042157) (lf 1477237857080344584) (lf 136904835915945)) (node (node (lf 1261021641035644936) (lf 3219847) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12282388643) (lf 14430134419) (lf 1728691)) (node (node (lf 14966595743) (lf 1105978) (lf 14966595743) (lf 14966595743)) (lf 1116994424494424216) (lf 122610379350227) (lf 3187075))) (node (node (node (lf 630829) (lf 3506485) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 125356540198966) (lf 127005875364007) (lf 127005875364007)) (lf 13624713411) (lf 129757943210148)) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (lf 8707709976289488486564) (lf 14698504387) (lf 8389501029)) (node (node (lf 7969822190145161576584) (lf 3506559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996995733) (lf 117112149942421) (lf 1153058409375531192)) (node (node (lf 88521290481808) (lf 17046757502) (lf 88521290481808) (lf 88521290481808)) (lf 33539064504365) (lf 139103053717709) (lf 3211529))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920940892388331929636) (lf 126458065109076) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 97926681115943859833552900) (lf 131407277777095)) (node (node (lf 7822230220957683957892) (lf 3359079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11745452199) (lf 6375989323) (lf 1957999)) (node (node (lf 2214830107) (lf 12214255621) (lf 2214830107) (lf 2214830107)) (lf 1396149973036711958) (lf 1540282755446358038) (lf 141304224653533)) (node (node (lf 12013854883) (lf 14630920282) (lf 12013854883) (lf 12013854883)) (lf 138551150149804) (lf 8523603999) (lf 3522835))))) (node (node (node (node (node (lf 286725) (lf 3162391) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 16643981329) (lf 55528088969251) (lf 55528088969251)) (lf 4228341807) (lf 69825364418639)) (node (node (lf 1433735) (lf 3506497) (lf 1433735) (lf 1433735)) (node (lf 101716168335525) (lf 125358687682646) (lf 101716168335525) (lf 101716168335525)) (lf 954875284410613892) (lf 1071984270166769830)) (node (node (lf 47830836387863) (lf 3539303) (lf 47830836387863) (lf 47830836387863)) (lf 16040583343) (lf 14966989007) (lf 8523735087)) (node (node (lf 4093878293) (lf 14228168788) (lf 4093878293) (lf 4093878293)) (lf 101717107957927) (lf 119311441748167) (lf 140754468831420))) (node (node (node (lf 172037) (lf 3359011) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 138548666662936) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833775) (lf 23623090208)) (node (node (lf 1812111379) (lf 3457353) (lf 1812111379) (lf 1812111379)) (node (lf 1342097980676988962) (lf 139653412798566) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 118211393151171) (lf 860261)) (node (node (lf 6715326495144419672198) (lf 3539315) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959857203) (lf 5839151171) (lf 1657385143260479536)) (node (node (lf 4228128799) (lf 1105937) (lf 4228128799) (lf 4228128799)) (lf 101717107875993) (lf 136354006221012) (lf 140203773386943))) (node (node (node (lf 1122313) (lf 3522857) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 117659824472116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1597507) (lf 59930162274341)) (node (node (lf 12013756563) (lf 3359063) (lf 12013756563) (lf 12013756563)) (lf 90673421238059478307651620) (lf 43435877294147) (lf 136355080077480)) (node (node (lf 119307817394327) (lf 3391869) (lf 119307817394327) (lf 119307817394327)) (lf 29140480991253) (lf 46734814781461) (lf 3080313)) (node (node (lf 14966579351) (lf 14630469639) (lf 14966579351) (lf 14966579351)) (lf 94902964506261946789871642) (lf 120410684874907) (lf 3285391))) (node (node (node (lf 1286277) (lf 3473719) (lf 1286277) (lf 1286277)) (node (lf 8486322024707295297670) (lf 14227767354) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 945866985711370435) (lf 57731273482279)) (node (node (lf 117108257235091) (lf 3473761) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 7315497029) (lf 68726792429645)) (node (node (lf 50031738740763) (lf 1106053) (lf 50031738740763) (lf 50031738740763)) (lf 103915996881045) (lf 990910679573217476) (lf 8523833403)) (node (node (lf 3422855203) (lf 12080021521) (lf 3422855203) (lf 3422855203)) (lf 4094074925) (lf 1135028616763637916) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 17046683665) (lf 55528357437477) (lf 55528357437477)) (lf 4228309023) (lf 140202699612375)) (node (node (lf 1695919) (lf 3424579) (lf 1695919) (lf 1695919)) (node (lf 128104447402121) (lf 139652339056726) (lf 128104447402121) (lf 128104447402121)) (lf 1026937276964839556) (lf 1908841)) (node (node (lf 84022336846697872777953286) (lf 3375473) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3288719401) (lf 14966972615) (lf 17114718439)) (node (node (lf 12684861595) (lf 14630821978) (lf 12684861595) (lf 12684861595)) (lf 105015642841255) (lf 122609976631495) (lf 2089087))) (node (node (node (lf 1220741) (lf 3227941) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 11274764328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139650796011678) (lf 2883616)) (node (node (lf 3422740499) (lf 3195211) (lf 3422740499) (lf 3422740499)) (lf 11745452195) (lf 963883583311200390) (lf 7047258153)) (node (node (lf 7896026205551422750854) (lf 3424633) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405347) (lf 102157552558725185994768402) (lf 1007715)) (node (node (lf 4228112407) (lf 11274616839) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 1794139) (lf 1153061708313116862))) (node (node (node (lf 756683911430455428) (lf 3260715) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127004935774371) (lf 136351522422836) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 13134568224772871192612)) (node (node (lf 46730922074131) (lf 3490135) (lf 46730922074131) (lf 46730922074131)) (lf 15906218155) (lf 1486237360290627659) (lf 16040681643)) (node (node (lf 119307280490633) (lf 3506557) (lf 119307280490633) (lf 119307280490633)) (lf 1387137825643986964) (lf 1531270608053633044) (lf 141303956185273)) (node (node (lf 2214846489) (lf 15435874311) (lf 2214846489) (lf 2214846489)) (lf 94905178115550791936065562) (lf 990912328639266970) (lf 3416479))) (node (node (node (lf 1679517) (lf 3391803) (lf 1679517) (lf 1679517)) (node (lf 57727112241189) (lf 15435874362) (lf 57727112241189) (lf 57727112241189)) (lf 46734412128323) (lf 61029808136231)) (node (node (lf 99516339658901) (lf 3309923) (lf 99516339658901) (lf 99516339658901)) (lf 4228243495) (lf 15906480331) (lf 15906676941)) (node (node (lf 120407194837147) (lf 1187973) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 990910679573102740) (lf 68727732019261)) (node (node (lf 6644097059) (lf 475153) (lf 6644097059) (lf 6644097059)) (lf 8389107741) (lf 6376087631) (lf 3326221)))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 100065759117336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148527) (lf 140202699579599)) (node (node (lf 270353) (lf 3162439) (lf 270353) (lf 270353)) (node (lf 6789194545579406164104) (lf 138553095848026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5839118407) (lf 57731273498665)) (node (node (lf 118207768879251) (lf 3482023) (lf 118207768879251) (lf 118207768879251)) (lf 401453) (lf 14027440272) (lf 17114718383)) (node (node (lf 14832378013) (lf 15436128358) (lf 14832378013) (lf 14832378013)) (lf 855785096552530086) (lf 999917878962176150) (lf 1720444884832075870))) (node (node (node (lf 73735) (lf 3227943) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 125355600674856) (lf 56627600613411) (lf 56627600613411)) (lf 4228259873) (lf 6913024067)) (node (node (lf 82814444134824463330082835) (lf 3440973) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3020251173) (lf 4765294601) (lf 8121032745)) (node (node (lf 18143619768329) (lf 3539321) (lf 18143619768329) (lf 18143619768329)) (lf 12282405043) (lf 14295916691) (lf 811059)) (node (node (lf 10805829787) (lf 12214255623) (lf 10805829787) (lf 10805829787)) (lf 1116994424628740264) (lf 12765696389844703002650) (lf 17249059064))) (node (node (node (lf 237573) (lf 3391797) (lf 237573) (lf 237573)) (node (lf 100617059360931) (lf 116560447045686) (lf 100617059360931) (lf 100617059360931)) (lf 6644392003) (lf 128108474179749)) (node (node (lf 29139004497941) (lf 3490139) (lf 29139004497941) (lf 29139004497941)) (lf 12684992677) (lf 120410416439491) (lf 15839346858)) (node (node (lf 7969714099905612644488) (lf 3408255) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740197) (lf 119311307530389) (lf 140754200363192)) (node (node (lf 270365) (lf 16912449543) (lf 270365) (lf 270365)) (lf 4094124077) (lf 121510733455517) (lf 3547567))) (node (node (node (lf 385041) (lf 3277117) (lf 385041) (lf 385041)) (node (lf 57727649128485) (lf 117661971955796) (lf 57727649128485) (lf 57727649128485)) (lf 6778626117) (lf 13208337187768711561254)) (node (node (lf 6641530511650192507012) (lf 3457381) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702695) (lf 8707854109071898132676) (lf 139104127590605)) (node (node (lf 119857237680274) (lf 11275378728) (lf 119857237680274) (lf 119857237680274)) (lf 34638307581975) (lf 52232641372183) (lf 1711436586065690684)) (node (node (lf 11476967587) (lf 14362001425) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 8523604055) (lf 3260687)))) (node (node (node (node (lf 1597603) (lf 3244315) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 119856968712216) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 1144036915530088606)) (node (node (lf 1450129) (lf 3342663) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123400) (lf 138553766936676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151012419) (lf 8121032807)) (node (node (lf 100615985488019) (lf 3391859) (lf 100615985488019) (lf 100615985488019)) (lf 97318457376912) (lf 6107603027) (lf 7449976881)) (node (node (lf 8117414157133615939732) (lf 16912523388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855784546461073558) (lf 136903762043093) (lf 1720444884026638398))) (node (node (node (lf 1122439) (lf 3408169) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 139649252048936) (lf 30239724199971) (lf 30239724199971)) (lf 175926021685280) (lf 57731139264549)) (node (node (lf 14161191059) (lf 3424597) (lf 14161191059) (lf 14161191059)) (lf 7315267629) (lf 1477237857080344584) (lf 136904835899561)) (node (node (lf 1261025489527685128) (lf 3277179) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12282388627) (lf 14698569923) (lf 1720498)) (node (node (lf 10671579287) (lf 14227767303) (lf 10671579287) (lf 10671579287)) (lf 34638710399027) (lf 122610379350219) (lf 3195139))) (node (node (node (lf 9887797121271134814212) (lf 3522869) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6715398561535624495238) (lf 126456051843126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14161584323) (lf 127558718357668)) (node (node (lf 83417800140907063963435012) (lf 3342687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1433647) (lf 981897982156300482) (lf 7315693645)) (node (node (lf 7969822190145161560200) (lf 3539327) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99517816152213) (lf 121510599237829) (lf 8523849851)) (node (node (lf 88521156264080) (lf 10200743953) (lf 88521156264080) (lf 88521156264080)) (lf 33539064504349) (lf 139103053717661) (lf 3227913))) (node (node (node (lf 1302673) (lf 3375425) (lf 1302673) (lf 1302673)) (node (lf 89464347790445215167578120) (lf 136353669906516) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 117111747289283) (lf 128108608413863)) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (lf 12819226795) (lf 7449731147) (lf 8523735143)) (node (node (lf 1946378261) (lf 12214902838) (lf 1946378261) (lf 1946378261)) (lf 1396146124410372118) (lf 1540278906820018198) (lf 141304224653501)) (node (node (lf 12013887651) (lf 15301640209) (lf 12013887651) (lf 12013887651)) (lf 138551150149788) (lf 52232909938767) (lf 3178773))))) (node (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 16644186232) (lf 29140078338083) (lf 29140078338083)) (lf 4228341791) (lf 69825364418591)) (node (node (lf 1695879) (lf 3522881) (lf 1695879) (lf 1695879)) (node (lf 92919941079177) (lf 126458199326806) (lf 92919941079177) (lf 92919941079177)) (lf 1026932878448541828) (lf 127558852591782)) (node (node (lf 47832447000599) (lf 3342701) (lf 47832447000599) (lf 47832447000599)) (lf 8781505959783715651750) (lf 13893198023) (lf 69826438291535)) (node (node (lf 10478020867438799962132) (lf 14362001413) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 101717107957911) (lf 119311441748119) (lf 140754468700348))) (node (node (node (lf 303109) (lf 3391779) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 139648178307096) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833759) (lf 23623090208)) (node (node (lf 3422724115) (lf 3490121) (lf 3422724115) (lf 3422724115)) (node (lf 1342104577880981547) (lf 138555109113976) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 127007486173379) (lf 7047258153)) (node (node (lf 7895918115861830975622) (lf 3252619) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187619) (lf 5839151123) (lf 202317522370608)) (node (node (lf 6375612447) (lf 1187975) (lf 6375612447) (lf 6375612447)) (lf 136901614297257) (lf 119311374647448) (lf 140754603065566))) (node (node (node (lf 2751668233) (lf 3162411) (lf 2751668233) (lf 2751668233)) (node (lf 88859811084653856798556166) (lf 119858847760436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4765294659) (lf 13134568226422340206660)) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686315) (lf 50033081294923) (lf 16040960203)) (node (node (lf 119307280507017) (lf 3416479) (lf 119307280507017) (lf 119307280507017)) (lf 33538661720085) (lf 186922681647172) (lf 25233924200)) (node (node (lf 14966841503) (lf 14630838362) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550665770) (lf 999920078253867210) (lf 3293443))) (node (node (node (lf 1417349) (lf 3506487) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 14362001466) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 57731273252903)) (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (lf 3154468903) (lf 1495254455082893380) (lf 68726792429613)) (node (node (lf 50031738707987) (lf 139269) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163571364) (lf 990910679573217428) (lf 8255135803)) (node (node (lf 6644080675) (lf 12080783412) (lf 6644080675) (lf 6644080675)) (lf 4094074909) (lf 1135028616360984732) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 17046839422) (lf 55528894308389) (lf 55528894308389)) (lf 8523341879) (lf 122610245099679)) (node (node (lf 927837191354318982) (lf 3490115) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160357) (lf 125358956118106) (lf 128105521160357) (lf 128105521160357)) (lf 1630279) (lf 7047274597)) (node (node (lf 84023517438318590189256710) (lf 3408241) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 401455) (lf 16040714439) (lf 16040911055)) (node (node (lf 14832345243) (lf 15301640197) (lf 14832345243) (lf 14832345243)) (lf 105015642841239) (lf 122609976631447) (lf 69827243663455))) (node (node (node (lf 1351813) (lf 3309861) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 116559507521576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139650795946142) (lf 6913040483)) (node (node (lf 5570224147) (lf 3244363) (lf 5570224147) (lf 5570224147)) (lf 95669055742114) (lf 1035941177349128326) (lf 991337)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 14430150867) (lf 1007699)) (node (node (lf 6375596055) (lf 11275395112) (lf 6375596055) (lf 6375596055)) (lf 136901614280857) (lf 52232909905947) (lf 140203706269886))) (node (node (node (lf 237585) (lf 3309867) (lf 237585) (lf 237585)) (node (lf 100617059377319) (lf 138550545711156) (lf 100617059377319) (lf 100617059377319)) (lf 5033746499) (lf 13134568226422339960868)) (node (node (lf 29139004465171) (lf 3539287) (lf 29139004465171) (lf 29139004465171)) (lf 11879686309) (lf 13893214411) (lf 15973843146)) (node (node (lf 119307817394313) (lf 3539325) (lf 119307817394313) (lf 119307817394313)) (lf 11363464594523139899412) (lf 186922681532436) (lf 141303956054201)) (node (node (lf 270367) (lf 15436144742) (lf 270367) (lf 270367)) (lf 94905178124557991190806554) (lf 999919527894007962) (lf 3449251))) (node (node (node (lf 1679533) (lf 3440955) (lf 1679533) (lf 1679533)) (node (lf 26940786663433) (lf 16643981370) (lf 26940786663433) (lf 26940786663433)) (lf 55530505150531) (lf 13208364209916567371846)) (node (node (lf 117108525703317) (lf 3375461) (lf 117108525703317) (lf 117108525703317)) (lf 7449468967) (lf 14832738501) (lf 15906676909)) (node (node (lf 120407060603027) (lf 10200743941) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 1761367) (lf 208915598884972)) (node (node (lf 6644129827) (lf 1187898) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 8523604059) (lf 3162383)))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 10201022488) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148511) (lf 140202699579551)) (node (node (lf 401425) (lf 3211591) (lf 401425) (lf 401425)) (node (lf 8560118009301034123428) (lf 139652607492186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6912860231) (lf 8121032807)) (node (node (lf 100615985504407) (lf 3506545) (lf 100615985504407) (lf 100615985504407)) (lf 401449) (lf 14027423888) (lf 140203773452495)) (node (node (lf 12684861589) (lf 16643981317) (lf 12684861589) (lf 12684861589)) (lf 855785096552530070) (lf 972895731106496662) (lf 1720444884832075838))) (node (node (node (lf 188423) (lf 3260711) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 126455112319016) (lf 30239724216359) (lf 30239724216359)) (lf 4094042145) (lf 6913024035)) (node (node (lf 10134659219) (lf 3342675) (lf 10134659219) (lf 10134659219)) (lf 4094009387) (lf 180326886850628) (lf 136904835916005)) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (lf 12148170915) (lf 14698602707) (lf 679987)) (node (node (lf 10805829783) (lf 12214919222) (lf 10805829783) (lf 10805829783)) (lf 1116994424628740248) (lf 12765696389844702937114) (lf 17249042680))) (node (node (node (lf 368645) (lf 3424565) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 117659958689846) (lf 127005338427555) (lf 127005338427555)) (lf 97322144410151951708749891) (lf 130307497435301)) (node (node (lf 46731190542357) (lf 3211615) (lf 46731190542357) (lf 46731190542357)) (lf 15906218149) (lf 13893198019) (lf 15973564586)) (node (node (lf 7969822190145161576596) (lf 3441023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973740181) (lf 121510330785989) (lf 140754200232120)) (node (node (lf 270361) (lf 16912539772) (lf 270361) (lf 270361)) (lf 4094124061) (lf 139103053766861) (lf 3383707))) (node (node (node (lf 647185) (lf 3277119) (lf 647185) (lf 647185)) (node (lf 57727112224777) (lf 119860995244116) (lf 57727112224777) (lf 57727112224777)) (lf 6778691653) (lf 13208364209916567142438)) (node (node (lf 7822122132367603810436) (lf 3506533) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819243183) (lf 1695823) (lf 139104127590573)) (node (node (lf 119857371898002) (lf 12080021509) (lf 119857371898002) (lf 119857371898002)) (lf 11437260579116744491030) (lf 1540282755446358086) (lf 1711436586065690684)) (node (node (lf 12013838499) (lf 14362484822) (lf 12013838499) (lf 12013838499)) (lf 139100905971869) (lf 6376054815) (lf 3293455)))) (node (node (node (node (lf 873787397950718084) (lf 3277083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 125354526933016) (lf 125906229436579) (lf 125906229436579)) (lf 69823216672815) (lf 1144036915530023070)) (node (node (lf 1712273) (lf 3375433) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034107016) (lf 139653278580836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687883331) (lf 66527500754985)) (node (node (lf 118208171532435) (lf 3424627) (lf 118208171532435) (lf 118208171532435)) (lf 97318323159184) (lf 5704933443) (lf 7449944113)) (node (node (lf 1302559) (lf 17046683653) (lf 1302559) (lf 1302559)) (lf 101717107974313) (lf 119311441764505) (lf 141304358887647))) (node (node (node (lf 1237127) (lf 3424553) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 100067638165556) (lf 56628003266595) (lf 56628003266595)) (lf 1441185969645944864) (lf 59930162520133)) (node (node (lf 10403111059) (lf 3473749) (lf 10403111059) (lf 10403111059)) (lf 4094009381) (lf 180326886850568) (lf 136355080093924)) (node (node (lf 1261025489527668744) (lf 3309947) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 819754100241744018) (lf 14698569875) (lf 2039929)) (node (node (lf 12819095707) (lf 14228185172) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 121510733439179) (lf 3219847))) (node (node (node (lf 1286289) (lf 3359031) (lf 1286289) (lf 1286289)) (node (lf 8486285992611741450374) (lf 136351656640566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624729795) (lf 129757741613220)) (node (node (lf 83418980732527781374738436) (lf 3375457) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719403) (lf 1679437) (lf 7315693613)) (node (node (lf 1269787) (lf 57349) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 121510599237781) (lf 8389615707)) (node (node (lf 1335331) (lf 10201735192) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 1135028616763703500) (lf 3260681))) (node (node (node (lf 1433745) (lf 3408193) (lf 1433745) (lf 1433745)) (node (lf 10920940888539839889416) (lf 138552693194836) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125907840311491) (lf 131407143297191)) (node (node (lf 30238247673875) (lf 3424615) (lf 30238247673875) (lf 30238247673875)) (lf 16040452267) (lf 6375989319) (lf 7449927759)) (node (node (lf 4093878299) (lf 475141) (lf 4093878299) (lf 4093878299)) (lf 1396149973036613654) (lf 1540282755446259734) (lf 141304224522429)) (node (node (lf 801734203301724323) (lf 15302008932) (lf 801734203301724323) (lf 801734203301724323)) (lf 138551150084252) (lf 69825364451415) (lf 3195157))))) (node (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 16912449553) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 105785658223678075989245982)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 128104447402149) (lf 136353804124246) (lf 128104447402149) (lf 128104447402149)) (lf 1026937276495052932) (lf 1071984270166769830)) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (lf 1450033) (lf 14966972619) (lf 69826438291503)) (node (node (lf 10805813403) (lf 14362386518) (lf 10805813403) (lf 10805813403)) (lf 105015777091751) (lf 122610110881991) (lf 139104060407996))) (node (node (node (lf 565253) (lf 3178789) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 98967321215016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015575691422) (lf 23623090208)) (node (node (lf 5570207763) (lf 3539273) (lf 5570207763) (lf 5570207763)) (node (lf 11745468587) (lf 139654620758136) (lf 11745468587) (lf 11745468587)) (lf 127008023044291) (lf 8121032805)) (node (node (lf 7896026202252887867526) (lf 3375481) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3557187603) (lf 6107586627) (lf 202317522337840)) (node (node (lf 2080595991) (lf 10200743943) (lf 2080595991) (lf 2080595991)) (lf 136901614297241) (lf 136354006220952) (lf 140754603065534))) (node (node (node (lf 79790579942186610048679940) (lf 3195179) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 125356405981236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5033730115) (lf 13134568226422340206628)) (node (node (lf 1220629) (lf 3424599) (lf 1220629) (lf 1220629)) (lf 11611234469) (lf 50032947060803) (lf 16040960171)) (node (node (lf 119309428007063) (lf 3441021) (lf 119309428007063) (lf 119309428007063)) (lf 1387141674136125476) (lf 186922681647124) (lf 25233924200)) (node (node (lf 8191210140627843104918) (lf 15301640199) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178124558541550665754) (lf 999920078253867162) (lf 3326211))) (node (node (node (lf 1679493) (lf 3522871) (lf 1679493) (lf 1679493)) (node (lf 26940786663461) (lf 14630469690) (lf 26940786663461) (lf 26940786663461)) (lf 5704818755) (lf 61029808365607)) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (lf 4228243499) (lf 13758980293) (lf 13429788191944442740780)) (node (node (lf 10404224882845128286226) (lf 1187845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571348) (lf 972894631594852500) (lf 13946306041455445753914)) (node (node (lf 2886000675) (lf 12214255633) (lf 2886000675) (lf 2886000675)) (lf 8389107765) (lf 1826911) (lf 3260685)))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 92369177608216) (lf 55528894341157) (lf 55528894341157)) (lf 8523341871) (lf 140202699612367)) (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (node (lf 128104447385737) (lf 126458467762266) (lf 128104447385737) (lf 128104447385737)) (lf 5839052867) (lf 66527500755045)) (node (node (lf 84023517546408279781031942) (lf 3441009) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3288703017) (lf 16040845519) (lf 16040911023)) (node (node (lf 10805813397) (lf 15301910628) (lf 10805813397) (lf 10805813397)) (lf 100617327796375) (lf 122609976533143) (lf 69827243532351))) (node (node (node (lf 1613957) (lf 3162407) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (lf 4228358193) (lf 6778806339)) (node (node (lf 3422773267) (lf 3342667) (lf 3422773267) (lf 3422773267)) (lf 1417261) (lf 1035945575395639430) (lf 8121032745)) (node (node (lf 18143619768341) (lf 3473785) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 14698586323) (lf 1007667)) (node (node (lf 6375858207) (lf 12080021511) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 12765696389844703002698) (lf 141304359002361))) (node (node (node (lf 368657) (lf 3440941) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 139650057355316) (lf 127005338443943) (lf 127005338443943)) (lf 5570617411) (lf 130307766132933)) (node (node (lf 46731190509587) (lf 3359067) (lf 46731190509587) (lf 46731190509587)) (lf 12685025453) (lf 13758980291) (lf 15973843114)) (node (node (lf 119309428007049) (lf 3359103) (lf 119309428007049) (lf 119309428007049)) (lf 1387141674136010772) (lf 121510599237843) (lf 136904835801273)) (node (node (lf 2214830105) (lf 16643981319) (lf 2214830105) (lf 2214830105)) (lf 1548349) (lf 121510733455565) (lf 3482023))) (node (node (node (lf 918828892453732484) (lf 3522875) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128487) (lf 16912449594) (lf 57727649128487) (lf 57727649128487)) (lf 55531042021443) (lf 13208364209916567371814)) (node (node (lf 117110136316053) (lf 3391845) (lf 117110136316053) (lf 117110136316053)) (lf 7449600047) (lf 15906480325) (lf 16980484301)) (node (node (lf 120407194820755) (lf 10201636888) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 52232641470535) (lf 1711436586065690684)) (node (node (lf 87650737709102135901454371) (lf 14227767313) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810909) (lf 6376087583) (lf 3211535)))) (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 116558433779736) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705591) (lf 1144036915530088654)) (node (node (lf 1187977) (lf 3227975) (lf 1187977) (lf 1187977)) (node (lf 8560081976655523119240) (lf 126459138850916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6912925767) (lf 860263)) (node (node (lf 118208171548823) (lf 3539313) (lf 118208171548823) (lf 118208171548823)) (lf 97318524526761) (lf 1728595) (lf 140203773452463)) (node (node (lf 14832345237) (lf 16644087928) (lf 14832345237) (lf 14832345237)) (lf 828762948696850582) (lf 999917878962077846) (lf 1720444884831944766))) (node (node (node (lf 319495) (lf 3309863) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 136350717116456) (lf 56628003282983) (lf 56628003282983)) (lf 1441185969645944864) (lf 13060754226330580041762)) (node (node (lf 10403094675) (lf 3375445) (lf 10403094675) (lf 10403094675)) (lf 3288703013) (lf 180324605132808) (lf 128108608659625)) (node (node (lf 1261025489527685140) (lf 3195259) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12148170899) (lf 14430134467) (lf 1666398938913718322)) (node (node (lf 12819112095) (lf 475143) (lf 12819112095) (lf 12819112095)) (lf 1116994424628641944) (lf 12765696388194831515674) (lf 3162371))) (node (node (node (lf 368669) (lf 3473717) (lf 368669) (lf 368669)) (node (lf 127005875298467) (lf 119858981978166) (lf 127005875298467) (lf 127005875298467)) (lf 13356277955) (lf 129757943210180)) (node (node (lf 46732801155093) (lf 3244383) (lf 46732801155093) (lf 46732801155093)) (lf 15906349229) (lf 14698537163) (lf 1941613)) (node (node (lf 7969822186296669536392) (lf 3473791) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996995749) (lf 121510330785941) (lf 136904768684216)) (node (node (lf 88521290514576) (lf 17046683655) (lf 88521290514576) (lf 88521290514576)) (lf 8389107771) (lf 139103053766813) (lf 3178761))) (node (node (node (lf 647199) (lf 3309887) (lf 647199) (lf 647199)) (node (lf 10920688686960707141640) (lf 125358553464916) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55531042086981) (lf 13208364209366475784230)) (node (node (lf 7822230218758660702340) (lf 3539301) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040468655) (lf 5302214727) (lf 1135037413527748780)) (node (node (lf 1286173) (lf 12080685108) (lf 1286173) (lf 1286173)) (lf 1396149973036711974) (lf 12617996332616565440534) (lf 208915598770236)) (node (node (lf 11476983971) (lf 14630469649) (lf 11476983971) (lf 11476983971)) (lf 103915929829532) (lf 8523604047) (lf 3326223)))) (node (node (node (node (lf 1089541) (lf 3440925) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 126454038577176) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672799) (lf 1144036915261587614)) (node (node (lf 1204243) (lf 3408201) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 7047274537)) (node (node (lf 118209782145171) (lf 3473779) (lf 118209782145171) (lf 118209782145171)) (lf 1466419) (lf 5704933395) (lf 202317522370664)) (node (node (lf 2214846491) (lf 17046741118) (lf 2214846491) (lf 2214846491)) (lf 101717107974297) (lf 136903762043033) (lf 141304358887615))) (node (node (node (lf 1368199) (lf 3457321) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 12080070708) (lf 56628540137507) (lf 56628540137507)) (lf 175926021586976) (lf 59930162520101)) (node (node (lf 12013723795) (lf 3490133) (lf 12013723795) (lf 12013723795)) (lf 7315234853) (lf 180326886834184) (lf 128108541542568)) (node (node (lf 101715094462613) (lf 3342715) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 8043744303020015894674) (lf 25233924200)) (node (node (lf 14966579355) (lf 14362001415) (lf 14966579355) (lf 14966579355)) (lf 67624059232283) (lf 122610245066955) (lf 3227907))) (node (node (node (lf 1417361) (lf 3408183) (lf 1417361) (lf 1417361)) (node (lf 8486322021408760414342) (lf 138550679928886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14161600707) (lf 1062977070777794724)) (node (node (lf 86321931657363) (lf 3408225) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 5167996997) (lf 8389501005)) (node (node (lf 32437539397651) (lf 1105925) (lf 32437539397651) (lf 32437539397651)) (lf 103916265447573) (lf 119311307415701) (lf 8389615675)) (node (node (lf 2617548835) (lf 11274616849) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 995415378645057692) (lf 3293449))) (node (node (node (lf 1695889) (lf 3440961) (lf 1695889) (lf 1695889)) (node (lf 10920940892388331929608) (lf 139652204838996) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 125908377182403) (lf 130857454854342)) (node (node (lf 47830433718291) (lf 3457383) (lf 47830433718291) (lf 47830433718291)) (lf 12819226791) (lf 7449731143) (lf 7449927727)) (node (node (lf 2214830101) (lf 1089594) (lf 2214830101) (lf 2214830101)) (lf 11437260579116744491030) (lf 12617996332616565440534) (lf 139104127525053)) (node (node (lf 1351717) (lf 15435874321) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 69825364451407) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p2470730 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x180c2fe82e3184d0dc60ea8b6506e130ce30987150f492d960118021186520661288bb886e3014c0d3800112ba0dc41b7810f100a1ef440c816703aa03ec4ca8b6507fe0ef45ff8c4f12e9314e3c98c5197322372627c0250046008409e834f188220325b2c99500a6069c000895d06e20dbc08788050f7a20640b48167130a07545b24c4d85fe0232625c8bb189318ac623c7cd11c12c36586894e96cb009c0118021027a203440787cb0f9a214c45c887f11c22de44ba8c47188a166c5b24c4788760f5c4cc87af133a17b43124c4587421d52621c87d188325144294c3f96e61e4a61ec027004230ee34584be987325144774c3795d220e261ac99518671d0c09e89311863239c4094b9d956e1bec5ce437186e22612617cb5911b930b657e87409857217460fc95110f530763e6892a96e72e6c55b4817926a205a57ec92b125a21fa1b8c97903aa008c010813d10161f5442e8afd06e20ffc60e437187fe203c3e6887f034e0dc45b9899907fe30aa60dc7970a021e525b9c8130fa224c440787cd10fe20343e588b910161f544a780270046307c3a1899516e6166c60cc54d13012bf640987d11262203c3e6887f10161f544a7885d034e306c57e8999185210ec200897c95fb306457e899d081a30761bb832912f9306660c899d081a1e5421f82e31839306e0d383731836266440787cd10fe30ae21d8c2987ae25f260dc8130fa224c440787cd10fe202c3ea894f00a62594000895d183e2bf44ce843f0f2e1e5416f8c1a984f01e40b487ef184b24e440c4b7390221f3c41f880d0f96214c01280230eaa1d44611897107562dca611c68b004a0084610c31505012bf64b3895f0f4e1ea430a8afc983f10fc16f8c1d1832267260ec05312ca00044ae87970f2a306e28080790fde1ef440c85ed02d130663d787431329305e36c868d16a530466088850982b15d427f879298271c043c94c118faa253c3cb4c0f8ebe25f2601c0270046300a606c4bb12e2125c128899098171c443d24c09925e301e59a866e980b12040374c038a321522600c54913012ffe19983a107292ff61eb877097f7215c13e8bf98f9e20fa5fbc60917eb135c2e64bf388f6158a5f8c6f500dd2fbe253859897db1d145f5c77117d324a45f3c94512852f962cd875697c7166c3aa4b45968a253a5b1c02700462d8a5f0c52d0b292f7e012802306420d2c5eec37717b72ba44284bd991de19bc3e588fa97af17b43cb4bd58bce164a5b6cb6d04f92e0e5c1883e97a718342cc4bd1979621725e7c6f90d012f365e1834697971f545e4c9270e85216e3e9885a978f2f0445c4bc586962f0e4298bc18f962efe4948742977b2e6c3a14bbb8e8a24a44a2885306952ee6199839d072d2ede3e888be976b15245d9c8f3122622f25d8c34b175f22fc5d6c8e710b12eae44f8ba9928a22e25d3c6fb097e1e545cc889c974b0eac3ab4ba387ce04ba5d0cb2310ad2e7e37d812f0f292e763ca8b9b924e2e664a8894e972f19b45cacb59124d2e4e3248b3f967e1d125c8c92b171f24b44874b8d8c1616625c5c7c302d12e2624a866c970f18b43244b8591462e0e489892e97031ee442282a296ff0cec19c801c906724944194b7d87a20f12434c7d510d12dee3ea89270e892de61918b77804a008c1a54b6d96da20fa5bacb6f10812dce1a5897496e31ad43a84b6f8fa222925b6c7cf125e1d125b5c6e90f052da624f85750a0219b25b3c8c7125a255244bc925112d17ee29085fb093e15d25b2c98116c7146c2a44b618e8a2cf659e88529097146c4c047c3903a1f0c42582a296bf0ccc1d0839696bb0c8c1ee834696b721445acc95111f12d5e276806e96ab11d43244b538c5a191a5a8c1990bc613a427886d2968313a45a04b4f8a5a166c2c9412f8642253c4aa87d50f9a214443d8861069210ec0978378969b196c32c84ef09052d1e2868b4696971c5c286808c9693092c35c8684968f0c0c0464b4592a220e25a1c39b07260e9c0924b4189d61e0259fc8ef167b25144944b3b8212041c56b4b3986ee19bc59bc863166b244c47f4b33818e151a598c347165f07fc32e4b2d817e1cea595c5330e752ca62048078964f031c1a54b25925e1914591c7cf11e52c860828378963f1cb458ec4750a892c6e11c83769633041406b8b178af2151c58acb0d11852c4e27886cc96231f2c4298348961f03442a34b0d8faa22da585c65d0cae1aec1134b0990a22c1e3ea88c30ae92bbe004820f15dd2c1629e853b00392c0e2ea806e96031b3c36a82d709d601ba57fc7af0f512bf6389871101192bee3f787e380b61ef43f14af98f72034457bc7b700112bd626c86d295e70364578c00915df016c3db89350fc12bb61bb8aeb924e2ba64a8885c95cf1a843234ae591f219b2571c6f10dde01ba570c4d70c1e171256fc4170f292b7636c8adb87ce1dba56cc4d308c52b5e11f824115ab002403c87bb12721fba569c7ef00f12b463b68acf8f9a251a566c91912a2249a565c4590d992b2629b853900392b1e1258684958b04642ca4ac384a21a12560c7790ad12afe3508740957b087419b835b003a11fc2b34abb842a0da255cc0ef0acd2ade34a873e956b088c32d4ab38d2a2922558c69514f12abe5578a990d1a2a7a557c6a10d2a2a5a556c171001601ba555c02b016e06240b8807b00dd) (ReplayFast.packedGroup 6 0x26042a488b90f96227c2cf89850042323c2b984b69903265413b872f000225b4012802300420eb41d7897512e20d2c42987cb10760c54358828098ab1a2c01380210b42167c4c089851902300a61ec76d186b2e644a047f78b3e1d5a13bc99504ee00044b687f712ea30d44c28c551879320645c87cb18e7227c25f4c55804a008c1d383af12f225c4190834b10a621643e587d1107622fc61187510b42315261ac00112da167c3aa800112da167c3fb8975004a008c1d383af12f225c4190834b10a61f2c41d8c230ea12f7e32b87790ac509de4ca827719412c364a3876c84ef1fdc4ba800112da009401182770b4226046018c73186a22fc3e589990fa2237c3d78859133a0d3c58685f3086218a213bc27712f22f7c3fb8975004a008c3ab8ca50f5e2674640831f069625f4428840719131f544a7895c99031a2c07d802500420e541cb83ff045e32244b88c8104f909de5ef87f712ea009401183210696214442988550faa1f2c3e6894f107621f44a38ca3133a1ebc13b89990eae25c456e86bb131930664a2883a97bf1fdc4ba800112da009401183a7075e1d2c4bc897106420d2c42888530faa1f2c4a7883b10fa09dc4ce840d17be1e5411782390df21a044c84277804a008418a827706e61ebc60c8438994717cc64e4ca1932a1fdc4ba800112da03ec4c2859f1942328a652cc351331328e651898118e61f2c44f8027004230ec3ab4c73804e00940118c72986b0f9c61a4ca3804e008429685950eae123434584bb113e1f2c4298b7996f225f261ac025004630d2650c00112da167c3fb897501f6009401183a712f20c841a5885110aa21643ea87cd0fa2253c4a388bf004e008c6508b4f0b26260428b854a9943179c64e899d0f5e266464fc3e70ee132762068796993717cc4ae8c9996ce15d264bc92d118d325658a8574992725444614c8f8b4226046018c8b9176311c31047f78fee00044b683ad191630f63a987550b42260460188b90f9630f2645c7f719161d24345800112da0eb407d896712be0094010801f192225c418a828110761f2c45c8c03130203bc6474c918d161aec35c898d13220dc461c8c3c991f012c0ab4c8b800225b41d6802700421d5c2d08981180622e43e5889f11be12dc5ecc5730c412c362d0898118062c344ae4ac9804a008434c8c208fef2614000896d075a167c3ab868b0eaa03ec4b3802500421fdc4ce87af191626644c0883f117222ec3e587cd1076251c3b686d9131a1aec61089708fef2614000896d075a167c3ab80fb12be007c3fb897917fe2d7c1ff8ba715911fde34580fb004a00842068bd912e20c54140883910821f543e8894f114a1fdc3cb4bd98d161aec35c8c89131a26441b9862d0df62f641b84c8d96b223b2642cc851321322e1d6859f01de14b45a781550aca18540c981d699131a2c35d86b9131a26441b886fb11e61e543e78956990f07240ac4c8586e2263243ac7f3120e21d2641c22f0ce921c649c887098fb125c3364c718a5e1cea60cc3e71331303e0128023178b0c845e24c0d804e008435684be907f009c011854c8fef009c01085e70bda262429a8599091a12da000c0010fed204e1b9843e8fef265401180210e8624c43e8881318cd1f2603c87c90fed000607d8c19020a00044bc883f12ea1cbc0128023004231f241fcc0f00460084638883f1146303263ec34b18fa214a607cc0f13321ebc4ce8023004207542f98b87027931fe1ee83c6989f23e4029c9511139000607d8c19020a25e4000805303aa009c0118021027a202c40688110faa1f2c3e788cf117220fc4518c0d12ea313c63f83cf13321e142a689810ba2262429085e90b6532060138021107221043ea87d1129e22943cb8573097531fe1f38c4e80a725e40ea8021004604f440787cd10fe202c3ea894f00a62ffc63f405387fe10ec4ae805298ff25d462783d112f931f63e5880d18cd31ee625854c98f322e463bc94511bd2e9e01380210d2e2e9a63acc47114131ce42988b906961cd42a44c3d913e30f2638c7cf1022319a637c457095930664c280fb004e008c01081d5027a203440787cb0f9a22e44708c6f169e3062637c5e70c4931b6246859898d70e843ab4c698f9622e42a64c6783aa04f2632c27d10871f4c4214c618e0a1e4a41ec92d10792b264c8867b04ae2b242ca4c35869e0efe62f8770800303ec011802103aa0004630810512f230d439780250046008409e880d101e1f2c3e6885310fe0d2c4ba8bff07fe10ec1df897c98c307540118021186a00044c281d501f63182631cbb516a9318639680270046008409e880d0f9622e42a48981169e179c5c3c80f0f9a2d964708624877b17dc3cd400183aa00045b2899486e3009c0128b86800307541b8810512f203ec00083ff17fe0ef44ba4c5f959e21521decc4f077a25f2000c371020a25e40ea81a701f6000262ecacf1175316e37d8c598c5a19b262bc62d0ce53156601898092cb18b437d868d0cdd00060968023004204f4405880f10221f543e687cf129e21fc41f88a3000230344ba8965189d30a61288680981b009c012802116be0e8411787530d1609f460649658ada0f3c4be83d707a226644ba8333074231143c283670aba16924aec5f30f2d000621d843f0002014e4ce87af18522662000c05312ca00044ae87970f2a)) (q (ReplayFast.packedGroup 6 0x311c39f47ef8c421fbc46e4d999b32253a6d8c0d7069536be11c866e9b5b0e9c4ee4dab881a32746d4c3771b4f2554430c92d10c136964aa8d95925a23f26b7c20d068e2e845aa4ce592b22edc2a24bc781ae2ca65e38546960f33943a247ef8faa253c64e47bd80c201742f2412980fe01ec30f806100ba04a42f247bb80121eec3de87ef165104a603d807f0c3216ec09485e71ade168c4f88099012e01ec4d2805d12d61ebc5838d95002e0cd419c80f9025636860a885a49b2b1ebc3a989f50a3236844fe8da50e1636526d2c07d00be368e15686d49b4327d435a8a011b3f125c6cec5751b37230c6ccc7d51b2f23743104b0793e227d428c807d134a1d3c2d28ac9074e0ebc4f08d931b2e096c58389fd0cb6196423286d70a8a0c5435888bf0fa31ca43e88914960f14646bc84751402151434288b7091a2c1a6cbc9f513e201fc4d2896b003607e42558b4d0d0a27f46cacd791401364e02f896b03ea089a6c8c8cb1b1f239c4324d6f9ade1cea6bcc519092e11d42ba8b15962a15126b2c3330e7504a64f889f51af2281409485e70132025c6c689dd02a6031c6b24d8d83aa1d0c6c5c625188f311c4954d7980fe01ec030805d1af2187c3d785e49af335e43aa4d89879e1dc264acc951a913086022820d1841361e34586b5140208e46c2c31504fd35e60948d6f13e227d428c85e700fe01ec030805d0c3e17943d78d7913ca31141d689e91b0727746c0c10503aa35fe2bc8d7d91861f546bdc8dd0c4935e64f88099012e01744b5833f1ae227740a980f91aeb02e439d4d7181ae352445c87cb11be33ca094c9f513e2179c03f807b00c2017407d861f0bca35d450287af025227946b889dd1aef035c6a488b903aa1f2c40681369aeb27d407d8d738a322f2e2bc8bcb118535c64f28099012e01744b58d7102220e9c07c815a9ae303ec4f889f50a32026404b807b134a27a40958321016a056c1d789e11ae221943e888cb0af135c61bd837904720ffc2068a01141a2c5e38587a68253026404b807b134a2c5c6b88a05188a04a41d6815a9ae303ec4fa85190132025c03d89a50af2230c3ea88b7124e15146b8812902b60ea46b94d719ae20cdc6ba847513fa0da41118d729aeb0e746b9c7450d6627826b8c099012e01ec4d2812502560e7c0ad4b1781f627d40638519162d35be030805d0b72177a6b6cc93124d35ae35987449ad3232c082840106521f4443283789acf0f444f64d65978e35226b1c65713f9358608285789abf01ec4d280c10249323e64788ca9abb026404b807b134a054c0ad8389018204aa6adc05d12d602ec07c4cdb80fe01f402f86cf055a07ec66d86cc9ab301f403d8c45084d355e18a87209aab14642a24d538136025c1d28cd09aa314f40b84d4f8ba217126a6c6f90f49352e1d587529a9314642a34d47967e191a566c737159a1d126a2c2570d11350e2038bd69a83101c69fc1d508751f4e3e988849a7b17cc3c94d3b83aa330269cc1d5026d2b3e56788f09a6f0e8419983649a6b026c04b83a5053934ce347873e9a63125c3394d2f8136025c12882929a5b0ddc695c267087134a623986449a4f11a424784ba9a4b148c3dc4d23820a348620083789a3f026404b807b134a03bc1b48151066e0ccc0954d1d8dae1e1a68dc2390ce5346628e851f15e1345e19a83370039345642e89511015344e4d08967011e032c06a8af09a230f3c1b24b8f971e203a687c59b08ea27c2686c40d06f9342e0e780d3026d342600488311a0f24e43dd4d0583aa110257dcafb00f1340e082857a9a030af415b844099ff04141bd4cfd989e12d2572c4970e3e242c4a88ae499f70c841bc4cf9839a102c21f4cf787560a7267ac0d3069133ce0ea862899e30f4421d4cef86460f441a347e18fc2016a568cad1125533b628c8ceb81ae151a674c6a715ef11d432247b98f722bda673c4970ae933964988bb70a8d338e06b834899c311d466fc64519bb2ecc2a24bf78a6a2fda66dc73b08c2333c2de878099b32e843234cd7880e1e62454c93511510fee22c84e709110fe61fd806907f1335629785c699a702fc0914cd184a20a6a667cb4109b533362768482999713b42444cc98d621a8c5194cc795061a345424cc58d562a72661c68b005a00bc355865b131d3306022813c997f2a2c2cd8a7e997b14d42e685c50b3202f42eb81709607175c5814c199832214a5f0c59d17c1303e607897899771d8464e4cb991721f2c46f8624996f09241cb4cb592aa32ce60e873e9963244c4514caf8dae195a656c22f0d1132ae12b8396995317a43124ca7891a1a22652c41712b932865d48928992322fc647c7410fa224c262ac2d300dd308e206879498031e143c188f38bae2b8a13bc277132a00044b688f30e5e00940118c0118aa32044ba834b10a61f2c3aa883b075e308c4b84c81875a1d52600c72f0e5a009c0128023159225d41a588590fa21d4445f8c0095930eb43a948f3932a09dc397872b004e00940118c810d162b244ba834b10a623cc42b4ac9932a09dc3958c8115921d2c3a4872d000225b407d896712be009c011801f0a92260407781571922012a564c68b004e009445c88bd11e71f2c3e7883b11e619244c686b50d7626445648970990332046474c018b423002647c9950eae09dc3968027004600044b689950b42) (q (ReplayFast.packedGroup 6 0x3a6436b8d589d331d443aa868b0d7e0ebc38f89dd1d2b24440ea891311c618aa746ce871d1639fc2a789f90bda1d8474683cf1d2a27a42068c9d129e254443d87551d2f10ec21c81d5062a27741d789e09d2b1d541d383a513ba2784749c1d5062a1104442c885110e23a43124e8d93f217b43b089fd0f061b5c6f28e8d14021a3437d8dfb0f2d3a4648989110e3d3a363a8868b0d72278418a8729121624444a88913129e22044ae8c9d087e27d44f481d51bb62772745ce871cfe27f42a789f9025201744b580610ef21ebc50687610bda3a344fa852d169e37947458591091a3a3c50084a7090a159c05a813f1bce0e840794e8f8d1a316c6d287969d1b3a1c4fc87af141a17b4310876111ca239c4ac8de512b93a2e2968de50b221d5c345848d13f217b43b0807f00c21e5c4aa892d11fa316c50084a70cf23a2626d86cc9d0f017403085e29d0b1be43664e838d723a0612586809cff01740308b270bc539f64948e7b928a250c64f4e79925a24ac3a14d0d90c2343273bc3ff072539d635a86809ce72ff465989469ce324b446385749ccb11947274b27964e3992737c9571cdb1c9c735c913122139a623286971ccf125c25a4e6580fa017c03f80610dd21b3c36684db00360ab2593c54f025201f402f805d00fe01845938a050dd2356438c86b50cae196472c85df08fe136c731c2ad0da5356602f805d0f5e1e0c3d48d5907ed2c9e3748b269cc31ab47274b278a9e018402e81290bbe2c9c50089f91cc2195c33c8e570c4539862a7806100ba04a42ef8b27140227e44b589a508fe155439d86230b22164c33c80bf0cb207d400e4b2780ba01842ef807f0cc21a542a789f9025226945938c6f0aaa16444fa8e5f8a4217a46cf4e5d9c0a15d2593c73d0cae197436081ff0446279439f8db3125217a44a289f510a614b439d8567063e2c9a72dc3370e75396603f8061003607cc26d86d29caf14b42c84bad84461adc32d48bf917e2eb41a44e55880e1e52729c6a71ca311d4727cc910a8939363d286f90e162804725c4971c931a3462c4e478df6125c722cc990f25390e0828d61081a36441bc4e41802e006c29f4e3f95d222da71ec6b70cad38ee39983769c730de459d83768fe31fc403c4e37820a38d624b857a9b732e5c39f4d838e161e922a7c9f900ba01842ef85e30a9e1684502859d0c4738744fa454f8a9e04a44ee8e35140a166c4fa85210bd2188c50687610bd2148403e805f0c42238446f88e5125a251447388c711a225646b085af0f2627a426086f90e7636e436a46238b3627d43d787a50f521be471b86230ea61c2c50084970aea232448988a311fe12f433680450c5a278435d89fc8c470ffc2cd89f503aa188c6c188e513d2239c1d0888313da33c44f24e378b3627d434586b10ea627841d28d8313d138d64ee8e339c4a37ba718c8e11c5f07543154e2d8bd233ca715cc510c4938a66d383789c4f1d1c712c92b189307546244bd197a20de2711c62b1abb239c47247d593d20ffc0948743124e1f5442e8d5d1c3a27d42c980fb06f2388618f873a9c3f01ec4d280ef01d2048a70ec5e91b6535762ab852d1aba27d44ee85e91b191f363e680c710aa0d2270dcbe90eed36fe6df862a9c330ff41b34e1782b638460638348825304a42f38e109c2b08344f04e11941238443104e138132025c1d685a11be5384646f87cb8f96250c707cbfd13d9383628b873a9b0716846c14e0b8dae19625fec75f17f938263af8c9e9c0f1d7c4f64e0599262372701c72f06ed1f3e3e589430ed904a63e7812900fe01ec2e886189c031bec3c94dff957e37f636c8ad09a3718b468d4df596b225026f3c07b134a04fc05a81229baf1dc4106894d10b60d1a3e7cde70f9e375c2f38df49bf71c7c6fcc94f1bef25444854df5941227a4506875b193a253c3ea89410ee20f5c4f64df381de056a6f8c743140937b656887409bcf1f3c6eb8a091bce281450681290eb614b46f68bc19782250a6f7c6ad0e8137b664f873b0666279261fc6fb187d37ae65a87929bcf1f3c6eb81290b36379c6f4c7b10ea9379e3e78a0d1bae28243ad85e7074227941f3877112821f544a787971bcb101c4f64de383aa0f9c6f0c6250ee2377e5f388de9bbb1ec43a84ddb8132025c08c8dd9874e05626ebc12900fe01ec2e8861c9bab1ae44f047cf80ba018430585e30252179c3e78db31409374e19c873a9ba30de46e7c40113d91f3e296807f134a01744b587af0b361d543a887cf13c20ebc35d83ab074a1ae46e7859518de12b42b3801901e5373e03d89a500c225ac0918019016a12142b34dcd99de27b26e5c321068d1f3e2cd85e70f5e1d44345831519b624443e78dc991c618823e8c7d111c9371e1ff8dc50e41336e3d787290e4e1b5c37c8cda9b8b1be43d34dc382322f826e0c3b301de0eda6dfc1d513b91fbe1068b528253018402e81290fde182c2ef4dbb8b3e3202477cdb70f251fbe50681290f7a018402e85df0a6a16ec3f789e90bce27c431088dd11be1f543e5894f117223bc6db8dbb13fa11d435185450e621e4c32286f91b7b1b5c3664dbb80fa017c37486d30e7636e619c82ac9b6f1d8c4f647ef941a27c42f3807f00fa1fbc3968db3140a188446f87cb11721514232847513fa1ba432b86cd0d6a1c626dac6d70c8936ce3568c478c42) (ReplayFast.packedGroup 6 0x2294450869711ce24b448a88e10e4e358e21a862a972f242c472c3150e4d04ce50487bd00a62c1450081290ab616844ee84970d2e04cc396873111ca312433688f912a2237471748e58d2e026c04b874d0e9223944a3892d114223f425e8673008a08bc5cb48e58eda1b5c36c8d6282672c1450087bd0d2e014c24b854f0b4227742ae855b141214bc094807d00f6017c02e8c77128a250c09988e50e9a1d2465e866d0df21bec50687ad13da109c1fe875f193e27941998366997b1cac316876d195e27f2472c697092e3124472866c826723e447f89511226237444e88c90265239603e807b00be1cac31689fd0eda1b5c32e86570d76239439d8d93141a0ccc21387a898ef227c46288df026712f42bd81330c55312637c86fb0f4a28325a1c5bd0e752c160948e151da2153c624873912d6269458289ed0a7a014c2b6807b141a17cc3b18d99194a1e5c4f483ff04ae2d0a624c54f1c2a174465e8ed300a604a439d8c4913fa27c428c856d134a01fc25584750cfe151438588b918ee3b3a68bc96b134a345a70aced30a9e014c094805d00c228242f2852f0e7631242b6807d00be269403f84ab0cfe1c2c4728a0c989313646244cbd9da6153c029807d00be25ac4d28e151412174437489f10cae196428c84650a8a22e44a288df197a1c2c7674cbd8d0232f47554e159da6153c029812900fa01ec02f805d00c21da42f2852f0e762394506870b0f5a19fc70a842691cb1d6c2f9862111be23944a288e7128625643b68eb90f2522ee49688bb0a893b6e36c84750eda3b6662e85449daf24b445d4ed38d6a27f47698a090db2017c03086f70d16153c03e805d0bca14bc75586f90e161c7c506890d1dab1d6c3e74ed38d6a27f4029854f025217444f8851908ea151445c894511be3b3c768c7af1b053b3e5068ec38be618826accbb30c8932f60f88b04972f0a6c4f048f1925a23c21c4c3a713d1014e2a7812900f625ac4d289f50a6a2e5c5028d590712167c02985990e7632f466940538a9e27d429a81290e76014c624ceb70b99014e094854f13ea14d46ac8b97140a1cec70a89e9091a0e242cf89dd0ba201f402f896b00c2117424189ed00a63aac37489fd1a1e1a8c25a88a398922282029c9a500fe1174256848d0df219e438586c5141a195c3b189fd15be343c351894f00a612d21c4cb97140a35642a789f50a6a04a403e807b0b26228c3d787a90eaa0e2421348a38a9e27d429a81290b22228c70a873a901f24b44074e159d5a38545bf48a3941a04a42a789f5172e28146ac85350b22164c2e88099012e01ec02f805d12d6269403089e9081a3b0c3bc88a30e7602fc669815b01f20cd4555801d1c2b11742e648a393d203ec29a807d00be01fc3a58e1506f2228c38c8eaa914712344f8896b00c2129c24188a30d46358a70ace1513d1228e4318913114612d423a8d629d8727a4094854f13ea14d45cb8a051ab217444f885930b22123420680fb0eaa1d443458ec30d6a1cec4fe8475063e12d41bc8d8f9b1e2292761c68b13d2123407d807b134a28047618123075a0ebc4f289e1064208e41bc8863122623fc766c6fb0ce93b0e4d2807f003212b26accd59172e28144fa805d00c2166c2f24d599d8627a450489f50a9e14d4094859301f635644f289ed0ebe10047634ecb881a3b1a6acc54f0f7a2e5c502812913ea14d42c98ec300f626947098d589d9310ec61583789d8f0c847588c9e9d8b1cd42a34ec393ea2e5c502854f0a6a04a402e896b00c217942cd8b4f0b22376c08f8ec301e6159c22b8eae9d87153c75e89f49d8312f44a38ebf925a228275ec5351ac93aee0c086249d731b5c37c8eaa9d63251c430837890cf221c433485d90ba34ca755c73b0d9e37460fd82ac972f1f544fa485d8c5a2e5a3eac85d0faa1ab42ce8e2713b921762a785351d621cec094854f1d561ab439f892712a221744f485350b3203ec18f8dd09d63153c3de89f10a6a25ac030848d1d62129c24186ad0e7e24bc39d8913114612d423a89fd1c421ba432b865d0d6e364a75bc07b00ba3ad606181709d63153c29a812900f60174758801908ba3ace0b885cc9d63269403f84ac9d57153c29a81291d563abc29a845d0b9a3ab439d4eab8252153c3de85351d553abe5bf873a970b2e1425a4b7f92d626945bf4ead80f6017419d81709d5701ec4b589a50e7632f629a8599023e0ce465e84d900393aa600c84a702461662753c5350e753a961f383489d471cb464f4af78c5a1b6457b4ea18df21b3a74fc6f90e3d39fe23a854c9c4325ac4d28d170e75385619489ec9ab3334c39d492b8e7e24ac49689551845214e1bc872f0f291f56094854f0a6a1ab439f892b125a2384493895110ba164c07d8dbf023227a47108dd08c470ffc21f454f80ba01842ef89f91ab2281431181290a9e39fc4fe8d59140a1a8404d809712d62694030852d0b22164c3ea8a01094e12142b38747018e02d4494801d128a1cec429831f03f20ce419a81f51bce27941498e1506951f56094854f13f239fc4fe8d59140a3a7c506852d0b2212342c986a10c5a2adc497891311fe19b437c87ad0faa0e3439d4e9f8bda36ca74ec7611bd53a6e24b8e998aea19b4746cb3511912dee5bd88f89d1732d43cb4e87867a1cea6acce871cfe153c0948e8b1d1a28343d2870b0df2)))) (q (q (ReplayFast.packedGroup 6 0x2ca03cc7f500f11f9e3f9807880b71fac02d47e58fca016a3e3c7e700b500263e380088f8b1f1400447c18f8200223dfc7bf001135be3558d6e991b18b46464ce18d22338259dc03516752b5e01b8ad695ef1a5c57b4ea9802a3aa23dbc0250f6d3bee3168efa99af1d8c66b4ca58ec63292787c3391e1d1fbe34987ee969701045a5410d806a043206ec02301b92b7e3b18ade842300941084213804a084a087c035021d042e01a810a848b00dc1224243806e090a123c037048d128601c84a088f3009c23c40478042011a06dc02301b53e0e3ad8ada9efb1d6c3ca4ddb81363df26a9c59f1bb531be0208c6e999b00bc6664cd38d72354a665c02f1995144e01e8cd2813b027428944ab808212aa257c041095d12c602084b0895b01042564487805e121a025c03b0095145604e851481e700ac07940f7805603da07ac02b01e903e601580f88637026c18d431d81360c720ecc09903b1076e04c81da809300ec0244b4780822d1a091c03d0245049601e8124824f00f40934261807e098212dc03f04b504ae01e812a890700bc241431981360c620ebc09903ad097e01f825e84c700fc131425d807e0972244c02f091112160178484891700bc245422d805a08b2114c02d045108ae016822a844f00b411343fb805e0fea7c0c6bb0ead1ede31686330c6a002410987b7126a209a7bfc733065608443234f7d858a0c627bdc4d70b893de626b86d29eef12a43444f759bf21e527b9c4d70d993dc626b870d0d993dbe26b85109edb14d42c84f6b88ae1a124a1c9430e853da6117848d0d09215649688549ecf088432c4f658dd61b3427386569287250c4944f6395c61e0a3f6c7ed00f13c8e24b8f229ec30afc1a343ef87de1dc27afc2ef05da0dda7aec41f1eb717e43cb4f5981a60fbc1a447e980b623643f44f578bfa3d5629085749ea71cc43224f5188ca12d26fdcdfb1149244e31489119222244c4714f4f864204141bd8d910af93d365f388c4914324b445084bc9e3f3c7c38f4f4b845e3d2607d837a9e8f1d6c3b74f458c5a29da43ac87500f13d0e3ec8d079a0e0022448c92511210b8617082df06ed3d0637c848d0cfd3cfe3ae876c928725144a1876e9e7b1c2c3d64f3b8df219fa79cc23f0c6a19ba74ec5ed1d393cde23286489e6b07fc1a34f338bce1642798c60b0f593cbe1838f2d845e0a4a795c1c90c513c8e791866c9e531aec3a94f278db23c826fbc71f11f337dc47c4f258a4229d2791c7310af53c863908f1f8ede3c765f3890c9e371b5c3944f198dd21b3a449c93511253c5e3858a789e2b09441c948fd925a23f43374f138d4a355a788c329082e0f1a787c25707353c3629785d10f0a335460fc5c505ae062c5a0806e885707040e28b4e885310ac0438428918707546b0843b183e230a785c69b092e1cfc6b6857c9d77251c4708ebb0ee1181630287969e1337ec56f4e038cea23fe47e88ff125a244c4aa88631c061e52783c315080e10e2782c72f17993c0e59e83469e03176c2ec806e9dff01ac03683f69dfb07142164efb8d1e1d045ca86729df30da41b2819501e92d365a68ef7805e196a670c62d19c13bd61948ef388020dda66fc51b19bd246e48d8736967308e459c4c4d807e3132778c02b005e159a777ca6314ce3bb628d8b1c9dd714d42e34ee986460c845284ee78a5a166c2b24ee5884a18543d44ee3841a3b3c3f74ee193a2023276fc1c10b313a1e00c801b1d0d3b760c585ca8fdb24d43f64ecf97420d1a646c66d191a1912755c02b005e15a26feca011bfa283466d813302523a5e3858e698f6a1e92726cbc10ed937f666d8a090eb604cc50289fd1c1e37f439f4e0f8d4e281266dc133140a27f435380530a9e17444f88519026639445024c4984120f8c1928346960b01e408587f3120e20224a7c6dd06261ca2477c323068d231e2a28bb30c9122e63468475096a2eac2a24133826623bc3d7854f02521ea41ff80530ba227c428c88c711f623f44a2892d1172336c58e89fc918f153c09988ef0f5e04a43d483ff160a280462480530ba227c428c8e0f125a231c4a78ce69c1f336c72589fc99b7243c43f87af0dd21e0c1e78e970ea61a2c35d89e1062a336a4a7c12900a62c1450081330a9e17444f888ef0f5e31242f888c711421ebc28c89a1011e017c02e8967092e1a5c72684b50af619d44fe846701f608bc59d86e913d21e0c5af83f691df014c5828a01141a17cc37d88ef129e254446e8ece9a7b03ec0a889dc98ef1ebc3d248a58eb634f23dec75b0ed90e263468a008267153c3de852f14122c14500812900fa017c030813318ee0e2437c86fb141a1eb44f683ff07ae22944a4894312262514488887d1d2e1d5c70786f71d55383e297807d00be1aec75589e1197b1b5c55ec3150e5122967078a088713014c58287bd026631dc2a7852f140225ac4d284971dba27f41c488f912a2242c44e871f1cd21b5c55e865687132c145008053092e3b744fe8a090f7a153c0998c770a5e25ac4d2866d0e560e244a289430eda229465e86d7157b1aec39d865d157a364a1c4c8c507113b7650486d9160a28043168c770cda23ec769c94512863ae6703876c98ef1a5c500438991be268404c8097011e259c33a866d0e6218cc3108c770af617c44ee80fb16760e240ac4e158d1a1912452c7711cd2) (ReplayFast.packedGroup 6 0x400e18a893e9fd33fa453b8a9b148e2a0c5468c77064614648038ba9116622d42d78d9d0a8a137c2a380d108a6271c4c684f7200618d47fa50038e162a5a7f4cfe9145a29d45398a4114fa14841918c7720063c5e3168f169fd3406c5448a81148631dc28d8323163a22dc410862d1fd140be63b9003205b18b43858a8ea037146480d9006a04318b43858a349ffb3ff4810502b864622d2812c743152140867e890209ffb3f4480c8ffd14fe29dc5168c1114813ff680c8fd1204a2a0c5458a2f1502290c3cb820d0a363ff44a95025a0324092814ca3118222912812d025153a409e6cc8796a04b14648128a4f20461e5a812d0250f2e402451d50258a32408e4aa8ed716393fee3d48fd11ff6408653490071ddf2ea4777501f8f7e206a80ec3a70ea53fee80c8fd11ff6293c5208a47148a146c809901b97522c7280cc7630eca2a527fdcfd11ff629fc53b8c1114593fee7e88ffb138e27ec54e8a83151a148480ad013175222cc6a485b30b5e035c0688163202a405e44689591f6140562ba857909ee188446e8b990f2e3eac20c8b04a017201c3f84ffb86463f447fd851b201628ec4ef89711356404c5d488b50a8a19047fc501392a63ec2808c33904b9403e7d5900d916a254a805cfd120134004803c8df0c41401619190038e6e216c4d150019882268a7ffc00911353ff64df89f3130a3fe27fdcfd1152a30445184ff986462ea462088b5069623bc317863101b203441ec87b90fc23fde23b85449feb13243df88ac9fe722d43168a849fe317a45324c078472301a7f7ca450bd2290a7f6ca750bd229ca7f5c62d0bd23fa63858a849fcf35743104c11880e30444d14fe5984a2b4a7f1cad31fc322ac2644fdf8a4215e27eec7431fb7249c5cc8fb09fb33f5c7d649a387a2268a7ebc7630ec2299a7eac7631f593f467e88fd38bda17cc5404fd1951617a454a4fcf86520dda7e6c2a70da13f2e2b384570b293f26309861500293f1e20083d708713f16082857c9f8701141404fc1953a1aa451d4fbf890219727dec2fd060207f27ddc2550d113ee604585071f6f1b5416582ac9f6b010401e85948a07140c04e4fb3957a283a7d6cfad1f63101c3cb4faf837e05c27d6cc9d14a13bde0168ef69f1f003c4da8f8e9f57105c3cb4fa9944a28ec7d3c0450979346e54e8a3b1546346c5304fa58c2e143c30e808703861c6433c85949f47143c38c8fa1810e187a30dc02d00560da230bc61b0112185a7cfc75f0eb629c27cec5310e753e6e0e181249f33070c0954f978d4a1abc54c4f95866a1cea7c9c36706da0cd41144f91812e012a7c7c52f08fe13642b486cd0596172c3758aaa9f1b002c006833c9f17286c0828a569f13006c0fd84db0da93e1e754876c9f0b3dfc2f185629eff159c0cb856296570cdc59549b58252173c4da4ee3823e0e52754c75d0ebe299a744c45908f627224d8c017066e26c26edc75f1c121db436c8a4698b71b0c34049d987ba1d7c36c89bd18be1dba4eac33d007a00fc1cc49d1805a00ac1b649cd808200fc34449c98d9a0b2c37b49c58d9e19744a2c1f31289270650883a7147926f61068b5c937329641d38a1c936b16ec2e982cb00dd26c607489ad86d20d9c1698228935314bc26c84d10b762696242856293470c8c4cdc20d068d258e200843892bf14bc23f895189b2118a165c6cd05961b524a2c2c7044d24fe194840104720ddc49ecc2b087124ee56584811d1124e61058b52926f0c847bf49358d263b8a496c5371d5124963468c5a803b261c00e49239306248a490c97b1241247e4cd891e923b265c48e491b933e246a48cc9771231241e4b7890691d7264c47548e7931e239a46cc97311b1234e4bf88d291a3262c468408d92d60232467c96b119d232e4b488ca807700a401d403192c200c243cc01f10f10bc61788dda809700a4025404980520122023c0910066011a046c9630119005600a808c8027004c04640118022023200ec9c10039248e4de801c924326d400e491f93aa007248ec9d10039246e4ec801c923326c400e490793520072475c9cd0039239e4e4801c91b326b400e48d393720072468c9c50039233e4d2801c9197268c00e408381060072040c08100390106020801c807f00fc00e403b80760072018c031003921e64af801c810b021400e403d807a007202dc87900b5002643c800880f3236403c47c591b21f123efc8d90fbd1f9e48387e68f8f241c3e347c1920e1f0244cc907113120d648388348fbb241c3ee47bf924a1efa415c9251055201e49288068fff24943ff47db924a1f6a445c939111522ae49c88aa908f24e44234829927220a23fec9390ff9211649a8844905f24d44174803926a200a411c92d10451fd649687f4916b251448d44e5928a139222ac94508a907be4a281ee91672514468486b928a21aa410c95110411fae4a887ea910f254446741b1910e06c2059c887016521be443886e902b221c40a47f391ce1fca458c8e711a5223647388ca8ecf24ec3b3488b926e1d9a444c93f0ecd213e49e87668e6f248c39b482592421cda411c91d0e6d208648c8736903f247c39b463791d618da295c8b50a55139645884e48ff322cc2724455911211523fac88b08a91fce44684548587213c16141ef904a07ba3f5c82303dd06c641081b0830b207c0c240b38ff2)) (q (ReplayFast.packedGroup 6 0x40a454685ed080e0f443cb895512b6215460e87d3068e09cc3a0509d8bb62b8a4dcd019213a2a3454c85ed0b363ec43aa895512b6215443087d3080e0f4469f843911de26e41338fcea13b406460883230bce17b4548859b0eaa2d3c07d840713460f444288c4115d221f41bc8d3f14ae0e9c50d509b888a128284cc3231f821e242a08c89203228cc51885ed080e0f443cb895512a6256c42a8861183a21ac3e983c7078a34fc0b08165141e167484c8abf146d426650783d106461d541d3843911de0d2451482b705c2081c5c050978b361d4284ac9ff13962bea7e0c7891f823222849c1d502753f065278a3b153a3f04553859b0eaa268c1e8908f988221f418a90019a0a258c51283a714c13f0654e8a3b1f821d04800892893f314b42ce898b8232164a3c4c789211e17b44c589f91dde2a4a848c527116908de11b823315a91e263c4908f933e28347778aa8a11b0f441a4508b8b3a158a844c1ff19dd1e263c4908914722a9480c8fb112aa30746b54fdb9fb61d02844d0191f62255460e8743132e2814777427384e610e2843c465210b196c32b908385aa089a840d035146d41fe08c8394a0fb0f6483dc209068d41e6140827f03be091a3c4cc892032166c3a887550d6a1e245498a4d14722aa455085ed20ca1bec52f8793074e256c51187d307a241de18a8d048f13166c2968ef10f1241dc5068eeea0ef17b44fc8eef8dd23bbc78087808f13166c3a886b50d1640643c48a4f144e29247d886fb2063255c73588e4a02b40c45304b278a52149c0b18ad48f13166c2968ef10f12283480a859b0ea214b42b1864f0f011e26191859b0a5a3bc480c8fb112aa21543c48b27202b3c04777c6f50f060b4c164865d0d9e1b4c23f8509199d1e262cd87510a5a3b9c2b180c70c9e0d241e78788991340647e88eef1912405455490739b323ec280acfd1202a41cc6d98aa6a0e73f4480c9072a0eb31e42a250739b321e4c838c6f90dd21b343c087831682417a80acfd1202a2a2c53f851920c6419a80acfd12032405483386b5150a41be37d8c5398a6188280acfd120324054833506d88ca07fc32d50678dd21e043c1865709da417e0cc85dea07b1f044045017803607c45a65015a02a290482f8d9d8a32367280ac6b5202a29d454785191c8d40562909015202e339a80ac5210d6a29e44ff89cb202932267778fd12032322481e8a93149a2a24554852120ce1d442d0840707a2288c835c95d1a7e41a63e9895aa0cb3eac20b823920c9419e35a8e47154140f67e8903d15162a542908a0d133e418c37486590f021e0c1698f00a0c71ad46cf8aa2a07b3f4480c903d148a418c52150659b4e3f3a831c521080e25744aa8959192e35742ba905f0ea21684830ccf31421417e35a8497149140f67e89019207a28bc82ecfb120b7256c3e99059880e415e1e89034a07b0c8c2a09019207a101c1e8895d20ab25544a9895b10aa21ac3e9905386920f1c69f843b02f2028c0cf905182d203743ff881aa09b105c1bc503d86461504290904d12e226ac20383d112ba25544a9895b10aa325c411886b0fa615d41e283c71a7e11440f6903ca09f254c3c9504d8a420c8c2a0840707a225744aa895312b6215464b882310d61f4c47783490aea15e41e38d3f004a0804050803908a20584823504b8a1a12aa809c6b50cfd322677790192026293c5258c891485404e31c8fd120320c8c8098aa7133a275c51d8a8b152a14843a18929124e310445a8c930aea15e422883d119de0d2410080a10f8a125c31b50139fa240648098fdd146d404e7e890192012255460e902512b61f4c809886b18820c8c2a0840707a234fc1a483c7078a23bc21c816102ca07841048309170303745c087faa09314c423f8462a01340647d84eef9fa2185c80c8eef201228cc5238a9d06463f7454c8fb112aa256c42a88610fa6101c1e88d3f11de10e450e82670b420ddc4dc8754a013185c8048eeea0532f0c4d14c898e86101c6448926a0133f4480c9009151628bc6088a42a013406480490291529411e06e87c110014116194900ca0871684820c3a70ea9402680c9009149e101c6cc895ca07f059457850098a4240641919009147640fc45a9012a07f26ac4b883230a8218bc318840707a225744aa895312b6215443587d3078e34fc81ec16102ca1ee43fd80dd069140ee4d183d12073310443e9035862a10e2819cd07100a042a7fec7ff0fc93fee2008a609fd3024c3144eef9ff60ffc7fe8fe914d23bbc5338a650bd2401a7f5c62d0e1629aa7f4cfe91fda3fbc8178feb20661d945188a91041a40e2819cfef20662a0428c9036a067146c2f48a87145e26144f989bf20693fae7f78feb0eca28c48198a92a05f2a0c2f48a8c9fd73fbc191902f15122a0463b851b1fd62c7641088b7163940be19185190bd228c48178a929fd33fa43b28a8d14622914549820d20662a4481cc3d11e0940ce63b83030e161c445479021084a40c452b502193f20054008801311a13fa67f490211b662a62810d02114ea29cc5208a7b0a420c8c3a18929116a3c5c3d25021a0422a1c517898513e626fc5408a43041a146c81950218a3240845138a4b0d52394281bc989138627dc5188a91206b0834819c7431ff224a2810c3230a32402451b9021179320845e45021a01240843d2503187a2) (q (ReplayFast.packedGroup 6 0x101c1e890cb0e861e543cb89290bf217dc620886b218a0d241e383c501a2309a867c9e913ba354c4fa44c38986438486790eb0f22439443f9056a07340e447750eb8986433c87289551f61437e23a864ca19f433c1068fb10bce17cc87585f911e6437a875c05d00be04cc874c3f70f0923ce37490dd150614d44798c1ea1bf1e0c1e7879120721e0c1e7820904020c8c2d590c50692034418a8703087221f443583c717160f12867d0df0836433a86fc5ab21bd439e06b8e7ea1cb215467750e1a1c23952871c65d131d438682d84c2a1bf25544a9886b12b61f4c86950dd8dd2263a86dc6e90f01434e42a90c50646101c1e8843911de0d241e383c506120c3c10080d11715130e4f0897321a6179c2f98a2f0a6a307c58185d70646130c37c879107a2435c50790d981ae34fc6218348a1af14d42cf85930b22045c08981710b9a11747da8ae321ab0aa436744c392e627842d589df12e226ac86985f90bce17cc5178535183e2c0c157840709861e52869c4070f2e432e4ad87d312a621ac4aa885507a2101c4d5897113be16ac47790cd2196130a868c5190af1433e4ad87d3219b0f440e6843aa1970f6419182b3080e0f12600c105141d130e4aa8855218a254c4358323080e0f4460083c7078a23bc1a480a303c205a440d881d10561efc3e3821308de130c36d84e4a193146441150c783a61892862c32307b642ce06c83489e1b03440f08b8a9803256c3e9895310d6255442a8323080e0f441e383c5069210e4051816905ba3f923ffc2730ffe1d8c50690b315511ffe1398c011e1a1ffc55450c3802a004401f50c1869205ec1e347ff94722a942d587fea107196c32b81f1210542fe612884705460f2c0518168a17b1bb432e50bb808a12fa3ffca0713a6101c82987950f2e14042fc87fe9e1b3c3451d8a7f154e17443c28781079e2d8482ac6e915393c36786905514f5429e36d871ea0ab28b44dd89ef20aa17e42fb87ff8e8624a44998c4110d61f4c191840707a21ffa786d0a70ba21e143c083cf0a5e3aac85b8fb10bce3c345028b610dd227f25b0c20d0d522d8447750b9841a193285bc5ab20a5429e51b8bbd0ba214bc75589e1183e179c7d84c0184e616ac6008a7d14722aa485b85e70be62a242cd9097169e03ec82990b915361ad48538aa0a1731d54191840713460f444288c4115d221f41bc8d3f14be0e9c51150b7a0a63ec285ac6fb1541414e4ad87d312a621ac4aa88550646101c1e890529803300450690b39dba29fa600c3230b5642cc4f88983145a27bc4dd90550bce17e42fb85f314e614d460f8b03180229dc37a840707a242dc85a879510fe21f442a886b06920f1c1e280a302f6309e1748c26a16f0f44191895512a6256c42a886b0fa61ffe1a483c7087234fc21d80a302f20c2406e87ff0fe130064f8898320aa179c2f98a730a6a307c2eb8c0110fe2b8c85ac783079e3c1a60fc7850f02307c2e34c01841a260c4f8885511de0f3c6005055864616ac20383d120aa1e5a828c0a320a142ce8598edd8ba21e043748edca1671744858c7850f020b5c857c05d07ed3b762e887850f020b5c2978eab1e1a3b740ca806f1682172c05b8fae9dbb0b5c29785d11d5615a4277848500de116476e4273a03209cc5279037948a17b48394d438c66322631a8ad497b721bc4ad427384e6322480c8bdb133a275c5058a3b155229fc54a851b1a862a9c3a18929175231042a29037153a42b447783cf16d542b623290a583fe41c6374865ca06f08347fc4d4394fe146c51d83231a862a747ee8a25202b035c8564fdd8b3e1d443aa86b5074e40545514d43864608345d88a250b3e1d541d38a61080240ea5edc32304e6322480c8d4317b63f742f685f90bee29d44c489c313ee2a4c81b8a8d0e8624a44938ba918822e6483887f1214a22d42a28547089603443df81e519dd41f6191907ca14b29d44e189890a3a147c3df820119dd40de3a18929188230e439e8323041a1aa481b905d8696402639885430c912f6e80c8bdb152617b482e4bdb8646406482d90090bda17e42fb8a75138627dc5488bdb151a41c456987f1100e42a450d80d7214a42b667588c110b64232855c6fb15bd42962fc85ed0a3a147c85250a98b3e1d4435a8a8f214f1bec72a50a5938626246838201184a27dc191856d01ae0d2c428885910d22edc618854d1982011423881d102721f8c0b4810f07b23c42838c41920e21e525edc5ed13ee270c4c485f70bf20c8c1068bdb1762286c2cf8755074e295c72a840713460f444288ae910d220841bc8f5f078e18bc3188ad30152341a5edc5ed0bce0c8c28b90a31436167c3aa8593074e03ec52b840706f22f6c4d150a3841a035c1a58859176e39fa850cba1069542662ca8593094e128c30e808704b92ec606b8bb119d53f0628e851f0f71350e5188fc1146e2ef46a14fc1946228b428d85ed135625c4191856d080e0f443cb895512a6256c430882310d622cc3e983c7078a16bc69f816502c607b42298a0f1a0e167c4028755021a0e9c1bc8a288f13179c07d8b4e84e71e2464490191f8209cc5138a47149a29142f684070f2e255c4ad8e6b0fa6426452586a91fb542662cd8755212e1a2c84c81d513820c544b1909f879e3c6c3c15099862a10fa4dcc5290f7d09ce7e087891912406419190991372) (ReplayFast.packedGroup 6 0x2862000c0230042000409c512994a6285c7148a72a24f04640ab50bfa17e2b4a892c859186204e2891c8ef20fa44861008af0a23f14940548578a23b11fc2b1511b903a05a2708ce110ac91f0e0bc87c3147644667048947183a215476b8a0b13ae267419183dd1f3e1d0c47790c520fa0d244de8aa70402034406b8a9d144a3f7454585191aaa208c22587b908e21f823e1c1791f3e101c3e151178646251c4a08855104621a41e383c503da0a8c02b820902d203441a647c39c1225045cc87970bee17e43ca83dd064621a41e282e9078e251c42a8ed70b5620fc58787c313be26ac3f38ad3103a05a406c834d0a8e0784880510981b20d32714c5350b3e262a3e1c7970bf21e5417488550b5623bc83e8e2904021f0a714c323218a0d240688168961f147c5874c158c063052479c4ff0ae909ce2fb862082f309cc0bc8a4f13ca29344798edd148123ce52688f31496101c3b1902713ca25dc2f385f3148614d460f8b031c5228440ea86f10f060f3c88450d78df62922714c9e512ee14d460f8b030bae43dc2cf90d7147a164c37c832915be03ec714511581aa04f2889c95922230754887cd5d0c49442e0ea91098876388c44150f18f0a1e0c37a8b0291e71d8c52689e3135e25d4513840711e61aa439f8929125e249c4998ba919622ba45cc87d30f2a1e5c4ae85010bce17e4521853521e2080c105910906120bb421f8fcf147a442c886c1d51421442e08c859908ea123425a51098fda2b4c8808b290a8a11dc23787e1019e341a883c4750975441623a91011c9d23ce4f28a270e86249c4998b990fa61e5c4ae85e711e61e0c881c3cf2069418e318862f1a0d1ffe2f990d082f30c8c13987ff02f22aa48318a23080e34b2880c51d0a3e341a87dc859176e215c59190e8a1a7404c2538b4ca1971fb43f887bf08d61f82847c1f70559418e3b18a39064616ac8318aa5080e0f4484789a31536432c544895d12aa254c4ad886b0fa6433486950cb8b3e43dc3a88a5f0d6a400c550508f90a231045cc895d0f2e2a242f385350b3e164c5ea811914bd2f5642f895306f21e5c07d8bd4a0c71d8c50389d30e8624a46208407219633ba0bcc7ff04e605e43b18a3b0e560f44191899f141a15046b78a9d16d61ba477f878116060b241698af504eb120c32e417984ea0c8c8318179144a34b61e890d882f3418c51d8d2d154e282c4eb899d0b560f448478a8b21f629840bc88ef03fe44044d18a9ca203298487990fd8dd21962879c6b520062a8a0bcc3d10646214442c8c4115d221a45db887d06f20ddc1e390cd087610e4083823102f20c3c8798168a1f7423c545851907a20e9c3a9868b21f6083454e86b515460c5424b843910fe3afc85684b4a11f0f447ee859f153a1d5484789a2a1f314645455063947634b4553832321f22a2c8318a2501ae0f4487f5063947634b455390f91516146450589d7133a0c8c1e884010806101453083a70ea61a2c87d820d04022a7483186b50be22a8c3f8849721fa18cc3df80d121ff22fc6a450fd916a227c47d84bd04d219ca87dc3d1064623bc42b885110b22c8c7358bf910422edc87d90e9153943ee34586b515460c5413c86670e4d43e619183d10802298487b8a2501ae07541a488591862330287bc59f208134b650589d7133a0c8c2d58743125224cc5d48c4110d61f4c862907d07a233bc1a4820101a243cc69690cd207b05a41e34d2d8e8624a462083231416275c4ce83d10692035c0688cef040241f486289271926100420184051a5a3fe454585f10a3215e42ba810b093240f2879c81b103a1efc23587c69a5b1d0c4948c411416275c4ce8d2d153a33bc100907d218a24c46ae892f1962100c2028ff921e6188287ac3390676246a879c53503fe28344cf85e709fa307c58186f50d66150c25a50f198722ea487450ef8122025414050ed853e1b3a874c4750d5615143988b54a1cb0b8c17682789ff31d0c4948ba91ff1432e3a1892717321e5c2fb85f90f2a24a462090c510d62ea410080250646130c865851d0a8a438622588b4a1971f043df881d0fe205a417483cca1030f3c0ae83c6a0731fb43f084770a993fe63f687f10fc211ac26187be9a5b310461c8323041a1aa482e8ff88987147c0688b2888d71474235854484eb130c86590e10be6179c20383d104ea34b45b089a3188221f48404f0d983a21b2696c8f300ba017c02990e884eb101c1e884c3219640e42d584c3219643842fc85f70be6101c78687951a5a08240ff85e704e934b619183d121b234b43a18323139e280c872885115d221a41bc90eb01520f1a872c323218a0d2406890e49a5b249c4998ae90fa634b2872c9cf140643ac872885ea1d70de47af900b021909d6191840707a24364875885b12661d0c510827514b943ae191840707a243642d590c506920344876827514ba26cc4f390eaa1db28844ed89a721d71d0c49490e590d60f1c61383c484eb0f44203827510b63104499887d0e86420213ac20107a2101c19185ab218a0d24068827510da0f1c1e2816905d21f0a13ac20d1dae3afc60e874315322a1c29a81190b32123413a85450a87119432e42758a8612dc13a84b4a1c316ac7d88f0d92aa215483e90c50646256c3e9895310d6101c1e890cd08720f1c1e288ef06920c2478650cb864616ac4ef89ab146e))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c5c0876907ba414c4ef89ab20a238244a389411dae21a45cc840722c20f1c1e2879712ba306c3ca81a905d2179c5178ad3184a28c429a815d145a171c2e684e90bca05dc5878168a0a72e041ee916d0ec60c8c828840722c244ec8298e09128e25044a6886110d22e643e983c70f2e257460d87950352179c89f9117012a258c8e45053a2761d8c8b08a7520a643043cb895d228a179c894513f806a00dc4e189a7137e0dfc71489b2a22f0c8c4a08869078a0ba41e3894710aa470403c87e715a6213440e91170a3e44040b48201221144ee3b183dd064644f43cb913b22ce338a89dd13b0ec60c8c8a09161137644fa8e4c9f713b6279c71489f2a25344a453a517198be0d2289dc9ef01ae45c2828cb8107ba1d8c1918541227617b42fc840723924304704894712822154434834920a20f1a8e4d1c51c11471e296852f1fa147164a687d3228d44ee2a08763080e458489d51c38a4615d28e0c023004a0d328dfc4970af946f670491959bbe188285bc57d2133324c44e4c278d6a1d5a5c0d16d0ec60c8c82d89df1356101c1e88b81145a321c2f385ed0bee17cc5188a2f0a6a34b4507859f1c52164c51480fb17aa0de4620886b10ce4314613895b0f29321e2038763204d2e068b6905b14722e042f385ed0be628c4517852f0ba2166c5a785c70aca06ec05e918501da05c25c0c54120b645b420389730ec61e5c4aa895312b2256c42a8c971aba1f4c8cc8a0f0b4242dc5188b8114520e9c7c88c87145e14b44fc909902321654215919497030c8c3b183d1080e21ac1e3816502c20f146d588ef06920b940f382b3170142de3b18541216d46ee1d387f6a37314642ba51b58df61c7a8d9c045236542fe08d8394a0b71d8c191905b080e0f4418a843910fe21f443d885510d62e641a488ef20fa0f1c3cb8795183605ec10081a90bda1c0c4e189f7217d416e82d91b4a36f04642cf81589bb304642cf8dd8a36b16ac3b183231f6217e420383d1062a1e5421c870310fe21f442a886b20fa0d2447783c7078a028c0bd82011715434e35a90d2a36742ec25e8467094146c636691af8ef21712643c5210af218a407d8c86a35b221c46e51ab9f5e172a8d4c5e719a9469e773918519a9462e8c585c4a34b19744a286d2a347251432c51a181b235228cfc53d233b0cec39d519b92b61f4c8ccc407232f0f4469f51958a1618728c9c1610b65426e25e909b2175464635890ba994f08bc653518f808a12ea8c6d1850b95462e0df85caa3130964344518784a60e4a8c2c189016e03ca8c1c045097a426c25f5181807200cc25e517f8d3a08e43a08aeb1f9d309e1918349078e0f1406881a9184d45f63748786a2f7123425e517987a20f1a8bbcb0f21d533d619183db19e945d62d48592a2e7101c696c3231a5945c604980910c5604f440788e084db09b433a516f808e12f27d8c7631f6145b63d98178a06f14d44c544c7892612f20bcc4c702f23e7c81b8a4ea2d72ff44a687d322d14136194904ca2d3101c8a3515b8d3a08e4576caed0e8140de8ad9036937b26f44a9515b9f52292c2038bfd128225345f38b990fa625743cb8a430bce446688c8a11228f0f5c69f51198a6a38a42cf8a3d06522f52854c9e50022005400989189fbb2b4c36f87e29f531d0c49489bd97ce2ff23e1cd190a89131e0bc87c3215228ec1ee8e09128221a47cf8323228e2a541e3816102ca446453f894b1aba221c4a38c1d1d7e2154477907d069226f41008a9d0e862a9c7d48cf31416275c4ce8a2501ba3f743fd880115161ee43e38521098e16ba8a3ca3b223229fc704894b1aba251c60e8ebf10aa26f454e8743154e3ea48ad8cf314493ea651d85e71fa214b47ee859b212e1644345848d1f514266296811907320e5419c833b21322752854c7c302f23e7c8548a31080e458289bc955092e39c2854c7c302f23e7c2039161226e1d0c548916722c227dc4e190c1137a2a348548a1b227e451a854d1611c1225045cc895d21522a028b1c52d0acd45862f69146a2931bec53c47c38f8645242d5817922c2458c8b3c85b129a38228b2c1a7015205a28b1d139154e3e7c860832307ba0d2470489471282252c43088691aba0f1c71780a314fe289406e85a120821fec530881706f2069c0b451618f86452453f817922722a9c704894b1aba456c8afce2f144945760d785f115a5456e2d090411ff5456631686930c910b9e17382a29833082483e82bb18320a028a9cbc3069145262d581791f3e101c8a49152a2af16843aa5155802623628a9d147218226ac4ef832307ba17e42fb8e09128e250442a886917320d241e383c50f2a028c613515190ae453e65884b4a2933e7c8a4514d80262472896ca5d225a28828a4d0c12291452e35a9096a1830c8c1ee90c0a29316ac19183dd1c12251c4a0885510d22e64477907d06920f1c1e287950f2e080405182e90bf22e2a860c3ef128e250442a8869218145168a29147a27a1e5a8a2c9bb13de16ac19185f31c1244fc5398be7142e14d48a1c59f17a945061f78c5f1eb144fe2fb85f906460f747048947128221544348b9906920f1c1e287950192309a89ed13512a53ff67fe80dca277414c3cb51398e8644de494913597ce3822899c1e105660a8a898c0a10a4a15e2897c1ff217944b62f385f313f22a1a895c59b0b42) (ReplayFast.packedGroup 6 0x49fe1f983f500dd2d5e3c1878107e60fd45ab4c558f061e0432c819918a949f64338736a4f7146c67552798be23f12588c3791622217a93bc32124eb0f9c49a527387ae400a938c71f24df2e443a0526d84461962935c3150d5e1c9a934c3e7041a497a758c40d06423ac47c152679e26499661c890ca4c70fac0e78440a4c30de491c840b0fd9497e47888550c8e49763998346a4b7335c6fc8f12a4b311d428d91fba3f6191292bc2230dda1bac1b28369032a01ba92ac631064a208a577c20715dd39de1178e76a4a70fb4372876ea4a318c419288b4a49f0e841c9524d80724932925d24b0eb61b643e7890ca49b1f8c91d524b8df61a3490c52498c8a491e59189490ed949161ee9243869249065d78546a47f184c38a87aca47b06ec091523b89fa06bc569523986f20bac1bd52378a46123c2bd523584a20e9414c4f5987de1cbc7ac40c981920c9c1a440d387ce2154478834f068e034c0648733064a191c32486e30dca11a45784c058aca159c0cc8c04a4671aa43a052318026005401e522f8bfe3182916c02b005e15aa915c5950a1631ba914c50d18dd489e04884bea44b146c2d95223a2660f128a9c0d722a5488659e83489c8b1c042498e449c1707fc705521f81ae04e2892c023004209dc5bb912512d9487609d88151199486e36c8728a4331b6438f52179282221c2d7521590de2532909c16502c20372908cbb71049483e1868438a41b1464516520b90fa4162904c4570909481e366920588ba480e28284aaa40336548ffcc9723d147f65d785489e1b0f147868740a3f72c8c40f51f9841a09f28fbc0950e4d47d63b184190e061e525f8c6f317e147ce877820d13f547c624691ef88e212d28f6c90d0e3d47ae016802f20e145b601c80350af5442619183db22112be657c87e0a23311dc36d90b882f3268c546404b8096293c3b1817922da101c4de85e70bda17cc5228a4317fa25345f387d3223126f62038763137a1e5a8f4c49723cf19b43988574a3cb226c8f1d1870fc2478636f876ca30f0f843b8509b8672461a448c47911221f9244dc3df0dc21dba18ec4651aa905e60258a4f0ec6289c0bc8a4d22da101c18a91e10bce17b42fc85f70be62914358831d1cde1e5218eca270d62290c29a831513c626bc52786f90e061bec3e4889b23621cec26b84d921362844714859f0852164c05f8117123242a40fd81f9060a1b3c168831ca137477c022887f1d7e426a8f0c4070ec61e5c4ad87d312ae39ac513831513c626bc4ba8439087e0f541e981cd0d621ca439386d70df21c0c37d870114922b4c36787e3128a1b6c52386b50cb1477e0ea843ea3bb147c0508b28a3a708e47e751bf8dba1c828dbc635046619ba8d1d1a30d9d453e2b1913b88b243ce2738484a003171c60cd1850ad1012e0bc804b0ed21ec2025cb811476282c4eb899d02f22aa48b683d1062a46fc0258a9d041a268c3528857188239ac5fc887d050209e44b18d050882400421c804305d6298451281c903a646dc3948a8b0db61b743f1915c809746fc2f38a3b062a0f4450589d7133a0c8c025885710a221646208e6b15d2324c5db887d12c6341422090010872298451281c903a606942018f91236e1ac43948fd1151617c48ae87f1100e43cc53f8b0f229e355408584710af61f8c2598c18a1e7179c89d85a10ba2335407180ed02b206ec0b8404b94760f44477820103fe0c8c1a480c720fa46fc89d8a7f218a338c0688a25009621fc75f91d30dd219643a590f314c23e4408c859f02ad474e54586e90cb2197434586b508ca399c551514f8a2e146428d8a8b152a167c714859314c203ec690404b94760c5450589d7133a110421c804b034a100c2cf8a8b0d6217c48ae90cb0fc6341c45e8471091e453a89dc5e714760c548e3913b0ba23f442cd8e570096159c246887f08ca3afc35884b4a37f28ec18a83d1237e2a7410689a30d4a215c4288c4116462fe4649887d050209e44b18d050882400421c8043045e298451281c907fe46dc1cc8a8b01f60e4c39c91d2a3b71b6c36e91d98fb61f928e9d0d10af229fc39885210b42192454a84650ba2158a8dfca3b062a0f448df8a7f23a6215c4288c411cd6324c43e89631a0a11048008a61144a07247c886b10e4e1be48db8a8b0a3215d4246849720262a8a8e9ca3b07a223bc0ff83230692031c8df8a7f19c6289418a86e90cb21d243a5804b1f22220c0ad8d5d1e55012e5068d050882400451281c90096056a8e8c1d501b946fe51d831507a247444288c41192621f44b18d05088240045308a25039216843ab8f910d6a056455180fb023246fc54551d18a8228ec18a83d11416275c4ce8323069223bc06381ff0dd247442e89019152a474c0e990c70882475e3e988e8a3a70c541e891d31b2e23bc0ff8323110e16bc41085b308a60594891865909c21a2c8eac7d10c41474e1e888ef04020c8c1a483150a52149c3e088010c42037447487d31a094746773913b1516145c32c865d0d161ad42328aa3239f125c2ba9099a13212d289dc3150ad215942d08a251a0a1ac443f8ebf2275473631081a50c55472e271871e8a8707fc2a151c98a3615128e0c29f02ba0f2a8a2c0c722a5450624791c2a27f0284086513b88ca42ea88bc59d0ac9430629785d10ac9414e8318646a0a321541a44b818ec6)) (q (ReplayFast.packedGroup 6 0x4a8c4c192bf131e11d44cd88eb0d7e2bdc1d788f5120e2edc06b92c6a5c3144c04484aca5bf1d6c37d8f20a57f0e0c95192bf001e0e0c951802d00ce09d436b92dd921a2f9c96ac3e70eed4b264cd83832546260c18f800f001a019c005802d0b3e241c06b92cd131e09d436b92d5121e243476b8be72592151a96ac38325464afa966c00f001a002c23a854d117a2304591885b069608344b986b915ee23aa893c02b0052449a963c383254615344c152b78e6215224cdc99b10aa251c95b52af8c5e18c4578499b9dee263c1c192a313060c7c007800d00164abc06b896f0b3e1d5c1d788d907ce266a957c31f1d494ab6735872892c70c544b152a58cfe4376342870f04b5406e3168497104a22346814aad841a1a9418a925f10fe10e21c1c9870e72018c017802b0052003c006800b255a4b1c48f92d507062ab43aa85670efa260c4e889191ae23f8e4b78d9f82b6055c67fc1b503ad2ab64c3800b001a003c963891f25aa2ab480d8982990735c448c4c538a32367a556caad133e261c005800d001e4b1c48f92d5255a17442d088d1120e14846418c531b3e23aa629c5210ec24b544b48961001e00340058c530d161ad435c898f11b21884722804511c2237c46e8ebf192e22cc5cc90bb1a4e15e42d7895d0f2611cc08182ef1fc5314e96a867f0df2314a641c00f001a12ac04585050a1a3eda1c1c987155a267c005800d001e4b1c48f92d5255a0c7c39c90dd0ba23bc42d088d10e9e241c3b085211dee4a944c78919255e231446688b510ce18b44c98c83091a12ac3868681045e0e0c9664c838e9e0c7c3428c83045e33fc4bd52af801e00340058d6119ce15d44908993091a320a952c31f0666390c4bd50dd93064b5480dd0dd2036263a86ec00f00ce00b431c90dd04e94a6e4c786e904e93e3623a820d118d3b261ff8b16955b002c006800f258e247c3d7929b0f4e1c2c5564c8387061d3c3424aad8016003400792c7123e1ebc94d87a70df2261c9568aad25aa0c7c39c806300ce23ac9528611038623442ef85211de216844838ce7119a219c641897b1f1a3b2408283ab06f608e446c4c8399ce232459a8497255e1d4c1cc868b19054abe24b800f001a002c1d2874f11b23bdc661898f0c5a3a62952c987001e002c00692c7123e2ab43d7929b0f4e143c957529b930e4ab4005800d001e4b1c48f8aad0f5e4b5418f806507fe071496e808d0c32108c4bd8f8d25364a9448352dd8f4600347dc4aad98ee1c2c96a800f001a002c4758aad11a24b6e2908d9ea5ab003c006800b0bce17cc2f4899f11a22ab663b87af0f520c0c39c896b00ca018c03392d5084a023455685090b994b563d787a918ee0c0c39c842706a206f43c186c50b994b1e95689870e72018c007800d00ce002c3b485e51de2168448392c7131e4b5436c876d25b3252c96bcd5d1c5d4b56007800d00164b4e3af88d2a5a30754967c3e70c56377c3bb52cd9e9e25ea965c62111c2237c64b8be70aea4b26396876ca58f00bc007800d001600b432d865d0d6a1aec34587490dae23ac46c8497008a12f46588ebf11c6243c310871f0bce17cc37c87a5133d2ebe1a38baf0a894b16587820f040e0364961c47708de2bc2956c00b001a003c956891f130e1ce475589830a324adc4a389491dae39ac2a292bf258311d44c752bf805e003c0068067001600b413a865b0dae1a2c35d92bd8e524aee18a88d8a56f003c006800b256b2ff446950e38dae1b6487152b390422502957c71301192c6628c8b18a55b4ad4957899f130e003c006800b25664ab448c52b38e723aac4c1897b0a3217cc18f8e4312de00ac01483ad12fe3f544aa92b312b14ab6957899f130e1ce47558983256a25ec28c85f3063e390c4b78063005600a4007800d00164adc46892b9257605440a9874d0f021e1436b83cf25594aee39c8f99025606ec2e352b98e72075c0d9929d0b8d4ade2f987611b32328a95ac987255e267c2f987391d56260c0158029001e00340058333123225fc3b184071702257469683a512aa25644b792b3992e357486880fb1e560542958c70d1f6d4abe03280630f5e1e14957833307ed4abe3d783510f094ab618f802b0052003c006800b02a605443a783af1dee23644c7820d198611d41a38ba10c990d46031800f001a002c7c68351252e3b2448352ab837a109a954c3ff254f1c4c3d352a38e72166c7784ec99f1a25fc4bd89d1079e10049518ec8a54b25ac007800d001604141bc8865111a3584868852112463b7446852a383aa179c31091d708753b264bd8f8d13a225fc20083cf0f5e1d4c18f8739001e00340058c770f520c0c213808903823b2400e85990cf212b2764c1d5020a3b22950c70b13254a7e0db87a8a52f1ebc3aa802b0052002c94b859f1f32054494ec1b903ad4a6e1d6929307ea17442ea81330efe01bc016800b001e00a4015861b130625fc19982750eaa263c2cf898708ea14642a288b717324a544cf92971f32184494cc1d702a14a5e63b87a90606109c0e081b702a14a562f98fd4a52727443c2813316054a4637283e90eed4a3e37686eb00dd4a3611c863306f6041c3df528b81de0d9a944c3cf06d54a1e2bd8e8d9d1a19ca942cc4f09794a0e11c8105092e1a7c0228d03119223345fc881510ce09fc09d843306f94a0624e849f15a9) (q (ReplayFast.packedGroup 6 0x4ce6986899f0016003c00691dd12420ccc846896f261e0194031802b0052179c1fb87870dae4ce437c87ad07024a66212838d25314ce697f892f1cd64b9c38f530d8e723aac4c1800f001a002c8ee930d12414cde3b19336a11b1ce4755898325fe24a4620800f001a002c8ee8921066624644bf831f01ae423299bc41b1eb50ef638083bca66b10fc0c08438a6670c347af8726a6534c9c21d817f1a914c9e0c18d48a3bb003c006800b06a2247497f89311aba4c444c19329063e249c574932706f203ec1bb892918822ea48ee92e712d22584017802b0052007c016862b0c4207240d281d503a625bc0a8933505c20c5421a8973075224641a381df219614042f89271021a1b5c9998804a66b4bfc4938ae9125e39ac973831f12d22584017801f005a1c9c3948f5f0a021b5c56993338cba1f8c36d898ea6534c9c97f89330fa60c4c9948438a6234c3c39c802f0056003c006800b1de215a42e888d10c5618840ea85e926214c9e99392ff25ce0ffc206899f0f5a1be4998c9311aba24bc7358727265f10cc31552a18c5a4a82996c7010bee1e4a995d30f001e019c3c187870f3a1b3428385bb09b54ca6007800d00160f4c4695327a5fe24c46ae93258bce1882991c1cd0c494c861868f5f0e414c3e007800d00164c3c48f4e458c06391298ec3d70edd4776973800f001a002c1a8891d23ba2484199891912fe1d1c4948be7263a4c7e704891ea63b003c006800b06a224749738747126235744948c4123ba2484199891912fe0c7c39c802f00560f44064834912de03444918ef10ad217442ce88d1130e4c5e2f48620811b1c5c046494387ba250a8eec739001e00340059317020e03f400e896f23ba248c2ce8ef0a3bb003c006800b06a224748ee9316a63703441a45319880225fa98bc31f001e003400592ff124e2ba498ac37926271004469531192de167400e530fa5fe24a45f390e325a61db2871c02f005a438a986c333123225fc97ac3d125e94c2e10783e3068d4c2620388d2883b10747af8794a60f39f43a1530583aa241a981c40d06ed39563b18e548c7b2ea445a863d0a894c060e8862aa5ff003c006800b06a24bf63a1891ca367003c006800b2366234a97dc75b193d46ce3b1800f001a002c1a8891d07a2101c3a18929124e2f9c5cc87710f2e46cc48f52f98d5208346a3529fa53a4a7c0eb52f780c600ac0148d9ea5eb1d8c203800f001a002c1a8891d063e25a44b0801f0e8624a44938933175231044358b990fa60d241a390c5078a0f1c3ca8797183610e406881e1056e0ba40d490caa54703ec94dc1c902a146ce39c802f0056003c006800b0ad217442f688d093a343444c3499b83aa0e0e21d8e7910fd0d464cd8977066625ec94d89d100c601941fe8351133e25fc3b1800f001a002c1c192a313060c7c4b0801f236625cc97586b90d161aec475898f0c5a1bec979c47515be3c244aa86dd11e2365441186491e724bc67e092ef904e08428d9c99b12ee0ccc4bd929b13a2018c03283fd06a2267c4bf876308020f3c1c192a3130615b418f896912c20c5421c893f10fe21f443d88611d7e21ac5cc8379078e2b7c60d8f5d23ea02a487587f1112e330c8d9529b933625dc199897b12fe0e0c9518983001e003400583ad0756241c46c840125361d3c6618ef7131e11d418a91df21764bb65b78882a537003c005800d133625dc1d6890707064a8c4c181d525361d2c345833312f625fc20083ab11b20c54976843f132621fc5b88ebf131e11d485d52ed933625dc007800d00160eac46c831525361a2c199897b12fe10041d68907063e08e41bb886317f2011413f529b87064a8c4c18ef7131e266c4bb833312f625fc200800f001a002c1d588d9075a241c18a86a523be011423a887f175f3afc25f499b87062ebc94d896f0b3e4b243a5899aa593018c01580292143056c0ab811703ad266e1c192a31306002c006800f1336247c5d7929b12de167c97387af133e15b418f896912c23bdc3ab898f075e0e9c46c897b041a0c5420690a101a20364964834707c64bb447688f718722ba43e9890d06f210fc39381a10e0243aa976c20d12d2258400f9119255e2d52966c62f0c621ee2964c31f0e72215c6208b2317aa1cac5aa50a1841a0c7c85092c8a5374b34005800d001e266c48f83832546260c033802d08ea4a6a87dd0fb06954bae0328029005a4ba614c829d05e60c62966c3832546260c06b92cca5cf1a2c77b86a3131d2ebe1c18baf0ea2003c005800d0b3e241c95189831dee263c972c0d725c711d4966c1d518f54b2618f820d198647f25d7c00b001a003c4cd891f07064a8c033802d175e4a6a8fec47516aa0d2c39891fc975f0e0c951898308ea1a2c005800d001e266c48f831f175e1ae4475862d258e241c06b92c90c8a1b5c3c183cf117e1532964c8f5176e1532963c59f213f0ebc3aa4baf87064a8c4c1868b00160034007899b123e0c7c46c820d062a2ebc47b8c3910b6243484f8346975f083423a831f21722d5436b87310f060f3c5d752bf862a09e293ac23904f13f8e36c927493374b244cd83832546260c18f8063005600a495f898f258e1d2c96680d71fc54b1e964875507ce0e0c9518983257e263c23a899b0d160c7c007800d00161b6496386b911b2083476790b8a58f003c006800b0706) (ReplayFast.packedGroup 6 0x10041e88cf103924412229cd7712de202408b802b0052054c0e48ef1101235dc4b78117005200ac0a981b700c64a74229899f0f52002c007800d10fe21f460e8be712fe382448f87af25f93bc64bd800f001a002c5e8ccf111a5114e6bb896f1012045c77889830016003c0068063005200ac0a9929d0b2614d44688517039206744bd832112c2007c20687610bda32744aa895312b62154430882311661f4c859837906ee07ac2d7922519e2114c054901f02cd25ae2ce9162901335dc4b7800f001a002c4048ef112452026404899f06a2003c006800b12d61d8475388d092d725ec404899f081a35dc4b5800b001a003c4bd8809133e103403181d71aee25bc190802b0052054c07d837910c225543cb85ed26f125ae2b6896f064225a44b0800f001a002c2cf891d0e86130c4938b9915d23d743ca8c1b21d522663ae8c9e90130d446bb896f00c6075c404873b005600a42c0858d02a520266bb896f17a23bc403181d712d6019c9bb83cf1afe20244cb859f0f5e31dc3d48785168e3db42ef480987ca0f8c6bb896f1de2260c2b6897b06420cfc0158029001e0034005873d11321d0c21a892715d20de41bb80fb02a20ecc132880926f3234429a9378a3b3476402348098e8624c46ae892f196224a45d484c30c4a17bc404537986a21cea778c59d1de1226639e856d1aee25bc4bd8321067e00ac0148743125224bc493893112662ea46588ae91aba1f4c1bc8377087e03ec0e6815107660994261880992d2258400f810d100a20243f187dd11321884238846b008e341c25b823f09fa12829bbc06303ae35fc88252c989fa19b2882cd7712de25ec190802b0052003c006800b25920de407d81530b3e24743a189330fa64412964c00f001a002c430886710fe24cc21c92fd001e0034005859f25920ebc95d510592f610ec0e684390ada35dc4b78321067e25840158029001e003400f800b01f6054c0a8859f0b3a0ecc48e898304ca1d0c2618929124e04346208ae9100a0d1c1bb8829056e077c137910504252f4603181d70ada35dc4b7897b064225a4007800d003e002c48f83e71afe2f442cf859d123a260c3a18929124e24cc2618ba917ce310457487d3193e1ddc1a390b306f210ec39682bf039a151408684710fc620125e8cd7712de25ec190802b0052003c006800b2592054c07d937717a224729bbc3e71aee25bc4bd8321001e003400583af11b20de4430887f206934ae1908947129a215443087d3068e34ac1ba408d8e2a02329bace7b10f94dce42f937197ce4bea9b7c2f90d9d4db64198244a6d70f9c0078067005a21fc43e885517ce0d1c56d820d0dae09d44c7536987ce1034190895512b6215443087d3068e0ddc9b3c26726cb0f9c21c536382a64d860958f9903821ea29afc321081604241bc535d92d2258400f912184124482859c3e5216509be183822f005200b4345826f052e25ca57ecafd08754d6e30184930ae94d660e4815299e31004678531592f60c84007800d001603ec98a53578c761d029aac6f926a7179c3d25351805600a4005815702b64d3e0da812aa6931ae43ab4d77801600340078d771c6624729a3c5e91ac135de4bd8321001e00340058d77123e3a8c9a389229d470f9c06b834910b221545db89471d46151a9a3c97b268e102c204800b001a003c6bb891f07ce075494c898726924d36470862aa69717c43145349820a0c844b48961003e21544308c9701920d1c1bd923703be341c8ae8ad309263f129a3c00b001a003c6bb891f07ce07544bd832121b210ec491887f2532218459089869aef003c006800b1aee007494c89831afe4c6669688d29aff4c644bd4d7783aa25ec007800d001604146bb892325fe234429085e91afd35de4bd81051aed22fe06b88bf19d94d163aa87510d760ec29a1c6d90eed48b6031802f0056019c2b3922d0a5e178a9a0c1391a2a0dea99fc4971e9d4cf61bd933995d223728fec20d0d5647f2995d1710edd4c4612d8688883f107c1bc81ad0f2d4c3e0518166a61b107c08083789adb35b42bd52ff805e00ac97ac5d125cf14bc2b448738f8e21ca94cc59b1de314b47785245931e2dc44c951e590ce0dea604c51b181147760848578a36712b42cc508d8ebe4792604c0d72489274641089268f8708e46048d6a86a34b9c017802d25fe24bc73583510f86263c99d865c8f874bfc1a8892f1cd64b9c38f800d0016003c8ee89210666246497f8929188225fc677820f040e0d444978e6b25ce429c4988d5d175225a44b0801f0c864c44315898303a61f0a1a8c00f001a002c8ee8921066624644bf8351133e46cc97a898286a3003c006800b06a2247497f91dd124225fc199891907a2019403183f70df2274449987d3261e42344b792990f5a1e9c3bc932aa533002c007800d23ba24841c09298a11b34fc6c68eab87fe34762f387ac93a342344b787391d56260c97f89271926002c007800d23ba2484986899f2672274468e86f925fe002c007800d23ba2484199892f1cd64c3c973806500c60fdc3c3933b8dae1c7a95ec40521993476005800f001a47744908333211a25bc987806500c60fdc68e92ff125e39ac005800f001a477449092e726760e8c95e533b80c600ac014929902a24a743d649d181f604644e852998016003c00691dd1242018c01580292531)))) (q (q (ReplayFast.packedGroup 6 0x16846cf5127805e167c89353859dee263c348862d005e0d441ca839301f6046411789870a324a1e24b92868c370d4430d5383805e00a401692358d7248d294dc02f005600a41ff8391253610f29c0c5190af54dfe1288f1526c60a4a9bec36912ed2fae5f58742a6f717149bcc50f0d994dde388860f0f594dbe0d181a50f2d4dae3858688a6c70bd418c51eb84ba0c049b74ef7a3d63bda982c7d311814bae17f825ca52f075406b8136a2c723e43934ef7801a002c0079163132e4c1448c891f25d6267c94b8ef721c61a2c35d86b511b223ac9a8c6fb26b94bae97583ff26a14bae8b192eb132d4d7618a83e71e414c160178351005600b41d08368a5d73bdc35a92eb005e0d44005873b260a0e4c1cd83a70e961ea42c68f9aa60b003c006806704ba022c18082f90f5a4c1436a52eba5d600ba9a8c00b001a003c48f90e322c6265c017835100ca018c015802d07fa25fc1b5875f12322b6c4a687d320ae25cc975c3a50d764baa98fc439262b1dbc989cbe710f94c162df84daa56f148c56a5297801e0034005875b252d458e007800b001a0d44015802d22c60f3c1b5891907ce4a5a94fc2eb253d4a860f481df068d4a7e16f8438a2c7003c005800d22c64a5e8f5891ea48b0cb428f88b49aff25dc1a8802b005a4a224bdc0a115e109be2338af084d711d495b8ce8805f003c006800b04d624746bf897b005e25dc0158029005a1d0c493893315d21f4c13783cf087210ec1838315039207544b9896f0752054414980fb045e0df28b1c74312522f9c83ed0e30eed09ae135802f12ee25ec1a8802b001e0034005802d06d20dac1d583ad0e9a0f3c46c8907062a41f41ff840d133e07543d484410bce221283ec00f001a002c017897706a200ac0168369075a241c1b58ef1879e442a6bbc3cf1a7d09ae005800d001e25ec135832911a509be017897706a200ac016836a84d725ec007800d00164c4c017897706a200ac007800d001600b4135886110ce21fc499874304dd09ae007800d001609ac43f8c1d25fa09ac017897706a200ac007800d001600b41b483ad08a6241a343c75d0ee1114e96b888284df265c1b4836b075a0f3c69f890684d725ec1bc80fb005e25dc1a8802b0052003c006800b005a0dac1e7843b0392054c982425f8a36151a017c02f1aee25bc014802b12f60c84229898704d6267c206825f06f203ec0a981c90be622148b1425f805e114c4c3826b133e17cc4bd8d7712de00ac014800f001a002c432886126e6223443f8955123e328c3b088d125fe260c83e90d0805f114c4c3826b133e17cc0178fe710c900be4bd83211aee25bc017826b133e1034015802906f203ec0a881c904be256c3e98ef084bf25ec229898704d6267c007800d00163294469402f84de097c229898704d6267c2f9897b081a35dc4b78321005e003c006800b005a16841d7874f1306236428c868706ee08e44c9865b131e11d434086f90f362554916ced71aa91a1e4328861111a255467385750f36264c24686f90d0d097e229898704d6267c2f9897b081a35dc4b78321001a08bc1bb886510c2219c44689551266328c3cd87430e5a1be44cb8575075e1d3c246867f04bd09be4bd826b133e1034229826f0b4509ae007800d001609ac469516392f635dc4b78321005600a41bc907d81f641f40a9507b87c641ea684c4991a120912882c3e3068e0e0e15b843884df25ec007800d001624743a189330fa6249c5748d7712de0c8419f802b00520de407d838304de09941d9815120fb0724778438387ca074c1c1426f88a6261c3a1854112623574007800d001609bc1f3891f25fe202698b88d084df114c4c3897b06421d0c4938ae906f2041c1bb935f12661f4c4978cb1125231046bb896912c20d24137843884d725ec22989871aee25bc190896912c2003c006800b08020f4413589231012168448e8743070624a449789271266074c0e68c4119622ba43e988ef06923f3c1bc84390142099c137c26f05c203743fd88010fda1f7402384c69013002c007800d04d6248c83e8809123941f62298d7712de018c0158029001648b43d7929f26c509ae4bd840108a635dc4b78321005600a4007800d0016150413593511012265c1d788d920fa247c3af8ec726d603ec9ac8cf0a0fb003c006800b1aee25bc229826b26a220244cb83af11b20cfc032806307ee0f444bd84010f5e1e0c36b8315127e2ab4922480987a225ec2008d7712de00ac01487430706249c0e48ae9262a054a135c453130e018c1e88d7712de25ec190800f001a002c1358743132e202442f8ba917ce310485988ef06920344704891f252e0ebc46c8d5508e2119c9ae48099aee25bc229898704d61d0c4cb83d112f610041908063005e003c006800b005a3f3c1bc822f020e202448f92970e9e0ebc46c82391326196c4c78d6f25421a02404c51907a225a44b0801f0ebe38244a38941129a3b5c42a882310d21f4c9948d5511de07ac1e2847108ce0acc578426b92f610042298987001e00340058929125e249c5d48be7188232c4574935f1f9e202498f897b07a223bc0ef8321069203448598453130e018c6bb896f12d22584007800d003e002c94b83af11b241f4135823504d2131c865480988a615042d144539aee25bc4bd800f001a002c229859f123a1d0c49987d312fe) (q (ReplayFast.packedGroup 6 0x234a1a8c7930df21b3426085ae803f0754014802f003e25dc4bf8b15001e003400583a1123a3bdc4c7839d11b21aa43a389330fa600ae18a8440803f002c007800d0ae6264c00f883d183a4bf4005800f001a3bdc4c7938311b21a94610401f8016003c006801f0056247c470835092c306ec09243518016003c006892306a21cec296898725fe38b4468402ba1c625844a3802a92c315cc4c990e3001e00340058c1d25fa3bdc4c7800f001a002c9c188d9198649a2187c6a524d100ae007800d00164b4c56d401f81ae3bdc4c7800f001a002c00f83e312c2310443e8929132e23641878d04803f035c77b898f12d2007c4b9820d130622f44608b2310b60d2c1a7873307ca00ac77b898f0d4a19224c1c0d712e631a44c1854880cb1aac23a8bb500c931a677b898f041a1cd487d49839dee4b02015c477005525ce4b98997130624a24cbc00f001a002c0178029074a4bf24c1c0d71dee263c23a8c6892c30f8c107834e901b14842f485748ae7002c007800d005200bc2b983a3120e075477b898f074a24749c78d328b7318342c945739306261c007800d0016236477b898f20fa15cc48e8d33125224bc61c8cb11906265c48345739306261c007800b001a00bc01483a7120e41f41d0891901ae075446c85b9101a04dc07f81030a323bdc4c786930c5a23ec4628b69041a25a44b0801f1ae2231c2b9846f046e19ca83ec983130e003c006800b005200bc49190e9074e241c0ea849720fa247c97f88d10a4217a46be8574a0fb003c005800d005e00a41d38907074241f448c5127928e4bea874c00b001e00344918983130e23640148ef7131e00bc4b4801f123a34cc4948927126230e45f38c411926357478588d125fe247c874812d073e246410687ef07ce1b8c372834f1e0a0d1c1f783271ff943a6007800d00164e6243ac87508413c2e2908d7f8bd2339a0d8c163080a06c2641cef7131e003c006800b11b21a4c3168029005e0e7c48c820d16a9265e349849708ea463a2dccef7131e083461c8c410fde45641a7834b05820f942dc498392fe2c54007800d001600a401788d9130625dc1d0891d073e241c77b898f1a6624cc3e9800f001a002c83b88d8930725fc77b898f0d26268c62089290e8e265c191862d162a4a646b78982962b0f446bf493587a20c8c49a499f924e2e645eb461b87d61dc22dccef7131e25a400f84e3005711bc01587e0828704841cd408d992e1ffa033c5210119019610691fd0e662d52016c4690c5e1922015c961003e0c9c19287b880530d44015802d00524df2031c307087100a6032800f001a002c031891d1e16260c77b898f005e00a401686a708ea1d1c494893318722ea43e9806712e60a64128829d11d60c1c3168b5518d2035c1a2896f25364e12046c5fd0af101961a8802b005a01949be40679dee263c10690e880cb003c006800b00c6247434587471252310477b898f2716018c77b86bd005e0d440328029005a4dfa031c00d0016003c30d8919005e3bdc4c78f0b130600ac0148b15133e320c4b7912725ee050c4c3815108ea0454031891f07ce355476b89472685018e4c185190c363bdc4c7835100ca018c03387af07ee1e0c3c286d70bbe33844c9873b011a16e43d24c83962a267c006800b001e186c48c802f1e16260c1a8812d01ae0754641839501f604dc4068ba9271a247c3d787550f5216242d24c8387fe34b44bf4b159dee263c7858983005600a49cd89870a32320c4b792f70286054423a80fb162a1ffa641d39b130e17cc7858983001e0034005861b19054e6e007800d0016186c48c802f1e16260c77b898f06a2449c48380d703aa4e6c47088e9101e36543e9813701f60e541cb83ff045e10fc4b2831513264e0c4b9539b801e002c0069127273338bc483538d9d461cd467553879bbe4bea785c00f001a002c785939b133e4e649c389072532261c0ea85f30f624bfc46886250a4200bc1a888e111ba325c5cc8579272603ec9c65399801e002c0069387120e4a644c3861b12323bdc4c7875303aa17cc31488e111be4e645f3872d0a422b7446892ff123d4e6e007800b001a3c2c9c389072532261c30d891903aa41f448f87af25fe1d4c46885210bd22d949ccc68b1dee263c007800d001620f464b8ce713264e0c61088d8a0fb0f9c96c907ca72f388c4a5539588222bea9c9c7610bfa1e5a785c00f00160034785891ca71b0ffc1ca4f0b801e002c0068f0b120e186c48c938d07fe3bdc4c7800f001a002c353874712661f4c9c8d19711a54e36005800f001a3c2c48381d5271a4e3e7118930a71b3bdc4c7802f06a21d1c69986a913263c544b94f0b9dee263c006800b001e186c48c802f06a200ac0148f0b13264bdc2ce89870e86249c649814302a203ec9c488d125fe247c1f3938d1e2a23641068f0517d54e363a189330fa624a46208ef7131e00bc014800f001a002c01683ff072210e41838293271723644d188d2a71314842f48578828700bc1a880630286075c0db83949e17018c01580291b3e3bdc4c78d33124e324c4978b3512523104316868f001a002c007861b123225a44b0802b0052007c2ce8987092e3bec336822f05da4e240a880fb246e3c2c2bd85e90bea17c429288d10fe24bfc3df891f07ce4a829c4c02f00c6050c0eb81b707314e1e031802b0052) (ReplayFast.packedGroup 6 0x248294cc1c302454a4e19a833718414a3e5378ef314bd193601380250c9949fe922832b0f7d18fe31f925c995b105c56f83770df232b292bc0d9218e31e46a4523181823e6a8fec9dd002600540088906a3a70c841bb51c38e720e4c1cb81c1024946ae05d80f6a2cf415c5325159a15e0ddc1bc8239020a287a878ca27149228f48018a3ea15f2a148e98a648a7f08bc35d89fd0d72280434590f10a7d16fe3b288b48a7f04cc3a4805f00c21aec37b8785050e1d3c63b87a70a7e017c857453f80fa01ec02f842704920ccc15683690daa1cec23080bb0aa616fc2c0853ea1e31b5c31686f921e143ee1b480bb161543c66fb866ea1d3026c04b829721c71d3c14950c386262bea84ec5e71b1941f622291c2a0a701f403d807f0a2e14bc2ba85e92041406e259813c96af1c2c33f400b80162d5a7dac00b24fd3d8e005923097e3002c5f84f0380164a3a780c00b1ec53be6005925698ab002c62a4c058016301260fc00b183d3bbe00590f09c5b002c8614c8380163bba041c00b010526d600589b48103002c040403d801600f24eac00b13a902160058084807f002c01f4c6980163ed2020c00b0081273600589cc985f002c7804b0b80163be2581c00b16052c060058b0a80df002c0374ae380162c024c3c00b15c504a639c85cb02521732404d2c51a911e66005803f0082261c34288eb190631a447388091c5a1e143cc891d184216843d7801d120e246c24b81d50be6249461786288f33002c40487390f3231a477b8569007e01044c3868511d6239c34886d7010600ec699892918722d4c0ff8f0300d203c448c87ef11b20c6414b4f0380161e644678ae29c5b002c39c88090f3231a477b8569119e3c0a4c3cc8318d220243cc87391c5a16843a48ef7130e1e12781c19515c5261e2b48195130d3bde27784849c5b002c48e868b18d21e6436b803f00821cfc4978e6b0d7a3a7c3444c838f321ce4404856309de1214634c6e90f312f0e3b085fd0f25261e1ac80f29013002c3cc88cf21391e660058739007a01045e1891d130e1cfc4988d5d0f32007499285988f332f0c48e89870f321cfc4988d5d0ba220225e1cc2117860072610c00b0e7231a25e1c00b0f32174446885e90a4200fc020862111c2238c64b8e6b19ce23ac34286890d161ae437c92bb0e4d1e660058739007a01043c08c2111a22f0c3d7891b1906263c98487610b3217b43cc801d12aa25642908c971aba15d4005803f007a010401d849711d618a434281c903aa1d243a58159120d2f0e00580830f0e330c6108739010a24745e185690da6333e27384da99870b241564ca1859e0c624c3c00b007e01043458695130d2f0e5e18ca09843002c040878718421e0439c803d0082233c64187af171a1e743d0891d139a23ac34a873f1252310465085690aca330c93f83f509ce46aa661c00b063e247447586950e7e24a462083cf12320d1c0ff833d1dfe27542d383a3090a1b0432c4ca1879e0c7c063835906922462641c00b0e72020404287b30c3e31a62cd8fb498431ce42e38bb5831605c258ac2c90da5265e36c8b5293270b1c156498f8016263a4c3c68511d5260e1908f030e8125de37488e712ee247455f89330fa6261c37488e712ee247436b89971242264c4c14997801600fc01e8bb907360e5c46c83ff073e0c548ef89069327002c4c38977123a1ba447388cf15c61b5c0058abf12661f4c4988c3112522ea461c86f907ea1a840bb803f008200c446588790d1223ac5a986fd03fe0dac06380eb01e2241c49181d51a021bfc09b81012071261e0058977123a1ba447386ef0dae0ccc4698921130e246c3b18417157e249c5cc8795131f1be437d89cd11d5261e00583331242234c18f86a10102020c0428031119621e42138401157e24a44938c3915d2324c1bb89830df23edc4e687ad09b623ac2f3860b0c5a1bf4335801d0c8a15d42248e3893071a8493849778016233c57183f50dd2239c37886d7010602144bb87af0f0a176c5818197124623446678983063e3edc469870b0eca23ac316868d24b1260e1b3836b075608a24bbc00b007a00fc5af8921119e2b8c1fa86f10dd21b5c041803b12360c64206897713060d94114829b11a61a2c35c876311d61bec784498391ce0eb41d5890711b20c5435291df12ff4ab4440497780161b5c37486f1119e2b8c48d803d007e2d7c49083f511ce020c0428739063e25dc4698355075a0eac48388d912fe1e1458188d1199e17b47db86f924b525fe00587790e9a3ed42b2801d124617cc28c8e4292ef002c48d88d30ec60c7c39c803d007e2d7c490840d0de2020c18c88cf15c60fd437488e70dae0204020803b010a00c4465887912ee1de44bf80c701d60d6c483829303aa236418a86a523be21fc440887b11e2203c4308e6b173204dc09e9321261a0ddc60d80fd15a609a4829497f801600f401f8b5f1242239c01d8f9305361d2435c8fb50aca055c475801d1246241c28c901a92ef1ce41fa878525261d542ed8193032e18740a885990b4925ce0f3824492df11dc2378aee89fb15ec27e857892d3082c1018af08ae70c8c469402f840e0c941a54029820a04da00fcca10a91003e06b8064801b459c5ae400b8016003c0068ef7131e00bc014801f12de0e7c48c83a311b208341d3891d0d521d1c4948c4119de))) (q (ReplayFast.packedGroup 6 0x5134500869313c20e9469a93e3045951363538a052897334c35589e0a88f1a2c04d8097288e2814354868f13c228041ce8cd0a88f1a443558a0119a627826fecde51bf94f2e316866e9dd717b43c94dfd9bfa280477589f50be64f2c3cd4eeba88e28146fe8a010c5a214c1b7856d219e3bac4aa895b1b2a1f4c337822f0f1601f403d89ed085a46644f294498666493a6fec8531bfa27846698a05288f1cfc4938b991dd5511665a8f7c9bfb3bac4a98be71bfa2824a21c6d90f7950e632383cf03fe0d92881c1f1045137f631c8eeb12b61f4c4ab8e6b0cc237f488187870dae3c4a7bac33328813bae72a89ec91ff1b743f04871881a18b4349823911fe19ba429c85313c21aaca1c885313c20c544388e6d110121c642989e1062a50e431c8eeb19b61da44f4840d1342023c99a843f087207341e787870dae1c847ba890f12161cac397876311e221845cc864726060ef4105820d046a0fc44388ad2a873214c4f086a51dd627a442989e12872256c3e989571cd618e466d840d062a4f74394543993d23bac31c8cdb288636dca1c544390a61e2ca20c04b13d950e603d807d00fe32eca2090209dd7282436c807b00fa01fc4f48a0928764084a21875b10a627842068639249637f47ba86f90d9e4eeca1c8ca3193a27d42f38eea9eeb3dd478954438c72017c03086f69dab1d0c76a8928a883328c64e89f50bce14d4a03543f847223f2a1ec53d0a76233aa1dccbb287330d43de53e38136025c14e81f105354eee03d805d2776005c0b853bb80fa017c1564cbb8bda32ea70fc45d0959214e13289e9081a1e2c31c89a1011e259c70f8a050f662afc3508929124e24c44998c3917322ba46ae87d3077a214c0ea93e1087610fc1e782b9061a1fb43f88ad3104e20cc9dd86fb0e3624dc1bc930301fa091483181df1a8d4eee4f4840d1efa282466d878490a7281455f892719262ba45cc892f19621a84206878b13ba4eec4f893e310a61e6c07d85e70be6471c4fa859d0b254f8e4ee840d077a09944d0808f0df21c0c37d8a0127c627d4296859d1b6e3d7464e87ed0bce1f5c2c8804722f54f8e2f98ca30e5a1cbc2ba8ca726054eee50293bb275227d29ddc2650ada4eea9f0c5f926454eee55f892717320ef44978cb112522ea43508475097e12d402387d711264eec2508b1f17394eee23a93e29c3f1e2c31c809b0132025c03e805f00fe04cc70f89f127764f844ee83af0b3e056ca108c81174a1ec434586b914021c6437d862d277e1b5c367878706c6423c14953e1a77618e470f89f113d201f403d807f03aa50e42f385ed20424d3429a812d026601ec75f86a308ea12d4246859927c2048aa1cc1d51c5636dc64e5437992e255465153bb8c72387c4f889f50a3227a420693bb0be62e64649879b19ce15d437c8a01091a1ae433f53bb91ba3b0a70fc9e91c3e27d4a1a89dd0b420ebc9dd54358be64fae20681d527d635ea70fc1330136025c03e805f00c24bf4296859b1dce121400d84570b2a379c70f8757045a50ce35c943184c60a4aa17c6d7165d3abe2a8847f1d5d50b6063834901de2792a15c3e728530c841a44e8988fe3a22a13c2ad0e321b3aa12c5191c9d508e2388544a843026404b805d02b6056405a80f8a83f26840478967283b0c34861541b8dc20c4c3905011872a40441cc5419845e474aa0bc6b50ea5505607d8bfea82714ec39d48f38a0223ca60acc9317323052a08c6b12801503e4aa8953281b3b5c5f393ad0a8932be2328caea817317412f540983fe09f2a03c5c509b23882a02c5350b8e3adc39d531d8ebe4c72a01c7390a7203d41b55401862a3f0a9ffc5010e3d4ff60ff8b52a7f7103459053f989b217129fbc70315a54fd635b8ac29b8f371c21c53f380fa01ec6698426a7e310b45ff53ef985227829f6d08f0d9d4fae5cc8ae90f2e1cbc59053e98d4e11d45c953e7865234829f2c369016a2c2a9f1c44f0a894f8605e85c6a7bf0aec21c53dd8dae1c6c3c383cf08714f6e1cd828907294f662f38cf28a9f17442a753d786460f741a44f598f723d643f053d58e7e2812924c6d924914f4e6ca866ca7a32cd44ab88a4a79f179c28c8e9aa79b1d3414d53cba40225529e4c74d0e920a729e3c78114114f16989843aa787444c64e53c18d2e1c7a9dfc4750e3e4994322524788ea3384322872d248d4ef645a885f16412cb60608b2c9e9701fc03e807b0ada0dbc9dd83a921521ab46b38741124e2ba44948c410642026c04c809713060d240ff80c7052e3d2c0a953bb8132025c03d93aea773026c04b825107460a6a9dbc533119d4ed6195823126054d6e6498b9926b61c049d9c72d0f254ec62328656a75f056c0ac80b502554eb62328caf0ed94eae3748a08a75317cc6d953a7892e414a9d2ccd520414e8e0778564a743092c14b539f8c921ccc1a5539d80f220dc121539b87ae29429ccc6b70ded4e2e1d28752a1e72b2c87952eb872e4bac1ca5385803203d29bfc36906ca06549bf5383866a0da41b286590cb60654277937f85ae01ba484c7c912114df638987aca61b1ae45d251e796b2324c8f352fd8a5a4bf297fc53d0c1a05bc2e352fd8b36158a97bc53d0a762482969c4f1033201ba4dcc52713714b164c383f50f094b06478885524ba192295dc24f0d014ab63718d28a53727a40098011002a) (q (ReplayFast.packedGroup 6 0x19b27a1ca05125e32c44948ba91872383c2c2808f12ce11d425f8f4323b6011a7acc099012e01ec2b28f5902a52cfe3da8b3ea6a7031c1b650e981de15a259fca050d4e281459f90e9141149e6077836aa4ef14d45c650e98e8e1b64769ced312513d66299852d02553d4e5d48c391ea534be4948abe9a3f09241c94b3f940a18e466d87810dae2cfc4f08abd17222afa59fc63919b628143c2805f00ba0fdc59f89f1048e283431c8cdb0f021b5c2c289dd0132025c1d480ef02b605442ce80fb13ea347c0ff873f1a8e249c398862d192615e4500870b26a52cfe59f858513ba091c506863919b61e0436b8f5913ca0ea403e807b19d2437c31681ff14022c5c69784269eb311d455f8929125e30e45d48cb1097e3d0e23a85851342259c67490b904d618c43178997808e03447a145858b0a3d62484c9970e751f2e36c92768b0b1f2c591892f121228046998a050b0a43a4926c63919b642c2874c7cb164624bc4848247141a18e47ac87af155e4f527acc7cb1646252450486d91d713a4696a90a89b6f127c93c4d0f87fe3474312499783aa0ccc4f689e90ebe0f5c20093c50edd214e3968b288f972424500862d1d22282436c868d0c8a11944cb81ff0f961ed409988530e7636dc4f08f590ac6343a7acc09b012e4f226dbc20d062a279419989e913da0f5c49f4853921228043468e9114121b644cb862d0c8a1f2c3da8db713ea04cc0ff812d00fa01ec03f8f5921521fbc4f08853045e18b424b867308ea240487489f09eb31ce4096809b012e3d644f083ab05260da411780bb092e19cc585890121d32234a254f598a2e075409683151eb20e8494189e89eb31ce41b28369079e02ec2208b0b10fe325c9d34db7826611944848a010c5a4bf4687d24713e11f2e4848a011a1e28147488a090d1a1cfc3e589289a1f2424500862d1d22282436c868d0c8a265c0ff812d00fa01ec03f813321d242a43f7820f040e2784429822f1b6e1d5468789f5255a11a424b867311f62f9c62089a1011e259c1f380c91eb143a64848a010c5a3a4450486d90d1a19144cb81ff03aa43a44f0944f074227a411c924ca89f242431c92878d7e1d4a874c247141a1a34316809b012e0eac1498755045e343c4fa84970ce624046fb8d5d289d3a464848a010d1a091c506863919b6516c50287af0f02161436b8909140218b40968247141a01f403d807f21521fbc5a9864513c207fc29f88531b6f0e9474848538c72017403090e908ea27c46db885301e53a464f48909140218b403e822f04c60a240fc87510e76343c28b89f5020a4a1a29fc09b012e1d4c3aa853f052516160ea8247141a18e466d87af0f021e141e786d712122804346807d00f627b42c289e9084e10043d3843b0df23a444404585848e2834484812d0c720ccc1d08c450e761d4c2c28b5f0a7e1afa6afc01728ad16162c28d5ea8b724245008e251a65516603e805f00fe018436786cd055a006c7ca853509b5515e0f88b0aa8ab14e429b88cea8a31b647a9cf530a894fce190837a9213242431c8247141a017c03086a3271e281492689e10d724fcc37b9450a8a711d4924545180fa017c38586cf211e1a029f9d38f140a2424351924d13c2091c50687af27e62c5a926c1d5011e259c02283151bfa09fc4208bf9107a30c45b78881121e04f485d84bd1a0a477c3948727030611cc16082ef24994e3e0ea86a3271e1d1aa27d3550c5124263518908a89b26840478967020203f456a544b8a5a414c4fa4dd58c62077c32349099baa38c2384c9090e113756117944b0d1212343408ebf183a12f455f80451baa2812a25c2470e162832a23c01b0955510603e807b00fe0ccc85489a313d94fc606383cf06cd46763838f7d05d64f2a6dbc56b0aca14c42424d3586f630dc13e49a586422c82429c0190a6626921c4cda50f35091e42983891b6e511c6db8853048e27d46a9813300ba278469a852d1dce46746b280f2a33b14b48ce4d3593e2214c1b78db7048e433c69a804508ea42ec429836f1b6e091c86781d50f1601f403d88a7102a04f409d80d701f64fc44f242478be6091c4ee94411b6e0e24429944799a61bec50054419bfa27827bac74d072937f6355804503aa0c5431488e111c620f475f8e6b050242ec3218728848f1e2c42983891b6e37f45008cd31eea0e9ca2089f10a32278418a87030d4a17cc1b7807d00f61cec12394470af203ec9f85447992e2384761424793e211d428c89a10132025c03e807b12ce01fc8548d5b041a054403280fb01a2434446288c918722fe432482790c62418c4188246a883384ca2053e388ee393a81bc07d00f601fc2f385ed20424eec2e34db79b6e28046fec6fb0711379615d82c1088136de9f189f5140a511c42983890df237f439f89311aba249c5cc807d00f601fc6f28db70f2e179c2f69021206e36fa31ec7310e6618f2a23d3e313ea281442983890df237f4a2389dd023216744f8944b1bca11d439f89291752153423a873f124e2e644948c3910a6268404c8097011e01f403d896700fe031c0a8839f074642a44f0820d01a22e4c016872b0c621e5c60d87bf0bf21fc2a25c7030711511e502885307121be46fe8e26a7df17dc31453e3a75228126fec68b0d524fba1c4cdfd1c1e214c6fe944b071237f269ac68b0c72017ca2386a7140a) (ReplayFast.packedGroup 6 0x85c9d04ac7825227f435b807f0a6614b446784ab158d334e5068cd30a5a3b4a669ca0d0eb609ac03e807b00fe1cec92390a91d6e006400d89ed067a479466989471cf228128b0c07d00f601fc2f385f30bda014c9d24eb796fe3adc4f489ed0eb601f403d807f23ca105c4a09161173240844ae879700a646a2923c12913fa345c23f8bac99ef088c67b51e587ba1dba8edc12913fa01fc09991db0ad211fc46784ab1691476e09489fd00ba476c2d0855f175a03ca8edc12913fa1adc02e8c27174a0ebc07950b18b423d661d787569da727d42f9875b232a1db2135c9e10d6209aa756c40d23a5383e03e807b00fe14bc6f6875d204109ae1358a051da61d026acc1f904b533660fc873a979f08bc5e74873a3ca240a2c2c90f157914fe11c8321008a20f44308ebf04fe09f41bd90bb097a0c2c1008445092a5132135c9e104d62774187c1d5157a388c48a426b80fe01f403d8e132152091e96e8abc825301f403d807f048e28342c289dd025221cc29f87af141209ac70990a919b2251c1878cd9129239ac4a388f10252091c506853f0f5e28246ac863900be018437b88730b0a277404d809700fa0ebc3ab868b0d7228045a9871f03fe1be49f6829299b301fc03e807b0b0a2774094826b1c2642a41238a0d0a7e1ebc504887325a909ae1238a0d025214fc3d78a091ab221cc2c289dd13e233641d687570d1609ac4f086b914023376316924684d716144ee812919b20eb41238a0d0a7e1ebc504863900be018437b887304d601f403d807f19ba2c8c61c8949121a1db49a18f130eba0f3c37c873b20420d9436781f3287933760948cd9048e283429f87af141235642c289dd075a1d5c345887304d633744868be70eda4d0c395943899bb04a41238a0d0a7e0c543d78a091ab216144ee83ad0eae1a2c439872899b3091c50681290a7e1ebc5048d5910e616144ee807d00f601fc70790a8861f0c3c4f0453f80fe01f403d8cdd215214fc5048873025204cc2c289dd1ab23ab482187510eaa27a47ac868b075e0c8406383e713c24caca16820d0e563362756c53f141204a46ac807f00fa01ec66e90a910e616144ee8e0fa8420ebc4f083e725aa0834352925f128d356643981290b0a27742d0859f13e227d428c86a308ea3b6c2a2872b1ab1337643981290b0a27747098ac9190227c4345859f13ea1464670847514023d4c2a286b9113e243445e89e116461ca486f8271097d14fe926826b02521cec28b88730b0a27741d68e13159227c434584750a7e0da40ff8cdd21bd14fe094858513ba091c5068e1313e211d40998ac90d160eb4135873b0a2e1e043c28873018e0d8c2a4853f117a278459fce6b157921ce09481330dae21cc36c93c690e704a41238a0d0f5e2cfa135c129026621cc707835904d61b5c3c38b3f8db22822135c26b10e60cd4707835b167e27844f689e9048e2834094858513ba3ab464087af14120f5c98e8f43a626258a756c873066a01f41358e0f06b62cfc12d89e1018e16144ee81291c2627c468b8247141a167c4fa85190d5611d42a488bd164619143168a010e164dac728c45d1f6d383e2c289dd025221cc1d6833704d6026404b807b02a2056c6b3c59f025521ce43981290266091c50687af216121ce50486d900fe01f403d90a910e627b259fc1290b0a277404d809700fa0ebca19829c90e70f9c135831f025216144ee809b012e01f498e894710aa268c1a389e103fe0ebc14e82930d7207e4131426b825204cc2c289dd0c72026c04b807d00f6017c02e807f074e0ccc19c833b215227b41fb822d04d60e3c14989e1288221544a388730f0a382450448738252091c50687af14121d7c56e426b825216144ee8099012e01740ac81510b4203e2094c26b13d221cc5028e0f0e7e249c649858513ba026404b807d00f601fc59f815101f604644fa93892042359c39d8b7f1d5a13640944d6780f601f403f858513ba21cc04c8097167e2814707873f124e324c0a880fb04d627a408c89f52712408428b852f13e228147078e50967f281403f807d00f62cfc85488731c1e1cfc4938c93125231042c289dd0132025c0638d670e76356c7a1852f0a5a056481089f501f64e226b3c31f1ace0d227a1c5531ab52cfe13589e910e62814707873f12522ea42c289dd06661cec28b8f4306d2031c0778b3e9e873d0c13589e906661cec2c289dd140a21cc707873f124e324c04c809700fa01ec03f836302a2056c07d811913ea4e24810852f0b453d0e13589e906661cec28b858513ba28144398e0f0e7e24a45d483672516336e0638b3f8a8e27c2135cdcf04d527960f9822884d72cfc5028e0f0e7e24cc3e9826b13c20c5421c83cf125e39ac31c8cdb23b509ae4f68b3f140a21cc707873f124e2ba44948c41175230e431c8cdb0b0a277404d8099012e1004194837706f208bc07d829302a207fc0638cef13ca03bc1b1878713e21b5c1354873940a383c59f873f12661f4c4938ae91252310431c8cdb0b0a277404d809700fa01ec03f89ed10e627a4194840106ee0de411793a713c20ea48548cef07a233c40ff820706924a7c0e9829701423d0c2c2863901ba1fec35e882f0cc209129d3c9e912661f4c4978e6b12c60f3c8edccbd0f0d21ce2c289dd00fa01ec03f839f074642a44d189e087e321cc1f8449b8936)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27d409489fd0eea1a2c09489fd0d76278435a8a01092e2684047805f12ce19446c98945044e07c4706809716b2324c2ba857b0be217d407d86cf0df219b433a8633047208dc4f480ff1b5a0e5a04bc12913fa1ad450084970d161aec4f0807f00fa01ec6c98e0d0ca2017c1138017128a026404b805d113a12f402289dd04da240444685750af617a407d90210e7614bc07c81510e9e054a136c497113a12f448586cf0df209b43934b97a3ce2e5a29fc05313ea04a44fe853f17f6194468993a91419344e03e805f0e161b3c0f982ac99b7118426d4bfb82521dd44fe453f825227f429f87758cba12ce09484b313f914fe345807f00fa01ec09489fd0e7a1b0411190a90e7e24a462081ff1b9908ce1998119073e0e5a029c68b025227f402f8775140a1aec4f0805311c2243c1198315157a1c9c36b86f9160219740f986ce89671b5c04d93aa850301145fd8db0846727846df812913fa026404b83ad0b3e056c55e86d70cba08741ad8d3c80a71a2c3ba8a05025227f435d86b50ada014c97e853f1b2a3afc430883d101e3b5c4f88a0113c212cc4f490cf06660e846a98045217611c42338cdb03fe0874140827d25d60c4411980fb1a2604e266dc33316164f9400b92ea896715b402992fd13e204a44fe86bb13c212cc659c9dd008a361a259c12913fa1aec4f086b5140208e43458099012e0eb42cf815b02b2031c07d837b0e661cd433985490966361a29fc861101e27c450089e10ada026404b807d00f6017403f90a919660c8411c853f06f6277407d859f02a6356c07c8595003212b2659c9e100fe01f403d90a9219e035c69d47758d1632cc39e856d00a61dd436b8cdb141a1ecc3c08a090dbe1b846b34cdb8eea1b5c2b68053025227f402f805d19b61e1c32e8dcf28aa08741fb4dcf80be017439d835707ed336e3ba890f11c21cf450487b50dbe18842b680530d1601f403d807f0bce1e9437c872719b617ac2f7862b03a6507a6b3c56d00a601f403d807f1212179c2f68cdba80a4082484c9550eb64cb447089a1011e259c75d86290f261f8c9b793f68eeb243c345809b0e3e282409489fd0df215b4029805f00ba1ba48be945907ed09ae2cf815a81373ae44a38c1d1be23ae44a58d5d128e3b5c3ba809b04d627c43b4812913fa017c02e8cdb043a24244f483a11a7a27d428c8547018e3862484c12913fa1dd4135809b1d72251c76b894b1aba336c10e890913ea34f6a2a873a921304a44fe877504d627c404d8eb9128e3b5c64b894b1aba336c10e807d00f601fc28c8547018e34f41b383ad13ba04149c49021287a242269ec12913fa087404c809700fa01ec03f835d0e7650f481085e92712358469e4cdb8e76336c1b483ad1b7d336e28b8cda958f251c96a477593da2b1c502807f00fa01ec854809b04d627c43af83dd0eea251c76b88551c1a0c8c1ee834901a22d740ff90c5025227f44d0808f12ce1514232865b0d762784695d42308ce448a563c07f00fa01ec563409b813634ac50249438ebe250a695c9ed0ebe39323eac75f07ba4caa04dc31f04d627c403e807b00fe026c00b8019017202fc19b89ed21521d7c1ee8775128e21543ea8ce313b91f5609489fd0132025c02f815102a60ebc3a782271699026e3ea89ed0ebe1db44a687d3066627a404d89e1178b0f5c4b147d58faa277413589f100fe01f403d90a9063e3a8a3eac07f00fa01ec85492d5128e3b5c42a826b00ba03e404d8d9300fe01f403d90a913c227c409489fd0132025c5e287d507ce4b5469581530b3e1d3c4fa831d863a196a695c9e901f6373c69547d580ba03e404c809700f61f525e2c12d00fe01f403d90a91342023c4b3836f16fe433c22189ed0a3235241ee8b0f01b2508c891409b9c0e01fc03e807b1d2242a409489fd0d760c7c13589f107ce2b6c4a3885501360ebc75189dc81370c7c04d80971e6a0a723ead4211ace0542135ce07025227f45e28a05026646a41358ee713ea1f5450084971cf615a42b2807f00fa01ec74890a90d76026c04b873b1d5e414c131829713da07fc5ae8c5f15b5414e09489fd0136025c10b81f9052d39ee03f807d00f63a4485490531cf623128d4cbc5140a09ac7a58e9100ba03cc2998d749e9704a44fe8ed38d7642c275bc40d025e3272748c12913fa1aec04d809719ed2b1e56390a89cf31d0c4948be715b52f165e0807f00fa01ec5e28e909c1f03bc1d48368978b2f143ea8a010d36383c7104bc58faa09ac09489fd0136025c03e805d0032006c23f8531178a15b402985630ad2167407982230e7635941aa943099a703bc2d34bc5825227f44fa87d5140201f403d807f09621a6c824873f098224a4459895f20421d745abc5210bd216ba563cbc125a91f56135812913fa1adc73c8ac7003211fc2988bad16ae28143ea89f5178a1cec66985670b4e4ee419e4cd3825227f435b805d01e615749dc8f4b13d12f16502807f00fa01ec09489fd175a42a435b865b03fe158c2b485a7018e4ee45e289e88fab01743ea85630ad216740794b5782664bf48ed4ac799a609ac09489fd0d6e01fc56384ab16ad2b1e1358cd31cf2233c563812913fa1adc2b680531da6281475b8b569da735d47734eb784d612342b680531cf2233c5638743125e32c435684b508ca35d42b44e79825227f435b809b012e) (ReplayFast.packedGroup 6 0x4ece02985d50bae3ed478052c580a64b143c053ab966a255c480888d0df617cc9d98ce6a75308e434f867282bf141422e84da819f1ae434040b38fc6341c067815f01654e9e08f839aa74b085c7de53a1803204929b8c7170f593c460dd8f10a6670c0c17d86cea61f07149874e918d4e3a42987c1bd0b8d4a9e628895c905f20bc4135281884a108c854527f847208fc108524d87d2491e1898438a47b11cc25a523b8fc21f943f6882b126e4c82917c8450fc148b62db85af03524c3a8f2c29f05b1476e28386cca35348b44a3437f882e0ca41bf51938a323b6a8c3c04b147d45867a988dea297395461a931ca247092c14c5119a63a30d47d850cf97ce4c72866c4d9095542567a9889e991b11d424b86911919423e51f83291479414e28c9037a5661db23e5ca69145629ac3e58a509fc729a41068a2a9f9728fc1eb90f09f7307042134fab8b9a17140c681709ed701a42f24f4b8db229a279ac76d0ebe4b5451f4f11817a05c2771c0530f52373c3d24ebb947a284451f8eb98802451a757c6a31d2311d425a4e8594822bdc5244e7b80a600447b14e638eda1d7496a8a449cb318b470a4af38a3a081c5794e2d8a1a1b32710c3fb0b9a17140c684ed0bc9387e0ea8cb919d5386621192a69c270f445374c0b8c26302a703c321020a035c0ea8b211a2a04da6f8c05300260054008891e9bcf34b45114dd185ea0a6a6e7c1c1168d37360ff8c169b7f2a0c7f18a2e9b5b0c043ba4d939d46284a6c3cea314311dd602987749acf014c30a8fc90026004494d803f007a0e6a656c329195934ee1328d3a99bb1a4466e4b81867e2e026adc52d2805178619d8ee28bbb177403585e09aa71ccc93f4d3d8d464efa69dc78b009530463b18c109a2f1a8ca294969804a25a24b7c02512dd1f0e34e87c2998700e49404cb3867e012a5c0c78b170108de01b823698130c8c6044c4d8a623f2a5fdc99121292e363af918696ff1a9488c489b8ebe226a506c765232524e634989389413143c7dc4a058ebe4792500c761245d27f601c923a93eb1d8c7d549f18ec63c424f6c2f9211d27a62828e1e93c307ec661499383e6264a4eec0bd2479268602980130022005447549678e161b3a4b0c0bd12c124ee0298011002a004c4e64909946e094454f48cf80a631323bac0131c59153e18a8c4110fa3412259c815118104ce39587928253105c7e7409b818e0d9a04cc22f1f9d025e199836707260f3c1ff8438811f005c10e8b0a80ff4dc44a9407b87ce372a030cf6b0905017e206823923a5017622d852d0905014e09489fd00a61dd423f808f0966017c02e80610a9e1e1c3c087b300f61ad432c89a10a5a025a03dc775011e2834029846514021a5c37d807b0a5a01f44fa407b80a604a44fe84b300c21dd42a7878708fe01ea03ec5f3092e12d48f3889c80f7017c02e89a080c3282404787b1025227f4029877508fe12cc03e807f00c2026426d893b1d0a1c64467807b140a15445b840999412026c37086df011e1ec409489fd00a61dd423f8a0d096614bc03d86f90df61b3c50093bb22c202645028def183a242204cc12913fa01fc35a9013212e12aa03dc08f141a1dd450487b10966233c50280990eb601f403d807f0f2625646ae862903aa27747098f4b208642a44f0936913d10266099812913fa28342f98099229627d2467c08f141a1ab46f7933128891dd603e80530966018424184590036017c731408f8966014c03e805f00c2023c241801b1719023e259808f140a1dd409489fd00a6017c02e847f12ce14cc46783fd17f5259e09489fd00a611fc259808f140a1dd450489f114021a5c03f8c6f08ca01f403d873b1c420c7c5bf90a913d20f9c4b389ed1cce27d24f6c73b16fe04cc03f80610b363b9c2ca8e570172379c30588cf0eaa1e747c44967825227f4099889f114e31044218347069207fc06386590aca1aec2d08cb313c1023e25989f11402014c23286ad011e27d424b84b5196224bc3a1408f825227f4029896708fe023c02f805d0a5a268671083f692cf12cc047805300fa0184241801b08b2330c369408f896627c450086ad0e7a014c232812913fa2684047807d00f601fc0308967003607742418bfb0e760c7c68b8b7f03f607d485489e90d9e27b432c87430df210041e886c1125e249c4999271130609947358cb115d21f4c15f8213266612d486688291a2712545694bfb80fa01ec03f87390a5a14bc2aa855913ea408472c878706d617a450490a9237a27b24b3c05300c2259c22d93b70905259e259805300fa017c030896709062e3622c8e6292cf014c09489fd08fe1cec467809f096627c450086ad00fe014c63784651342023c03e807b00be259c030831f1a2e2dfc05f90a913d227b4156874308021b4c367892f124e24cc26d86f91cd632c459a8ae90fa62e3499984b51e72433494089f493e3014c03e805f00fe01843858acb0d9a1b3c24184db0a5e374439d477582661ebc3c0453f98a23b0a136c52d0e7503fe2f68620813301f403f8a0d0e3240dc367409780fe14cc29884ab119e07c4342405380a604a44fe84b30cad014e09489fd00a627d429f8a0502661ad45008497012e12cc32e821d013203fc2ba85170a3227c42b4835b0e7503fe0998d9b013301f403d807f0bce17a4810943d280d025e29f8a0500a6)) (q (ReplayFast.packedGroup 6 0x4d5c3a0886d12520f1445a83ff0c5a2a14a318d2f89564daa04bc52d13fa2a0c53281ff012e290c6778c411a5d025e29685330a62007410a8a2f043230bc0f889fd15061a845328abf062a24bc4998e6b0fa6025c78d8786812f0c541e7835d06c6258c04b8a5496c30c8c5b08741145e24a41258ff2a8cb1ce410c83f306d54d5e60e8855064633bc9ab882293fb14b453285330a6200744fe821d1486085c51781ff043630bc3748787079e23bc62089291ad527f64fe86e90f0e155432e4fbf89561a224fec6e913f93c3638b87a693fb14b4532946d14863efca328177079e0c8c2978a810eca14cc298801d03ba27cc4df89850e72150432e865908ca51c40fe829f1e1a2a2c3a38929125e24c4620886b196235741a483c5079612fc25a840302ca12344fe849126d62a124fec7b91a0e1fec4fe80dd026a18a2786c4071e193efe296946d148629942998531003a1ce45f88fbf0cb20b240fe9471845e1a2c39e8747124e2ba4a378a550802474aa37c25704921b02a36d46d07e60fd47df546d8e720daca35855717e21e1aa35c73901e20daa7dfc06f17e23efaa34c6d91e7d37061b28dc106d5519e3a094658d1614b434d8a8528ca1a14298904b0d015196296869b150a14cc298801d04961acc51754638e2a1eb42858688a7bf0b049ef4383857a0e0aa30c9870f0d517e5cd8e54a5a74b4c519869d152d4b4e34786a91469014e02992d2a6ff014c9bf538380a64e0a005c05300153ed60298fb49ec7014c7b14bf180a62fc2781c0531e053c060298f009df3014c77c4c5580a63152602c0531809307e0298c1e9ddf014c7774edd80a63b72641c0531905004e02980128023014c008401580a600527e4c0531f9130be0298c2e9607014c5814b4b80a62d2a024c05300912d1e0298b4680df014c0374ae380a62b8a4c3c053130d2f2628c8bc8a8bb147428f8ad6a8b71a3c1078b5305820d1aa2cc62d0d1e1912a2bc0530ba6173c037545581de06440c9928b0e7215924e8c32313a22adaa29c2d30459513e1d1907ea29b014c00a914c9dc3014c30786111dc131266838c490fc55136029822324da196c277937ea8972d6457493a90e660deaa22c2d3288306641fe543d85ae0b541b65439a2d250ce989931ca863014c4c386cea2ab014c00a91549b9f014c1cb86851b9e1a02a16cf1d0e3d5086284941f8a6a173493b85c5280f06347885405816a048a47bc495097910be11c86930c5a083432488ed11ee2ba4421885b06ee09e42178346a13342642bd5403862a1a9450389d3133208e4a018a6e9aa71cbc6a954038c5a33e421c93351f9e0f4c4318e6b166a19cc33784ff0dfe2b4c39486db0fc54fde3cd8da527950e2637d838912c94fb62e785caa7ab10343cd53c98e5e1cb4721c5f31c8546fe8df8aa90eba2a528dfc75b0ec22a4a4bdc6a11a8d1f0e0298011002a25da3bfc05312f64b149d98fd714e21f0c3748a69130e176c0cb877f09e21b5c39593c900360cd47ca836b1c8207fc0f98215181628ac26d86a50daa191c37c87130e1623b49db8a6b16b246fc212866f047229429e4c05312f64b143e1898727663f5c53893d50e261e9c17f86f1277213c42ed8a630dd229a436b872d0daa057c9b593c8a7ab25ec96293b31fae29c49ea87a70f4a071450493b6a7ab014c4bd92c50f86261c2ed8a6327663f5c53886e914d21b5c396870b2793338453547c380a64b143c183f31f6a13a43e193bb8da61b3417e82ac8f87014c3e1897b0f064b149d98fd714e23ed427483f3185e1b4c36682fd0e224edc8dfc7a91f2a185472047c380a625ec3c192c527663f5c53883f3185e298c7da84e909ba0f3c00583ff0d9a1be418187110e161e8c53593b7084a070452893bb002e077419a8f950da639044c9865d14d21a349e4868d136e25f44f5872d0e5615142a3846f018e0da48df8a15075a0ea453687c3145546fe0ea80d5019610ec3df88810fca39ac18991bea7931cac45b8ba916b224a4337866d156e08e42468a6d1456165c1d5859f16154eee9dc86d2a76f014c0098011002a234a4bdc053258a4ecc397872d0e5640643b289f71312270c9db83cf07e63ed43bf8c2f09ba13a453a93bb15224f241ff86cd0df20c0c388870b20422a3c2128ab70d2a295c49789271266393c59a8ae90fa62ca421d84390cda3ce41bc81d3062611144bd53c98eca406458b8a8f156e24c46ae93250f514f1e2008e38a77f1ff440253bb80a64b149d990190eca4edc1f9877f1f6a13a46178a7527761ea458b87a70bce143c5478713204218546298a80a777014c1e793630da61b3417e89e113da4ee4388870b1326005c0098a8f084a295c8018a3107560a4c1b4875502962c2a9dcc2fb05594ede0298765258a4ecc78085db14ea1e0c0cb817716d62a3436b872d0e564edc52b93bb15224ee41b6875303fe1a2c23a88c6a7731d94396872b075a0eac50d8a3108020c5435291df10fe21f44788ed710c23d4c323854708de11dc9dc53bb8eca270c4c489f70e5e1cb439586a11a8e1cfc72781ff125224bc493893308de11dc1b68c39175239ac57487d30a8e4ee451883a9143610049908d8d03aa032c1bb837927fe34046ea81ad21954ee63b289c313ee1cbc4b480a11a414ede395833306d60d9c0ff839d074228c454886af1a8d) (q (ReplayFast.packedGroup 6 0x55342b255718c1200540088c68aab7556c7d8556f88ae12aaab6c0bd024955ae1d48366a6231ae49885569807a4baaab3c53b0a7a0212aa6c0b72a99559632291fb1646550c4a4931caac714ec29e8082959f2b3c98e556180d601b41fe555387ce291a88ad1152aa655749998012aabf161c255555d838a06f466a555ba0d245a2aa9d1152aa555667cf876314dd555e3cb87950df654daaa9c01b090e120c329806b09ce554caaac1c5037a1722aa9c0170026233c0b882fb0b961ce40fe5541884a108c0095115aa8214bc26b86cd222a1712aa7d54f2aa3012c537554f809629c4534924b14d555360c48170a6f3141c9bc4d31951634c45514c7f864631faaa5ccd90d11550626b9540aa9328d453590571491007e00f873eaa8f055c0ac818f01f155165358a49232e287aa9ad53515155506044808b2a8210b2aa1ca650a32298aaa0c0890036005ca9f817100d6120aa9fc60f0b9154f65538e4f14fd10be190842eaa772aa42f98a88aa7317cc54155378be62a12a9aca7f18a62a8aa99c5f3150d54c63d98780aa5f3a8c50e552d90be24a439f8a5d14422694543552b8dae1db2a94cad706ed549e491915323f9549692588e6aa4706ec05e812aaa43174c773551f9a0e1052a8ec15b1f023e425bdc68f16f64f2a9fcc53b27f11056209841515a5546e0e58625035a04eaa61c0132985546636c8d4695e72d54587854d15e61512a8bd48b06d545168a28568aa2b174486d55139aaa151428d8a80a2470854891551186622082a87c73b066a0cdc020550d8496531aa85c67f0d121adc12d411d8a7204742cc55098d6e541e10b8b4caa0b11945d655038d5a0c549374caf9cd632c438f8caf0969540604b94ff8b3a4e8aa7ec59d29f203bc2b284ed185e3ed4a7dc21f06d947662c885930952045c73d487783a607548ec442190ee1082a7cc0ef12d549be9378728a9ef1adc340503f82c240fa482c2ff04b51b9e02d89050dcd53d6076877b033553ce19d83390f310ee608a83b8a9e31abc3a38b9124d553be9899056985b3e9c511467d8cfa18543098c2d0f421e7449d94cd8c2a184ca778259299a0ce4a678688a99b09641cd94cd0b1e3eeaa77c33b002209649d34c2d8cfa184c30a870b0f4e108c49d467d8cfa53bc616467d802e530433e8423084a52ba33ed4c106761eb433e93a6a9df53bc3d6937129263c3ca678599291e1ce401f839aa9df108c212879f295a52bc49d808529ae53b61c88688985b30cc3d494e307fe108c2129281276e52b400888d920ae1abc61654eb87ba2814a74d215078d539e19c8080a9cb1f8440b81668587215416154e38846109400a54e18ace3dfc07954df83fe0032a6ec11913f20e8ca6dcfc929b309341cc54d38746534aa6bc0150946523aa6acd2d143d534e21294d1822a0e62a67c4a70081524e0909492a99b050c1cd93a72926531401e4143884a050aa65c3e7087553261d18f9102a5531e35b8684a98b129c34454c38022005448d54bb838652ea88ac50f038a0c0c00941cf839e4452a60c11f0a721662a5fc39729761a22a5ec5390a6e246aa5dc70f0e1a39eaa5cc82b0fc952de30a8121084a021c787867d291e166429c8080a96b13649dd54b386660e7478a54b1862a3c82a57c4a70952004402054ad84ae004c38a8f76a957005400880130039043e050810ea953184ca5054a78f6a1ea2a52c6af185a3fca825c3d7228e412c43e54a385360a641668318a9431c443d6549f961603d4a4ec0690451526e5f38f3e96db01145b654999dee15a2a4bc21d06d1525612c84230725524e38a87171cf552467c88158a91f3f2429b8598905f077c17282b3105d52360fc81f5052d522e19b8335123535b628c8d6d0e7d52260758366a90f09441cb54859dce4bf40ca84ef00dd520e268806ea9030f9c94f8439068e4414133882f848a20bc109547f90c2208c3198e38a8fb1b5416589eca8f714ec29e88eaa8f31afc56454758872310c1a354738b36395aa33c39d06664dfa83ac7830f0217647da43e188ea41d498b43df8e523c7498e43c9879a0f24197833107c20f7c5785463862a39bc56f51e38dd61ad4809868102be07dc36a504b97ce1a1a7f9c31523bd2d86340904b0d0927f610e865c812f519c4948be70a5a025c4cfca8917fa299220dc7651252249c5f38b9923ea27f420d87010bfe1e4a20dc41b11361d944cf49fd924e2e648fa892917ce226c3b28797183618044cfc7ed23c50d7e1558012812f14b453280971516101c4fe8a830d4214bc5408765133e1d0204bc52d0a6214cc532852f15021d944fe8a83012e2d8452186a1003a1ce43a08929124e24c4499886b15d230c43e9946328e60f3c1af836928ea100452a82491fe551d611784391f9e0c5452a8249145d0d7e29685310a6629942978a810eca27f4541809716c2290c1e78739018e03bc1af9474a8ef072421d54759432075421d813707fe100407d839514a951ce29680970a6214cc532852f15021d944fe8a8316c2290c39c9472a8c714b4532873928c60f3ca39d46b06d6155ca3054718c321eb2a31c52d0a6614c400e873903fa0a7c2978a810eca4d5c1e2843906520c5452a8a2f073a0da407791c2a6af0ffc2008a5507260e747f9c39f145e41dc50c4b618d42007439c851706460f445b081fd053e) (ReplayFast.packedGroup 6 0x299452a8401215d597e6738a5aacbb399c52d55938522119434595930a2e14f49bb965d0e26585cab1565da29a004c7278922acb71ce4b2cc2530735565e53c8ce714e5564e1fd87b515c20a44232868b0f4e564c38980132b2d595e5368a37153e49cc52e5655ab125644b218012a97352e410856538802294ab28c3151465593e1948a5cac9b24ec7dd89ccac9709040838cc2a44348843a05649880e5612b23c0b5007958761db89ac87f758741fd564582e20d7c28785c8ac871b3417e86d2ac8329a456f8a5887f70fec35e563f8df658f653589f514b554960089524ac7755646f555259be2268400995252985509e00994269f9b1c4c7e65639ac2e020ab1bca6f1caa2aa2b1acb991949584e04387192c2558ce0438718ac631ddc3b8875f1e9558be38982a70d9d58b60b78080a9cf0ceca7343fb9ee20fec89d84852bee1b349f6806b0e1e06fcaf8556daada3cf2b15d0d500dd55b67b88b170c221e749b586cf05f224ea1fdcf71199612241fd806d0da6462c1af93ba9ec73d8c126839307360e8cab656298e2e093c3445627843e0d92b12d24b14b1588e494962190d60f0ab0fc40d14a158762978486ac370f741e556198b2a02d4634561786be1b3ab0ac2a90da5584e0b5816f2c17582c0375611837605bc1cd81f70101583e2e295ff0b9558364f6839aac1743540405609aa9a0daab03ca8919ce2a82847c40114bd3ba6774908eac0b1ce41cd8393073e48c2b01c395072600f41298e7aac03105c52955ff837e5532afec49d0ae93d8e0088f630eea0e6aafdc6090c1a16542f08e7b213631a29a7ca6f082e297a4d8c15b13624d3c0ab55f9880e29a2afbd13b090a13b42e255f5880e29baaf9c20d149957c60088170a2ff29bc52f840122fd57be5378a4d232e288aaf6c5e70b9957a629794732bd21652af5c5cd031a1792af4c6091cf5579e30787111edd57963058f6cabc71b3c36984d70e313dee3d9800a85233dec99995e105214cfe0258a51145629c451f8a6b14ca285411c85f3267d578600d91151412071400a42919ef60a442978cccaafb55f454555d98b761b342878718ab5f156c666429185223dec666856108524cccad7842cab9f2294532558f80760a4a148d58f2666194c7bd84ed2ba6573c88a82910d6a1aec13a8f910a5e15842ad85d128ae1cec18f95d92baa0ffc2138fb907f20c6c0db82d902a60a7caed95df2b3a384e70995a0abbf29445158a1522b257766158ff2abb73f2c52655d987fe10946b2959f06720cec9db8df107ae246446c90570ebe575e9898770aba716ec3d186ccaa5b29b47048a4a93370d941b6833701e90a467bd91152b9e4cccae9852f0ba615842ad85d128ae575c4cd95d907fe1a2c2138fb92a5a06dc0a9829102a9576699983ff0d163e44a9683b31f72055a4cdd33307fe10940eb8f790e76567c19d8381250245349db803b02b60f444cd91fcabaf3dec88a95d30a5e359499995d5aba2109a88ac53b2229574e6668f7aaba31cec7ca83370101573e9998f7b0a6a1cec88a8ccd0ab6515c2c981c1017e3de401e51158032136488a55cd809629c2ae5ca7d0a322a22ae4c335066e31a2ae3ca6314fe2e0452055c5832e06641b555c3873a55d2ae0ca652b7f041450a55bd86061e92addd58b009656e653195431c9d56ce1cf9574ab1f3decad981c50b76563cadc8acb0a1e0052adccf7b2b6f13b424255b58ebe4922ad9d0f31ef556c65378a8914be32945544f7985523de400955af9ba607040de808106760312ad6ca6f149a56ae1e895a0ab3b0f74704875f242a0f12a96d52d14de2a945268a2307a2266aa96d52d142a29b451f83e7133554b63af83d70ee256745f3952d149545fe5378a5f15422a948bf8a38ab532ff453455a780224edc7d4914c97d70f5c5f550f389da122c89d84850a5e174c2e6801921e556963d88c44ab47094434455a194de297c55090031471567e19c833b0109567639f892917ce1dc44cd8a22a22b44542e6559b91ea2c8c5db892f0e7e29ec6aa8a86a22b0634879c1bd02e13deeacd955d266610b4acd955d21e64ccc88a846508fe3dec50480110082233c2f3868b0c164dac00e89a1092e12d46e4ccb11b913dee29793330d1633547bd815d02e2234c0bb806903164ee43c386cf123e10b43af86f91ef600f401f80410062232c43c85c509ae0ffc93b936b003a268439d8497063e12d444f889d1d7e21ac5ac91e7121e0f341e386750be217d438f82e5056a3f72acdd333222a566c0e28a09002a5642ab8c5352ae1565e008914d002a248c3059596ab3744549fc95909ef714f47bd8010ab2f509400e5591ab1256442415593a7f2194c2e284d104e943ceacb91152b26557421691152b2656643d190f30d995666297913b0b89565e18190f32b1d565654c8aa7154a492c54f559387f65554ac795932ace28242e2559387f60054244959180da4eeaac7c3030d9952069509480a9d70c8ca75558d8b3216442cf89dcab1729b45538d3b146d5606ac08a6eab13139c22c8482ab0f2aa45508b9d1549561637d8a6aab0739ec6378598ab0334ec51c50af94aa42bc517557f94da292c19183c6aafb29945c08a429bcf379c5264001800225b28bcc32322f155ee65a9556aaf3022c2135577a99e1652abac33306d13f8e7f18a3eaae7)))) (q (q (ReplayFast.packedGroup 6 0x1a2c7ed953dab921cea7edc52f1fb61cfc7cf892917ce36247b88d652a795abea8b87dd199a0a4479e870b13695ab63da8b16a26f2a9c5439593226e2572b32cf9f0ee13f6e5378aa915121d8c2f98fdaaa2f5994a8b96ab953e2a9c37d8aa52d3b55ec53656878e725722abdcbfd186a3952a8bd6650fba56bc1fd865308ca1a2c66686c10a5e1584a2b95172af61cfc494892717ce2e64b538a6f15522a84b1bc6fb1ca955eeb0995592b920dac1648741183a251c4aa86cf1b121be4b1b55178e7e24a4497892717ce32c459a8b992d365a747cf96a72d1a545cabd9686ad531d044948be72aa25a9e7cf877107ae29c497d8a3ead4b39ccadc56a384723bd2b50c3390676247ab4fc77107ae327c51f566585221f74ad795e509da1a2cb3255e5abca3cc428684acaccb1454b32569d879e0b247509696accb1ed425795e70f521844b32569b9542399c544569987ae0f9c51f56978ee21cac3af8a6b18fa29928d4d1a917f95a5653e9425151159a60409668a9e741a472a53d7a9e61cea87ad0f50e751f763ee953127ad5a4637c8e54ad1708dc33956758eea39ec1cc56558b26592628584acac272a9cb05ca711ce62aa27fdcffb14e12f4e29a8bd2ab63101c535556d838655b2ac9d533154d55b60dd85c8a1f343e453f5463a9ce1ceaa13ce552b9e29ba9ebc7dd07f6194c345959327ae509c35b8f712ada518aac8c19b00dd55b6297953d2aa2562c7cf804b260e28faa9ed56d1b81518e23295892caa1b3437c918b0a2e54f4aac94630e82249c5cc94c19caa587c3ca546394da28dca318a5ca84f1f749eb959307f6194c232868b0d825914297848126f6509c29784ad2982187c638956d2b2202e405f80112d222f840ec55918a5e0cf4b3481fb03f2585c17b82d9076a01bc2ce958381da1592a60c4ad284e14bc66a954d0aca53042ce89dd0b3153060ae873b2ada030c19e96170df253045368aa514960f74b3a54c1ab0656c2a13c08926ae584c66a85e72b6259229bdc4d726f54f5e9eb87dd07f60a4435b94270a5e35948e754279ee25624ac896550da60ce47879611038617229ebd5930fba0fec329829108ca1a2c36096452d1a14bc24093d70abe509ca6093792c16255439d8c1d06720cec39f891cac17179c30f968f0b3a0764b4854c18112021ca7381b9038606fc38c80c50336582aa13d6450a5e33542e284d713d2584ca6085a707465a2ca1380692be15a2e1268399017a00f419c8fbd2c2d560ea9d8f9f2af65a12a60d58329821cec19c8082aaf755ec20385f314c94f5e2978565018e583c26b89e92d2633542f393d70b2a57ec1c2873aa7af4f5cb24ca9f154e2a1c37d807ca7af1cfc4938b9927ae29bc7d88aa8a7af3e7c39f89291882249cb4593d72c9255ea9ebca7127ae293ab49d6132a995a46b2185c1033601bc153831705b15a3e9db8fb129855a36199839d06c95a2eb1d8aa31516125c8f35645ab12120cac886cd0da6590c03580172c8a022438c55b18e8e249c5cc95b12d0f3e7c7d696859ce629c2ab6c335066e5744ab6559387f2558434584830a5e31c419a83372ba20214ab6c0832cd14d5e29a80892c2618342e351cf8e7643d471bc3390676234c5c089188fbb38dc1fd95930f0e0f3c3c08653052211943458ae12d0a179c308860b0f3a55bc39d96170d9a1b3cab6831f09ce0a7c17882c913c23ed403789ed05b6020c0bb809f0676120c360854104ca0ed409691cf0e5a1f745368a9f150e297424b8401096a4d5c1e247dd8e8e24bc65887dd01ba4884b3fd67f14851f764978cb110021f74b4151cfad0e2a7c8e78a86ad0f1d1c497893319621f4c913965d2d0e26fc5428a43244212d406e84950ffa2994b44d2bd15a55a1e3a3892f1962489c4938c932cfe45b42bc85752442042406e87fb09261fb2b42ce3715c20fecac98787079e194c31c829108ca1a2c2e38f3d0b8a05740c584e71e2201bc7da82af2c5e0b2416795f1286206740b786f901021cec0ee831f29ce07e436084ad04ca49dc1da812d2d0a59d65368a9f150e297424b8401096a227c44e886b16b259d4abf56858e8e249c574892f196239ac8fb965d2d0a29944c28a85148610046909221096a0ddc050849509222b5ab42c929125e3104658967f068e084c41687df2d07011c25f567f9cce29221dac049076a0a4a71bce372cfd5a065428d61143d596e39c839b0eea596c01f567f8a5e0a449bb96549c6f0fecac985350a5e14f439c85170f0e0f3c329829108ca1a2c04386110102328479e84830d82562477f86d30b920a7c0fb815d2c2238dc5368a9f150e29741948497080212d4b3ec3c326af21a444e4e378e8624bc49389331962324c3e98e3707520a4c02184be9c6f38dc5328a1926ae34fa71bd65d1c9e29e471b8a1685771c9c15d871eacf7285c83b8a2cacf300ac51a42e787960b9c1e35677805628bab3ac72b18f959ce36582a90b9205ac0375671892e35545d584b4ac371d7cb0d566f9962399a67eca9f150e125c67e8674ab27564c3088291294d59b66aa8a64acd700440b6962f00dd2e1624b8b84acd345349db8e731be1564eac9852f15c20a4434587b52cc9599e5bb8974acbb597452a5665962e1ea43d385e70c161be43898ee12956268439f849723ce249ab31cb3527510ece1d98150acc3) (ReplayFast.packedGroup 6 0x5b3418d845708ca1a2c56586f92daa5a54b52969dad3a2a9ab6ac18d1e221662736c73f189f39b4497476b945a08e4529431b83725b34276829108ca1a2c297855b0ba61584a2b85d12daa5b843d487ad0e961be49bc920928e60c6c00c84590b9a1cec35f815d1e2205c418f81b302aa2bd4024829f05920b14163836d052608bc3b58a8915422a6cb6d8c4f2d351daeb73876b149229ac1f396e526851dae31693cb11f630e45f386452c621dacb4f56e7948e29a4ad496e5a42a586ab71c21f06d15b860dc96cd0ba614bc665801908b25b7e2e696dd82e202247ed56db8c5a31f2b6bd4272d7959967cf966512822e644349427079629c2847d08f14dd5b569bc86bcad7b0f5c53855e98d6a122a0dcd5e90372182430595bb2d9a16ec276848b0d6a3f6aaf4d6cd2b7606e42dd84ed26f24824b2195e8a6f311fc665448994c6314c53541b98372184430796cd0b7613b49bc96d52d7a1222b6ad6cd09da06e49bc86110c1e16ec32996bd04e94de60dc96cd28ae184430785bb06363f3400a41b9ad9a13b40dc85d12daa122a0dcd6cd09da5b5424596cd199656ecb6b86b91f2215842ad96d50bce2b2c9bc86f90c3e070c0dc81532db35b6454e8a3b1bfa2892b6ccd99284d5b5e7d18acb19955b56add96cd0b761ad47d186ccad8b0bf417c8688ac770be4b6255bb9996006cb6685bb09da2bd49bc9643002a1844b1d93bb00d20b242f296d509153dee7bd95baadab1ecc5b55695ad2a2a92b1dcccb2d9a16ecb219379002a184456586f90bce1a2c2e88f9d2c760cccb0995592da736647d6563bada62a94b1d8aa8ada73e7cb538947128230745cc873f0f262a9ab04d60914995b462d093a2ad9f18243068014abd318342cd95e8ac1329f451c8a9b2146288a5dacbb52c115b36665845926f55b2e2008a68ad9329041068a2cad8f58a436156c585e60b62b61c40d14b95b0664e8a58ad7f1464673537b8a76462c9bd96bdac860052b5dcea312455ae638c86b522755ace1248393051a07f2b57c50b0a1e1a22b54caa314762a2c5309283144957ceaf98a38ad43103452d5697acbe29527edc6cd2c861c62217ca69145629ac2178a5099970fec7ed8ccaad2727b43674fdba2763f6c242556daada04927d0c08b1f415916297960f0ac957b6041808501025492ad7caa1153628e452f86fb10e14cfe9258a68a573583455450d5947624d45274ccb87f6121a611ca9d15522a8c3168f9f24910fee18d83fb0d6a1aec7c88c23199614bc2e895150f0e120439d87490e960f3c7da831f0aca065405c937b00de4ae43cc80f32d26056419c90d50b8e03ec878933f0df2179cad78a2b14d6294411c93d5081a369c8e955af880e39544aa895b26d321843e98d2126af415c514533f94e22a8c51d900314c1308e1fd86bb0d6a0c6c665933f2b5e4d5c61151cfab9a55f40258a2b14d62944766c497275608e47664c238d761ad48e795db2b9a55645c08a2b14de29ac52886fb26d2308a8e7c52f0d76473a9abc7b1188a57b299fd645199612041fd86bb0d6a0c6c297937b095a473c99f859b1dce4d5c2ca873b0f62144c09f8754a67f14bc8e796970b424cfab4bc52f239e3ba49bd868b0aca5a4c66a85e718e202e419e81fb0d9e1be4b4b8aa114722aa452f82392ab236aab4bcf9f2afa58347d6895510c25a5c9008a6aad2f2e045248a272d4628f2b22c3fb0d6a332c9f686bb2bd958365388aa32be328ec9398a60abdb14bc5958f952c194fb62978d6499970fec35a831b199a591218dc3fb19960c6c35a913b090a121c7edc06b09da14bc3ee873a99970fec3d78edd0f021e0c2768ccb16060b4c13a431b85220fec7ed831b27d91f2e3e58a3ea7db14bc89d84852bee01ac27693ed0c22183cb0795f10aca1c4c3a487a6ab572a5c51a89a314913ad6519927314b10c6e1fd8fdb0a5e1cec35d86530522119434596a907f25abcad785d328ae579418d8eb514de29ac51f8a65092e0f9c25a889f113a2f9c5ac96972c86585437c8fb69d6b3ad452696a12b553ad675a9615067a030c2e686110c1e58bc0084eb586720ceca7389191d6a57b48de431b8b761eb438986cb06360b62b57c3fb1fb614bc35d873b05225aa4232868b2d665abab5bc40114b55abe18f852f2bca159406396af14de29ac51f8a65092e0f9c8a856af81725abc526891f067256aab5acae92d455abe1eb80b9018e0c7cb578a3511d6292419c834914b6310443e8962ad671d243a787a90f4e184430787132cea5ac6008801306795abe1eb80c7063e5ac4aed96af145e400c52a56b18172031c18f833912320074b57c49722a345441a456a99aca2cac19a960d91b2234c49088eb24e6247a7edcfdb090d4a9e5168a41126b1b6449a4fdb8d16119414883fb199a5624329827500d61f7439d85350d7614f47ed95c90a2e01b495355c994d6298cb388a64a54f54f42a28a7d14f228b495394ef87ae53baa9ec8bd1dae32c44a3969b2a2f1d7cb4f54efa006294a953ca7914e6125c84c80fb2c1a1b4a7edc06b2ac20dac1b283ad01e91f7639c85cb23163ad21fdc7dd07f6174466643fb8fba56bc1fd95170d6e333429796af1fb62a9c5368763146e2a9420392a72a7a54b4a778a4aa54f2a1c9538ec29fb75abc1fd95170fba3334ad786530d6e1a2cb54852f0d6e)) (q (ReplayFast.packedGroup 6 0x5d0e2ea8780ae831364041573f85a60b3c149573d8c5a351ab9dc6f105e20c5ca1886d30a121c624cdc21f13355ce63c3956b2e6f03ac4c355198a6a0ccc4c5823320fe182430688cea7674ecc96243458db21cfc6ff951912521cb45d48be70a8e0d143bb5735a87a515ab99c3430c9124ae49586bcae631b7c3de572fa1662beab1bd63714dd5cb60c7819106cd5caeb1b8a14ae5328545fe8a22ae4f492c53e5725a4962a22b91c0a701b954463978c9e9f831f847e095110f715c862468c56ae3f31046e5571d8c922e846e54d518b8a35442e4571b8a32294a82ecc391882417445a511b8fb25a0a81ec7630c5a1e544aa895311e23b5c6ca886b0c9215342a293cb014e1cd428e911b03be1f041a280d9103a40f2b8cc3d108715c5e53283231485347e19c8d1eae2b3ec451f5713812227cc24b84bcae23125c7e2570f849a1dd2b86c3a914414dbe9b7862495e723c476b8af2ae174f2c1758794ae1311d461c8ba915e55c1e2a6854501b23462b82c52f0ac5446e39a851f25e2077c0f093cb0f221c1c1e683c50fce05f488d4aaba8ae59942e284d115564b9a9a9c1ff26a552d600d94b4ae072f9cad4570191a6382448c56ff89b20b2ab7ecbfd14d539f673e8a46a72b103c9ca56fba0d23ec2b7cc093012a10fab7bc04b14d145560089154adeb3ed43c3413781f604dab79c0930c555bc64948be70c351b8e5f386e30f795bbe01c80370ce536d6207879489e71344279431b8d1611946da831a93cb0b1c4f253958c364e52b76c4770dc61912b75c1d30c552cf655b8b3d19dd54c607492e6aa5b5baca98492bad4a24ac374952d0cb954c61128b0322f954b6374952d05a62c0ca9856eb85a61ba410e8fb509a24eeab74ce5514c5582e72a8a3e834f0ca48bc8d21034e02a456b552d8f663bbaa2fd035145150be07d8396925724ac553868b2c1524aeb52945f2a5a24ac199942e925724ac54f86fb14da2a94b5296e91495520e36b86e10dbe19743f18217044205dca4193baadd339549ce8952abd71364af593f92b9f17340c68f02aa5b24ac5368aa5146e54b44ad87d307ae3c1aa96c92b14da58dc54f54b187ae52c2a2fc92b153e1bec5368aa52d4a297456f895317ce517ca9682232dd21972a96d52d1549517e4959657154950be1ce8ef984463be432e492bab9e24aca17868b28be1cfa088c1110079517eaac8ebd124e2e64a2f8fb10f22555ab74c6d72639573e537942f12561a2c39f8a6b0df6249c5cc8ebd2b9d5b9e32886eb26fd5b66075836cabc718cc3364ab98a5e2ae2a17c92b2ab25a9434586c10446197436b942f2bc62a849a78b9cabc7088c32e873f0dae433c494542f9daa29ba85ac0090a553a868f596d904a6578a495c68b0e7e1b0449590b52ab2101c4938b990f2a3a8419190d6a73b31045f38a05285e2d7285ac2652ab25a943458a6f0e7e29ac37d89eb136e0dbc494892f124e2f9c59a8b990f2a1e4c0d790b514ca125c63e86030cea18d4175939ca16b14d439d83390676234ca9595ea92571a2c85a892aa2df1f6c8b750b59dd2556439f84071d43249c5cc879521ae42d44948be7183a0f7450286d71d4124ae5288a6b0df65564345892a98335994a2b8c1891d751ec72d88eaab7314bcadc56e5a5ee396c49055b981e256e2b70c16d0b8d5b7e29e8e5a9d4321b44aa83c50f2a0a7c75056c3835a5b0ab6ecc2522c95b660fb91eaadaf0f7419183c4a51b18d494656cd809629aa73ece7d0e81271637c89c4ad87069409d568b88ce5a2ab52c64f06355a56b3f875b1542297c37d93d4acff1e5c3c986fb2d4159c6b618aa6accb515c66a563b892e2a22b09c53b2bd7136423186cd0a1a3f6a61ecc3d0f2956e6a2b8568a29b00448a653798b32045c2d44f7b93d216627b5c0151cf646ca669c56319a615a21fdc06d1ed50a461908239050106e639d865d0a76087448e41b3863606e41488f3d06360fec35c8f912d9a13b4af485d30a5e1ad489d81b90b9a3c442b0855b090a00640b881b302a61cec18f815d241251cc2e88acb15ea1be414f96d92a763e7cb3296d712a62f9c665c76d0db256a21fdc31b03720a4479e96cd07f61744276848b2d9a0fec2e8831b1996115c2eb853b037211642e68f11003205c45e984650d161adc7bd43fb83725b34276868b07f6482466580190a7611642e6818d1e2205c45e98acb0df2584ca13895512b230746ae873f2b261882736c8f111c10fee9bc81b92d9a13b4232868b2b12120c00c853b08ae17340c68f1102e22f4cb4a431b86360fecb668cfd89da122a57fc3e714950fee0dc829119fa0fec57f8e6c87f70fec22c853b063606e4b6684ed2bd54cbeb1d825c9cdb5b340dc83fb0a76116400c85cd031a5b7267ec3fb08ae116429d8443063606e414884650d1617340ae96a5283e1eb439d86f9063e2bd414f932f1aca39b44ca8a03153e29ec5438a5d19fa125c28c8c53213217c459d4e6dab721cfc494892f126221ac6588d5d2cba10041e18d631cd94cbe9978a9f14f659c4543532fab721cfc494892f126221ac6588d5d2cfe0f441e1932f1cd95a961fd80192d9a5a942eb84590a7606e4b6f56d5880e3fea1d9cf9107655a961fd845708b20c6c0dc96d5283e11943459695ad2a5a948d4ca7b14da46a454356d587f6116429d81b90b9a) (q (ReplayFast.packedGroup 6 0x5fae6aa8c5d2df95fa6a9b89bcafa730acb5149b181de0eb42d089b0af3b166c8e0579b88ea318c18f882111da22dc5aa93530a91318e23a836706ca031c0ff8c62af1307c401f575daa7226f2372c3d7080e326c4c289f3137e1b945394c9b892e326aba1ca652c02298a906d20d145d470629a91c10b254f469e88c7cac0317cc6bc54638032048aa03d60114c547062c889e9077146de40f8b3518f946a65299789145932466488d4892571bccba14737afa6159a1dcc5c5280e173216fc7d30e6d06e635e96a505be06e436086e90cba5e7410b8b03296a24749dd853d09a25f1a0dcc6bd2d4a0b7c495868b154a46a439c853b0a7a24748db979b0df21c44389914d146e29b43af96572962109436b865d037207c41c983b9073546de16f91a90a7614f448e8535150e1ce45368aa50ebe1af4b528a9f0d16085c32e84972f361be436381fd2a5608bc4a38d950ce946a635e96a505be24acbcd87110e2645348d493f90b8e17140b7816b09a22474037821b217946a649582df0d7a5a94552979b0e221c4c8a6946314f61be453683d70ebe2a7c50189cf132a1a2c3b889471292250442a8d951cd6506cbae8a870a3246a4b2b8a371aca52c48db8a4b0dbe0c8c862834910421f9406886330f7d46a65438a6d07ae1d7c3b8894110d2251c6ca868b23521bac2688c7d0b9a1b4c39991c0aebb24acbb594a6a8c72aaca4194632cad46a653d8a870a3229b41eb875f0ee2251c64b8ed71406273c4ca85ab2352125c23384710af615d46a481ad018e5f9c5258d6504465e7452e865d00de340c02985a303265d7451057e7814214641eb875f0ee2251c76b8941064633b406c88210c6a1efc683881b0fca20140b486e129d2042abf2cb030b7a1bc4b0a562da7f258b42e357e3861a090421c93cb16b221eabf0c4011a595f7e06c97509623041c0688b10afbb21b41e3559bab365d22bedc46f1aa92c4e2de8b13139153a6194875f07ae4c7420094e8a193432454357d9861a1bfc79357d7844a1972beacd5714555f4eaa685ccaf930c54be457d194c628fc94b8a14af9f2fc43c3865d05a60fdabe6c2232b855f2e2e89764aaf30224abc4eb388461eb2269c0890032134c75957c9ae32443421f42df85be1b02be3d17d0b8e5f16169818b00dd573e5358a2b062a573ab59d0a919de4eda16fc2df0d161af4b5286e92f3a197458194b503fe088c10b917d0e7e0fdc494818b1882171c29e88d319de2462b39c0a317153d8e3889673130e1b142e4816b03163d8c3cf8784ace71c4c38887810f0e1e7c77f93db1cf600f4b3996b2971710e421d82dd033e2e2abe1c48d12a15f065298a3d19d6284abdfd6f52f7b134436657bb948e18b452457b9960616f416557b788024a6abdaca6914d6298c532862d179147961918cef07a25c640ff83c5060e4792bd9cb030efa5ec610f968c9ee71c447b954218a1a5082bd7c73b2ba207d4040822702de0fec2e357ad884a529abd5c73b29ce5ea69fc976387f6344aaf2cbe72d3d573e515927514a1520e2978d130dda42f49bcc2c715e90b7e49586bd2d4a1b04555868b0e7e249c649892f166a0994bcd87130e221be4bce93790962254416f8a892ec62a846f88a5f1e461094a7380fb27b50b7eb52892b0e221c4c360868b0e7e24a45f386f905be54ac32e82232d3d0b7e3af82df033a4eda9bcc92b0a6a3dacbb58d13095a4de4af24d1389b24fe4ae794b4955714bcbce8aaa85bf1cac3af897d136e29ac4f5873f125e39ac59a87270e3e19b433782df2906344abd3c6330c6a341c661915d0ae95d8e5508a89092e281c4e9899914fa1cfc6b6892f124e0424082810719622cd4649969b097a5d8c23380470be22b5c3eb86730c6a1ee2b35d6172cd6020ab80c01300225c02bd2c08b09ae5e8436a86cd055a07ec375801b0a2a579c75384aeaf47174ca2b8f03217a0b1c36757a189ae0b2abcfcf032efd5e7611090bcaedb1ea4181976caf3739a4495579989ae27229e3c329278d2b8e57182c907f95e5ebca8159275e108c73d5795836e07040ac57938022004c36c88e6af232a5c535978f8db24c72bc6cddb14d52c4e2688b12a9d71d7ca75578b80d613c46a8577daefa2a7abc4c4972d462cdc9d45787844a515c669578594c61dac7e78a52af0742a41ee93b6adaf1d7cb6b578199aa4b9c0de954caeff4cccb76c6cf132619729e9d3d3128d566687995989f8314942fa8ad68dcb18b43af8771128e23c4b76894110d23b5c23a8b5519ba15142a686e50e6a14741e383c502f607847e0577dad462972bbdc3d70ebe2f9c435931d078a43b636b90ecaef30ca445a5713ae2627fabbbc013002a239abbac5f5218d5dce54b8a772d7e2a0abb8ca6b14ca550c673576f94f25b6c539576d884a37c2bb5c60b2ed307040de8f7b0b995d9eacc97658a5e171caa68568aec72a84b5f8a7ca6f713649bd4b438d9e1b340fd8b42aebf0054baf55b980d256e2bb0c3551f395d7e0089758aebb0ea40ad828f06d95d6e30587a492a314ec4a85759a56a247ababc01112455d56089803caea72cd473586ff27960b7c39051cd8dfe4734569575181a225baba7c6db2e0d5d36b0792e6ae971cd485957498c5a2d4c4b78644ae8f46142b2574585f207dc131504f8ec640ac8274da59b4a2492815c7632055) (ReplayFast.packedGroup 6 0x11a471c4bf58db21a2c98e89471b2a2fd4b6d41a78802069a5fac68b0df21e943a58f2c8e6f1b6431681b915de034c35f852f0d161cdc532931d128e25244788e6b06361c7c37c87a50f5a1d2421184250ace52acaa68bf48e6f0e9436c868b1e5e1cdc6fbcdf72db51cde29786f90f4a1eb43a48423084a4edcacc84d70e6d3cb64a388f1182e07fc4a48e6b1b2a3afc36c862d0e52125c25e83070ce6010c79652b7840e2e2a069c0d315362aa454491ff892e4eac49240d39846034c774933f1f3e1a2c8ff8a59153a2a0cc118417275660b43988c7ca3ff3ba47cf862d0db2492c4ce8a0b149e2a2c5308a05092e251c64b8d95104631f469885230a4a1bf459d8ad70bea15f2069c68b01a62a745419539304622949d591ff12a9034e0dc8aef267e3e7c611868b0c5a0f5c3d890430db2492c98e899d13ae282c5278a8b144a251c4a5894d06465f640ea80d310aa208c6ae87d326964af410380c9256d2bbeaa7976b15dd54be75a95db1dd21f2c36c931d128e23c443087ef1a4228a2577d8050d7e60bc6118ee903721a2c2d58aef148e29dcb2383af2a5d2bbec178c230d162bbcbfd8a6295df18b4bfb875f07ae1b64774898113de26ec5208a5315ba53a44a3956524be1f54051817b08d211cc577582faa9e06e461185ab306260babb6c7112ed960ceaa0801111cd60c629a81b923821d243d48e19181610947b557a7a0ae4af420197a69b7f290c1918dbeaeeb365431696ef192e1464411833106460cbc51389e31a0e2da44b4977515a54a9e9538a62b05f1a2c35f83a5300a591eb23898d138e27ec53b8a69148e2a0cad485190ebe125c1918c53128e17d476b8ebf192e208c6a491ef304f15ecc0cc6332fcd591ebfa97f32bdb3cbc531554fb032553caf69646b033609cc0c564783725634b23582d94b227ec4e3898d2c8260ae4aa8e4528fd563629a85c70b8a27a4ac65819a7f260647539646a1ab554499f982b21aa2a72c15d24b30532e045235827abda553ac12c6fb1551608e37d8a9c82e3173416580c302e258ce0449632abdb06e41fd964723821d3caf6581f94de29f45548a23149a57d469655eda382167c02497ed296a14d439d981f2bda4eec05f8f7ab03f07ec0fa8b4303f21b4c284829305ee1c62c0cc339067657b2742ce85148d5fb627886f6ac8f60147cf97ed14fe2a748c98a8aaa9f553c611c1b9184614bcb2396a5303e6064b2396a51846515cc10c2252179607e61196472d4a6076adc96a51e0655eac0cc5632f021d243d456479846591c35f981903720eacc0d98178a5e605ac0dc1b90a5e3e541d5976b0d1656e4b71980f0102247c042808311a65e4c3af980b0df257543d658198d7e308cbd7c1b9075614bcbd79817a27657dc0d985c508f61bdc2b0943caf5f06e4bce83ab0a5e56e4c0797af2dc754c419b80e92dc6515ac07c95109a612c275aceb514d15ebe7ca95ecac8f4fb46114dfb866614bc7ca8f9d2bee37ec3a4856701d2591c01f8b5e9bf71ea43d28e190e22603a611c1b9184637ec53786bb14725a9434583152ad2297c11c96a310c639ac5fc827903fe583678d865c9bf7308cb068dfb03725ebc29a91c12f521cec2cf950f2ba2144c93b57af9bf6308cb0698150e221c4c37c81b92d4a1aec34597fd2f5e29945158a51092e08e48b1c31522c619d2c0ac1b90f4a1d2cc0a57af896225443af980b0dae197410e96e506525ebc4a38ed710c23afc64b8d952e2659848dbc4970a32314c8db85f10c66300c2bd8b3b0ce95ebebac975f0a7a5ebac0ad6a50f5a5e94bbf84b12dce254439c8337066a604e04195d4affb52c4531560d8372308cab4c6bb07420cccb5296e71aca197429e853b250b0874ab44ecda50a19b26fdc1b918461aecb52868b1d4257ac6fd8a8914722aa47668a5eabd714d48e095eb2ba21cec2cf950f0a261662047c335011d37ee61181b91d421aecb0686fb2d4a1a2cabd86d72ffa37ec53257fd8dae584e37d914aaaf71974b098225043a4eec26b957b2ac6396c041557b8e325bb2979cd95192e29cc2f991e89d431aecb5283a106663594b73853d0a761974750821d007a2d7a611d7fd184629f435f8265153618b4bb58aa90df655644e9899914de0cfc3458ebd14be0ca49794c23affa5dac99f8c23153a1becbb5957b15395dae29a81b923821d243d487a52ed6302c1818f6ab023591c4d64c238d16492c611847514fd603e2128dad301b39ec5af4acf8db2492c5678a7eb01750b43b6533fa67e29c2c04c3331d422d7c92781c1300f4ccc21657fdaffa601654d8a7d30072a24c00c5192fff125c45c57fd83721a2c35f97f914c629a4bfdc4752b915fe61d597f914ee2a0c24b85192b52251c4a58ed71d7e325c6ae8547097a15ec31580c7008603ec09881c902a22872bbbc0112eed5fe61d58f2f2fe95fde36c8aceafeb29ccbf9c6d919b92b3e5678af69e5f1b6424b931d128e25244788ebf1b2a39ac60b84bd18ae1ca40ff80431e5d5fc638893b6a9df0e841998d650a7a14ecad488e7128e3b5c6a480c72aea0d9c0f882192ac2493c37b8f732a8152c6a778a2c96272c4c3af8ccb128e23c476b8c172fde3522589c53b0a7a1d7c51689230db252c437c87ad16261094aa084d72f3201ac6a857ef83fe031caba57eda49629dca9c8c531505))))) (q (q (q (ReplayFast.packedGroup 6 0xccc54590f914fe11d424b909918c603ec7da83f51a562ffa71bc62d27665ecc19986fb1caa25544788d950cde08bc5af924f038210b4045809d09e61b5c37793fd28cd13ce27996f49c2f4eacb6d4dfb8372034c8e08749276534ae26895551aa1312653096a3167e218a597c6fb0be6496a4bbca3b1466483451487630df6395431690448f9b2a74a9c8a590ec641920d2d3b30666359429e853b301225dc37789870ef64dfc1b381f101d6470a069c1b901a62a840d287cd2d4a1aec5978a35149229ac1ee939d10fa24f44b18a5a965f1f3406981a52d4a14bc7ca948311d51f3659781b9034a034c5508a6b0d162a5c36c8c4914920c8c50289491cd61c7c37c87cc9893069459781b90d7e0eacc0b8dfb30352cbe0dc80d314d62a8c59786bb18922e045244c49965e5a94c0e81a4965f034c5508aa3034a29ac0dc8a970db22cbc5248a0512822e64bce95371f612cbe0d297af0d7d06960698a6b037206946248a49165e1aecbb58a35150a29e428c8aa107ba0c8c4ff89cb1322382487f894701a2036476b88551a563552624c1b901a62cbc55081a52ed65a94535875f0d1655a4c0a86f90e22602c25886d712a2197410e88ea984729e48c98aa08503034495741a581a629ac55081a5149229e40dc8e09128e23c476b8281152e1aec02542818d160a020d2c0d314d62a8c0d28a5b082e2a843af81b9165e5a94af58a850a7e555a597c0d3154229e43458a972f22251c4788ed7050311d4a2841a581a606e47508ebd154229e4535875f2f22251c4a08c9717322a8c54295570ffe046e1ff941481a706e461180d30d762cbcad681b901a60a04bb58b2f18463ba4b52811b0a5e1aec39d8fcb16b61d242d087a907fe0694aef4b5b8a5e158c2b39457017242f410d833c834b0694bc04b2f8372034cb52811b0a5e0a04bb586bb18461a2c5978a6f14722a24526849707a22bbc2d085630ace515c0719483217a086c48f4b2f81a65a9408d8c23127b14bca41873b06720ceca7388d312325d940d2d457225e003208dcc230372034c35d811b2b5a06e406982812ed6046c6118ee90d761a2c7e581a52ffa25f44f58a65136e28ac52895c9091208e42388467062a0f9c87f80d101b21cdc1ff840922ba1eb46838c490df22d6c79c4737927a474a0d2c3dd0ebe5dac0dc868b0b565ff470489471296253476b885510c23afc64b8d951aba1f4c41f97132302188431581c9034a2cbc67187372d46284a597ce09128e218476b875f241a28bc51488230a8e508cc0c8d208e6f3e4434587370e961d2470b47378f521e941ff86f926ae46dc8b3411b8d1606e406982812ed6046c35d8a391512125c6118a4d14de0f44577873707712bbe18a8a23185a27069768d0487735db43d2411b83720a041b78c2301a65dac35d83b90236298c515831507ce144439b8a15271a4c1468245118f521e9470c84252fe1046e61181b901a61aec140976b06de0ee42d5875f0646046c4b889ab13be28b49068a2f092e382462989470bea3b5c64b88231a92508cc13411b8372308c06986bb05025dac1b783b906461d7cb52868b0a221cdc3a589c10df21c4c3cf8711202259d425897ab023625448e1803d03e2197436b935c93831eb4bd28423084a538caa091fd00225aea39bc1b90e921aec1d387370e261e7c3889011022a59d239bc1b9074e1aec7c887ad2f4a108c2128e7b0022551a288c7a90f4a38641ff84250e22415ca7193132e010ee67c88a3f144e290452183d7092e146418a8bfd128e252c4a68ed7192e35743e98d490af618ac68280c701f6072450889c102a10a060dc83b92f3a06e406986bb184655442888c231dd23e7c0dc83b901a61aecb52868b2b9a012c8c395c70df628ac52891c10472167cc058a150dae2cbc140451198460ee429a81b901a61aec8c3851117025ea439d83390676234a288d7a921e90ee60dc80d30d765a94611868b077214bc8e795cd290638dc39d43b9984606e406986bb2b9a012cabe85f30911034e0dc8aef2f3a308c34583b914de2a6c5448a4d0a22297c1e880d32db623ec4808d9518822dbc4878dcb2d36190c38f40d398460ee4526851114be1a2c0dc8aef01a629bc19183d108022a2454d8a0713a6266429786f90dfa1e943d68749269643cc2b380c70692215c4288cb115d23cb4b4d451187722a2424b8a9b0c5a281c4cc86bf04ca1a2c28896db1d9a24046ca8b6f1aba243c91e82bb10ee18aa288c3b915de034c37c87ad084610949a58df10b9e445426b8515095e14421dccaef01a6308c3458737131a271c4fd8a69148e2a0c3af849706460ee452c96cb1ede43b463e87312b52251c4a0947f0be2479a7b7d6cb14d20c8c3af89fb138e263437e95a91d8e46f44a38bf58ae251fa1dcc1b91506125c35f852f0d160e945fa8f6f21da19d4117873b0e260ce419d88e727f21364af083b9073143b6b8188fa9edf29a452383230ebe1a2c3d683ff301643b4ace4bf58df21eb421184252696173c88a8515095e3dbcc19473783722bbc06986bf0a82308c34585ab0c5a1b6439b8ee917ea29944c289bf148629543af83dd0ede251c478882329d2305c32284490162553e10390b497eb3ba436c868b17ea28fc3e686f91bed1f361f3852f0f4a1eb43a4934b21e64d0c2b387cd128d4d2eaae97669e5b) (ReplayFast.packedGroup 6 0x16ac5318981137629dc52083d70ebe1b64316868d15ba0c8ca0c8947142e23c442a88230192305c32284492a9d0d0e1a18a6b152e2a143af8c2286870d0c3af8a6314d23a167a58cdc86874d2cb4f8947129a3b5c64b87d306861cc431697bb131a271c4fd8a6915062c3c74297a714653a162d586972c8d0d0e9a5969f128e3b5c47890d50e6a3a145348a3f182e0d0c2a34e8586463a129a5c5ab14ee4a9c3469646a1ab5a7c4a388230a325fd45414f798a6a5da47b54e07a8ce43547bc8e06a1ab4d2c5378a7d155257d49fe90d5282a29329fec3a1075656ba9a5d33f27fa43541d283af1dd24574925934aa7fb0e841d583ad27f9519e3d880d30ea5514668b87311db5506606987f6a6af5c9c53b4f798a6a2a8455195b12dfa3de47cf8be71c52167c1d68ee926ad505669683af14454ff6af88bfd128e253443087d322d2284cb518a0ea73b035c828d051224d4d5e5ea8a5aa69729fc8e2d1c5149d4c1628c92a39f6240ac4a9525b81ea0d9c1b495612f89493e169806ea47714d46b2958c83130ccc29e853b23865e2458540f5816e062407a4f598b3e3d62599c31f0e6a2ccc1b3521193261b4a85ed0bd15522894527920d86463a8a85ed559239e0c8c6c390bca39f290c60f8a4c8dcb5d7434886e4a38b3a8c51251b79e5a298a86dcc5d271942f6544953b1ae2288a6c3d69f128e208c28c8d869ef329ac5508aa32b62287c8e296fc9ec728946968a4e963b18b458e4f2d94fa29fc60f8a729c0f29ac55097e91545307e2f989bc8373298c53b8a730c5a46a2069c1b901a6266c2978edd0ba21d242b28cd50ac606244c381b29337034c0dc899b183e381c3d790da9c0f06e460f899b01a61ebc77796a51e5936865328a731a5a286260fd0bd01a606e44cd8c770f5e1ea418183ff0df21a2c35f976b183e3ba42138fb9033a06dc0de91730bae2c0c78083cf1ec63de453c8a9714b62a1470390ff08ea287c0638d55075e368445e8043196212fa7bcc3cf055e3de41d791b714d229dc6968a1ca36f473c86c91b70a3228628e7ca632ede285c481911b8fa6465a7bcc3cf055e09943aa85a5025a3de44e38a771506296424b8b1121fe031c6d080431d9a12f43db971f113d3de61e782af04ca18b47bc91b70a3226144f989bf14aa11d469e971d0db6081cb849101113e446a8dbc62d2ffe26144f989bf14aa11d469e85450db622e4bf188c1092a216cb974f798c5a29cc529976f092e3b34481804310ce5064b9f4f639492290452398011485307e0dc976b01a61ebc63b8f79183e1ce429e853b1ec53de60dc83a501a61ebc3d4842518ee2c0c2eb83030e2244544c38f011ef21dd40088ca105a6563a8b9c7af18ee1e0436285c8a2cf552487acc432b5543ce801831514b20834a3a45118f52109418183ff0a221c4494094e32a8200448fe8d2d124536866d08754a17b266c06981b9208b1ebc9d9499b81a606e44cd96a5182214d48e087491dde307c796cb0305a642f2722c11f25d5304635d868b18222e5eb6695cd0df6012c5328a2b092e17cc5cb4c63a3ce242c3934c11ad4a1ba4abd492b9dde24ac7da499b9e5a266c06981b90b5630442b68c632b1a4704581874f0e92167c8ae91291c8a5a845358f6f94f253545244e45a1ea44a437d90f31a57298c5209653142e39541e8812e98c706e4608899b0d1647042cf90452d993046796899b1dd21a2c608826518c629ac4c889cb13fe29e45518a9714b629245428763082e14646528e4512aa255c4ad88f11dae215443088231cd61f4c1e88ff7265244149af863f2475318e7b78a69153a29dc5418a590ec6105c6954c119336318c5358aa3152e28d4524953718213cb60dc86bf074a0dbc4cd80d30b563cb42b685351c5247043a48c1f160643d48aeca69148e2a7453b9173143943d689490f514d644be53c8a49143e56c46965129949e29fc9728a24a1eb1bec87690f380921bec31684751a7a1b5c3c1973f045e259447d8b351752255c2a6960b01ae5caa876ca63148244a48cd8e549e5b43b47968a96a1db06e435f83a513361a2c8768a6b14f22a8c5248a852a6e146423a95b11f6234b44aa8959143e3f2e76b8ebf192e35742a48fcb097d43b63458f6f9ede01f631686fb21da43d487986dd0db611d403e8a65130a27cc4df8e552e12254a87ad601148543ce876862d1a7943b653993ab2edd411682296f6a0cb48442a250458c5a012c8c38a6314563f8c50a847521461cd446350058c5a4012631c99b2dee57340259742933706e43458c630d7e0eac4cd8dfb14d629e45518a9714b62a143b19537082e11d428c895d12aa256476b8ebf192e35742a484bf2d023f2e3ff8629018e010c9514dfb84ca385a631c1b90d160e846318a6b14f22a8c54b8763080e37ec54295372aae11d428c895512b23b5c75f8c971aba152425f87ff0c52031c02180fb026207240a88a1e9c2f0cfc7968e171edf2a2c87c97ff14fd385e37d8f6f1c2e29927b7c6fb0c5a1d8c72a895511e23654b77976f0cde0dc475f88f108ea2d54b2e8645057e077c19492f11045266e0dc83ab01a656348e085d50bae2c0c2cf8fb51335318e35f8dfb01a64eccbd993f9090e318c796ca69153a57e453b8a831c6f1d8c695c5191935318e06981b927665ecc1d5868b18c638dcba14c638c5a)) (q (ReplayFast.packedGroup 6 0x12c3d8938b003a1ec497b804b01a63cb4a6a90bca5ef299453896a70be6251c64b977090df195c32c95890442085c9dd401d8686034c437801d250b0e84450c3331aca513429e853b250a2d3200ec0d30686228400e897d13d6299451f84970d2e572423284710cae1b5c96a89471292252c75f8e6b1aba12f4394911b0c5540ce24b851910aa325c411834d2d7e15ec319863501a206b48194ed9892e14643af969f1db2251c23884671dae325c6a496bf0af606b4bf3401d868621bc450875f2d3e252c6ae89471d7e3b5c4a480d325ee290c00e85172475007639d97a906720cec00e52f7907e39ac28c92f6a2372af488d4c5fa03a1692437c34301a621bc62f86972b92119432d865703fe088c36b8a2b157a573c421891698bf21bc450834318be51fe1d680d328fe29541eb900317ea28baa3fc51917fa251c4a4894b1dae3afc7358d5d107e4bde6aa84650cae1b5c24b8697284612f455e87290c565c4c88dc31310ed317e450886f01a616945d283430eae446c5fe8465128e252432d865710c2325c735821d06a61b5cb30873b092e1a5c28c92f71a063eca437c34301a621bc51f8a5107ce1a5cae484650cb6195c0ff86d71b96317c3bb486f91420d0c069886f025a16aca3f523b8ebe48eaa3fc3d70ebe5a7c4a38941129a3b5c42a886110d21f4ca3f8a55148610045878dcb218a0e0c7e791792dae08fc5c5547f8ebe5a7c4a38ed7107e14646aa84650cb607fc3af969f128e325c8b6894b1aba2154774954913c628f431084010be251faaa4c3d71b96279c763486f91420d0c2d2886f268922861a180d3114255246b2853d0a76248caa7c21d1699552653180d31c520eb4bfe8bf5844651349368b4d0e721bb468948a194e60d0c0698bf5114204b45208a63137627bc763552f8cae53beac49211ac864842763c697092e1d7cb4f91bd128e25244a685f10bea3afc65787d3097a1be437f87ad0fda0ffc3eb9057008d2286539849714c60f5c0698a170b4a1d5c34b83a5145a59ec02288a110fd2fd65208a73137627bc4c08a6314a6594c191875f2d3e46f476389470be22fd2a6ac3af0ea550665fe8941129a2e643e98eb914aa4a54530511ba2362ff285ecc1f2d4e42f44a3894d0e623b5c3e98ceb1d75307e50c8c1f144950565398a7f1482285c20393fda33241a44ae45118a221e9291dc00d20da3b6676c969ea237251c76b88611aaa598286ad5790f5921be06990d50a7a14ec093886f07fe4a9c3d693770e265edc040911b0cb23c0c362816b0b92064c0e3511b9dd2085c75195da90df1d7c1eb90d5235614ec29e886f1dd20fe41e283c7053e057488d87ad26ee1c4c91d934ba3fa34b4854523b9dd221bc3af83d7078e057409380d3038e02040ed81930b921b1432c8657042e1194aed8da11aaa3174b4f511b8f3e1b5436785bd1e06066c0db81d8a1ab43541ff87ad223648ec9bb87132f6d4a9e2008a12a477034c0b5816f2f523c0c040873b232707d432c511b87fe1eb42e385cd09d2179428481930e261cecbdb81c7017e049a86ac86f1dd20f5c3af83c702ba4352437c75f10de2534b4f50d59dd20f5c3af85ab0b8e173427485e52d3e05dc4a38941129a3b5c43487d3078a0f1c75d8da1161e14644118635249a2e2a714d6531c513a16bd495d09c5329cc5298a17228e38866158d229c0f0e843a94d238652348a6dfc64306992c4e53b8a4113b228b21a1c34314de2a8453e8b13005629341d083ab075a297c51c8a230802361ebe98ff2805729bc1e8802b14460ebc1d395a080570f4419181d51a5a035c200834914be31041d2887d005628e2589c343153629f46df8e070686034c3ab8a7d1536361c5118b1303aa2a84346862d24760fec23a94410c5631ec47080c711e20db40ff8b549b7f600c5504d879542167cc014b1394de29341e8832315362a84346862d14fa034c69680d703aa0ffc20083490f5a297c42b885918821be459a8c3110fa4a5c09e844101f6010c1838315072a0e6451c8739291a0cec1178e2113aa5f0c338434386862c4c1d083ab075a36fc6c38eb49b7f29acbc88a1f14b625343e98eb89b0f18b41a18b1307420eac6df8d871d0936febfe8a7896270d0c70380d30eae2c4c54b8a6914ee36fc2cf8a830d2e5fe4a778eb49b7f56a44a58d5d184738bc50e4b1381a61d5c611859f162636fc5358a850ebe464a6dfd8012fe92c4e1a18e0701a61d5c2cf8a6314f229cc34695ed2ffa2c4c6b24c2398465e4496c8a1e9847308c742862d1846361e3af8d1698470d0c5318a79142e1d7c1eb86d90ede251c4a688f10fa6305c0ff8c2306662c2c29e8d649847594c8a34343868636fc6c38e291b7e43546114e298a6a0d0c6df8e290b3e0ebc2c980fb2a5d414e7518a149b7f29ac54b8a49269627641d78a349b0f308c6c38a691506291c1eb8323117e28741d783a71d69361e611862d1b0e0ebc1d38ee90f961b643af90531b7d361e3168d8712ea28fc5218ddb0db21a341eb875f128e252c82997d9249223c46ae8ee908ee11bc60b83a52ee9361e1f39631128e3b5c9c68a150ebe0c8c6c34c2394c629dc52092a70ebe2b741d283af129a594c88d8a1686870d0c8e0859f18464d2e5358a791492483450f4c23868647042cf8c2321ab5fcc5348a47241a2872611c3430ada) (q (ReplayFast.packedGroup 6 0x740dc80f50a6a06949d994671f2a47042cf874d1d7a56343be877902e202f45318a1514d2234c0ea8475066e026a05ec01d0372034c0d2946701ea14d47ca93b323823af4ac68b030ef205c405e859f2daa265c8e0859f04e223aa04dc09b18f509c637d8e5512b2357461186fb1caa25646ae89571cd625546ca8ebf11e20abc2d5862d0d1a0dc449296ef23ee11d45aa8621092a12fc39385f904e240f24cbca79142e21be37d81d50c56314472a40bd803a06949d980d301ea519c8e0874d0b3e14d47ca81b914fe2a7423a8a2503aa21bc9fc85c50b8e246c05e8f7a90df4ecc3be877918f605c4063948b06cd0696069801d01ea06e48e08b970b3e45740d28a63090f28549728a3e834b069407a91c10b3e44bc243836f003a034c0dc80f52382167c0d28b9722ba15b42d586fb21da144620386fb0ec61e54288895925ae28420b8c53527f21364a5a8ea70bae05c2288c6fb0c5a34f436d86dd08ea1a343b18795174e25544a98ebf244e4604b844487803a034c0dc80f52382167c0d28b9722ba15b42d5958d2daa012c5818265055e3dbc77487630df618b43468e5512aa255c4788ed71b2a208c735837112ca5bbc8fb848708ea2d5432281df0db65c1c97844879a5643b20d2c1b901a6007407a8b972382167c894915c81eb06e400e80d310de2e5c28881a514d629e454295b12a6e2a5c3b180f50a32555c3518475075a25547e58958834b00740dc886f01a62e5c28893b3132e03d41d68d1923660ccc0d293f92e72121c3bd8fb507ea13cc2688d510112027268cc9970df639544aa8ebf1b2a1a5c8058dfb1c2e1f3431684751b5e597207ac01d037221bc0698b970a2203d468c499794c62994b008a688a2314440968f7900fa29ac4c889cb14f22924ad89537152e1d8c28c8d3b2aae11d435189551dae3afc64b92550a9212fc8a0899680fb3de437d807d14ee54e452385191c8e29a4395904e80fb1a3403e4b978dd2195ca7786588a2316948ae85110eae0e946648b969a331d8cb6a8d192aae29e4542953714b6255428c8c972d0103d600e93b303720e841998189034a5ecc2e385c501ea13447da83669a331bec3b18e5512aa255c4ad88611b2a39ac3e9936922e626144f989bf14aa331c541938306523ce4853862d07a60f5468c8822a2e71bec8b94e4387a2372a288cee90a221d8cb6a94152aae36844aa895b0a32208c3e9862d2a8921be0dc801d01a621bc72194678dd254b432c486f8372007406995cd28ce1ba443754678372390a5edc4071caa2f6c8bc5419ad02296a9c1cd4114314da65398a171a46294a8d9c3ad0efa2c0cbd983330eae0d941b3821902824baa8b9c53f1ca943ce6ae8ec29ef32a14663807d1505390e53f8a9d15162a8c87c97fe8f9b1f34519451194ca550c5388a151c8629420dcc01d0f5e4ecc00e87af01a606e480e85108373007406987af0ea23de43a98c770f520c0c1ff8427037a45cc2ea85d71e02261c1e78c550b4a0ebc87881b921e629ac5348a652a865ffa879cee922ce46cc8798a2ea367146487997ff14653a167428a529b4336845214e8594e6290450b8343a32e30ac4d241b9837229e2061c81702d10076742801d01861d348e040c3818600747bc8e850742007429a91b306853de63d287a918161c4c7bc40c39d0a030c015ca7d00562932061c01d0686034c29a97a90e762d3406181ff03ea234c0068918a6a74a145288a2b25e70f9c11c83150e6d4a1698e894726d2253291dd23b14fd46cebd4958d199a57aa742ce8528cd430e3d887529d0b430c00e834301a61d5c2cf85351aca3a14bd4873b0a26543c93b40c38a6a030c05f8bf72365430e069875321861ec291dca4f155229c49068a24a187430c1a1801d0a6a5ea48cf873b06722754acf80831ef1430e00e83430a6a034cbd4873b169a07d419e80c3017e2fdc839c4ad24ed34962928d24a06708749c1500b8df61a5c9794cf7a20a1eda60fc699047238ec6d74bf5875e1d62085c40103aa0414691886510c230c443f813b1fe610fc0218a39060e33da00ec3430216034c942801d15420d0c08580d315121a5c53e8a6f14be307c1d68bf51472568418a96a304720f3c42f886317522fe46a4935304f13f960ff836c983f29f45448519144616949418ba51471042e00e8a6f02162aa4a9d955920e5042e00e8a6f149a29f45448aa1140e274c4cc834324760dbc34b92f701a6314c2f885f5183e1cac08588e1121e18ac0e98fe508ca11c432b86d70e3e1ca437f90c282171a5c24b85191dae325c6ca8b0f0af631f408586ff2015307e62985f50be21a5c97b83d1064640cc436887f11c2243c3158c1f07fe10cc3d690ff8df21c9a60fc1d307a20c8c2d5917921fe10e40688c1ea0673b5c819906d1aa94bde1e88323117d48ee00e8a7d149a2a845378a891e5b281c4e989991e5a297a85ed35f15a53cb634b840107a20c8c87f8c5301b217c42fa8f2d10fe10e4189830d15a61f8c2388fe5aa7a3552796ced710c235542338e38983f05a41868fe4803b0d0c069801d14d629e454297eb2dfa11944a5894d1aba1f4c31581d5143e307c1d688a114b62f1455a8a34983f29ac5248a850a3248ea00ec01d183e298c5328a710be6314a60fc0d30686007485e87b11c0e3cb4a0c947f183d42f600e80d325ee) (ReplayFast.packedGroup 6 0x2a727bcca6314e629fc6d0c407193522fe308860f0c5a179c45f8da10f5e314c54194ab1ddf1ba438993330f4d368645f86110c1e179c6d0955d14c936862448731067e46f40158eef1b4122fe308860f0c5a1cc439585e714ee215c38988bf14fa1ebc7bc48bf90ae1c4c539833f2b2e125c34b88c511922f9c6588adb096a1b5c23296172c5e2c020d3ced9034e2a1453c851914d6179c45f92a3154522fe54286110c1e26845358a790a32179c5d38aa10f5e22fc3898f798dd21e9cae98780917f27fc535899113964bdc50f92570a322e9c55087af13420f44191833f152e38643898a5b0f4e100458888cf05ea459c1d787530d1611d4b8e81ff040e083c1498043097e227c44e8ba919263fdc8a08af090af004400a8856891346544cf41a79db20cfc24481a714de3de445f90bd00fa29c245fca6f0bce183c30887af276e22fc5328a631af229a424597711456232424b96629ef3298c2f395431c3e285245fce1914a1069e76c81a70912179c19f88bf260a46a454590bd1ef146a628c92a31af22a7485ecc11172d22fe76c81a70912179c3078611117e314c54494ab0f5e0f4485e848b145e400c8d450bd8f5e52ac5418cc7217a46a670c8a54a17b0f443d794ab200628bc1d784752e3a07fc38987a7119e0bd414980431b9212fa796c6e92efd3bbe2588df12c0e108c34b88c51192426c5f38cb12d36467c23289512eb1368619f8f2c917f3b6424486110c1e069c19185e7067e402c3d790bd1dde0f3c45f8da1143207542008ce314aa3104aaf887d2ced22fe85e87af06464aa445f91a8a5530cfc2d29344a17b1ebc19f90bd1b424aa4a5550bd8f5e42f497b91a99c3247f285ec323224a4bdc50e868d0a32276c4d391fd254e284c16d91a91d3215d437e88c5119a30e45d488672a0242f28d4c68d0a320c8c24f849d292e217c4308c39175221fca809688a0172a2497b8a22834f179c0d38e8594fe3ec48058954834f122453e8a730bce1ebc74281a7092e1a5c2458a2d23520c5480e96a518c61be43d384230dd25bb2245c3af1e51069e2f38e85025a1ebc308860f14ee12c4ab287810dae1bbc4c3848b02ee25440d38e190022215e0098922834f29cc24b868d137626044f783232ca6294c0d395971d32231446686fd1872219c70a8469292d069e34683d106461cb42918525208e215c4288b3515d221a48f386730dfa069a823cdcb0692081c82355658c22183c2ea85d70b762c0c24589871f9a58544a897569d0b1ebc1e8833f142e3a140ea955f110a59eaaafc3a50b4a1d52982ca89260a2aa2aa4c3d10646338c4d18a0e9d0b594c74244898bce55242448a64aabb179c2445559961e5d22aa4c5e7237954f600c801b067954a63148ddf2639549600983392a825962a8cc9bd151554564a98e54aa1339a4389914ca99b10148bc4ed9803a2a7ca66862d14da273c5018995150e29ec4cd833f0b563b64a2d55019fee53543f194fd81b2151aa6ac6dd041e2d4aa66c01d150e29ec28c8a6d174e007454f8a8714f6266cc00945b954a2e5c54c539d87ce4e727b6d45b1ed9062629a81889c8b005c7225383a9ce4e0a972c60d2ae121de049887696db108c97246b38d662db2897c3a9225d44a628d91289ef7014c7bd53a786764e9a641d51519055326385975b162e30cc3d28615119e1a2449d82fb0daa4ccc275815ea92f0de408481072a51446e010911aa72b1d6c9ca40b3a20202ca404c02710110f263af83c8a90b14bcbc343e18a320f82a3fc3232b39516e29a95faa6b7180c9ad4f098ec63c2249bc64d126d2f6e3b18bda9c8b0cec722544b8d1a5f62a0fc68d2ea54bc601292f0a82b1424b5c5383837a58429b4c0152a4921de0108876a5cb1c5ca66526f8d5a49ba6b3c6131acd48f611c944aa33b1a3c8ce5231802a5e4a8d9c5330ac945ce00d950897af1d845eb4155a9920552897c52d29f944a63ae85b6a22b1a8c91e47c380261f0a876c60b283d1f5619187d4a0cf0c84690504f9906419a81ec39f2a3140e6191961a9f9744549fc4c7f8ebe31fa7bdc2d729093dbe2b695009c2f1744b824d3b8a16557a68cc335292d333e3c595588b1b16349184c5188b2333a029c2d700a508f63f187e115a608f43dc4ba786461d7c9598e08932f1f847fc87b90bea57f23fac2b7057e1ca224dcab71252310467781ff12661f4c95e892f166a30e4191869507a2488406c80d1137e27cc4c281b9093643f4541449b8d2a516cba482070db63fe43f086fd09361ee23f9c093012a1102265cd1f0492108ca5142718bea4c8a11ec6ff047a19ba07ac3d1064629ec5438519153e280c4e78995155e2a6407a80d10692215c428885918822c8c59a8c93176e21f45b48549257a09c45a986dd037240e2138c20f0c865d4c81c40f587a2146407a885710a221646208b23166a324c5db887d2e922da47fb92bd0dba1f843f681b98dfe4a7c33740f587a20c8c28c834911de083c103975101ea1b6cacd40f587a21f843f188a90f72127407a887f257a05c448086730cda4a7c0d2c6fd15a505c644687f30aea17c426540f5893a325c6ca87f516d2132a05ec995139e2a7c53d8a8714962a9cac9851906460f443b184071f6225544a98959192e208c4358d5d0ffe18cc31a957f218e459488f901e81374accb4f401d81a6)))) (q (q (ReplayFast.packedGroup 6 0x103c21f4eef8f3610cc3934ed9a3e6277a750d6eb0fc53a1624b8eae8fdf499c3f74e37861a1c82714c4d90da937ee1fd97ec9b433654430832126be208c291852519861efc33686fd0fe1023604688e09a6321548234d1590c2325c9af91d306f2592c2ba4c9bafbe0d1a624d72515053046b128a5e965f4d5c53f4ab58d7649b24cdc6bb17490cc63af876315510c763b18329201d02f65d48be7275a355203ec0bd14da01f45438aa7153e29ec28c8763080e44da07ac2232066228203ec0bd00fa292c5368a9f150e29ec07a862d153224ac55283311a62467c6b28bfd0bce14ec4a3899b123a3b5c10e831c92571ba4a9694672d4a1972198ca9f0c5a2a645368a7b154a34c45fe85e7128e266c76b88611aaa5df42328ab5146d03d605e807d149603d4552833112562cbc770879d0dd21f34bdf4b2f817a01f452580f5154a0cc44cd946692ef2c0c2e348a1853a0a6417982628fb32c0c3be821f06ca0a7414c8335062e098a014c1d51a46345401447cd8b762c0c3bc8fcc866302f454c8a9f150e600453d40f580fa02f453d8a6d150e292c54f89cf140626543b4875f1d0a2ff42f385f10bea251c4cd8ed71b2a43246aa8331065e0ca452e80f515321f348198d652ace5eb4a8447cd940626545438a7b073a28dc24b869f2d1503d61eb875f08de341ca258ad2817b00742f3807d017a2a1453580f5154614fc7d84489a2ca27c207aca490bce411455091952df902f63e680bd0c5a1cc4395807d01ea12243ec897715062a74afc8c9a8fb3007431685e70f6246dc59787d911423a8470348a1adaa1ccc398872b1a62266450389d31552297cc1596368913228485e97ba81eb00742f3860f0c223124822801d0c22183c2f38489182203d46d083a1066635948cf853b2c06233c211980c9b431cc46988df114be35a451183ad2c0e12c446488cd092e1a5c6588867096a5a8c2328a391df2254419b8335010534c639583d70ee2251c64b96be81eb215c07a8a7c982318b453b8a9b13f6263460882db2eed31264ba89e314862904bdd90a905b6304452687af1ddd304631a87310e560f5c3b8894712963b5c64b8d5d1a9243442ba82710142330a597d51915111f6654d89bd153902f600e85e700fa02f453c8a8514d6292428c87d91f422a8c77e87631f6225544a98c970ffe03ec5ff977914b51f6653c8a6b003a179c5428a491d0a411455040bd817a1f36532955d003902f600e85e700fa02f47148fa11dfa1f343ec8a43151651247d886fb045e25546ca86970cdd1f66714801d1f423bf43ec944917fe08bc07d85190bce15e44648c97166a25547d886971a611f6628c8a4f0ec636823e6c07d017a38a400e85e70fb21f345218a8b14aa1d8cb3f895510c25a8c5178f51198e37ea3e6c07d003a02f47148e370fb21f344bbcc1128cd1f3676c807d003a02f47148e370fb23e8c7d087cd12ee2cbc36b91a8965f1a345978c48a3535764bdf4ed980fa007405e8e291c6e1f6476c8f51875600747d08c11044640cc131829506320b449364ed980fa007405e8e291c6e1a5c6fd4e378a32179c5278ee90ec64034b8a47d99c521f6400e4e29803a38a43d793b30bce183c30887af1c6e38648544e379c6e4ecc5214e37a766146451e8e37144e35a4508848b1af2291a6b4cd691ac138a600e85e71c5136265d48be7116a36245994e858a321d7c5fe894712963b5c64b88231aba300c6aa8d4922da41f4198832f218e18943dc81d50ff6036a71bd6a310ca22346734e2998a612225d3d273145d1f662f396d50fb22a2471b8aa88fb31d7ca8c87d9065226f453048a1a39e293a05ec01d0bce01f45208e85017a411453e40bd803a18443078857017a29dc07ac71301ea0e84ab488a081eb29ccb298a5329620ca435d82232ef6196c24b8697113e3d4205ec01d0c22183c42b80bd0742108c84d95631ac902f63468a731c5252c41d495ec80fb01f454f80f50c5a2a64536832314f62a1c28c89cf1406265476c85e7067e16ac05e83d10c1e1844770871305b62e9c37496172c5e52d448e809f233e29742009003235221ec42891050f6e372a5d3ca6d237a2a9207ac07d14f62a1c28c8a6d153e280c4ca8ed90bce0cfc2d580bd07a22e9c30786111dc22a9416d80f50e261ba4b0b962f296a247404f919f14ba10048d488511b9607fc87e95bb0cb946a65748c9326be474c2ba823f1985407e1d194d881eb01f453d8a8714da3b642d585e724ae03d2805cb672d7d363e34b8c7c8fb31464412888d2d7d069e6718a1c80fb3b642f385ab034e1cac398873300fa272c53c8991150a29ac80583d10fb22a8cad88fb124ae25544a98c9710d61ffc2ba83c7078a114488f916503da407a3ecca790c1e18443d789a10fb23bbc54b47d994d626444e592f7143e0b6c1e88733067e18e431887131c321e9c52d83ff1622459c8318265075e1f644188753008e0914345847523a6363c25f500b80fa179c55091bd14d522fe398872b1c8e2aa203ec8bf0e56179c03e906f14e101f645f8fa10c5a179c19f8fa3009601f4a8c8a8315121aec372c6e921fa264c367407d917e0cfc025862d0dca01f47bcc6bb172d01f603e8a9c8dcb0cfc025872b0e623de431685e70f62402c37286bb203a5b54398872b237a326c554500ba37a402a372ca9b0dca) (q (ReplayFast.packedGroup 6 0x2cd4337872b1b51572634c935ca01b0c8480655bb8c5a2ecc70a55af881a0c84acec2390df636a27a3cca1053930d63ad8797186a3d1aacdc2d50459566600d9084ab1f504c32b84eb00dd5636b8d8a54aabb1d6c61e4c4998922a12a84ca1f24962872a09c65b05aa195a608ca611822296aa03c32129614fde5448aa1144628e49418a5ea6af0ebc7c0401da6ae00ac305801ca6d329245278a4d2496291a1a6c0d706990c0618086d4a5e326344e389fb15f54a8e020803d0b3148ee49188d911ce24844838f51123147165268a5f064229346d88a22a37704641d3950920fd46de5548f7921b7369c7d6503dadfa2a827bcca6f14725a8c52f405f9542293451c805f14bd3d4619090a29cdb29f45119609149a2a6c51c8e298e6a003a6c3c1211cf534ae86d92fa965f471452747d981ae04f2243c5350b22164c4f4955c8163327c51e402b890e00ac3ec80b114e23fec5518a611476361c5124acf8d1a429c316926708ea2d5415d84bf0c52099c43b48ed94b25a8c5194871945629a44388a508fb34d5c2cf802b090e02c495c95cd075a1d5c49586be8eb30eb43fb40b1890e00742f38d99016114462068378889f285c520919714c50c764138212816358fc7ea961f0f3500ae243801d0bce4d5c2d5831d01620124015844f063a16ac9ab801d0bce121c0588049005618243069369165e1ec413285352d2a25544a988f11dae2f9c7a885111f2a0eac3aa87530b0e1d64bc88aa08eb31a2c23a862d16aa0c6c0ff895101060cdc1b480c70a9914462888f5080571ec485a8f29247600ac66796952bca254a058c7b10ada167c1d7848b19021d6434580b1089f29c45518aa9159e2a7218ec01d0bce121c227903d1ef20124281826526ae14d46958f9527660eac3a487d9114207fc18e8aa314fe289454e862d0d1a07545aa8e6d0c510c767a8831d14f2501c50b86fb22261e6a18ec33f063a23b4889963c91db1a348db88ed17323f5471451b78c5a2d4c32486d708ca13ca18eca1f0d1a0c727a8ca9730463d4450e50b58d760eac07a503d9ef2113c00e8265090e179c6958ba5207a29c47fd8aa314fe26744eb8a0b14c2289454e81d5065211d4316862911c223a447888611d7e1f4c70a83791d5e10ec21f86db020212541ea941ca07b40f450b8a5314c6075471589f4a07b40f4b1e9113143d40f6345833f063a1a2c0ea8e291c563f527a8d1132c810c7637d8a152e56269c5098a1d254e0c72695cd2b1d9b29c47fd8f6314fd34ae7668a7914a61bec6954ecda2ba1446ac6868d0a2238a2227c01d090e179c9ab859f075e1fdc7c0844e9d1f33ec520444f8d16099429a856d0b56113c7ca8e8f154629fc54e862d0c4223844788ebf06363abc246859512a2044c48d431d88ea4fdc784862d12aa08fc36e831d11e24bc43244e8fa07a1a2c29a8ecd280e29dc5298a630df63c243b186d71d1e06cc246859512a2044c4914ecd8d163db4714c6fb14d2294423a862d27aa3bbc69e89591d7e1b6c36e8d5d1c5212fa227c0b114e23fec5518a7f14c2293c54e844f15e6218475f91d30cd63aba579c8e10c41113e1e8862d08ea5c741078a0b13ae267469e86db1ea221fc470890f19e24af486391b710ee125476640b195e629e44c089bb280e29dc5298a4114c618b41c486fb0ec64a8c11f8bdb1d1e113c05890b495e72bcc81ecd992c792bce5798f6d9b323f52714c8770c512bce37d897d136e27ac51f8a690c5a2bca243d3571eda167c71484870a6a359481e4f6d9c523e4424387b126ae14d46228f6d207b554439d9187063e571c02590529c53121c3d89357003a183430483a52ae24da41268e290b121d527edc8e514553db681e8119074e3914aa34b018eea528a243c01d0bce4d5c29a8b01090e359435f91bb22ba012c5158dfd1429121e9ab801d0c1a18241d284870b125c3c714c39707320ce419d842d05f60c0c7148082890f0e949ab8b01003a179c29a92e50eae09347ed84871f2a0ccc5dc9413023e5402243d15d090e29c453f8a25149e0c8c1e881d519c618a46ae8858890f121c53c8a630ec63db2243d58d090e3db2ac6d5b1143e29246968a6a9edb1a2c29a86fb0c5a1e4c4aa88f11b2a0c6c336848d12a2165439d838d1ed9121e3b184869fb7046480f859505f60c0c4f486d49603007430485351aca1ba45cb8ea71fb65a9419c85bb0cba2c04169917caaf71a5c3588a34aae30e9479451c586424712972c6090c1a004c97255698442197aab3c0d72681559651e92971425557e2eb8b0317e23d9aaaec9dd0b99546617b829aaa232e64b4a4cb7823232daa84c8cf072d540601e803f072d2bce23a8d3d0db61b745798fa2a9b310346d4cda90f2952c68b88770a75b2a74c1188a4a6af1cf403e4c958a323252597cb2f14f14c1635d83ab28994aa632e81b30cb1499e34b8726a2df32c48b787f09ae31d6c2f9851925f635c44a3894112963b5c64b8b991aba2c3c8b687ff193a09c47f48b04a39f2aa48e78a24a4af0f9c83b51f388120c3421f51cfaa223a8a8dbca0b13ae267489b51a9995e232289bd41d0e4d432624e95e29f4f125c7d350bd8642208a822d2dd1aad403e36f92dd0e3d07460e886249f47238448787271dde17e42fb96eb28393bbe4aa890f11c23bbc3144f5188ea1a343168af29df3) (ReplayFast.packedGroup 6 0x1be455c82f7010e3a94afb8cd914ca29ac53486971bed3366774875f07ae4c744a3894d10aa1f4c75d932b16ba031c0ff85670e9a528c66c88a09d4b006400d833d1f390bde29787a305e2012455c80d31c2a1d349bb87ad05ee4c7438993b685ef36b4024852f1d4a4d9406381ff0ace0a5cafb82f700292ae606983ab157238563d680d326ee36865808dad2a312ddeb8383ff1ba23ba479a89471292253442a88610fa63aecaa283e71a7e0d1c5bb96110fe6284c50c89a7142a081c316868d283e1d7c6d04dd181a614bc1d585c11573021ca518f9504c51706abc8427119e3742178c7a30f5e182c30786110f421e7417885c112da16845268df11c260ebc9ab8757135259142e99457253a0c5c14593ae862f0a9c18b8304926b3ba43e5875f07ae24d420091671d6a400c31686d915ba25c44d594e9250a251c05488f110462ae42248e14926b296c52c8935145117064b685a10a5e170439d89b50aca038c076833d1e06585a2e0c5e70b8229945358f4b092e4b2a2e0c5a1135217046de89a90a5e53a40ae89b50b9534c6071856695730f5c3af8a05265653a44a3817b1a61170652883d70b8125b62d0852f274603bc1d697350b420eb455c81b30ead17062d0852f14b6295434b84970e7626d418f93a30ac6159451e8465018e4542178c7a30f5e179c305910f0c16179c7e287a30c1614bc3d785e70c1e18443ce95d5136a012439d831f1f1e07643af83d712da1b5cb0b86cf0d9a0a7c17884d10b8241f420083c510d221ec75c896323fa241c50782f9017246cc35d93cca0fb1844307929b2dca2484b1783f9017256424b6c3d70ebe54a450f8a131432276c4b692a70d2e125cbbd8f1f10be227c46286fd292e41f425a55d5abaa443e5378a5f14462a240ea8d23221e2192aead5d52e0f3d2c36c8a1d150654c452c55d5abaa3f165328a6b14a23f1450a55d5a32a4c72ac7d4331d7154a60ea9528a507438cabd8eb50c5a1b64941931d128e25244308e6b2cc22af47d98d23145154c67108eb8a1c7287c51a8a8514d6296c7108bc48f47575476e972f0f463864ab883a50ea61a2c069860f0c2237c44d094ab276e3cbcbbb4fc583aa125c6be8fc48f475754b92852f1dba5cbca9887a30f521e9406983ff0e261d4421381bd0b9a171cb3283430d8a1b2c2e9855b2b1e0fe4871830705b207fc9b295a9ab521b6479a53659dd2251c4a688550fa65c2475d50e3a1c621f44408be71cd65e34ad486d90d1a1ca2871d3651d751e8eb978edd2baa5c942f3860f0c221e8c3d386f90e264edc6f8929b134247f4a558eb90d2e5ce23d1d5d52e4a18440ec8edd2a620fe4024852f0f46109c87182fb05ea1cec4da86cf0daa5c1c78185c10172066a1a1ca6f14be288c52683431511438e3d18611084e5cbcaea9579119e0bec17a804921c654c4ba180492a625754ba9975105255d4e02495312baa1d3c14b9751845a0b54b1757439dba14bc4d486d10dae5c9c2b380c72e5629bc52f8a2300522a22b95cf351d4b3ba44a3894d10aa1f4c7528ebaa1c714bc39d89b52e4e52340fa90e30ac554c6b978edd2baa0eac6a58f290d16034c3078611096254c43d386f90e2637c44d094ab2eee48c46fb55d58a5e575470c90431dba5cbcb9587a90f4e4ddc2f386110df24edc6f889a122aa47f4a5583d7062a1a646829739a40221fab95cd651c325cac069875307021ceab95c42507fe183c3d193b71be242a48fe919706465c76bbd887c98c7125c63155d59dba5cacaea973901a65cbc3d1971cae731d443a985a107615c76297971d0b421d4435f96a52f46158ab8ecedd2bb6384c774852f07621d4c35f96a52f4615a4bbf80c70dae0f9cb8e87d526561cac94155d59dba5cbcaea972aae5f182cbce572b8f521e9c9bb86110e2637c44d09155276e49cc94d55d5aaf214bc7ca84b12baa257c5959812abab14bca9887a51f961c4caea55318a5e3e5430887a3084e0bec4da972712a254c4041528394ca2944515928314295c9e89d86d4ae4b168484f48f991f22392941c8730e6a4a0ab8fcb211856451ab8eca1f150a29ac0148a5aae3756ac535570f88fe42143a794e0ae130f9c1a357078d7642d4a46833ca3db30e48f653a990e6125c3988d029f4f1a647d34873892e08e4082887327514aee38792baae0b1c34bcc57038956577a78acb4d210a089c03684829b9f09441d28dcf1e295c063588a2aadfb576422e95deabd30074af481b2a93f527c4d656f78a7613647d556db8e1e1b52269c5cd0b8a063426956bb94725ae66fe8a22ad17006c00984ab0e2e3eeab44ca2d14ee37f450b56818eea01049b55677802a57b2b31c90d15795966b9681d6ac971c2c49d4aef95de28e2b23c715094a19fab20c86119f558fe285850f0cfd58f63518a9cabd313bcaf456258ee21b64aa9561b85ee0bcc34042fd85f20bf43405611950629644d28a1cac032a2c5278a61134a2892afec9cd09b22722afdc5090a0a3512afcc53b0a7a57b2af8d5df119e2d1c34055ed807e01043424ad9894a2b62af5c01500264a8aaf2ca4706422962af1ca7f149e28ec512800f1539577e3428dad0cfd576628485050cfd574e340850d0d095426a848a229aaf1a646ab52f39546298452792f31475017e5508aa914be293402f8a39304a0c8443186990472))) (q (ReplayFast.packedGroup 6 0xa5a791c497020a340c91b8f230e621cd429286fd0ce62c84771c40b15ad3b1e52e977d1a465c3451b4ebb8cd612d275acf9102a1382e98e8e0b16b9086e10d86589c432fc4037878705a6196270acfa91541306652483dd154126a64d4860b1c2a306479e852f15c2171cbc081bd139a57c270ac9a90c163cf47e5852f1c292b6654d8a4d25f228e24d4cad9135230644d48f3d1f961c2c2978ae12f0212ac4e6867e935314bc39d870b0c1e18444da89a91f1e12acb2689cd01724b9a56cc52f15b23cf47e58e15abee3cf4bc08c198e161e9401f85d10f692b6630786112d161c2c4da8ad9007e14bc70a84ab1832006426c95fd0b9601ac7d74e15ad8e577a60cc4ab08ae306470b4df78d462a626e8c6a11535273632781b29353183c308968b139a11fc4d44c198a5e34ec22b845d2c1e4bd256cc60f0c2224ea4eacad900292736308860f007e504c32d89a92bbe52141138cd91696270612794f6920f0c54483890f0e51241e4788c1d0c8e1d041068a4a86875cacad48941129a4d9443487d31d760f9c69f8343142916ee52f8a89147229bc4838a22871b4a9c50a4269934628ba01fc03f0a5e16ec305859b169e51cc25484a71dc61ebc385873b1e7a0c7cb4380bf18420ffc215838d119e57c4b0b85850246033c35a874b0dae3e440ad80c7062e1a2c1348b5b147e289cbbd96628b7700fc29785bb0e1627343078611138224ecab796c520265c9a4e6c70b1e7a1e8c7e584ab26d619fcaa582ff2621270601f852f0e761c2c3078611136a5a2c49d85692c1e02e4ba049a98c1e1844b81495f83a610ea49ec1d51439246620089079c423fca3d1c71521a9197eb5d8a9a8b7700fc2978dd30e16467c4e684d91f6e0b2c70c94570f5e3a24ba6438184a2528a01fd72f007d0c5e51c8a9b14de40ec526422b841a0f441919474821759446828a1c807f042c3d187af0a5e00fc5508a89092e1a5c6e98a6f045635942dd8a4d233e0f4448f8aef08fe520c1d28dd0845700fc3d187af14de2a245508497021614bc18b822b074a374470a422b95421a5c6b28aef07a2293201fc10b0f4614bc6e9822b1aca16ec39d919f007e0e943a583812af65c3c84293770106539c46c890708ca5e0c18a89c1217500fe11585bb0092042c8cf852f0e7635946e987a3007e197c3d0879d1f1e275232fc7a32af614bc39d831f0216467c6b28dd3127a119423f89d511b2241c46983ff0f3e42ecbbd889e807f042c3d186bb1ba2197c23f8083007e528a115c7a304561d3448c879d135226d4b2249198f461ebc08583a10a5e0e94abd874d062e257c48c84652bee44ec7ce8e890b9a0c7c37c815d183228fcbdd95b5148d306615783e72c62251c4a088f110aa21a41a38fe30ebe56ac8bc903908060a7c0f091330da6212436b882b26ba396410949198a5e042c8cf94e084570c5c297810b1ba61e8c3d78df70eae30642f3860f0f421e746e884b11aca08ac89d855b1d12172c48c896106764baa115c3f90456254448c833b25d60e4c05a92e728ae4cbc36b91951e6930663d1810b0a5e0c5c6fb87571ba63ad470a8d65183201a4c07919f12332364473891913b2234a70ac7a3021614bc18b8df70eae3ad46e98e1506665b8c7ce95009d6b14bcafb855b27f1385608587a30a5e0c5c6fb80490996306403680690a2a603c25795e71d6a3854a7390bf01013ad62128423160137de35f8dd101a50c5e3d1810b0b420e9c3ab86bf01a6183c30887a10f3a26a4b3a9645049a0c5ca2b465f9832088414e82d10cbd30662978c188b77042c3d1852f0b420e9c3ab96a50ac6159c07180d30c1e18443d085bb096259d4824909b0105374630786110f4259d4126839907260cec7cd4cd98c1e184400a4baf87ce501a5adc3e725aa0c848b84ab9aaf62af451a493591e2305a2c2c1d7031e064c2b242f191be18aa134ca3d14b228a436c92690b09042e178979d02160bc406985a10eae0ebc3d187af12da576c709957b07ce09a45328a6b14a228ac24b831504721cdc1ff87ad0df2458a134c10b05e2034c2d08757075e1e8c3d7896d2bb6384c1f38541025a24d4abd8ee90a5e16ac39d8b5b08ca2ae451a8a5b062a2f1420094750e6e21fc1348bae95730f9c7748cd90802400c5178497096a227c4538be7188221ac3e9889b157133664f389b31d8e295255cc34706860d22085c2f12f3a042a1a1c3e729965b5c63f81d305ef0784b39410b85e2034c3d187af0a5e0bdc5378aa114be288c544840103aa348c082834310ca21840858c3110fe2a6c09d9403008628e46e88ab896ef5edc9db495f8a5e5994a2b974685ef012417880d30f4614bc17b895f16ee33643d68eb50e7637dc2e696650d8a3d9a75ac2f10f46034c02482f716ee33643d6895f0a5e4ddc38996b10e75336666c81bd2cca0884376865899b355e42978427119e170417a874d052e0884b3294572ae52dde4af87a305e2034c3d7852f21c6576c1d883e70eae1cec5bb87130e2233646fb85c72cca156ca094df782d605bc7819193067933668aa929b20064eda5bbc7ad07fe468c77486d70dda4d4cb32815d29d62994adf8a5092bf012429790b51f2a438c5958b7726ee12c44af96e511b249cc4694b77965614bc7ca95790962257cc0942f78f46012417880d30a5e5c1c9418b770f5a) (q (ReplayFast.packedGroup 6 0x179c3058c4700f91ddeaa1897d136e29ac5328a510aea15e424f81070212330c56986350656222c5e4424f937627bc4c08a532ca60ca43a3892715d2324c7e78379047e041c0848cc323ce15d437e8523278d026601f860b0c22183c2f380990f6a2c5c17f95f126664dac34586d7091a093c39f8a8714f629b455285190aea0f5c7a68776849f24a48078be714fa4c7453140998e263ebc04c868b25760bf451b86cf0dd23e5a04cc03f1f5e29ec3058a870a3229b4389860f0bce026470c825908461a243e69029091a2a641278a372136292c58489a2849f09643898689091a108c536803f14f6182c54386110c1e179ca59824f1496227c44e8cb10b465a2c25583d10646310464988e32ac613646718ed90c52583c51080fb0392055204cc03f14f6182c543851914da1c4c2f38a5d0132242c43d889d215e28dcb14848d049d42be53684010e26415c8578a4b0f9a4eca127c24f29ee3abc54c50af8802415c5258cbd2f7d02666498ae9150e29742ba8401091a02649b5509bac0a359281dca2b1fc64afa814c6e926f612aa807c929124e2f9c64991b9133d400653d8a6314ee29048148a2c9dc7283c6b48a28994f218464b8377194e46e276cc5190aed382e1d083332929149629287351dc6525a6fac31f06420e6c52d4dbf810e022caf88f3c8b0b16140a94c19a222220a5cac68f052e08bc3378b951a653036969874084a7108c129833907352e3676c89e2955723b454b49b58db228e24d4cd051429247636c862d27a61db244dcdf518ad1eae04484d71f55134e3898e68895f01ac03489c90dee1364b1c4413805228821dcc0b90f3105be60c8a6a823b3bfc3c3403f807e047453689a9136a034c29783b9082605bc2e994570ba23c0c552865903fe08940068a4a82df4fe42e285c709a205ac0b7806f1e06086c48e4413807e04744d48a9f0d2e29b44da8a9908261744552875f0db22aacc054413935200fc08e8a9f153218b41dc80890d2e29b44da852f27f217140dd95f7150e334c24b8a4b0646104c37c86c515ca392c36c88fb12022a946208b6f25ea1e1c25a80c7079e36fa209c11d136a4fe401f852f0b8e05bc48e85c509a205ac03782a9037a1eaca1887b4877314bc1dc8ae10e225e84a2b43b9935200fc08e89b501a64534389909a86174fe4afb84d2859f29a47258a64823b26d44d4803f0a5e42fc16780d306163e541dc84af0d2a1cfc4988d5d1136104c73486f90d2a1cfc4948be7011224bc7358bfd0239104e4da89a901a614bc7ca83b9007e104c7b5489b936a26a4069852f1f2a0ee48e0859d0a2b38bc51144af936a26a4069852f1f2a0ee470a44138f6a302a1dcc52f0ba258b481d430b935226d406982cf007e145418586951c290c2e167803f136a26a406990bf077212bc7058b8d033a0c2c44d841308ca521432d44138e7e24bc658965d0e7e24bc6589713124e2ba4735892917ce40048c08c0d211a12d424b84950fda1bfc209871f215e1b5c93650019cce29925c6c52f06663e74ae8489b8e7e24bc65897130e7e24c46ae892f166a32c4735892917ce226c3af9181181a42345c68a830db21c7ca0f86fd0fd92e368c084970c4237fc2f88a590fda1bfc120867491371cfc4978b351cd624a461c833f136e29946d98f4b14d2294424b85f10e52507c5a98c570fe20adc415927e861700fc4d4873f125e39ac4948be7136a42fc16783b9095e382c0ce80d30a2a29ac5428b8d0ebe226c8008e692a561be4936871f0e4e32bc51a86df09260c2c5fd50019bfe2a5a705c0d3276e52ac4d0875f092e1a5455b8929125e2f9c65884b508ca5d94a2b876d282648c2257c03f136a0b3c4d480d30a2a2a8434a8ab7125e12bc555c6f91cd1145629785d128ce4fe4afb8cd283774fe42e384ad037649da269c52f2001047638f86d71e96195c32c826d18de11fc0fa811d010112be59a8a89092e392c6578a9a877326d44d4852f15c2135c26985cf095e1454af342cf859e26d44d4803f0f6a438c3888e0b07721ea47e581c1095a2f4a1dcc9a9059e438c70a86950e7e24bc658971312522f9c705819d0df20ee4a8b873f125e2cd4735892917ce25f44db8a65147e311c63e900f0be21cac1f79136877326a44da82cf007e1ed48718e150d2a1cfc4938c93125e2cd437c8a4d13322a2453783b914be0c8c8f484011555382e4d489b5217e0b3c87187111c2a034c9db8df121522adc4a1892924622f9c6208e0aa1c70b3c01f87b5136a1e92167c9a9136a034c29785d10b8e171481d84d102d658b40b7806f130e1e1c10d83cf059e0b4c89d873b1ba64b9c2b1831f03f203cc0a59145052e43c286ac7ed211942fe01f89a9136a034c3898087213740ec7344aab8d2a1cfc4978cb12e26249c57489d315125a6c8bf8a5f0be211945558e3908d22a6a81dc52f0ba25f2c9fc95f709025f1c87e50398e8624a45f3975e936b00fc30589a90c1e12c42f3852f1f5e26544e78a031dc22a7c54382db0e26125c34b8a6d207612d42329039213626d4669509b954a46f4525507d91364c4c926503b8d2e125c44e8cb116b2324c8f388e319ce45042be86fd0c521cc429281a103aa19cc59d8b04a073174429792f51c2e2544b0785a709a2038c0768083130e58aa70ace1514d53f161cf83949f5f179c6d94f8f843e) (ReplayFast.packedGroup 6 0x21c01f8141003a1c5c9b882ff0c1e022c697414189a602647a6849d029e2a1c3898f3102821ba49994141829e2a6404c849d150e29b452e83290802213c54f862d155e034c01f87131e623f2c3d280870116470425685a924ee05140898141028e00f42e09617146e1b5c378877b1f26241a427ca99007e1c4c79882fb05fe1e94536853514f636fc5dc936b28624ccc3458fbb091a175c36b8f950b8e292c23a8eaf02ba0f4444f8c3910d6191439583c68f9b12347574611a4fe0dda0a7c0990e2639a43e6809901161c4c7598f3501a6213c55790291e620ffc7e590bf0a6a053c3088fba829f02643898f311f960bec17a82ff07fe14d4069884f1d66021c045961728621b5c0bb873b1f2a0c7c3a08929124e24cc6208ae90fa6053c3a08929188224cc3e9892715d230e4b7c90af136628f452c83d126365d22857c08b215d053e0fa831f14b656acaa28379291a0a5407d814f0b251f3604c808b0e263acc79a80d3109e2abc8148f3107fe3f2c85f8535007e29ac53487cd0c5a24a461c90cd1f7612b493b8591022616a2866ca69010e022cb0b86d719d142fe01f8a6314a60ca43a0892715d242be1bc80fb20e540a604c849d0e2600fc79a80d3109e2abc5398a651d6629545418a850e7e24bc2008329124e2ba41bb915b145e32c4316937d05ea3abc23a84bf27d219ac02181ff1729184638987ad0f4a0bec30893329f77021cb7b80829e6b02643898eb305b600fc9b88dbf0f4a0ffc17f82fb1f961a24a1886cf0d162ee4041848d02ee175c36b86e903ba3cd429a8ea71f2a171c18f815d0e7e24a4620966712661f4c4988d5d125e32c4735886b1f563eecb7c8f432302403c95e8ff927fe1882807ceaf148d3eee4f78a5314ee29043949115097a446c6784fab94c63abc5344f35811612aa6ced1651e85351e0ff8f350446573a66cca7d1f52298a24ec49d09a7026426949838e7e24a45d48c03264e1f8416082bd1a8d25de2fa91dc893b336404c80d3093a213e043808b0e261ba47b296172c5e52d4b35956312ed127601f856d19b201f4557873f12623574b7985ab05b600fc2b68cd91306026403e8aaf0e263acc3c587691dc2146439f8927192645b44948ba9180624cc3e98ae9126212742fa85f100f21f243f888af02e21ddc52c8ff70f5a0ffc69347778be210049e380071b3905c65d48c030a3215b45348a51109e18b47fb97b5248a0cac6a98cc308de05c224ec5ab0f160b6c01f856d19b2260c03e80990e263acc28c873f124e324c8b689291752300c57487690aea1ddc24e849f278e597a770c5190e7e249c649916d12661f4c5748929175227fc5358a9714b63fdc200832906f204240838d9d0aea124c693cc031dc22b4a588c84f2f69222e774851913fe29ac52d8a4908023bcc9af83d1218a2c446ce888b0ae9260e01f8cd90132034c53d8ab11a4e00fc531871328ce43f47598a4103fe294c1e889829f2f1d1c4978927166a2ba486493c69a4f00fc53d8cd91562298c04c8f970be227bc16d89bb0bea1fc43ed8a79130229dc39f892f124e1c4c6588ae91d66294cb518d23278e011c6934f9799b200fc53c8a7b0ada0b6c04c824f1e9b1c4c7594525893a127c2928b3b0af1336638b809926e20bfc043860f05f61e945dc8cd89dc34ca476c4d9d8be217d428c87431252249c4998ba910d62ba464987d3180645b499496f90fce2b4c3f6881d02d236741948fcf1e86348c77087e09e870f4c21c82b107853b863f388010e8624a46208ba900b22ca486580db03be33ba76cd6f9283a1f8c1e984389b3b1d0c4978e6b12522ea453486a11fee418c3f187f50dba351a66cc08b0ada021cb458082988f0f4c3f1460f8032183c3444bb98a7a1b3c308d4310ef25b82307c53b08ba3eaa18bc45d0955026601f860f0c22026466c87750022004c020831726d60072305c6b52bbd0c5e308860f0132182ca5585e71dc20c5c01f885713421d0c4938c932d7d1f763d0839a895f42a45dc9154862f0264307861100263364008968084b31dd49b5409981320c5c01f801d188e2c5c3d787130c22183c305825923121a0435a874b0956467ca4a84d92dfe12bcb2197ed0fb916ee1eb8f42862f0c5c01f85e70c16183c30887130132007476c85bb232a2ff2582c035160916ee53285bb091a36722ddd0132bbe29a47a5868b08ea458431043179db2026401f801d1a12311c58b87af0e26182c2f38a8914de297c51c832908020c542dd8317091a46e446688670fa60ddc1bc9057087e08bc07d8a4d03921a041d68e5b8e92524218bcc47007e007458b87af1a121c4c308860f20263eecaef83172ac657a472d89512c993b6604c803f003a34246238b170f5e1c4c5318a7d145a3b6412c8e0b0d02290435a89d914ed3b6601f8099003a311c58b8d09145a298c3d78a7d07ae1c4c529965306525c744b14d098d724aea623c03f003a1c4c307860b05fe0bec9b590cd0da91f3655b8a6a813300fc30580990f9a179c623807c933f2f044cf4c479c2a1a546234bcd97fa297a127ca731562093c53147cd8c1600fc04c807d0e26184430787cd0d162abc374946721fa585cb178ab303fe558c581873b22fa0c7c1e78bcc97931ba487e89cd0cb91f3604c87cc961313fc938488b80720f448829057254234247fc47cd807e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4467792bd2e324414b7c9221061a03447fc8ad303c230940b483c28b87300c28c89ff152e170c52445bd8e7e24a45d48c030a32249c649892f166a30e424e89eb14d629a451f8ff729aa468402d87e10fd222245889251064e265c3dc86ff2191061e04c814102e2168c38884d70f5a1e941ff8f71030e1b543bc8a651506290c14f953f0d420c8c3a283d102ba588a2d1c7110f5a55e47e5959f09ae1c4404497a10daa467c5818993176a54fa0aaca63155e1cfc49987d3125231041ff8a41200216f422a832307a25c640ff83a3069210ec1838295018e07241c885a302a9061e01f81710e22026426b87ad2af21e947e5959f07fe02240a08f712f421b548d889870ef20a7c9dc899313da145c29e953f1a8a2ed4340815d2a9a061c246868b0b461cfc494892f124e24cc4358cb119261f4c2bd80fb02aa3eac22a900f06460f441e144559482465c50b4171813205040b88a6508aa093c0698a85156e24a462086e5125643f48448a428dcb00fc0b88a730132050422a824f150a2adc4988c31125e2cd434a94ab084a1eb437c80d314ca2a0c9e5822f0dca539c1cd839301f6045450c9297148653c41ce8a2e8dcb2a0c316803f14e614ec6b2849b148511560b88a650132295419484550e8624a44938c4115d23bcc11786e501a624ac87e8a4303fe390a372cf3d0e163f2c7df445582e22a0c04c81412956295401f86a10e7e24bc4938ae908aa2a146588a650652067453989f3130a3bcc3508eaf08ea1254a2e8e4e88ab29941948f3d0e163f2c79a4171813200fc0a08171049e034c5cb84548b7b298c53c8b3d148111560b884550df202640a0824f155e1cfc494892f124e24cc5d48e6b19261f4c3728519093a300c2de83ff0f3e10948fb93b3276e2684bbb928109a6170e7fb92bd23425074b8c45bd813205040b8824f155e1cfc4948ba90dca300c24e892f166a32c462084550df220243bb888b11d629a439f892912623574620885709a21b144558dd30b7a170cb7a8787148e0f3c19181a7022a071c0e4862a90af215c2e685c90a7a5f9404048eb8df2392a445c1411d0a5dda3bbc73f124e324c269892f166a432428c89311aba24a46208ba9049e14ec9fc80150eee2c0c0ce848d1a925bcc1578d650af619b433a80a10c5a5eec11b8a690f6e33ba404c0990282093c53589a1152e202444584d10d8a22ac4758d650b7a5bd2475ca6b2e36292468f92f70746287a455d19f0101222e42b85cd0b925f94a3d485782d64e0c4c386d2901327fc29d8d551aca29244048cee8dcb00fc04c814102e2093c557873f125e2cd422a86f92ede29da22ac0990282093c069803f0f5a3f2caa0842513422adc4978cb10dca004442b8e8511cd093e79e870b084a24ea0b8c099007e093c38580d3172e093c3858aaf007e115424e873f125e2cd437c878b0b5605c452d8e4b14b11dde732895082e31da439f89291752300c0b883290a32249c649897712661f4c57484011de65be43bb8ee104763c420b8c5190e7e249c649897715d224bc59a8931125227ac5358a6909a643249e5817115ae0cb471c4455807e1cfc4978b350e161be44c089ef1376298c5298a7914ee3c5c336849f1f2d093e0a080991156093c22a80d30dca2abc39f892f1962222c52d8e8514b1222e2d5878b007e02645578141084e1cfc49489330fa6249c6498ae9125e32c424e819d1f960ffc3b496f91e5a3f3c3bb8141084e06745d48c03188216ac78881dd047623ac4454f2d94d63a145344eb3847209fa22ac14108aa1ba437289cd2dd911561278519013222ac0a0842725563f142688fcb07fe3acc5288a590d421cfc494892712662ea464987d31fee3cb4340867f091a46e42f889e712f226cc0ce9329283a5c6421f8439147a07541e796e514260cd422a4f2d849e026445583ff0282109c7e592ab1f8a13447598a590d421cfc4948ba90a3212ac04c8141084e3f2c9b586c3036e00fc144824b0516168cbcb96e52f813ace3a1892715d23acc1948f349d671d0c4938ae909564dac11791d306ee0df451f831f020a3ed450a8455aba214f4bdc97890f0e5cdc1b5424f813222ac0a0842725563f14260819d1f960ffc01f898113de26ec5318a5306523d0c53c8ab10e8e24a44938ae91de60de4120823f020e093c66185f10ae23e5c59d866708aa11947968eb29f8b5554bdc85cc9f771ba4bbf89cd0dc93d0e01f8a5314c60ca43a1892715d23cd6779822f1f7d22ae04c87ac8eef1cfc4938c9309a624a45d48c0315d224c40b88fcf1f2e09043358777237105c6200840915a61fc403c88ab02e13c465d48c0313fe29ac52d96b7152e2ea4994886b0a323fdcbed832906f2041c3e084fd103a05a47a14eb388d229da6fbc7111cd113f63f287e10f7e13f408392389adb2fa46994d53a6522f9c5d485191fee4a4423787c70fca20046a983791642041c06d4d2f926235741384bb984460ea41b244d3893e134a5a5c2412795183e199860e920f4fd4128884f29a62d2a427c25129ed183e08a8fc48b8300e401a9381137d13f63f687b9020e13f2269c5f12371127601c80351ada26fa17fd6cb14b1053e3568df6828f11d454c4141813200fc0a0801d26e21c5c17d8c770f4a051c29a8dbf26661b5435a87491bf613ac37b85930b8e01a478841478132) (ReplayFast.packedGroup 6 0x1ad48098f650b86093c7dc83fb0a6a434ca878593090607fc2cf86570dae3ba42d186d10f464d9498e47a3a0a628fa368ca63001a29022d1ca7d1bce29ba1fdc07d068600fc00e870b2026026479e8fcb0b4612aa1a1c07d013200fc00e870b0f4a3cf41d981410da24aac7dc83430a6a171c2c983fb0e921a021a1c03f00fa050404c801d07661b441a147779626298a1fdc3fb1bf65a4a368cf3d049e109426b8f712f165c121a1c3b3007e01f404c801d0e161e9479e8fcb07fe05042d585a31f72109c25581b726d619fc35c87490e964c446ac8f9102b2005c0fb81f128fa1b3c58584d10dae3ba4b0486f7055e0d0a2f2ca7d14c6294c51683d7262a2f122e1c03f003a1ad4b2395d30b462d348cf97888b4700fc3d1801c837706ec534449b8d72352a209c40106e90ece01f807d003a026476841bb9e2628aa03ec07d0132168c0a083b3082645340dd92770382529a209c535007e022438884d717ee2b843d5816d0bca5e2c36641bb8376126c24683b30b462a94536875f013239a437c85c283770ecc0a0914d0936168c03e80990376104a2e1ca9f15322abc48e449b8936168e1d98a6d007e29ec03e8535028202643b485c326ee1c4426b8c0b17ee2b842d183ff21da05743bc8a4b091a12a436883d106465daca2d829f2cfa3aba2e1c3b300fa050404c803f229a170c12780d3172e2a6429a84251e621ea43bb812124ee123454f803f14f629b420989e91d5e183c2e686d31d4e22e444f8a4b02ba0a7c18f872d10d6222a2e1d14d14da00fc53d8a5d0b8649dc876811709b2288442e97e11495170e5368a5d0652170c069803f172e2974536848d0652170c54f803f14f62a64557862d10121be4336890116de3aba404ca6d14ba0ca42e18f311f9612b22e1d14d14da00fc53d85351e7a1c2c1ff81c1261e3f2c2e192770bae18e424694312ba2051c14f8a4b1d5e0f4444f8ba910d6151439683c48dcb23e46d743b38dca0ecc04c8df68dcb0ecc03e8535013250843d284d7236116a64728a34893b3a3c52941bb8a6a00fc08b927703765d8c2564413807e16a48e043b3876601f429a809902820554a538fcb093a026474b83b38132050403e853502aa0ecc2098fcb093b0704839441381320ecc069803f172e02640a0807d07663cc437c8aaf0a6a0554372812124ee12342c9803f0e7e24bc59a849d101232c4494886b0f521ddc4f485a90b9a1b4c307815d053e1cec18f888908261cacbdd888b87a20f2a444ceaf152d1b961d98099155e00fc03e85350282055437290ed17a6136407d811710ba1d047748927126224cc5748c310fa65f444448d212ac92226b29845490bb14d4ae84857ad6e5512404ca6910ba29aa372c3b3155e1b9439f47778d8a46ba372c03f00fa3cc437c8099155e12344978b35093a249c5748cb10f520504069853502aa47044f484ad037616a47d5801900362c0c3bc82630da63a9c4c982c5067a1b947578aaa8dcb0ea414a449d94f2316453b43b38132050403e853502aa067401f85ab1e7a1c2ca64824f07fe3f2c0e081b7261e49dc2c98b030bae17543be877916861234157943109063a9cae8977f254616a414f831f013e02e43a183b3125224bc498893304ca31044358cb11aba1f4c24e8fab0dca1d0c49987d32df224a46209667125e32c4735886b17520abc0a7900f07a243148f283c30e5a05a42a2881d23961f1a372d6f9029e403c8c083d1218a5c641e1830d02d2188440e85010fcd12765318a5314ee2904678814f222a21dc25e44138d2a36e21a2ca691bfe29ba0aac0112bd501f60a08099007e055403e8f3d0e161e941a284d71ee25e8436a89ed0d1212343da84d70daa0a7c1ff8a6d007e29ec2e185a30ef23abc525953f113e0c8c1e8815d2c410d1604c803f02aa01f438587a502821ed41278a5d1e7a45340de81b71f961c2c5368a87007e29ec7e284d10b86104c1a28a4a882757447da97b92f7e261c0cd80c701d6104a1a2ca5d06522a1c28c849d0689170e7dd8a98893b0f4462083491406273c0c343458652217c79a41879752310464d854482ab02640aa8df7013205040c38155294e55042129038830f061c01f8155013216ac4cf8cd9093a034c70a86e50b8616ac1a246e5868a29ba2e1ce150e8624a44978ba917ce2fe46aa84650cae196c36b86951a8d061e04c8141030e093c0aa94a71f9655042128df100222684bbb8d6d2569061e01f8155028216ac24e81868b7b1bfc5a54187933e385466c8187068b14643a18929124e24cc5d48be710d62ba464987d318062f342e084d312ee0ca42008ef32df24ca41bc8241047e2b4c0838c251b3a432a0c3c9b713d629bc52893b714d21d0c0ce868f0c5a24a4493942517ce324c23b84d3068a061c20487ed13064d0a24ec1550937026474b41878a3225f44db89eb14de294453487431252249c4998b2917522ba43e98d531aa905c60fb825a82ab05c40aa86e91ee5055604c814102e2168c38887ad2af200fc0c380d3155e055424e8a651506290c542862d0935127601f849d013205042d184f50ed21e2c2d585bd0132050427a87110f5a0ffc2d1873f12522ea449987d30b86300c4358c410b561b944f18a470e221eb41ff84f50eee1b5c7b947778a3224a45d48ff712661f4c497941f1a5e349a372c3232342)) (q (ReplayFast.packedGroup 6 0x3b9c77e8457090a01ac6ba80f29dfb14b42ca859103863c424bbc1131e5a166c2968977090211fc77e8ee721fa088410b806f01ce31a277ecc2f0ef23d9a23dc59b02261d5c1d28f5908f625dc7918efd1dce3c5e78994049dfb30bc11090fc92ef044c79692fd185e1de4ab4447b82263d642cd8ba50eae0e9423d44ef947a284c8cc8a5088f7166c7708f171e45044e79687af0b3614b435d874b0d7211ec8978113023227e44bb8f230a163dfc70b929d0c3a3764215828b0731044e0898c2f25fa3b9c076806f09de0472089c7af0b3614b47b985950b22044c08b8069130e3bf40d98e169dfb01a44c3861d0a0e3bf27b9c06d241234c4036920925fa1de42cd89e91dfb14b4752961518d111ee35c8f2d0f5e166c296847b25fa385c3bc8efd169e16547d28f4393d21b3277ec47b25fa30bc35c859b1dc23cb43a5877d2c4e087cb46852d00923e547bf87af0a26021c131973b052511ee35c8f2d0e961aec7918f171e860ccc23d8c2f0efa589a23dc59b0a5a3cb43d7874b0d723c8c08f81211ee616441998ee701e211ec7da962700dd11ee19984ef08f606cca80861d1a3e022c77e4f7388ae31bc020808b085a347a7a1c6b91e461aec78b811f1e8651cc904806b0bb203cc7734f438a5a166c35d913b1e621ae47918f1702423cb43a587af1f4a18740458f430aca17643bc8acb09093d0e08f804901e601ac03484850632006c1168293071e1cea79ad069232d3cc686085d123193c8e2cd852d1e453cb62cd852d212e1d54b9286bb0d720eac1d28ee11e2e3c8e9158b4e9e2f166c2968f111e2702240e18c6f28e53c46a0281230aca0064779c5d909093b86296856729c202d400c8b4f2c921652768d1951e7d34c62d085331a613b363c187850de230ba67fc5a102b6055c2b5819319fd3a5e96688ff8db623fa140c5a3153a58f44788a7f1dae282c4eb899d1d2e437c5aa86db0dba1cc4a7e82810a913a5e76b88f11416275c4ce8207041e3a5c322873129fa15247fb82809d2f3b5c50589d7133a5d3a747c7b1212d3a166ca8c9710c2267a732cf0b1529390e08c95469c7322746498f0a9bf708940374d699ad229826fcc1f116c137de10686a50db2497a248c491092a2b52133cb530e42375415b82672971379e3d094da9b73291c546851b1c3d36be1f390509b3b014c83a4d6d8d721d4a6a3c333074e03bc2d08e0f0eae0a1c14783931a8e056a6a9c6b91b9d351ebca96589a5f37e472a430193da0c02693c73908c534865448ca91525186630c803f0c3d336627885de99374e2453a4c75939a151a624c73f1549273628d851915011dce4a38ed72a25148e6248a8a86130c2420191de823703c4034852302361dcc1b5821d139a30bc48d8f7f0ca6377248dc531123527362b5856508fe246e299891a8ee7300c51285230236273453080f100d201ac1e78fb5033230145548a711ff63e7c77385170a6214cc1948a8b260a5aa448d8b210d6a087442f865917ce1b5c3b949cd81e20e84635957506ce194c0cc856a8237148c6018a2501e201ac2cd81d518ea2984be683a114760d9c4e680451f6a3f445548a710c4a2384474880f0fa604ec08d914698eb326c2918c70939b148c63a95b9139a430a63ac0f100d63b747da8c749937150465f859b1806289454a8fd10a42360263ac74d06cd148e6018a250a821ce4199948b14c211fcadc8f7f152a32fc290852298073b4c7c88bcd81e20eb42d0945502b52ed65458fd118a52e6e28d8a94960729fc3c38a9d0b4658f436d86dd160628ec5898a251697075485d8c750c552c0e13283ab168615342a280c70a360db454a821f16052d0e45e8ba91962237c25f8b3d90ee18aa589ca7f0b462cf45898a94967b3e4451d8a7f153a58f42d183ad00562cf4135c8e3117a29fc2a685450c56031c87c81c904d52cf67b88e6b1962239475786f9091a5efc36786cd0d125ee4b6284d92ba21dd2589ca3b2c7a2a7428d85451cc20f8445e8ba9154e2a2c7358cb111be239475790bb0c421be42468a250bce167c3ac85910d7e52f436781f70d112c4610688c700ca034406c92ae96170ebc9a44ae195564d2400e4aab874a0eac1d78ecc933f1a5c791499794fe2a2c65f92fd0eae309cb52498394c229c4527856d07a210044c1483194c228940ea8a711a46388c43245238ada3f446c04499848a20c441b8d0700f2148c2f884990ae9260eb008a2510c221fc69f46798dd22e5c4c1850d0cf21c644f4964293071b34367845d13d2562435b865d03e62514a6785392a1d25de2ce8ac4927707ec7c486cf09d61b52495c739223923e61f3831526ea10e2475c3e7081a4bec893894d10aa21843e9834726ce4c0a45cc3e7067e1a1cb5388ab807e299a0fcc1f90e72574c340870f0d8a462c009488b8a424d1a444ca6d0faa292a42ec79d0f3e071a404d4ab1342408429085e919ce125c34b91a88f5700fc36a81fb1f6e4ee4045808728e100f62c885950c26185405f803d1cf61c4c7c447a38e221c2c25646d19e061974112821d277613a403745c3a6f252d20d0c1a303420de22d1ca7f08ea2a72257c74117364f521fdc19515c50ece1128658868739ec3ba84ae849f3cf4211824e82831adc936409983fe3f0a03ec3d7147d00fe01f8099028201f400e83b31e7a1c2c1ff8fcb0686) (q (ReplayFast.packedGroup 6 0x27d2660cb010d16004c00880152462248c4d0801d2042146c66088d90d76239c23a8ce10a8a1b746b3c6db16852c0607c859f23fa359c4d08b0122c64552580c013002a00446f2803b1601379607c8013002200542cf91fd2462248c3a7874d03aa359c00e8cc1204223646a5862b215236f64708ed724f5359e00880132ced330607c859f23fa458c4d04bd19cf61dd45af90a901f2167c8fe8013002a0044918892317a20e641ff931897a303e42cf91fd002600540089231124639ec3ba8b5f2152035c1d2915503aa3304407934c81f3004c00a80112462248c0208e7b0eea31a42cb873925062f4407c89211ace2d7c8dd83ff2696234a5e8c013002a00440208e7b0b2e4a0c6348535204248c449185e70e7200ec3aa87af1be22f4431281c903aa05648fe4bd18eba238446f8ed717ce097c3438c9f018e0f3c1b390a881f3004c00a8011008239ec2cb928318d214d481092311246179c28b80f90f5e1d2c3ce8df10eba188476d88df2eee3d945f384db1b7a3cfa07cc013002a00440208e7b0b2e31a491889230bce145c07c909f075647f470f90a881f30dbc00980150022010473d85972462179c01d91551bca247c87f90a9076203e40a981c9110a2f4207cc0f9032e06543c24bd183922f4287fc013002200540208e7b0b2e179c6dd91fd03aa189447487d316ee3fca6f2c0130022005418a8c690ea21a2c0208e7b0b2e4a0c29a90212462248c2f388cb10f21d7487f90a91b7647f40ea862511c2237c4748ed717ce22cc3e9825f1e7e478430d8bfd244a33e40658de529c943fe18a88f9193e0ffc4a487a71cd643fa941c013002200540208e7b0b2e31a429a861ca50304149e494370ffd49de4aa8cba9b0317a46c04ce58a36339465d52738b4a1d42934c239064204149d48d9127e548c62cd852d18d148ae1ff91d28b6313242d84693802a004c008879712ba2f5c2f3865fa956234429a92a288f711ec81c801d303e4c3423d9039003a288c53e8aa914721ec45b88a9b1f2e468a23dd08914be11ec3498661147215b45118aa9081a274c4cc87b11fe6425c5b8887f0d16197c2fb80fc88f711ec1d58de888f711ec667c7b1213d11ee23d90888d27297c554840d00be42242cd852d199e1a4c39d9293125611fc7bf469395421a4c54d51b78ace13b47734ccf999e2aa2349ca390d26297c11c91b71ef2179c4319473166a5c8223dcaa914be29341908ccf08f542268448a889913041c59d86750ce61bfc644521d866651328f3cf9723922a4a8eed28f14de0ca452f51b18eba3f8662e8c9e96ff163c0e195de95f30c54106840d193a0c846d5895528ea08c4478885510460f8c1f28b7f069618bc57c48958a3636ec24d8cc90cc215b48d88a9d143a28cc3b085ed008a188447088df1d7e22cc85d84bd0b5e11c423384f709423f8444a51c181aa151a8d8c51b1b7611d48d88545144a2ea42f69006a367095c05a51b18a36332423a8545117a2ea465888df217603fc51d51af88ea3d4a089c333066a144ca678112a143166c1d68bcd01de42828d4c3ad0666376483f81b72cb1468e3528dfd2176229c75f87d3121e3fcc3c888e4a34329d454991bf28a125fe35c83331b9d10f620386a3077a4cdc8fa941d0fda1f841e986dd12fe10f27e3d4331f8d437686e90129b0f4fd425382510d6e574c42793a72bda0ce478793a51b0d464e276836b2b8a15842ef4b15874a3e02029c05303322c528c6c0530332197458ac4ed08b22c5403751298a6211fc2b480530cb913e64fb803f1415001e3ae8007014644a491284f9099145c63ae9170a2ff17cc2f4917194c200fc52b492b8a5a2cac7ca873b18d211fc368892a98df166c29a92fd0aca3c8c63794050c1a395a8b5ca1322c628a28b3ca5b14c21bec2f687610f253e9e71c8fa6a2c70c5434b804503aa18ac47088e3107a3afc7358d85097a19ac93351618eb61bec34b93d10be645463988e46a28b14b42d08bcd12da53e49d184ed0bc544be80984a70d6a434c0f882831e2943365308a710652433288ec0690bc5446e4458a1ca22325045cc8fac988f0f54623510fa2d6285a87ccaa90bda2a4a844d089144543b63b884310f2d438ebf7813ca113422452f50cd9f8a29845548a8b144a5c7c5384d399a72286a85fc53b2bf2095c5b040b5935a02d4a4f50af8a7614f4af6824b16c14226554953b27d541ce5118a3914be2a4c54481d511160114082921c9fff205409d40fd808a075440788611d7e04ec9da84bd2176460c07e84451ffd414e75f90baa0a332ec811c51b204540e65118a5f15522a4c0ea85ed205338ac65d500f8be625745b391b8a00343e401f8f249ff74e6c52f4f259e4a27345394fc59ff65b54b0f4fbb9f9e57041be4fb99f162a027cbc47515353e262068a569e4b27347924f7399e628627b3d6d51f9d3436a608d0d12a912ce259813c98df3c8c637808928093cb611c84950dfa19d2788c3e7265535d664e840d174b59044aa49778bda295a23dcaa91446297c5268a6f0a224662089c1c30b2103ce2cd8f2d0f5e044c7ac8ba508f625dc07985d90ba2166c296873b1aea58fc30e81c30b2a129c2428567017253826bac59b0a5a51cc5a784a7017e1214a70451190f62e6443f88611f5a1e2428840f392ee044c7ac859b0eae0e945d2852d25fa) (ReplayFast.packedGroup 6 0x1ea243ccc2f0aae51923eec17503b2066a3e1c4850acd1e661d083668eeb0c5435282788d27287c5518a8514f24a0452d465199e6287a2a1d349184e2792292ce0115090a2e310825998f23bb20aacb6108be1a12020c6512db100c67e18543217500563ac91a904660a2c7c840138bda3ec2008c65f2986004c00a8011008200c412c89a0807747843f14031802a004c008803b29864c2400a8011002603e48a6803122aa1a7401d94c30e8e249c5cc85250ec2234434994ab0a6a05542f385728d2700c48aa80f9229a1a7401d94c30e8e249c5cc85f30ae71bec3cd452581f2453401891550d3a00eca618747124e2e64349403b9cf600fc81080f9229a00c48aa869d002a004c0088745125200ec29094ab0a36248c02086610a2e1f0a01dc0150026004401d88e70c5a00fc8108525215215cc45a876511a5149600a8013002200ec473803122aa03e48a69233124e2ba4330852500624554008801500264a6cb5188d28a4b00c48aa80f9229a39ec009877506660e6c97583ff073e52948fe43b58dd2469201dc0f9229a00c48aa8013002a004401d89230d3a1cfc292892112661f4c01f90210a36198473d87751c9e11941da833307364bac1ff839f1fe647f21dac013002a004407c914d0062455434e873f12520ed448f8c41214a5aca292c0150022004c46980f9229a00c48aa869d0e7e5ad449343b581f2453401891550d3a004c00a80111bca1cfa01dc03b1be203e4ad3403b802a0044009803122aa03e48a6869d0e8e249c6498799007e408478585248063004c00a801100821dd41da9777298e268401d8b770cbe530c00a8013002215cc07c914d0e8624cc3e9892918824414435833f007e408413280310cc21f7429088d32d661d941e89179116a0d2405187b68fbb03e48a68013002a00448188923008239eca5580970f873dac5f08cc086871a6c6478e3480771dd40098015002201041da9777298e26841a1929b2152088c818892301f2453446588790076247c3cc946d1c1e47f434d8747125e249c4988b3515d2324c6ae899f29564f647b5403b8026005400880f9229a1da43a1803b0d1659a2292c0970e7500ee49987d3076a5ddc8548223002600540088b7700761dd414c829707520c1c8ef91fc868709941a143b58cbe530c01f9021076a37c407c914d0e8624a45f38f3f076a1b646f843b581f2453431c8013002a0044818892316ee197ca61803f20420994465803b10f200c43ba879917a21cfc494892f124e24cc61c8e6b15d2324c3e98c690f860cfc2b9909d0f0a1e1c36b959b213e0a4c1da85e9271220343ee91fd07464a6c8e9932126be041c6ea852509311f765bb8015002600449c843b58026005400890311246197ca6180f9229a010473d87752956025c9518be10fba0ed284fc2d10631427600a801300221f0c2b980f9229a0cfc5e8873f12661f4c4938c9315d224a4620863916ee00ec3ba83cf28a632841a4843908760d1c14b8293018e0c34103909d1a7e47f284ec1c9002a004c008857301f240c44918b7704ca232c01d8879006239ec1d1815325361af42ce91d319f6068433094ab020e12623e1c0f9229a004c008801517a21cfc49987d32062248c3cc803b1cf642a43e183cf213a47f41d480ef2cb2054284ecb771a7d1f0e8548c690f861e1a634c0f9229a004c00880150cbe530c5e8873f124e324c81889230f3200fc8108c2f213a42a410f83f31c1e0dacb4691fd0aba155c94d888b18d252aa84ec013002a00448188923185e03e48a6865f29862f4439f89330fa624a44358c4116ee00fc810909d213e1de4469876523c9427e84e80150026004481889230bb63c0284ec65f2986005400980110ae603e48a690311246176c0eb8c2f17a21cfc49987d3125231045bb803b1cf61dd41e7877d2e7e0d2469f80c723fa0e8c0a984270b3a18643d4503181f245346d9865f298600fc810851b01f245345bb8265002a004c008803b1cf640c449088d3068615cc1e8915316521d0c8fe80c712660e8c3e9947702a140c600980150022197ca61803f2042146c07c914d16ee232c43c8b290e8624a44938ba915d21514469876527ce0ca47e781ad014222d4b25844b134217ac56b4b7781f2453400a801300222ddc6f887431bcb24a45f392b4998342748fe4b7781f20ffc132914d1cf6005400987750022234c5bb839906860e6c1d1857307a21e64a934c7d8dde5ef2580c22321f9197e32f8c7d12aa30745804c7d8f165a3a32fc015002600442f385f30bda197a4f8c3cd13e20ad41514bb18a362ec25e8c0f9229a004c00a801100821dd434586950d0a2682580c0f90e86453246cc2390f2a36a44aa8733287d182e29087610bfa391a07cc0f92956182c4d0869711b2530c2f986fb131f4eac63e872b22a1236630589a101f252ac01f8e5f2041182e0098011002a182c46c86b92bd9182eb2594c301f252ac2f98013002a004458089230082182c07c94ab131e2f444528793123e1d843cc8c7111a12f460098011002a239c35190309603004c00880150082182c47386a301f252ac1f088d1007e530c46985f3131e1d8c818879281f3004c008801500821dd4918892301f2167c8fe8bd125363794580868b1982182c35c88e72476455423a949f21761ce444e936b02aa234c5cc94c30bce)))) (q (q (ReplayFast.packedGroup 6 0x41a48ef54338fa238ba9c8c335272150961d496d892234c5c488939aa70335947a693192c0933663c28cd90f053b966058e191dca00427f7ca431fde17cc01f8a4ea6f34de49c053d9891a4f62974c5e918a50b461d5822302820a7416892e8a84320f475f8e6b261d01060208f02a5d3088c9745413894e543a697c6b11a5d45ae8b58a5aa81b006caa75407942a458c515540388fa19729f8c5ed20dd4faeb518a8ea7b31be480953d3a422576462853d1844605045f8877b2db14f367208f94a793071430c4b018d762c029e3c6bb1a95417e3c0905f0f054ed619a93af866e020293bc86124ed4ea6075839f06cd464e8c98786a74f00fc2ef400b8dd24b145b5800b03321b42072c0e501011bd637a83b2a74b1234a6344a5a10a437478a84a52add4e6e35888e48ed7294c3b593029bf737ec1b25391866e4eec22c8080a7070eb4a4440f58d76012407a53818dd22dac3c0819900de0b4c8c682749a5f34bc472537d8d723d629bcc6ef0f022d0427683b4a0ab006c23093baa0a7414c4704b618a16070c008456f87465342247c01b16c104d64a58d5d009214bc60e8a250e862a9c75f886110aa29c41ee83231f3e0cfc50589d7133a2d741a480c903fe031c2b48465097e12d409a848f0926125c3148aa30ade48d44118a612c020794a8f4e1195522a5479f8cb39bbe4c5a48dca711966246c5388e110cae1964240847f03fe088410b806f0102039c2b285db001a2aa2708c91b14e20c8c31c86d720aa3c0c55483dd140a251c4a5894d10aa35743e993790ba638429bccaa91da64de47c0859b1fa218829bcca2514e20e9475c8a60923729c4297852d1236406454593791da6085c51290fd0cb2196c55486d70aa20f749be8b15128e29844308d22a6f329c4297833f1e322aa49bc9376a6fb1dbc55453798dae28ec29790190d622b6c59fcb3f12914dde32b8659242225149bacc510a121b3a78cc6e921fa195c908894518a2142478c537188fe02029b3d5d30d0a2d84ab79598a6cb484432e53538d1a4d3637e871e807721fc4a3924d0c3600ea9a5cd0708da1f8a9a3c32924fa3f3a997c6cf0a121b4a7bbc70d1eed4cae29b8535264f1b3c36a84eb09b54c8698c873aa637141436a500da01a327298cc5390a6e020298ac22f1b094c4e2ba857b0bd23e2a988c0ed033215927a3c5a1075a03bc0ab4b13895258fca394b038112022c216426b949e150458183ad0eb21a2c35c86b514763e442d1826b1cd62af436b8b129607293c2a08049144a38bc47088df11c623c476b883d1d7e39ac9888a9d0b4658f473f90bb1ea615148048a3b0dae342458181ff0d720eac7a35311949e1ad49878a3b02820eac11186f5053a586c18c530f862a1ac455e86d700613fd65518ff514fe4c2600e8bb49feb2a2c5518697075e16843ab9357153a3fd4551862d092e119425a889f113a30e4649831b101a2a527faca8b1c2e2a547e892da815f18b42378477004e365428d876112ca1bec49288232dde1e4c0f48953116648942d780af09ee3fd2133c68d29aa1b7413352f79dae3bb271dc8e111be3b5c5f3825f27e21a1a6c4c75d08120c3412086ff24ce243c48688611c763622969ca45149a4a6c28d875d11c2503446f52bfa0de4ac295ad1a115194ac61458a96a55f1bec5e14e5d89be111c3f088a9099213dc72e9316997332e46dccdb9143932e665c828b148932e623a8cb90516286a65cc0d703aa32e42a64f0d98722ea4aac4c3398661ea478692ab8c2a0042951ca7514e63c9498b8e0519cd4a6e7178a10a52f5afc521529381ce02026d8c3211b6143562fc90d4a5232a8c5308a3b2d4629c2947cc971dae3c9463a9596a50b29fc07f8a74a5070ccc1d092eb010e070412e944884df146c12f854528460354065826ea42f485c79f50918c6642426d0d4a3010e36824b0c961024a48ee0da819aa4635a745524305802209541af870f06092dfe2ca8b7f0b2147f632c8657044a120403741138e762cac08942d585aa08a287fc6b72899044e08990fea1f71ce487d51e58e1631a49b551a58d422a326d1c08b0e1a368a84ec4eb02be427237bc2d50ded455654e85ed1519454e754876ea2a31c343878010a29b533c3448edf119d43fe39c83352aed42a629e853b010142967eb87929dbf071476f4c9980225bf495840838a423262040c081010502160a7873e810702140418010a13b1b1433f4f718ad615a429685a697ef05ac2e5460997ee135c30485350b8a06343868f710596261cbf6507f8ec61d945459031807e2a02810ca6b14b6348c50f4ffd95122a0450c8a43145e1d7464f931324ad3dae54686a5146139ee54d86a5147138063508a769be32ef44fa4de594ca0ca452a4d87873e41fa660c22f1b512d9e0f8825a80cf4e4c5b38066993317f464c9392805f081c002802f068e060c7fe4c6993da1b5262ac84f1b0e09449fa8b4703820e5c25394e697a300fc5e886cf0d9a4ee4036815e97a300fc37586ed02be4ee436a4b77a8ae5d324d0c035006e4fcc4d9499f8f260bbc3cb49238d722e02490c6b117f232c46c28f690975018632c86570506156c2768060923f1ba43c0865709da3152473ca590d1a296a469c71b088123462128010834f0cfc1e88347034e5524b64417982f228c20d3c1a714ed232eabc87a70a1e) (ReplayFast.packedGroup 6 0x37de3d88df71c871ad45cb4df7ab8e22ee6fb8cc91176231e52b89770516296245dc8bb151a45546cc8cba9177231c45d90511489231e8288a309177083418a858307ca11d445d806519ca231c487802301a2270c4fb8e970e5137de6648a4f147629fc4ce89d71416168c54e8281062a08344878065118e1ca406c80d11d2d36f65548edb1539312e00793190e720e9c6258cb71f2136e637d94d8997319845138a4f21ae103446c4c4b8b3e14b429c83a71c852d263d794c88b070c8420694748ae72b741f38df7128d0fa698c8b490b064d22137c6bb2a0d003e146852d2632077429a800f142229145208a4f04de32e471794c711c2238ca108a26801f0a3429685352632145c6de83e91b72003c6258a1714ea52540ea862911ba2e6465d8a5324520e94a488d1f07fe15ca625ccb908ea286c0ea80d7189615221f4c5170a6a14b4146845907d136f653f8a95144a36f471743e987d24a6453f43e9a37e502c74185ed07d243e2741cddf1d05502ea4a8a7d1bbf18846ef8c9e801f578c6dc800f142e52546fe8a2c801f32e450d800f146132e62f68cb8a5bf502c64f5299944a473c62e8cea87d334ac50d426fa37e278c4d78975142229145208a4f149a17b467988e111be3b5c5f3826f07d21dc2920cceb0a8a50fc50e523fac6e2a82914c7391aa546aea848a249aaf39ac6ab509f8dc20fa496f458b9422289416fcb8114290a46b488a3e851b145c98c85390a6a14b48d5858b051a0a4477282de9f7b035c9208ce285bf14b42c585351f7a524428b93190a7246ac146829107fe3ba4a4b86970dae116484f8a1714ea290453191970eca4a6416f509fa922427c91f9229253318b4bdd8a1d07a2442a91fc765143634b45225229a9223ba484f882124522374696929aa453286c92c8a1ca13f33845344fbd8a6a14b428b93190a7246ac2c5828d05223b94296853529220ffc98c81dd0a2e3ef42cb42918f5e0a442cbc8e1128e1454227cea92d3d0a46a4887af0bba1e7c1ff81dd1dae3ef421283f902ea07640cd807d0522165cb4f894d0fa6113c2a3854501ae1194a1f979f143901f6522929b149a01f46ef86869f7b3b5cbe08c3313c626bc4ba8a11148a2904526910b07d209ba619c86110aa3b5c1908cfb13422c6c14883e71b960d242cb8c9f0142208c4a687b70fa60e0a2cbc75d143633ac53a4291944633ac53e428da95230cc2c5852d0a6a14e429b93190a2e12b414687a90f5a1ebc148859701f632bc754969f128e252c76b880f10c23574be0929b20ce5f42657ca2314be293453e97e114dd1dde3ae980a85231be43d780490e9a1d2438982911b425e240fb829d213e0c64369806d09b50a46abd9491195e406c14881ff169a1dda148c2910eba3ef280dca2722c628427dec3e7193e251c76b88551b965f027baca2d22c6285a146cc3326321ce42c0861500223dd43d387510eaa3ef414683b09eeb18543ce8e6c9d07288c5268e1f14f939b698c835f265530ce29c853718661854309858d2cb530ce39c87ad1866050c6d6c7110e260042657ca23149a29f473680d7195d30ce3d4858b0f5a1c4429b8739095a36b40908f750b2d162e7418c33247e3cf429c85370b1618543ce964c9d074c64a64879f23b63a0c80d51dbaa8212a46a2501ba9921e7c80d85350a5a1ebc1d88c271cda1ddea388ea92d3e251c4a58ed710aa357494d94c30eee3024a4f501b8e92160c33f429194362a3c53a8a4514ae0a445184679976e2102018c3152736243c41e8ebf00611166a6386e907721ad422c801d0cf24de43d787491f4a1b4429b83b52b1241c44a2932f09b601ac27497ce876b14dc1da805d199a3bfc8be4fa58dd227a41da92290d991b462c8859503863e948ed861c8cf311641dc800b0f5e1d2c3a48679011e4c6439d8d650b22165419b929888b30ee435a86e90b3614b4641873b0f5e116497e8ee11efe1b4222cc6b508fe3c8c05f8c21067207ec09186d30d9e021ca0a43b98dd2531c87e8459172e166c29687570e760d4c0fa83b921824dda22cc6e921fa195c22c9210995f07547178c7b11c2238c407901b195d524650f8a792922536ca6854f18d7642d4a72c3ab2439538606397cca9b731e471754d38d763d6402490b4a9a3287c6758a48a98f1aec0798b96a987299c5318a1524f628faa5ec333066e533c95242fb85f6462418b96da94132c5c3858d83038a18644658a090a163512249c493096952d6407813aa9570c8c412549f943a283c4d18a109d1b125c7468ce69f370e541c98f9b002e0972a4bc7831dfe417a93bc401268d1dae52992770ed552562f68a74a9232a3c28d8a78a91b28c428d8a2ca917285c28d8a1a9dfb16442ca8efd038650142b348738e6a1cc42908a311436295c4398a8ea91329542908a56a90b2a2c2908a94a90728bc6738a34a8f72a0c5328a43145e4014542547794ee298c5168a79200a2902a38d47114ad3cd67e28a651432290c52a8f35193935a65388d69144951c65468a31148a286c7a88a74a8cb291428d8a40a8bb101c53340c5818a0202277c4ef14c1516e3d381c50f4936e68aa8db914ed51565388323149d2e6e5cd8a7e9d6b3ad42d25453950a17f45474ac38d722b0aa26c3150d621ca2a1fc475142d464e53491a314552f2637490711792464aa1bc4070026)) (q (ReplayFast.packedGroup 6 0x5542073c889019e14bc3768b7705ba515c01f8f030d6a1cec63781f9067a05b407396650aca5484392861e85bf1ba4067852f0dda2ddc16e803f06623c0c36b82df1a6216741a68419154e54cca6744198e86250c4938a4f148658d451e434d94da39e451f42df807e1ba419886d705be562c0258a2b15a235aa16fc6ed019e515c29788890dd61ba49cc82df03f21cea16fc6ed019e2ddca2b852f11123c0c20c808102da039cb3285650b4e34ec97f95de85bb467ca8640cf8dd2197c16e80cf154a29b45258a7b241a2882067c03f0dd2033caa886d70dd200fc16e88890d6a033c16f83310b9a298c51f8a150eda035c4a38ed719d6153428b834c8b9b00fc067804a869b374c84342dfaaa20d3416f83dd809629421a6ca7114fe28943ea8a4e85bf012cae382df147e1ef406b89471dae21542a6906d1b61033e36b86e9007e222416e86ed0d6a31bc1988f031a1203e40b58bf70b4a45cc29a8ea70c1a0c7c68985cd0b8e2d3404094e70d8a064c0ff80bf019e071c11783ff069a29f452f8bdd23890d363b6894710aa0d343b6894710c20dda1a6ca51147a284c52983dd06992fde3d88b708fab035c3ea42dd85ba197c01f958b05ba222437486ed0d6a2fdc63795f101f20bf4b0d96db060a136478a4c6f89ae1c3463495d297ef00fc2dc95cd2aa255f419885f32b8e02f480342dd8cbe222401f86e906621bb436b8c6f05ba2aa45528a7d282a45cca9d8d09083203e46c7934f204d1c96781816b17ee171c3628d3b2025106626b8da285bb1ba401f82dd1daa2a9a16ec6e9007e0b7476a8a7a85bb1b5c374803f06621db44a58d5d128221a44a48e6b128e3b5c2d58f0302ee469c4e78a0314da188458785f90bee4b9438184190e4a0b74b6b52e595a63094203816922f1469e374803f1dab1ec459c4c6f807e293c5268a4b282a1ef47f791948cbf00fc37486d70cbe293c76a8a4c8cbf00fc374888906621bb43758c6f155229f4aa8939919aa4fd461492bb0a1a197cc0f8d8fa7ea123412883a318aa2a2480783ff0add33565378aa906624d3c52f8743124e2e6457487951f9e1be411794f698df00fc3748331260d2dceae98da091131ba436b8889026928165b98794911300fc19888890e7a00fc55483312bea561a444c03f11123b545384889807e250c5278a49135e25d44f18ab7187e24a449385f717ce2e648fa90d4826b00fc3748f03026a222400e96aa911300fc2978d310b42167455285e1954e2a7c8b08a86826b04d437486d7003a29ec5528a4b1442035c444416f8bc2347c0404135807e1ba43768f030dae515c5bb8c6f2a0204d42cd92e5234d04d601f813515422a8c0b795372b6230d209ac03f19aa57345388aa91516293c34b8a05026a251a66ac03f066222fc9e0950e917f1beca9d88be98df1bb45bb9457007e1ba4781808b2a1212b46378fa119aa2aa4a9d8aa1304a22fe54488bf2756363a66ac52f0dda2ddc781945719aa05b40408dd302ba00fc36b951714d62a8c5248a5b082e53aaa8bc52f0dda2ddc781945719aa05b40408dd302ba00fc37483310dae543c9e08a4f1f8a53aaa87ca7122c22992637c52f0b3654846378dd32c314f0637d950f12ae39ac9e0550f8a5e1e4c56f85e719aa469c0b6917f2a1b374c04055098dae5402a83cb770a5e2cac7ca8080aa032a945538a6d2c262a7aa6cc16d01010cc61988f9f14dd0b7e16f8a1096ef14bc26c847f16ed533e5528a4b154e29b452e841707ba30d248dc91b149d386e70d8742a97b0b2c8f254a9aa1a542a9c9c51b07ce0c8464f92df077e251c06c80d11dae208ca1186332241402e08c83a71f2239148d495468bfb17f48059392a49f139c7104f4799061afa698c0ed0ba615924d8c5310bb230bc378961505524cbc26d41b581de0eb42d08f91179a37cc7a381b51a62428409589b1066e1204945924f06d134c67a383ad0b4237cc0da8d3129f204aaa4fc0ef2b6551c608c8f22a37744ec8dd537383663a2477b51bb9d123bdc366514da6e6474a578c5b30b5e05ec2238af0a1bb0fd47c9501d8b42174486080ed28c1405e35a901d094b2dc424586b50b422b24252901726cd375e1f383211bad32ae3d78750877f0efc1a34b478036129c86e458f874e04642c7873919564c622c7c3a70b3e262c5628b470bc2163a5a3c59f158a12a44c581c523762d1c19c833b2299163ea67858f1e1d50860e295f099bf11d43558cdea82b167c9ab801d0b7218246848010a81703cc747529981de367a116c6b9074a08b2940c40d149d45fe8bf8a54a46b168458545b98a6a167c08b85b8859b1ae41d28dd3009208b691a8cd1059a08b27c4c33529793d262c9929d02a53a5e55e8a3a9bef298c50a8a51250229926a8c5e71bf9140e1d29348813b027428180891aa12aee1d58aba9ac3129c33f4363832a0b4c1b183f696730ebc6b648bb8c5238146b0476b921e39ac4308f491d2d0ed6625852d0a6a145c3d78df7076a29fc53a8a4114f2294c190876a876b14d43d785170a5a312c6fb88bb2af60ed459c87612b992ce6397872b152a2a3c5188a571f121bec59c43b58a6a1ebc28b852d189637dc1da8a45152a2a3c51895af14ad0ed63d783b50bda57321dac52d0a2e188446f88b30b5e13041da50518ec241ba74bc8bd11c6151c31580c726b1) (q (ReplayFast.packedGroup 6 0x2a8453e92e915250536374802b01ea010436b814d09620e9c3d5c4d5154229f432fca9325d22a2226ad57b09aa187e5408a2f167e3cfa26ad57b1f221354123ca31048e291226ac5e91e7e251c64b928f2712031c07d8156896303d40a686e90056010436b8ffd29220cdc1c2d01b25aa0f9c4a3894b129a3b5c6ae87d32cf633b498b8a1a829b0104625814c84a70754511414d9dca1ba401580f50bba0104781873b1ba60fe419d8081029a42143a5900b03e703dc3ee8087084a0484808414d8c9e115c3ab83850b2903d678180f5029a09b4296859b06720cec7bf847f1841053607a804100561ba436b82530b4212c439c85330a62154404084d5029a1d243a787d50f4a470c09295250a0e51f20a6c081008200ac37586e90dae196c7fe81ff03e6053226acffd0cbe0cda258c25301ea0104376873b1ba60cec040847f210a1d2426a87110d8a12c482444d58f561e9c26a94e284a703d478182530e76374c7bf833b26e1094e37480f5008200ac78186d70a66094c32785550ab21d5c1d38ffd066e197c1fc89610c3e10943ee461f8e721eb41cd947d0a0e3142129c0f51f223c0c12980ed074e33fa129c5310a6603d4020802b0dd21b5c30f85310a66020439c8ffd066e197c3ea812504a620241ff851710e522264a3883d1b0921ceb4c9153128e253464b87d32a8a339c2f48a311fe6286a404c7a70e9640423eac087084a1e9c3d6874b1f35197e37c96991d5255ec78f461f810255ec020802b0dd61ba436b865b1ffa07fc0f98337029a1be4b4c861f148a29245138fa71421187e8a989471292215473588ef2fa9053636a84db0a0e1eb41ff814c866f2a845498a391f4e288a0a6c14d11be23a45f387d31cc657ba0a6c5152536003498b8a6681eb00ac78186eb01ea09b4296859b1efe3c8c23f80bf184200f40fd815f0f461b5207ac0410dd21b5c07a8a89150a290c51792dd067903d63748f030056010407a8f910dae0cdc0a680fb0c3e251caed8e631c25187e64b8861271228c45478a672d46295a19bc6e900560104abd86d70392576c709969922a6251c4a4894d192e39ac3e996791e162af4518415b965a049a0a9d44d144d053607685a102a503e6673941881eb1b5c839969904c2454c439861e819f218464b966119ce4082020c0f90666033c01586ed1e0601041d590b5044603d47c093c70d76534c0a6814502960db4769865b031656243d586f90e261c4442e8808808303e419a833701020ccc39c802b1e061ba436b804101e211fc2b385a10b3641cc13088730cbd010607c83370666033c0158f030dd21b5c3ea83ad1f22056c020833304c20ccc7c880eb0bba22244a181c9140a2a847bc93391a4128169cb8f869287066ca91815091130ccc2f080eb079e06441ab95a122a6054432d894701f6119464b9513193501060ad83ad1e0603ac02081912a3a05443a4936082b70eb478180eb0b3e1fdc0ad819100811f56374802b01f20ccc18f86d70d9345ac2f285e10d921f545378aa114463de420095dc8fab0c547c38fc7128e299c5358a15107a218428d8699047236141bd81310a8d1b263648a2a8e4b100482546c9947228c4363c4012096283a2f2ca7d1d521792306cf7514f1098652a8a89150a2e9c532412ba2c628ba07cc12b01f24c14067860d2dce1d2c375802b0e76232c66d86e90dae098436387a70f4a1b540e2835e8c1b04ac07c873b0a2e4c140158f030dd21b5c363821d281a51ac29683cf2b4218344a391528d8f1cec28b931920e6197e754876d0c3f251c306c861192e598481084972625098639d802b0dd21b5c37c87130d8e098430693192af641cc754980a8c1b08740fe460b94fa29d4531904b142d178645b8ed715d2251c81e8f871ef11736abc94a086032cac7ce8080825703e4067873b260a00ac78186e90dae03ac1d693832dce5cb43ab87f7180655ec75a83cf018256840958f991d521db40e089490f5a39ac74f40f9819e1cec98286ed07425b9c819928325d60304040846101f2108c180938081f30ab407c87110da90cf634c8abc83f3166c29690970c9e3dfa067c6e9005646fc36b833d06663f140fc86bb019d07e63d893c703f21d4a29ec5ed151d10662f68a1a869b3f44a9a433d8dd200ac36b930503f25b9c98281f921850b7e5548a891542182c54941f9a37e0e847e280cfa572033c3b68c3d129a1f4c37d8a6b14b62f1451a416d8df6514a067caa11ef2369c91f402b8dda00fc06781f902da541c015416d8dda033c0fc95070d6a05b401f86e90f62405c93941f9819e00fc78186eb03f23af419982df1aca14f429d8081043a095cae2937f03fa0e7c36486c72ada3efc581839a85bf033c0fc8ebd0dd200fc19882df15522a94a9d8c3f15410b7e06781f91d7a0d320fcc4190a6a0b7c0fc803f019e1ba419886ed0dae5b7c7ca8081067a179c2e68743153e41bc55345cd86622b4220cc2df03f20d3601f86e906621b5c726803f0bc10b7e0fc803f019e1bb436b816d05be2a9c536953322310cf629d8d1285bf1b5c01f86e9066239320fcc03f019e1ba419886ed15522a94537934f14be07e45508df12a7605b629a816c83f32aa4c128a0482db039c26c8d13094e5b3cb6296da81cf3a9c7ca93ae819f00fc37486ed1112033c2978b7705ba039c16f8aa519aa) (ReplayFast.packedGroup 6 0x14b41fc8365189651bc5a643f98e7216341cb9319072a550429c85372f1207dc12b819506d20fe43b486eb265d16363d593190a5a046404785170b1a285451f8bc714c5163609085390232163429b87390f761eb438896028f774c64296851707fe108ca568e33143e284401f8a1b0eca0c8c4d38a170e8624a449984c3188222d43e98cef2f9233da3d5d3190a5a04640478c4b144229ec5258a6d01ae00fc54883d106460d2442c8bb724f51dce507905714291bae37480f7154a2a8434a86d70e7e24bc4988e6b1aba1c7c37c9825264a39a2327c5ef264507ce28d84711c9d05de04580870c323d3207bc6d70dd23c0c0bb802b008202240078f2501ee1bac0f9898915262a3c5408e63128e25244a58ed71cd635743278c5283e71d740f946eb94fa1d7453a40f781ee1b2653c8a7514e617a495140f79e4a03dc19b876d128e25244a58ed71cd635742a380230d92193eb7985f50bd217c454789c30c9d1b265408a8513e626fc2f785eb0c9f1a5ca11941d0e5117762f48a1a866f2a4c2f48a8881ef46543b681f2801f022402e86bb008200ac78186ed0dd23d6432780f7001d0c6619b8a2481ef3d643278c4b1d5201241d285dd07f201f4b4c873b063e0cec07b87dd010e0c6414e81ff077d193e5268a9314fa288c30fd27b1752237c28a400f80ba1aec7ac86d70dd200ac02080890e7a5244007873b063e187c52092d1142d187e96991250c3e3a8c50d461f9b26146c79f875d206e251c4a58e830c6a18cc76b8861186635742f785eb161e2684b7987ba8113017435d804100561bac044861f1eb2166c7708b1508fe3c8ca05826d25c200f230fc05d1da6010401586e90dae187c32785210bd24c5c47088df192e2f9c73196068c9f291454992d11435187e5448a4325a228622f0c5210bd203e42aacc9711c24c5a292ca95151e458454044d594ce28541c2c5211b01022602e86bb008200ac3768f030dd61ba436b85170a5a14cc2988ed30102085c32d84650aa215642aa8b1501122a8452f8a231512125c34b81052131022628b8089148a28f45218d811421022602483f92d321f748a98089010e251c4a68cdb0632218464b8d950fa60a5c117947d0df20e149f995c11f763ae4953438594b629548bf834d8d2e47a20fcca451702299a07ac7931f62561202ec6e91e06017402f816d005601043d8904303f203d4025950f2d9905b6374805d008255440a980410dae05b452490d7144e1ef46ab894882db054c374802b00ba46fc36b957b02da29e49a88a2c82db55ec0a9805f0dd200ac02e86d7237e1db44a389491dae39ac0b680d704be0d320b6d1bf0eda252c6ae816d066d0d368da8a8e866f1064310416da37e05b43d8904082db252c6ae89411732167caab8fd10f260bbc29282731ae1054e02f86e9005601748df80410dae2aa45518a4f152a054c53f816d0eda251c76b825f01ae28942cf834c82db2a545548a4f154646fc3b6894712963b5c6ae8bb50c4249ec62585e7131628920a9c6e900563c0c36b81530c9e05b47bf8c4b15161b5c374802b1c2105b62a0816c82a71504374802b0dae054c3ab816d9c2232fa0a9ca3b074e458c512414d9462567454740f5866e2a2202fc6e9005601748df80410dae55ec07a805f048e0a340a68adb129239ac74b414d8dd2017436b802b008255ec07a805f051a091c8df815280bf46fc02f92f3029a28f4514935114b505360a68cb9149105367c18eb107ce250407d8c351732179c3ca8b4f02d903d68df814d00be0e1407a8a4e870b017c8df8385147a23e45144385870a435c37d832111d628d21c2d1bf187905360a6828da69e2aa20a6c247237e05340a9c1532d41091e9408a3c82a71bec20695c9145105364eb899d14162a8c5278a3b14c22e6c53f869906422ebc205935d081240dc06886fd1a8503d647c8a3a80bb010401586eb0dd21b5c07a814d1dd2054c2f285e12bb6384c75496991cc60efc4a381ff10c2196c2328d552cc2196c5a6805d1d0d054e123814d0dd200ac07a80411e0605dc36b868b1dd2576c2f28e132d32398c4a3885519c6187c1c28153051a15b426a43858a321b2428d838514f91b261c28a9289ab1a2c26a861f94924b5478e8ab889ab04b41c2ce63128e25244a58ed710c23afc7358d5d23021f54b79871f0e520cf4310862b0dfa10cc5138a31145a17bc8bb428d851a524439d831f070a28e48b18a22870b5244306901b25aa3a8c4a48e6b1f65054e0a9874b09aa1eac9fb83852921135654484d51ff9054e345934502a62a245408a8514aa290c30f8a7282a73e440a98a31148a29d4547880914ad054e2f486c9004e258455089ff149228d40a9875d0ee6485a4b0c5e918a64a8a3b9c2091cb91b2636487729287544c53948738cf209e2404c32104720c543b5872882a73cfc4a3894910aa39ac3ea807b02a51f5655e8a288ee72a845248a790ee64b52364d2a303e6544c45b8ed71926251c96a92968cbf3f242c84247829a1ba401580f500821b5c123859f051a1cec18f86c88c3f28bc4c289f3137e1d749c944b18df23aaa0f9c65f154105360a686e9005603d42ee80411e06091c772859f0e9a39141fc81f2848f03d4020802b0dd21b5cabd82470c3e2a22123d57b0962091c3c590010bd23cfc4a38949192e39aca2694828963))))) (q (q (q (ReplayFast.packedGroup 6 0x28ac5288a3f14d628549348a650b364d12217c871075628fc2f08a6501e629bcb4c8cb7085e0ebc50a8a6b173e00fc53392d90d0d2e7e5288a711f8a2e7a702d43514e22bde01f838514cd21c60c086bb17ca29942f0c181085e29442b68871007e299c76985e090e329c46769435142910be0c086bb162a10bc074847f01ee195a217c1810112195c2a8873a859f3814785418194d629a42178871007e299c0c082cf1c261ebc6768a6f15ee2852709c691074a00fc533862d2e4a1d5450a859b14ca14842f48f0b1d36231446686f917ce1f4ca3487a714de35de1ff8d771d990b3e0c08871007e299c5348ced142a0b3c3d78a6f15ef4b64a3442cf830221c401f842f14d20b3c079859b15ee1d541d58a3e859f21c40c08a5119da29ac01f8a6714ca570429084970af6232459a82cf0df21e943d388cb279136c62f487cb9afa3c2a0c0ca2b10e200fc533842f14d61afc6d887af030229bc3e58db5836a501a6d8c751212e16845328fa7142936767668d9d2589361e2328ee09a1f0e946f4487194e210bc535933f0df629bc6c38a670a5e17444388d0f14ca166cb2284d91655343e53591ff14d121c62178a6b14a221c468780f31b1f2854a1a8a649b0f29ac53885ed20a102be2f6851b0d1a4abc4aa8ed7015e1512217c01d14ce29a42178a1514c6360623a851b1aaf536c2a24d4391be38ba217ca6314d229acc008a650b3e298c534847519da1afc3ac8bb5085e28fa698c5a10ead33b66878a67075e34c467687af258e455c7948a6514c60f845344d319a1e29bc65b8d31128e344a698cd0f14ce29bc53588f11dae325c6988a691e962bdc51f8e5908ca3c2c7768a6529f2298a698c6bb1eb23482689d69f1f0e332c11186d70d761962676ca711a1e299c5358ced12aa325c68994c71a433c2c5324d1394d629c46878a6719da25546ca86fb14d2344c07992f714c5344e1678a6a9a1f0ebc01f801d0b4237a4686c5a111d640742e88e17218259144c38363036643f489d4cff92da007267bc13507e3299c5358a2b0d321bec67683f112ad04d639e81350ba214bc9bd8b2a980f0c842068239163636a4431872b180d33b67eb85ed01e92bde535863914de3d2c65b8add128e23c472c8465129635744a48e6b192e1a3457b8a6314ce1c7c78586f91c5e2994895852d25fa13c67bf85e309e233ae27486cc99c728fc65b8a6f15b6251c60e8abf14da252c6ae8ebf07ce18e435c86a31e3e1be433f848d1f5648d466ace2f142932e61179302987b081c61e9250996f29bc198803f1d51313e39693e291571ad4a9792a890eb17dc2f588ab14e113ce35184750dba0c4c7a9890d0e510276b7a84f300d6134404e47efa76a0daa105c6a30dba082c86f43fb8a3639820ddca6914c6145c398851b0e76191453393b50dae1364253937b19fa349a0c0c03f14d21a34132831503020fec51f87ef14de3d2c75481bb1e42243c1e788f1183a305c91981ff1a6e29b23f7c3150d1a1ebc5368c4f24650fee1328a690d1a1fbc7a58a6f0f5e29b4919892f07e339ac7ed4181807e299c3c5836f14d218b44be89eb136e1bf437f83fb14da48cc49889331aba1f4c43a818107ca4be447f864f0fd9060637e86ff07f629a43168a3f136e27ac1b7878b14da48cc49987d310ea24c46ae892917ce1be418a803f14ce25f4a348cb712f61b6c36e83f10302343c99a4cb7866626dc4f5836f0f1648cc49987d310ea0f3c4988d5d03fe0d941cf8a15294a07546874875862a40d422081a310e90fee37c803f14ce29a43d78a6f28d23aa44a3857311e228fc60b83a103fe34dc1fd957480ef25f428d85470eba1dc40c185450eda138c4f582c10fc222a440b85af088e146c3ae85b30b5e001c0b380770991326e3098615276d3266a36821d02e51b8e371919d15f5322636e83e3041e4974573460588221812637c7031b692fa655f8be915b90a9615281ee98a717e49b74c3f83ee1b3a61ec72d0e621cd482e4c35906e0912323d0630c8e1914103934a98671a9418a8cf9266a1fb447f8abc98431a8452c4c038db244625eec7af0f4d2f1e12b8bb782e61cea259c4b30a8d08f6b77823c95e3008c57842678212322202cc05904cd14461b78510976b163c8054ba78f163cd25cac62d172922fe45f8aa8807b00fc01e4b7786de343242bc85714d52cfe399928c8f7755ec3dd40f98ada03e2596c01b19312b9634b8ae4965703a439d40858e7a0212570c36f1ecd197e9da98108a6f14dc32f4ad18e1652f2137c01b04dd2aee01f8ae0957314bc7984a058a6a42fa4eac535215d104e191841293630ce465b49618d1a5352475c52f1a6114ce29989b0919f0cd455d485986664ea22dec68d0b7914ee29d89d4831314bc0c448098666361a3eec70b0d9914cebf290a8867700fc81641738a620cea074c33902e502060748080823f047c04040df81be0202071c0e3010103860708080817302e404040bf817e020205dc0bb01010cee2998080816f02dc040417386760202060c0c10101027e04f8080803300640b94175803205d2093c019024d005e00b81728fab005c0ba4123802e048a092c01702491eee51a9401143d1eae1fc8d648b1b1acc51c4539884a233a1fcd3190e7216341cb81f7072a55041fc8f03265d0fe639c858d0a720e5c98c85372f12) (ReplayFast.packedGroup 6 0x23ac50a429b8aae285414d88eb9c0a299214dc55703020a6c5a48a151c5e23a43e988e11dae0dbc07e8a631f8a3fcc5158459075629a48738a3e8537155c50a836f01fa1d4c3d78a711f8a07546fb80491c5e238446e88e910c22e643e98cbb1fe610fc5338a2b060e3a9c14d831f1971155e07e8a630aae28fc3ac8ac914ca16e43d78a711d86238446e8b971dae2e645348b1f194516e607e8a6314de1ec401f8a670bd201da2abc8eb0aae29bc0c0859f0ea21ebc538937d01fa298cb8083b914d211d46728a670b7218249db95df0e1e0bf424686cf1f561b5c84a48eb81fa298c5328af714d20f8423a8a671aaa00fc5d488eb14e12bde07e8557172e29ba2abc769196e155c5348f4b0ae628ac534833f19c60602475c8df1d85155e3b48cb706420cfc07e8a632d321dc41df894703fe3b5c32d865908ca1b5c2ab859f2cd9155e3b48cb7067e5a643b889491cd64d5ca268a2a81fb155c07e8a2b030223ac35a8a15138b38bc21788e281fb060447586b50aae285407e94c714ca381452888b984a2213c1d2804916e503f653780fd147e22e44a58d5d138923ae07e8af711d606045378a691e96338a57bc8eb0aae28540798a651c0a29441d2804911d6060407e8d6d0f5e33dc528822d845a48a46e948eb81fa3f8c51588eb11d227162ab8cd491d7210c2ab94111429155e07e8181246a16842ab83a72086163c6138a3f14d25c045328a2b03020c5447587af14e217cc31088e111c620f4735903b1fb61ca411786f90dae481c34448eb94de32dc2b94557830248d451580fd147e2944774855714de32dc6eb9699077e327c53481ff12921ad432c8e6b2e0232f22abc1810aae29c4409c7af0b07532450445578b42060491a80fd138a155c35a90fd0dd24ddc90886570ba223ac927455794a210340c0923514560c5407e8a3f1dd225f44f589b714d23f8c2c183cf203a299c7eb8cbb0bda255c4ad8dab1cd61f4c11a8c3281fb06042ab80fd0ab348d40da44d5862a135441d883917f22f9c5cc88810f7a31bc60d93df24c63f7226ac0450d6a50446c281ff045e196473a86d70df2557207ec0fd0756155c5288a1503aa28ac18a9701008a38bc47088e9101e20f43e9813b1026361207eca150aae29440c084d50eaa35b42cd8a2b14ca2bdc07e44d5830228542ab8a5109aa28ac986859b14ca2bdc67b44d5830228542ab8a510d62156401f87af14de135418a8a652866166c6138f4a8ab3155c07eca7114a21ac40c0866112fa26dc7e294351fe6271407e887e8aaf155c5a585591ac933466e490ba969706041d08157009228542ab833306ce55d41698b4b0d7252cc9b18cd09697119451597011695367e4718e2e82af0e8491a85a101de3e440ab8bcd1be604540eb45578742367c2d0904301de15ac2ab85669b3f06046cf859b1b6b363c0b98d649b1f0e8419982571b1d367e0c083a1188a367c6b28557866605cc2ab83672aea1df410c94409b3f0e8419992fd0ac605cc5e38d8f87262d7c092c1c1024936267ca80809af70ee49b34cf794e2060435c92352816363a676cf7b1411304e16e93f909b258fc8c58618980f1be48524bb59a120e024e2c701138a5c047ed890b122a357438085f717324f54528818126b64fbc53281d50b1e28525cfca2b0e0217dc0c086a31fb637f44858a1517324f54528858f26b629924e2c5f70f16060435c92352816285453281d526b635ea490c6a3283a44dc39487030fda23fa301d3b50e7510be0228bf9124241b4a0843f18c06304a0c0c42f07e200745338a63030229ac9748a65138a33b4599c59f176927165318a670a362854717916311c228ac76b94c329c2151a2f0c1ff282110be52885e11dd20fc4531801d14ce29ac28d81810d2e4ba4532842f29861514676859f08ca28ac7c88239062a05b43b589c50e4d10be53583f1003a299c2178a710d2e178451f88bd17523b5c73588df128e38bc31088b9142a179c5378ced18ee21d637c8fda8bc30fc4531801d14ce29ac528851b030225f44f589b70bc229c45cf8ced075a28ac7c8823925d229942cf8dbb0f5e29bc65b8d8900ee21d42f78ad303222ea476b88df128e00ec31584310d0d06462a380c7032101de31088e111be3b5c5f388b300ed06461d6951d1b3e055c0e4819101f618ac599933c973f06045358049216a501a2f0c3f1003a299c535842f9fae4fc21f8cc070bc24fb467b842f1f2228ac53583f114e22e7c532914522c6285267bc5e106660604605cc990e75301e2178f910bc228ac0c08315180e14b42cd8c0b007e299c67b8a6f0f5e410c6e98ee108fe21c267bd6990d0e25343e989a90882326e0e48dd8981710bc515831514d61a7c2f0818114e21bec67b8fdb14de1ec448b969920861f4c4d44c078bc210bc0c08a6b14ca2e7c538950f19ee29ba5cfc497007e299c2aa880c90e3047c79145e1885e29ac6da8a6b085e28ac5288a3f0bc229c439bc6fb0d32301a2f0c42f1456294451f8a6b047200fc53385e10f5e29bc65b9699062a1a1c5d78947129a031c43087d327e626a42208f9101f616849ac45e1885e28ac5288a6b047206042f08a65062a00fc5338a3f190629bcb4c873707fe1e9c37c89108bc317842d081810f1610bc296815318163a9425685910b2a326c30a97550e26585a2f0c181085e)) (q (ReplayFast.packedGroup 6 0x54c25e865d114e07fc6324cd196b2166c5b884590f61228e633848d1476119451280450d62228c25d4c678a5a166c5128a3b28e616542f381c3280a159c23286b119a12d66296859b16b2319ca398595038650148db4c6796b228ec6628a9d144a01142468c6725fa17642e78aa9152a3b04a344c67891a289423284ed09763b9c45380c7102a319a5accb590f8714b42cd94730b2a070c3e14b5994763314512852d0b36011424684bd113a229c6588b59102a238c68d84a7090a159c063813901f64c942c9491b953a1ad448d4c5587420ccc6c78c548a131b3c369850909b536462a28465063115562aa8a92979b33cc50d4b4798ee2f743d78423038a1d4c00883870a161a0a448c6b10cfe1a04246822f11212c861d38d3091272a2ca428fd111750dd620083292bba0dd2448c4bd111f2dd46c245e1a336004a188c6b106221b8439441b1948a284451e888b1b222c82081c1030361162e1e8947489ef0eb42d08bcd253111e6c128aa088331ad45a343198d6a195a12fc31904be23846fb4319929635746fb425f84be28c4358859f1436011475f84bf08ca20f43b4859b256a46fc3b686d70bc2197212fc769237e166c2cf8319144a106450b862111c2237c76b8be704be1dc406383cf0f32162a18cc59b0b3e0c643b491bf0ada11e47188a3b0b3629fc76b883d24f6097c52780c706660e842f0836888f317b407f88e111be237476b8ebf17ce22cc5cc87710eda51a416086df09ee149ca46851b0f261ac423c86fb0e02223c449918289ef0f3c01385b30b5e05f422384f713de224227bd27b04be031c3cc89e3144e016c02286b1115e12f427b84c89c0b031c6e443198632285c51692850d62414a18cc51b0a8a22f45d48cb111be0c6407f9191147537de2cf8e2f063137ce693804a9baf57a416e84a712a1373e3d8849a9a4f3a9c9da8f8909b2129caf48d269b930f3c3cc429b89aa0a6a6d3c3a50f6235b2602cd17044a30142b3836708fe4ed268bc3691a2e0db22ffc7610e0217fc6f5479986661e6268bd1292769338e61783f30bb630bc5f8822519c60dac9da8cf788fe1972671cc2f044a176c5f885610cb92b9e36e8ae68f3b17ac3104615a73628a22c2c59f16e2309c2c98615114a1e7473a873b225e095405c858499bf0ffc79e4cd5845e4daa65ec04b00ed32e651e8a27142201140ea86b125362384474880f107a1f4c09d8d8506e63fca3e1d40528c61f0a0d2c6ff0349318683e9347116a208c4108241047e21f4436894710a233c41e28adb069205fc15186df245d315639d89ad21f602eca4e93849813002c9bc4bed944e28c45168c09141d2f465ee87a90df24f3a5d5c0770f165544c1486d9263a01dc5c08a27129a1f4cb4c8f06973f1ae46144b97a89234dc16489ec96e75d547a4441188223d6a336c3eb17d90bb633982ed0cd92d2e1cf928a95ef4f143b848eb8b360e9c1d08ee0914b184c95547059b4e3292259c0d70965180625380e88b73251c4a08c1d17321d0c3cb85ed152114e637e8ea12399029e05391d0859b318438292c883770c8420f41818e0a2e2207ec60108221e5a03bc1810376294429c858f00ee03f4914829b92fe0b3207ec0fd14c601dc5348475053629c40dd818114a214e42c79193142913561d28c5480ef060435a81bb14a2135453788eb053629c407e8a630bda01da29cc29b14e203f4531818114ca17cc31088e111ba3b5c64b8b991aaa46e423a848d14d2404c72186f9114a29ba14dc03f14ce0a6c0dd8a5101fa298c0c0853914de32dc03b8d170bd229a453286b50b1e285471788df11c62f9c2178d13145514e64098180853706ec52880fd14c6060414d8a71007e299c2dc8a691fd63bb445e8ed71962251c7d59469091a29bc568936b17ba31dc28385388b730a6c538818115ee29942dc901703021ad414d8a7115ee29942dc875101fa16922dcc7af0b712bde14d8a71037629440c086b5007e03f42c78a151c5e23844718ed7085e530ca728a2a85370a6c53481810d6a06ec5288af70bda23aa57bc29b14d203f453181810d6a135453781bb14a201dc475ca67140a155e01582dd0b86196226ac1810d6a03f45cb429b8c7206ec52880fd14c6060414d8a2b0d72373c0748ac3091a129c23a8fab14ca2eac6aa429b8e621a940dd8a5101fa298c0c084750a8a22f45d48cb111be42ec7618a150b1e29920ddc0fd14c60604330897d13d626dc14d86b50d7229a45158475062a06ec39887330a8a22dc45e88c117523b5c5748e6b0fa6237c9cd8cf90c4214047af84d50e1106ee0c0829b0d7228ac35a8a6901fa298c0dd8a71007e299c1f08cdf14ca3d2c5a48a6e8377060414d86b514d21ae4515897d13d626dc5cf81bb09ab103443f890f27361c0c61941bb83020a6c35c80fd14c61ad453484750d1623c476b86491aaa15147f181bb14c90d4e28393c885370a6c2ab8a6f196e23ac5a58af721860604538836f1f8a285407e8a6312fa27ac4db8b73281e3274a6086f91cea434c897835304463a9c515970114ce180426a4b7381fa298c0c085170e6a146c9ce8a67147e0eac5a380e6969703f4531945114d12bde14d8cb714de03f4531803f14ce146c57b8edb14d12bde07e8a63007e299c475829b14de060438590131cea434c03b81f10bce2f443d648eb8aae) (q (ReplayFast.packedGroup 6 0x31c626c918b165931965518a2514c226745058541197e319446e915e98cf4c5c54a4c65892e04145748c9327e6340c91b97111b6e3f02597c76918ca2cbc25285a4965f298453f833f0d763d645974c658ed21ec4ab84b878c5a2a0a56ac9cf132a2b525add44704b52cc60ff88ee958f58fca10455188fe15445954865853e21924b6c5f313e515be01f89c28893112487044ff8e7e24a45d48b0f1c9e53f4961411b807e018454e809d0236298427f852f0ba22aa436c856f12da168491a8a4f15462b1c4788e5908ca159c0638b5a958f00fc0308a9d09fe15bc4b68a4f0ba22aa436c8ac68adf00fc03084ff0ba2173c08d856f144a2aa42a08a61013a2b8465f8a8b0f8637a490483ab1dc12b86a988a708adf00fc5128061153a13fc2e88aa90db2027435c87b103aa352c9678a4e89ff13fc01f809d003a2aec538811b1f8a289453f809d1ec634b424d87b104d6169227fc03f013a007435c8a7100c229fc08d8a61153a505454585a31aaa22dc45e8ae919623abc2468685045e2b8208dc03f013a018454e84ff0d161ae400e85d115521b642b780e90662136408d456f807e027427f86b918e2007229dcf9d010113fe27f803f013a018400e8abb257609449148b2b0d0a33f4253853b2bc215bc2d244ff807e02741d285d1218501860308b31170e007427f9456970f00fc1fd44ff844213fa598c03f013a0fea030c03f07f600fc04e86bb2abe1ec45fb9417005601821edc3db05cd0fee1fd8aa9154e27863569684932f2ff453844ff80564aa2223c6d925a90fee3d98aa7088e13fc31c899714fe168c1fd93b31529265e3d98d9d088d156e64c8ce321d113fe0058a9c865f18c41978820888f2a9c52787b328aa111c53f87431262357427f91c70c4113fe3d98a4f154e51542238a7f14e21d0c4948c4119062a747668eff07a20d2406389330fa64af44988d5d125e32c47358c391416275c02984ff25ea38bc6d98a250b3a3f4227fc6a108ca156c25a87810dae3964937871f061a13fc38440538aca159c0298484888f29c41e88aa70a821d0c4948c4119de0d240ff80d1088e2a7438cc6e916d641c43c0918d1999111e5388aa70e8624a462090c519de30e4505899d13ae1a84644820712de2ea4ba78f5285070c7c59842278f8e1f9440e87bf088e48b2112c01b0a1106ce95485c30a5e2cac112852f007e1cec0fa80b92182159c3d881b30ea108962cd82271dba4aa490884d70b8612ac2d0807709a214bc01f8283132e43345c08cb9044a087438c4997842e088438cc06f29b25992141d2a92422135c2e1803f1f4218644c986cf0e321ad4a0b86852ba20a0c1d842278b42012403b92a92422134426b85c30a5e150401f87b10e9a1d242e8952d2f8e1cec71087870bce3e8418f80e903ea278403486cf044e1be46d0822f170e260c4cb4b879f8a1e6c3b1895b1b521f4c27744c58c5e059481f9063098a2b4a51dd111199524d68aa85ed21f2492c5474865a6ea1b4a42dd0a90e75054e0a9946890632a2c7e894851ad1054e49a89468237173cc0586f91391027642d8a2514762e1c6338a4f10b628940a98a8b1476046c54e8dfd1fa202745cb8c551061027651d8a9d1bfa179c35891c70ba231942e286d72276027208dcc67149e216c51281530dd2334408d8c9923fa4b5c35a88651aca4a42668ce43172d3316721801c98cf0cfcae64c659d2a3a5a602d2d71081216e42d8c05036a32f2602ca7f02a6216c5308a8b172e12947218a9d0b4601dc5eccd55116e22f45d48ae91962237c9f38bd91d5d12965cb900114fe2aa43d88f9f094a36f25cbcb9714fd2396551801d1cc9216e4728a7f02a6216c5cbd3091545216e47283a7147630145548e4311ca28ec0a98a8b074e301455486b114fe2a742d183e11aaa2a5445e88c11cd632c442d80771d2e4e6c75789a30dae1be42468a4f0d9e35148c497bf066627945cb89ad2bc20382602c6b114fe1da43d89417153a168c36c8f532cc52c46841936691cb3e4427b8cbc8da303bc60242eb8b1e51c46ec898b1efe4a720a9cf9102a60bac53f90a12b990ed609f8f2285d7054c2a08b3305d60ed4554807717fa251c43092910d6a10643ac8b4d29be293a1daca3b198a2a742a082eb1552054c1da8aa3003a18b454a8b9b237e3e347768a4f1dae0eb44a38771079e5e6a1dac54105d62aa41da8b9b237e36f21dacd2700ee293c7048281128d0bae0a98a3b0a822ccc530859f1f220bac60483b90d6a2a8c00e823917360ed40c88e3f25210ed61dc86b50dd23e941da86d085d715042d182eb0a8a2e6c00e8d272b990bae0a98a9d09e615042d18a3b0d62167c505899d13ae22f45d48e6b1962237c4728e971d5e188436d848d0bce14e42c88aa30a2e2c44135420b9c52428a0e7cd270039054e0a98a3b144a075453f8045141626744eb86b1170e116454e85a31bfa42ec44f88a71d7e30e45d4881510861f4c487820b039e424c09e96c31b0a50447f988e501420bac101850121952e1e18a86b11552458ca198aa30db22a745acc6b51389054e51d8a25008a166c29681530b2a51cc07d85e703aa2e1c849415382a62d6422b852d16552d660a9852d16b2129c5954b598b36054c77088a38a5a35920a9ca25147629845ac8c67091a33445518239114628ec551869f008a) (ReplayFast.packedGroup 6 0x238448787270df21bec50586270bce188c3d6445fa44e361cb8943738fb227ba18dc3e70fe509fe0388073009e01d40268051013a2fec04a80911d6509ee0ff827a82373574b7940bd88fe156a04ec09d017a280c08d89fb012a1abc1b98d6b03fe24bc32c8e6b1e35046e05e831b140502f608d8a07012a01d4039807100a2013402786b1017a4bc436c8729121a2f9cbc789ea817b09fc04e82651f2202f44f784f7138a276a05ec09d0236281c13f89c52de6276c46f8759159227cc3d880bd0f1610de3ae84f884ff278c08d8a07012a024c1f384410d6209fa1b9c6af1ad62e0c877411b823627ec04e8373070343f437a86e90cae48442739589185e5bd21b9c265013a046c4fd8281123e3c6401f87b285030a04374865721fa519c9e942818dd243f478c89450d9e2bd43878d7b03e22d9c85482dc82370c6c50186a5012a024c14089eb04fe10fc3f98407079e046c27c427f813a0254048887f110220f4735827e823727ac04a809306e61b5c394890f122e20f43e990ef087e07fc200811a86e727ac04987830f5e00a42f684070c4e475cb7c42818d4a18e4132828086371a9404e809501222afc4978e6b17f209fe8fb8bcf04fd046e69b89e6813b013c028807100e601d4026809d25e21a2c132811b0503278c5c6883b1882268c4f5411b8502280c027805100e201cc03a804d013a4bc434580950122046c117827f10822fe441e8b6f1aba2204487922708ea27bc18d921b140d0c6e04a80931b3a1ebc21f91f71fd21e44014411b8d16024408d8841107a2dbc48784bd091a1a2437c91f682370a04501804f00a201c40398075009a0274978868b04ca0254048827f21de07fc18d89e706e60e040ff811b06d50e063458739276a0e0444f8cb11d7e238c4878437140e117c3d787491fd200a410b896c88bf1e0c6ce86d7235e27ba21bc09524350e064f58091244e12f4321848d0d124dac01486f91e110dce34581ff0636279c04883cf06e61ce49da835913d60e0491384bd08ca11d4246895113de1a2423185690ace1b14365874920ea2d421c0c3cf114e1f4c04a8093080210da1b9c68b03fe0c6c4f380950122024c08d8369075a1d3c3a589db0702229c40a87d302760dcc21b4381812a024491384bd08ca11d424689ef0d124dac2b38d9d0df214bc50391bf1e4d046e0ff831b012a024404980c70236489c25e84750c8612344f78689036a1be44ed8723171e04f208dc0c70122024c44f88a71752205409e89db01de27bc23a811a863702540488093066634dca2483a116be0f3c1ff81c1297e123425e88a70fa610da140c09d0e7a0994361426ba2f61a2210bc4a70d121644a5d8594823738342a4409d8d6a1a2c501809501221d144978e6b17f232c487784bf03fe1194b0640618e764c6422f84ab0a0a0b2c6d14029813a00a41408061246a1ae4281930d12361d44512940b14c218e43d881d51126385c89d8ab880c30a04014809d154609ac545811b153a1aec04486590cae085c110846508fe120434b817300de399c9498cb10aca238c0308c66823709ac55182810052027413286390c5a1a3418d83810236385c89d964487032a2c24b89d714162a54a428fd1094a3c2c74c81cd03aa232437f86fd22dd0c6e1358a8b15521b647088aa90db22a8c346862d04d62a2c1408029023614bc2b184650c8a23d45b78e6684d72a8c1408029013a502c29680f30d161aec5548a9d0db218b4135811b0ac64dcc18d86f923d909ae04e828128161aec54e80f315521b6401491bf0f9e237c717826a850300a404e826514fe2aec54a828117360e045519357153a1a342d18eed19c213cc6b34381813a0a041d7802926910a06512828100520274555875685030e0404e86bb050238c21c0ca7f00520274527930d133600742d18b9b1aad09ae6678a24805309ac2d08a2503aa150465f859b013a00a43a683a514c2224c76e8ae1155100a6014809d1a1209ac2d087cb0d7201242a08cbf0702260a3e5c09d00521ae413585a10092166c1d5912302e634241c0873b10624ed408d8c70826b1aec90e4029954609ac2d08541197e02740148a4f18ca0e9434b8a71026a2aa43d88f2f2ae22a7209ac26b0b4228940148a4f18ca166c2a08cbf15460754252811b14e214bc09a8a9d0f960c2e2f3830a8f9718b41e8869703aa125c4ce8a0b0c52238447488f110aa3afc64b8d9524021f4c4b08cf5019244548a086fd257a08f2014c26b0b4228940ea8aa30a8232fc2cd8029094b2a547e887ca805309ac2528d9d0e922a8c34b85a10092150465f852f1f2a4fb45519467153a18b408d8a71013a0eac5128a61114200a469181ff018e217c9738c391e6d129613585a1144a07545518541197e2aa46d88a9527da2b84530426b93aa340c47088df1dae2f9c25285a504d6265c554426b813a531c2d18a7f04d6151400e8b9a894b275468188e1192e3b5c04e8a4f075629fc2cf8b97151633f447284a52a262ce49e885a293ab346c2cf8b2f11c2251c4ea8aa90662327a4eaca8b14fe02747fa86b9262e2a5408d89d514e233446098a9d0b462f645304b2f813a0a045978cd11551346e53f809d0b4a457c47088df05022f9ca6391ce972f0ccc04e859f1aa62e5a681ca4f22be167c5458c6719fb027408d801d0d72275495d873b276a)))) (q (q (ReplayFast.packedGroup 6 0x1fdc4d380370066460444f88a71752210c93d8545135e11945d6865b281226aa099c2fb086e04cc4df855508c60bec3459097137600dc01980350ea2167c34f89a7135655c49e389b3135e0c84ab342fb826626fc2aa84630cc200dc01c82fb0c5a271c007857f0cea1be42e086fb13ad17063d387a52666229217dc03700665bbc48188430afe271c2e082fb0b825bbc2bf89c71206219c4808b6f0aaa188c1d289a08c4704cc4df855508c600cc01c86228b835bbc2bf89c712022dbc09989bf0aaa118c0198039135e17041d5862397c6441c4dd45c1adde240c4d58843006e00cc6c2457f9206210c2aa8463006e00cc2e089af278e15fa2e0c90310ce240461885c1137626842aa8463026626fc019803521ee487c4d345c1908615542318133137e00dc01990970d7615fe6c289aa8aab273c34d84f88a930e8c4d8446388c6273c34a8463139e13e63a0892f19624602231c4f913ae118c4e380370df6259459a89571caa26da27cc463138e00dc01c803f0f5e270c4e9868d113651a2252c50b1bce12b2231c0370066118c4d584f9135e12944eb803f0f5e270c4e9875d0d32222464f44a588c626ac01b80330072129227cc463135613e48b189a689f3118c4d58699026626fc01a80391f2246a44d9923d113a4602252c6fb0d3219d448188431b09118e09989bf0cc21aec23189af29ca534a231c133137e118c4eb84a51376531c4e986bb1eb234ac4d344a5a98e274c3ad80350b362c5476589b288c704cc4df86bb1eb2269ca6389d30cc200cc01a803f13861d740ea845f135e327ca5a894688bf534c1d587aa826700d401c8133138614842f48d9b0afd10de34889c686e7424c4d34133807e275c2f983731192325c59a8955006e00e437d81330ced0dce01f89d70be600d401c857c863715b42e042fba3f226aa05ac3a10e72315405a92ea859f2c0c216830305f509ae75487651525046e3458657155d02760af89c880eb01d452f40958daa427436740718d721c2c340824b1a1201c2049ca89066e15542ba40918cb6115c5a640759db62962039c5e719bd01c638586810cfe00fc7db909d02be1b3c028c06d13d9013e45291d880430134010803315f5013604e804d140e13e43ad809313e6188c20389ea809b046c5018095013a27dc0268d0d13b5013604989f3013a117c27c807100e6013c03a804d00a202445fd94351fd2279c471869704d5027604989f300e201cc0278075009a01440488bfb059e129204ac11b1406024400e89f713de01c4039804f00ea01340288bfb01264ba44f940938122046c501809d13be024c1d583af13c6276c04a8a0701e6007423189f6812b02744ef811b1406024c1d589e307ce0c6c43e8be70ee24bec21b40938236280c04e89df012a01d4039807100a20134027809317ca03cc2cd868b0d76281c6f492f10f161b6427c87291e3a3cfa049c0910236280c04e89df13de00744fb80932de627ec46f94c717ce281c5fe89ea812711d40388073009e01d4026805101222fec348809d16863bb2048c5490f1602744ef811b14061ae4048809313c61ec46a540938a92024450393872de502462a4809d13be046c501809500ea01cc038805101260134027809106e627bc4f584070ec6188c4f994c725e211d4351922725da10fa311c09308be38ac4ae43738a921e2c04e89df0236280c35c92352816276c4f98049286a2ed44f340918a9202744ef811b14060254048809307560ebc1d289e313b6279c2068321087e21fc407886127f627cc07983728a9302744ef811b14061ae40498a0b09f2152450387af1672352c3a989db13c60e9423189e7212e27cc22f85211175152627c811b1406282c3ae803f013a277c049862b11be2f9c68944b399c615a4240847f1f6a1fba252c5e91fd1046e08d874288bf17a42f984f884d739ac65891f70df202744ef80910df627fc128826a84ff3944074413f9c1e08540b9409d827e280c0388073009e01d40268051013a2fec34e87410237046c498413f80e201cc0278075009a014404e8bfb04ca1a6409f89ef003a27dc97491632de627cc4ed88e1166620f413f89e6827f01c4039804f00ea0134028809d17f604fc27c86fb1a5e27aa09fc07100e6013c03a804d00a202745fd8265027e0bac8b189da85d73e4427b413f93c604fc22f427b8a5a1684175413f80e201cc0278075009a014404e8bfb0d3204fc4f98e392e2504fe2d0807100e6013c03a804d00a202745fd827b140e1a64048852d094a489c25e8465091a25ac2ca8dc3027e279c3aa87370f5e282a252c093114e32c442188e304fe18a44f385e713f1117e0388073009e01d40268051013a2fec34c80910126276c7d389f30b363b8422f8f23114e03ec7ff44638122024c4f7851b096509ee13d89f300e201cc0278075009a014404e8bfb012645846d884f884f7118c75f807100e6013c03a804d00a202745fd8699012209ec505875b0df647dc4858915173235743c980ff097a179c4fb848d28e6007213dc07100e6013c03a804d00a202745fd8699012a5bcc4718e6b0e4e1e2c27c84631d7e20f40388073009e01d40268051013a2fec34c809501225bcc46f88e317ce39aca34872913f61b5c91384bd08ca19ac13d865c88c701c4039804f00ea0134028809d17f61a6404a809310fe) (q (ReplayFast.packedGroup 6 0x66a4d3ccf3143926860e687e2933b075457e8746932f51ac07884b293071bfc71b496f86e620824b6ca872b2617a401f8a908187074c0e680c309f125a6362867492bf408454249519c5e2862490c70f1039246e58d84b6922b0f944af4903a09e1aec60448ff9e8a29e247ecb87150923d634884f8901711d45aa8645057e202a46cc62309f117f637d85fd150228bc3b088d88bfb17f437d8239092e380a2feca310bfa28b2332c66524fe192227fc9550e6623f2026c04d15a900ce019804d09fd089e019804d044d1316019804d098914e602680330a7123960268c60834b00cc02681a4919b00cc02689208c8f01340198646919301340198c328dc7013401986e2917700cc0268af080b3013402c48a7809a311a44ec04d11fd226e019804d1e19224e0268033269500be026802e8077013401d48898066013486a4867809a00cc8904491806601342484709809a00cc384443d809a00cc21e4267809a00cc13348438066013496144998066013424c4831809a00cc57c4815809a3a12405c04d297113f6019804d09f91fce0198ed8830f013401981868fe3013458247ef806634923f6c04d1a291fa6019804d226d1f9e0199046847b013411e47e5809a00cc7d146e7809a1b9a3f1c033009a50723f0c04d00665f7a3ecc033009a4e521e4c04d00660f2220ac04d006610523eac033009a40fa3e7c0332599106e0268033083502ce019804d01651f2e01989b88f9300cc02689688f8f00cc026896e8f8b00cc59f47c1809a00cc93047bf809a42323dcc04d19851ede01991008e9f00cc0268ff88e8b00cc02690ca8e6f00cc02690ea8e4700cc3e2400980660022387c0330f811bd60198d068d9700cc0268b268d8b00cc3df469180661ee233bc033009a2b4a33ac033009a1fc2311c04d00661fb22bfc033009a1f222bec033009a1f9a03cc033009a01e22bbc04d0f8d15be02687e880b7013402d4557809a1f922aac04d0fc513e602687e0846f013411b44b780661eda231c04d167510de0268ad6883350d4508437d9b2a325cb888e4b14390dd624b8c94837b06f43ea4125872e04941c94373ac9e29b2144d3b506661a246b08d5905120a1c1b6431b8daa141c993426b84d632da13ed3b506c905f6026803310d60ca456f89f5082e413420e841f0a0243ac03c80a9109a27c20a5c235048228d209cc5e914e904ce00d93ba81cf0f141e6817d22c9024e3ad91708073146c59440378d5a1c7a01accb517ad00ce01989cf0d5a13e2019c0e7137e04e44eb80930266272c01a80390066269c91a89ab0d6217cc85b9180806704e44eb80e7137e17cc07389bf006a00e42be88c9196200cc4d791810d46118c4e340338072039c4df80371e9e26cc01c80e7137e04e44eb80350afa325c4aa88c9196204cc4e58033230212dc35186b108ca271c4d58319109e00ac60341398126039c4df8033006a00e401f89c30a4217a42bb88c9119a32c440a91810d461ac44e389ab1da60dca049c9bb0126271c23a80e7137e146401a80391aaa22dc64985770ffe17a40a540938266272c09c89a701ce405c4df89bb006600e413e84b708ca0c6404986e90f61024e09989cb0072039c4df89bb006604e44d3901704fa12dc23283190dae146401f87af1386024c2f492ca829715bc4eb4091875a309c35a8ac905a22eb4936822327a2052cac4943d012247943d84139825a012407389bf1376146409989cb0636271c35a8139135e0b444d5842f119245b209cc519006600d406b81391016324c8b6431b81ce26fc4dd8033007211d435184bb04fb2274649831a81cf0dd409989cb04fa039c4e38037006600d42c7859f1b7626cc4d7832108320df44d544198d722fd21bec6ab041a34d213ec0e7138e04cc4e58037006600d413e89c31d4e0c7c35183750b1e4df44d989ab1b0a30dc1bd437581ce271c3518033006a269c0ea91811ffe229a13ec27d0f5e275c07389c70266272c01b80330d460dd44d3858f26fa26cc4d58cbb168a36121bac27d0f5e275c2f680e7138e37f414589ab01e626ea13ec27d13560bec4e189d30eba04cc4e586b901ce271ca2889bb00e23a3a17dc03f0f6109f607389c70d4a274c36c803700661ec401f89c311123cfa073c0e70266272c2c789a709aa26ac35a8033006a424c217881081cf04cc4e586b5006e00cc17d89d3298e26ac20c80e7212e2d3435881ff23022dd413e40e785f6274c07389c3136600d43d789d70ec20df42f68d75135d0bee07389c313660bec4d789a110be2f9c44c42fb85f600dc01a83ad0756269c4d58375136d0df617d83ab13560c541d689a7006e00d4206837d10c221fc8ef40e7936604cc4e586b5006e00d401f89d70772274c3ad843701ce2dda21bc13313961ad41dc89d3135e268442f837fa26a01da073c6b50df2358429a80e685f700dc01a82fb138600fc4eb89b7086e26bc2aa89b306fe218c65884632301155609989cb0d6a0bec4e185350aad10de09989cb0d6a2f9417d89c3136e14d43fb89a71376035c19184370aae26ca21bc037006600d49a042fb8266272c35a87f7134e2f944dd8033006a0bec21b88bd118232c440a8463243e26ba231c133139600cc01c86b11356541425b44378a3604cc4e5927b0a8a26bc2328bad0d6226aa17dc13313961ad45f289bb0a36) (ReplayFast.packedGroup 6 0x8e4372873103210dfe1a980290062291402f8a310d6229d43ac8a8105e6195c23295891aaa1f7445e966f151d0bce02086ed213a1c2c6348e7480bf09bc14c80490122010455a4031846e0d4c01487af04d608dc1a980290f5e2a4c0188a5705e6286c02f8a810b3e4d5c5188c9f129a1f4c5e2807680bf08dc1a980290f5e2a4c1f3803114ae0dfc4a388551b9607fc76b84b114ea3554232865b0cba1aec35a805e896308dc1a980290f5e2a4c1bf894b1aba252473582f314363b4c51888f9273612c4310454f8df234721bfc23706a600a43d78c9f15250bce1a98029046e1ebc54992d707ce252c3b8403186a600a411b87af152600c4540805d14360bcc53a8fe127190bce1a9802900ba286c11b87af1526166c58a8a3108a6495a02ec59f162a3e4413d8b3280630bcc53a803108fe01740188465046e0d4c01487af15262a3c34b8e6706fe227a02ec6b513862caa018c23706a600a43d78a9300621ad418c865b0dae07fc56d894710aa2d7403b403185e629d42b6835300522a3c02e8a1b0a9e1a5c018454f8df205dc04496ec806308dc1a980290f5e2a4c1f38f1f0dae195c01886bb1461017611b835300521ebc5498ed3146205dc02e865d00ee264c89a86cf121a1be49cd42f38ada08dc1a980290f5e2a4c19f8989139a327c4a3894912963b5c7358d5d271a355463a94fd04e2286c23280c7074e508c310862b0be207243f1951d0e920bcc547869724ce1ca4370853885e7241c588429984461aec1d58299053a0bcc1688ca11a6e22821a9c3530f161ec411b435386a62c041a9945d1fae1e9c540895d12b61f4c03b8a311fe6286c175854f1a5d1e9e1a98077298e28c4697854f0da211622a7c6fb1c862a3a1a9ca4506a6531c518854f2736245c2fec7d320b201da2a7c6fb151e1ad478c435386a62a3c540854f0bfa48d472145fd8d6a286ca1a88b914ad153e58283538f163f4454086fb06a62bc451843538df62a043c58fd106a60d344708bcc869b365464b834c86a71bec540878b1fa23b4c53a86972d7e325c77742378e7a0d4c014823706de10342fe87a7151e2c0c2a78afd0df6531c9e387951f722e945224b0386a600a454991bf0f4e2a3c11b85fd1436103437d879512aa21846ca8c1f14624f1c5d18a448f4f17f450d823706a600a43d3943515011e9e35a87a7298e0a023d3c3530d6a425c53a94170bfa286c0148a931a5629141d589c5146117f62fe87a7151d17f62458a3106a600a411b840d06de1a7c11c8afd152645345228dbb036a17f257ec6610e7a153c0a68076846f0d4c014873d14ae08dc549854f16062a0457e9043202e3f447928e47151d2bf652b9571046e2a4c57e8b05951e1ad41404b0394ae08dc54990f708b12bf650d8a572ae214968b18a30846f295cab88353005208dc12f8c4503f108de52b8353046e0e84a0b8524846f295cab88353005228c452292fb0eb62a044a08b990c0a31bc4a38d9510aa20f452283e70d620c5452b898926b601e441b8afd2086286c02280c91b0a41e411b86fb21912bf63ad8a8112822e64637935b1ae229d257dc1d51bc11e9e5b8859f202d0d4e57c8a8f01ee1e9cab88ee514622a0447585e706a61be4578c699062a318a3d3caf901ee2a3c4818a9314ae2bc42e08713114a1ea403b83ff07ae442c3d34af98d6a2ab65568d8295e32a044818a93151e01dc1eb95310f4f400c50d848b14610d4e3d383530d992ab65638b16829b0ca420b814c8a9f2a445568a570e5a3f5c0148ee50b062a045478af114ea410c50d81d511d6179c57a417987a228c42a7817891d738643d288eb0f512bd66be8ce695e32a444818a8d155a295c7eb80290b062a3c3468ee5150238643958d7917a2179c47587a4955b2a441b7877f1fae01dc014840111962ab436b8508955b2a443bf8a4507a2240c5468aad146201c45478af114ea34b450d92c71502272ca2d86f919192bc65488071151e1cac0798a811396516c37c8ae495c3261c3788c2f1d4a05cc94994988a131e043c181991dfe0fdc82f82c91d4a1422481cc8312052b5e04580870c312b5633a8833048507466fc8658827b28348d681d0821f0754849810f02792b4e550955b143d17262f385c91fa12b2678b8f228f1327d43c4904c95773e5429d48eb91d61c4446841258672049255cc08125064e82555cf131e452a2e2768a25a4121f0a09bcee725fa031c09b8f228da316841d686d094171be437d8bdd005123aeb19842c90e321c423f88ea90e314b44758dd310e1184e3098592940f03bc617877d13e121e643c817285ab0b541b54a038a5a445a4ffc06d223927ee3858fb693ef0854ae149f386662d2a4f8c3a929f527be04085648da303bc3688d1902e5044e850852d0b36044a4f5c08b010e5c0a4edc0f313b5279e3bc9583130d0b663c382d9185d278e52c8a13145245fc6fe49df951a446c52c49db87622f924ebc657043a11fc4eac1730c05274e2ce804e883328f420c8a42939f1ebc64149cb8c320044ade87a88ee701dc20391990ee504fe39c813e9393229c33b49c78bce17b46a78a90938705cc296825702a926fe07783a90446345a4ddc6f9109d123e125848e9373088c98683ab175a157c68b49b79ebe1c22468c42311a126ce07897d700dd26c61b1865c935f5c5452749ab81da))) (q (ReplayFast.packedGroup 6 0x2cd45b4892918720dc449987d3196239ac24b8ce71c6a392c62b82ed0bce3f440d686f90f5a1e941ff87b51d2204e40b981dd0a6612d4234826715aa4f7419e453d8df614f23e6d0191fae29c23c2c15f1c5a12b2354c5d9185e174415482248beb2a24541852328d240c2292c8070ce905e6354820d1775044e2f685e71fa629d450d89f914ad02d60d2926a8063044c518831503f217d454987af00622a3405a8d9d1d9a291403b83cf041a05e41919475143610048218a56816b044c518831503f217d454987af006202d43c1878519b21bc40cb8525148a1e647c9807714ae0eb42008a1b23be246443f8a8110c253249f545258bea2a4c0fc87af016a1e0c36b811314620c542928031151a08343d383d100ed02d60898a31062a07e42fa8a930f5e14940188a8d079e02d436b86ef1f6a291410687a7a4be21fc4878dc6816b0f3c0898a31062a07e42fa8a930f5e00c482f8b410fba2a3c3d38a4528f201dc49f8a571aca3b9472080b48f4f07e42fa8a930f5e417c19f8efe8beb044c5188031151a0c5436c85250e5224345f3978f00ed149601881131ed512c636c8315263d07e60148fd703f1114e380867684570c546028fc283f300a403b81f914ae044c518831500623dac1158a8f0df639bc72a422b8052517403b811314620c540188a8d08a608ac5224453829a29d40898a3102ae286c21ec4531fe507e6089802906de28c4206814d14ea10f47f98a1b036a07e221ec87f10f621845cc8ca315021e2403b420b882241a467c414d80523f5c014820b14ae150408984b100ee149428b8f25087a05342cf94130b22179c64345258416295c0148077022600c4546814d08ea151445b88bd17322ba465887cd195912c6014811303f10dfe702877084bf097cad2420b86fe00a41058015087b286c0898a3100622a341f5c4752345082e1bf8a450a82044c5188031151a082c5998a1a86ff1504014811306fe0fac0fc4415957a499485c43eb80622a3454091ff151e044c51883330742315439d93cd00ee26b469780eb01761be44c384610d990dfe018854125690b465cc8c930f363d048dc4237a3764bf20b6c0470fb619d209bd2fd15923b9a089c11314ea0b44b928a1b06fe1ae4547823700622a3471781d511c2203c09b8a8123fe05b401441378d725c942cd8be31dc204dc1d28a8a82db38bc47487d311c236540188a8d1c9605b437c8a931aee2f721bfc11314ea0b44b928a1b046e29144c490970ea62a041d28a57286a38bc01488e110c220544d28ec9151d0b460898a7500622a341688a9301e61ebc54080291fa20dfc50d923523fe2a3a1bfc1d505e3189446e8b991f6201da168c2f1151e1da416842f180622a3436c8237148a044c53a92d5128e25245f388f11b2a39ac4b08e5908ca00c4546868d0db21da44c4871f05e21be454092fd053a27fcbf68cea85e31a3431682f1255a392c0e681d30aaa069214ec52d0b364bf47bf85e2846f044c53a8031151a0eac11b80f30a5a2f94549829d1c5e286c27b94f901de5b4414784ed0bc606641b6429d8db2237c5f38f86846f2a0411b829d15261ebc03b835380523f44643429d8ed20a74547823705a301c43d8429d822629d411b83ab00622a344c4862d092e47fc01487af15261b649658ae50bea1be40d2829d0eae0b4450d84f701de0a3c467836d02e64c4457142d18db21a8c0ea943305e20c4c61c8be7255a4d0c1f58554853b00c45468237022629d48ff80290f5e2a4c36c86a3075616843a48a1b00920754a1982f1060e30e46e6829c846f044c53a83ab17c635b45408a8f02da3674549416d80622a348ff8029092e18b436c92cb26aa2b92089c113152600c454686d902da3374547416d822615040188a8d00e24682089c113143600c4546826508ea05b43d78029046e2a3c9be95131fa2322a11bc031151a13cc3518475131218b4c0086fb150234f42cf86db16861f942a28ebf0e5a145c757906f091a3cca0b6c113143600c45468b39258e2a3cc008a808227044c522816d152601dc0188a8d131208dc24d87af005203560ea84750d4638bc63d88df11ba03547a98b990db610f211bc077151e08dc4378028846f044c11b85e702da2a4c13287af18ee1be40188a8d08ea2a3c346862d131207547178c7b1a7a238406a86db11e23654475880b279608fc52b4237951e2bcc0188a8d0d1a18b40898a4500ee0eac4c488f11dae3afc23a8b551cfe3abc72c81ff018e035424a86db0dba0db4aba8555079e295c20a910a82db00c454684750d461b647a98d428227035c01892e3151900c60188a4502da1b44024811329e2044c5478031148a05b436885251435044e1a98029006229140b686d11436012411b86b505a228c4022842f112220443cf9093022603ec5ff8fb882db00c4522805f146205b450d916316b22a3a0b6c23706a600a43d78031148a017c518831515261ac47c88a7506fe1ad43a48a8f02da12c4ac4865d304207fc10e91eb0f4e1b3c4208a57047221cc41c484180ba05dc1564839847209e40c8883b10722104396873517ce2ba46ae877106ee10c431547a78d620c5437c879f273651244878a57107a49d2258c23706a600a40188a4500be28c4358837f0d6a05b454787491f2229d4b2186cd0df21e7c388939b0022243c3078ed714ae) (q (ReplayFast.packedGroup 6 0xc6400787b12e4913564c58ac50bce12346d287928633135418c904289ab06d400795508633003c3d842f189aa094c00783192a760bc455444d58632003c26a8aa10f62405a26ac00f063222fa19bc8e111ba325c5cc8f5727b22f0a18cc33709d61ad418c84d51eb21f946574515801e40e2275c00f06622aa4550801d21f241ba18cc00f0632167c5fb431994721ac4511804509d639ac6588c2d097e1234232901306321be499d44eb866e003c4718479001e349caa84479a1f2188219bc59b001e2aa43d8875116e21aec23c8a391a5e29ba17cd7cd25d50bce6788c2b27cd05c617c81708247359409189e5032251243cf86d50d9e13ac37b419183e20972091c333007e34dc1b481952ac22b8c1fe937f0e220b2466d86d2813b048ca31865e801f0274007803f0062094c1798a890a420642179c03f001e0bcc19b809d0cc22a6c3518a23053a08dc74a871e846f14b42cd803f0dae08dc388871300222294555947325fa3b844f489ff04ab3e549dd42378dae00fc11b8ceb04a90cde53e851518f2479a14ec6f9007e08dc4ff97ed19d61be401f8255a3760a720c8c33715ea2a2204ecaa1001e0bcc511809d11c6145204ec0711472011454d86a317f232c425e848d262a4daa007c03f0062266404e8aa104aa29f428d8551001e2a6c8f38ce109e62ea436d88df0a71003e2a886f9013a2a8401f803104aa29f49748a890b3e146c34b861f00ba003c51c8f9114be1b3c36683150472562432e81ff128a09e433c81908aa30274550803f0062095453e92e91512167c28d856b0c3e01742a88a391f22297c399939b04721daa2b5c6971536479c7cb8ce109e622f436d8e6b27362d0a2a8c6970c3e017451c86e514bd095604e82550aa2045e08b91bb155636b208bc03f053a4bf403684e92fda1b34b218711114a004408b8b4e8aa3095404e861f00ba1b44ad64255813a2a8401f80311cbe2a2204ec551246a09542d08a391f222a6c66484f7149a1c2c8dd8841157a1b5c3ee86cf013a4bf42b5409d8e1600fc27485e3013a3dfc34481f702e515ae2b1856b02e614c407681f7055201bc34484cd095521064878855134629ba2a8c55100e228e22a8ca7d007e00c413286b110824c5c3108a890bce163c2a891e71f2e22f47358cb1157a4e6c25a86d70df212349b58f3d187e24122a8c03f14fa210431085e70aa1210635880310a3623844718ed71cd615148f38abd08ca1b5c18c42f38c3e28e45118b5922c62a8212ac61f14721ac417986b504aa4d9c117908308ca21045118045111e42ea420c6b504aa187c1799367210611fc4f5803f066e28e43588b2116ce0c5432c86d723a909561798a4d0d6a187c7c8859b0a5a2c4c5bf848d094e01dc1e888410b0a013cbaa82550e2e39d2420ca390d622bba179c6b50c3e28e401f8031138a288c1d687590eae2a2448886f9202615441798d3b15960c6230fc8410c3e017c526461f8d7621bc7ac8a23007e00c4420861f14f921be01f8031108229f428d833700e2366cb03484180e200fc018886f1512148419b9607192e2384420486f8d7642c428a86bb17ca0eac52683a514be42c412988e90fa633c45374841807e4c5c01847a595ae1eb22a8c6b50e163cf48098f6502be1b3416586d523c64ee2069c0d3056e154437c803104ce1d74308939b1e3a1dc22a8c61101a63f4415b826700621d742f387ad07fe0c54aeb8438856f034c01885e90f4a034c15b902f0d7600c43ae884101ee49b432b8fef08ca327c4a38ed710aa01ec8bf8b150aa2250a420c0d3056e40bc35d87a5107307fc408c0f70cb10ade3d2830904ca034c018875d0c5a0adc7f786d90d1a2b741f3894712922504a2588f11b2a39ac72c8c1706e24ffc10385ef0cea19dc3e58811217a0c2456a867290231d7422286f5064e208215bc7a50612034c01882b703fe054a308c3d700ed0ade06980310bd20cfc3d283090c72099406980310eba3f443b485e70bde17ac2fa86d90d1a054c4a489411cd621a44c1867510560adc8bf8d372b860f3c0ca86110422078c0f088110df21dda408c7ad00ee202e1ff83c48c231da415783fc856f034c01885eb0bde3f4436c87a506121a3431c87690bea252473589830cea20ac4a38d9510c223c40a9862d04ca179c40586f90f5a0ffc30882b70e51184649b8610901719bca0d927e8fcb26e402f47a581a601c47e8452581a2036447a40d381a61da417d43dfa7da0072184c1ad1509099e0d68a2e83bb1c8c61a40d38bce034c0ee8d831fa1077606981ad00ee0c2401f802903ba54e420383d70ebe50e42588a19167228ba069c1ad0ed2034c7e8852303660072069c1ad150a261403b83d70ebe0c2406987690bce00fc3d488eb00620ffc130917f1bca4c746a58947129a3fbc42a88610fa63c44a7583bf220a028c2d6891b11c90776015831903ba4aa20d9c02b036507760ee85e704cd0c2636b80d30bce1b640d68a830cb2195c0ee82679fa21e94908871118a107760d994ee835b17cc2f48029007e00c2069c5e7035a3f4401481dd0db254e435a80d283bb00a42f98fd10d16179c03b80d30d7228bc18a83de821f01141848525021d06b603b803f006217a434585e71a9a077436c902f15f21aec0d641dda85a4c720d6c76911d6098209cc5171a66249c649862d125e) (ReplayFast.packedGroup 6 0x3602f807d0402003401f80310a361504091824d045646c4920424d874a1d5c02f803f0062146c3088687128e3b5c2a380c72b8627dc1438b5f2892047c4688423094614da091c07d0402003435f8c6b06a101f6100800d00be00fc018851b0ed20dfc3a6807d049a0d446b281230b023d321a8c05f007e00c42a0822b00be00fc018851b0a8249041a888c10db21f4caa9810a80fb1504199807d0b2e3b5c920424d80be0dfc3a6820100921d242659319001a00fc018875d0a3615043b4824d0846109466594a3128e252c1c88ed71aba535c92085472536031c92d80c4849b0dfc3a6805f072a0e4c0908589049a5284008437f9dca017a1a8c05f007e00c43ae851b0a82490476b8b0c8403017c2cf8119074e150487b8b330a924c6456284a51315003602e800c829b03dca978810801b003402f83a10f5500362b6836f00be00fc03b844f129635740a686bb253620e4006414d80be00fc03b80310a822fb4b4c851b089e251c4a5894d1dae203c6ae87d3029a20fc2a294230c9e17ac233810f1422003458794fd10cd05363ae814d221a37820a6c3230eba146c44c83e71c3e4b7c4a38941077e283c0688ed7110e0824100942311761512046d2290b1e0a6a02fc05f01a605341a8837f00be034c046814d00521da419887931bbe435a1a8c541003a0d44018437f8a82017c0a6801d1e4a02343b4833100ee012c35d940e829b145401486b5029a1da4046837f175514562a0814d00be1da43d88c5f0ea10dfe3b48da6811b017c0a680290ed20cc4046895512a63b5c5f387bd0ee21b5c1e787991a6e031c2a38c750a2e170c16e408d80be1da4046814d07420ccc069802906621e5c1ff944904ae216c0188e3b01fd02360a6805f01a600a43b48331011a150400e80d3029a1da4198895512a64a3c5f3837e811b555c3c983ff0df62ffc54280fb011a18821a8c7690a4636649588d792759017e0a680290ed2150419883510a2a007401885ed0ad6017c95f456b803a1da412f4515829a0d443b4897f04be05342a0897f1a4d0d4665e814d0ed2312c1a88515053600a42a0801d006217b428d8769066218844708ed720de534228ac14d0ed2150419880290b1e167ca0a944326ae45548378a9686a300a42a0894b1aba0d442c7859f282a4d5c49a862086a3252c6ae8c4b0052150414d801d01fe00c20a6c5410a2a0d440a6802b805600721a8c02906a217b46cc4351805217b43b483512d2a00a21a8c51506a2146c2b586d71b2115ae79f894b1aba15aa30fc0a302f6059a2b5c0ff00510d4601485ed0a361da419888b71dae221c4a387bd0dae0d422a8ceed14b114560148769066215442b5814d0a2a01dc7e2894d17ce25743e9861f14b22a0c1948eb90a6a450c50e461f805215ac28a894b1aba250443489471dae3f1403b85510ed20cc423a827329824cdc2a2854d0e6a147c1eb83c7078a05ec17485a382d2309433b456b8aa200a43b483310bda5b047768ba91dae237c4a390ed0c4915464a98be70a2b1da41988cca89d707dc9934479a82a37ca015c02b115510f696f803085331164007426f88021504024904b001e10f41c28d2d04de531c14c8a42887b15042008d2d04560c662a084012096003c19487650a3638bc88588e111ba35741e983d51dae2e642a2854716c63bb465d85a308ce11c406587af0aae126c3628a970c6a2092168c0770eca16ac2d282d1261a0eac3aa87af00521a4c178cfd120dd0b4603b840105a2286421e8a2e85a301dc20083290a3606b477183850c424ba448888e1143e1be46534259a92a40a2115ca111482360452341c38eca3ba40e18a4128ca2c7452341c38eca3ba40e181f9942e2874a458b1c83870f4477481c32ca6442a0e1c51b1f79063e0c781da822b1b14424400f801e070c1788a9b022a07e20e7c0fd133e19da032c52500c904561788a9b001e070c0e7822b14721aac08a95f300ee293453e8f970aa22aa2115cda7003904560e783a10666070c00e800f066229f41788aa91aa6349c42d8a8918aa095c1c98b5f07fe0454807848d297d073e0078a5f0456073c2cf84eb00ed07e612c81f8839f0bc454d81c314fa297c1688a3914463d44526822b0b4a073c28a42d183860b4418c800f1b9e32ba18cc2d10386007428a42d18456070c53e82f11536003c2cf8a892a760b446bc8aa085a308ac007859f2a76070c5448a7d15521ae49a782d11b2d08ae115831908f22c2c51c425984b229f223cc47900ee0bc454d820d0d56003c55481c314fa3e5c2a8c3d1258221fc82c44798632297c52684791526070c03b800f04ca349c275ca89155254ec23dcd99194911e600781c314fa0bc454d85ab04b3096423c431994be003c0e1801d03f20bc453e8f9719ca2aa216fc703046a36a2115c00f08f5070e00782df09d6070c35c8e8e838713ac2cd8319001e11ec1788e7b1472166c18c8a231536003c3d8822b188a57ca04ec52d1cae16540e1809c89d70b7c2758a390d720c6400787b127164222275c00f2a760c6417896b91535121e382904c85bf13ac24382f1001e0b7c35f8e8e89d7121c18c800f05be166c687847a890f2a84178800f117e166c24384eb0d7e3772275c59b1a1d121e0078aa1117e166c18c82f115362aa409b85cf0f86123449289011aba18842f384868633)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3452f87af0c22294c0068a5f0f5e298419b88c714a6003452f87af14a211e4530917f190d0cde1ee8a53001a297c2e187af14c2184435a87f714aa331452b8337262d18465308a5b003a295c4bb90508b87294c0068a5f091630221eeca53001a297c1d785c30f5e0f746048a5887bb294c0068a5f0b861ebc1ee83af14520c541d68a3d041a1a9452883d10f4e1b5ca4b45c387ba0ebc1d68a6112ee170a2c5ca3d14a23f14774858a87bb0ebc1d6859714790bee2d0875107ba0bec1d78a29075a28f41ee8a5f012615cc52c83e70ee225247358a29062a1ac439486d726ed18060b886ce87bb0eb42d08cab075e0f722fec5650ac603b42408e208b87298451e8a290c4217f44744597807e29845c08a50861f18e40068a530ed20c3c52d8c11007e295ca3489471296325c6ae8f0b1c5e295408b8a12861f1a8c36c80930ed2165c018803f0f62170c50981d5061e28a424d8a3d272e2b6a2e1c00d14a6024c91a81b5145215cc51e45978db20034529876928d225244a58e6b1aba513471793171452284c89583af00e237a22adc4810ab51646612861e8b03212c3e54241848210241bb454b92661f4c4938ae90816068421d44c98e3606940d1c43903461102251c6d1003a2a3c2f68c8714d5117e18c803f151e29e422f83092561117e53c800d15421ebc18c92c70b3e1afc655443d8e26229218cc03f063229e40068aa1066b1ebc4814319866a287c4e78318866b00fc547878b0da23b4c5248a35139e2a843ae8c9f11f225244a58e6b1aba18849cd879d0bde0bbc3844319954238bc01f8a8f0eba238446f88e3107a3afc5f38e6b193e292407b8ab5261e28d218bc32124710bf64988d5d124e2e64629407f80521d6c3b483e7067e003468782fd00fe179c0698e571dc204dc22b84ed090a1aec747407f805201fc1f380290eb6327457d8a1285fb007450b8a53292a3ada044c48108fe14b401f80890e761e1401e4275a26a482a113c0fd1402188a0a9d5d9062d0536189909e80fb0ccc167885b04ae512203ac0a106f1017e5218a830ae628ba006c15300fa0cfc17e800d00be00fc018875d0a361da40a6845f28a201d454b898d05fe01dc665831907ae0ca44a389411dae208c43485470c6618d41e3816502c2036c3878800829b054c02f82270bce01f417e800d007e00c43ae851b0a821da40a686bf0eb2128c03a872500ed053607b814d04ea4c6439d93b5066a16642c8859f0e92144c76f87a8866b27a422b936484eb006c10e83351f2a09d403595611ab60eb41b24351804e008c2a5424d899248b2113c05f007e00c4310875d0a36238446f8ed717ce22cc2a2876d199616bc23286d709824d920a9c05f007e00c4069807707ae048a03ec2fd02a629240068a3d00fa0d4402f803f0062146c113859f26ae289c11c83150d3203dc126865d03fe251413c86cf107a1be44879266849b150423295890a8a1b3445e86f91cd6499a113c15300fa0bf4006805f007e00c428d80f7253632e447086bb1dae09320a9c59700fa0d44006805f007e00c43ae851b0b8604b42cf93570b0225e40a980b114520c9c1928323128e25244a08ed71cd6221ca7e843d0a8a508c18882268b0315b43ae8c9f06421d7428d894710aa218441196670c6618d4190875d07ce2ebc06886f50b02048a2e1c59700fa003402f803f00621d7428d85410e7a170c19091251132251c76b88551046180493d854529fa2c3c03d86330d7611c44338a0e8c030bf442a883900f5170e0588c5d2f81165e03e835105fa003402f803f00621d743c58a5b0642327c1f38ea31292252c4a68a1f1cd635743e9859f26ae28d4b3c88f9039a1024abd85a90f3a1c220a9c00d12f201f41a8805f007e00c43ae851b1b2602c42cf89471292252c1f393571dae21547358d5d14520d1c1048615284614e203ec05f007e00c400682fd06a215b40a9807d0b131d74a28407d8eba146c54b898d14b2579403e8baf1d46251c4a0894d01a2218441188870fa618cc31a86f50d8a201440d85810b6616240d0840b2995162608690670c3d160640285eb0bde19dc086923882a70bf4006805f007e00c451e8a4912ea5eec523875d0a3651a436c868d02a6252481b924903c639aca0f832d08de11dc00486f526a622bc33b85ef0992485a2b5d2e91491128ea288a1c85fb128c02f803f00620bf435a8f3d0ad6179c8ca42fd80be128c006803f00e21c2c79e867f0d0258fc2c08d61114a0bf418d45818f4a2d6a251c05f00e2160402f84a30f421e7c0068541007e36fc33f8681120a356439d8e4103ee12a4995458180be003401f80310d6a1ae42b58947129a3b5c3e9855100ee2f147768a328ad71d7466545158e3e1b649cd8a328947017c6c1800d00be0714abc94c90c310a1e3d08582801b003402f82870946132e5b688a48947017c0068287089f128c22787ac89471c5438b949311a2004478794b72632050c300859888cf382c452846711a21c54227446787420ccc0468bff28921eac8d9444f91a20e468ed84a9263253b42cc437f8e161cec79e91db26310a1e006805f007e00c43ae82870d0e1db41e786d706a2382c69b899312cd0d4602f8201050f252c6ae80d30c4109369d88544840300fc227400d8c22017c00680d3007e00c4091d1950d0d01f63ae96251e7d) (ReplayFast.packedGroup 6 0x2a440d784cb1502179c199839501f635cc5db8a74850f0a1c0d7c42304a228c41178a6700622a4405186af062a29141998337125e24cc0d78bf90fa61eb413c83ff070e07fc68890348847299c01880a3148a0cdc0d787ad084623446c1936b1cd21a0428287dd0daa1ba43bd89932d1a1b0a0d7c92f1cd600c454880a3148a1be438a88d1296649ac51841ab835606bc8684509ae66007a277c1730a62092c34496af09551326106877488f32914236c0a314cd0f9e1f3914d06425202181c303038a143c008443382e62fcc0af442fa3ea188c3df43c38a8a15340638fe520110bde08387b885d3102c33b419f806237fc548417fa6da19d20b4cdd506560dda051c337125244d45498c4119de07fc4988d5d02d2028c315416980622a4434590fd2349028e0518433066e517454a83ff126235744978e6b0e4e1be499287ac81470cdc4948c4119de07fc89a8a9306460f441a489330fa624bc59a886b1872441421d843920ae28c4174830d0e560bdc54690fd0dd241c434586b7151e028c43283c2814705fc0cf80a302d22074612857d034a2e2217bc17f07a20c8c0188a911312081c35082f722660f0c0cf80a302d2206c40e88170d8a15dc44e846d0c890bde0188a910d42262442688450ade227469442e987a20cdc49987d308760c8c4948c41069205fc8828cef10d60f1417b917882f70f44191887f10fa21544358349078a45e417481a9014605ec2d1442183aa286a1eec30d01610d8631a86c4866f00c48124311924e324c4799270861f2a8c01f8a8e85f716c43b341b5801a003a082c52f0a2e025c3a18927192615d42bd81050bb9057e0b989ee81f33264259855f0cb902c603c8420812b025451480b10b3a45fc01f8a5701f2238498b8a5481f300fca448a5514ae01fc52e8c97183a2034b4b8abf091a1c2c52c9629295102c650980b101f2296a05fc26d0f5a14b436786cd2efe07ec4f4847f017e166207cc07f14ba1a6c03f8e2714b902c65098095145201fc52e85a701621adc9c78a5881631c2c01f8d610cfe1a042c384a904963cf499393b900da057c1654095812a296401f8a5700fe297435780b10dae1ba452f873f293624a2058c09514b201fc52e86af04ca02c42ce8a13008a35ac4978cb1217612f4232848d0cae197436081ff0e161a2411786b2816301fc52e86af04ca45fc647803f2912295452b880d2d2e123438586010d11025603f8a5d04ca2afc4938c93126218e401f8a570d86025452d8f0b14aa4b5c2ce8a12812b00fc3858c5b02e20252049cbe50a5a166c770856706c2196a03fc09314b601fc51481b522c6284a049c07f145206d450980b105f61ad452c809314a6003407c8a5e81270bec35a8a5900fe28a40588093036a284c21592d71bfa220c2f38ff31e7a3f1217dc1b51426367c0da8a1300fe28a418a86b1008a39ac5fc8cb1085e1ca4a0884bf0c86296213ac7af141102c6058807f036a278a049c09314a601fc51480b114b206d450989e31bfa166c29685e70b26144c39d4093816229640498a5f00fe28a40da8a1313c603e61f58b4914c102c635a807f01260a0452f409380fe06d45148a1316b203e203fc1b5142601fc0ea80b122fe18a44708ed7012656342d2930d2f81024e058917f036a284c03f809314be075431488e90fa609d44dc82fb0f5e13ba17dc07f0126297c13a86b9123d09d603f86b90162123c0498a5f04ea126c76e8ae10a1109d6058917f036a284c52a809314be075431488dd17321ebc530929500ed024e07c800d14a601fc4dc81b5016245fc51e80931bc6284a058c07f016201c453040b18f1601fc35c940b14a6003452f94c714b206d4509897901aa294203fc0b105f601fc52f94d301f30c3c52c407f836a284c0ea807f22fe03e452a407f85f6297c13a81b50622034c2cd833700fe37a41d58a3c866f0bec52f82750622034c2f39473091a024c52d80b129a62964473829d123902c617d8a5f012606d450992d901610c461888a5504ea166c0da8a1303aa0bec52f80931bc218941f388df147a2f9c1d594d30eda08dc6f44311836a284c0ea82fb0ada5224312803f11ba544453042fb84ea06d450980f322fe0bec3969489007e2984889967e85f706d4509827501e629548bf81d501f318944708c9701f109d6529801d14ae003413a8a5f0a3606d450986111c5e1ebc4708d4b1dae5f0213ac1b514261aeca6d8550836b06d41888a3c836b0cdc0da83370da22964077827505f61d2c34585a12692233c52d81730c5a4e8c2b38a0708ca297c0499248862309d417d874b066e168418886bb2692296452d830f14be1ebc0798a6123fe2952188c27505f61d2c19b85a107ba309c52d83110f5e298437d861512162e648b380312d4a385a188ca2912f2297c04983e7193e25244a68e6b0fa61854188833d11a6132436f81d30aa90f765148a5908f20f7452f42fb866e168417d875688f328a413a8a59067e0c543d7820d0b150f76049857284eb0cdc2d08c81147a5c94514875104ea297c76e83151e8e1ad452c820d1d9a1424676858a84eb0cdc2d08c81147a5c9451483dd04ea01da1eec0931452298464f88f912920ffc7358dc50c290cde52983dd066e296423c87550b3e45fc52a8d7914b62ce4529800d14be29541f080310b2e4ecc51e447994a6)) (q (ReplayFast.packedGroup 6 0x2f47da86f3033e13741e78a9513120be450d81d5066e24cc06187d314ae10ec6b283ff19320b8c518822324da0e749f293da85f32a542368a4500122a3453380bd04623ed4379819f09ba0f3c0188a911312156c11a8a570e86030e19484011252249c499886b15d21f4c9f383c5078e10ec21c82b10152030a11ac1af073e35941fc8e410182038417c42319f6a1bcc0cf83cf00622a4423e865d0cae07fc111835d0d1628c43a0892f12662fe43e9831512c640d413c8e7714ad067e9da8357280502f654a82350e720c7c19993b514ae02f450d82e31462088c0cf899717e233da0cfca1b03aa00c45488a570e86249c4988ae91aba4f9c07d8fb9033e18a205ec0bd046228c4111942517e21e1c32e847d274d08c60188a9114ea10042218989062a1abc6b5915b125e249c4998a8f1cd632c45748c930fa63bd44b18cf9266a08bc11883d324d61be4a62868915023c9424691ef09f908d654a803115220cac50d8bb914621abc3a3803115222a541958a1b177228c43578315131224a4497892712662ea47358ae919261f4c19d8a81070e295c2008cf91dea4f9c4b19335046a08c408383d324d61cec28b8c9911e61d1453a438780622a445a5839f14ea0d9c0638c9086772a541958a1b177228c454a856d12661f4c4988d5d125e32c47358929175200c454886af1312540c9cd86d70df21e1c671862b0c4229d40e681d30bce14043d6860707fe235446d88d70fe615fc44b846b08e21bfc25084b486570b8c518822317910b8e0188a910d5e1d1c4988d5d125e39ac0ea8031152252941ff86290a9e49aa004c031152200247198a1a833f179c8ba401f8e62190400f400994ce00c4548800914ea067c171832b0e7e24a461c886b124e2ba449987d30676295c2368a45152a06bc547973d03fe56cc0638ba91d8a2a540d78a8f0c5a11b4522833300622a44195873f1252383445a433b865210049f3843b08720f1c1e2816903a602a41588b8a865700c43508a9085c700c454886a10db600c4548800914ea1cfc494863d001229d40cf803115221cfc49489311aba24cc3e982e31e4a5bac28e85190a3e1cd4435846d148a2624195843b27be030c1e38a668657249c574812d00622a444c483ff1012295c2a586dd0aae201c362810d06f6077c9f442e3801200c45488a750e7e24cc3e989311aba249c649892f166a24a45d4819f08da291454a8989116a0c7c0d58a57248a0cac36e96eb1086393a0d5c03115223fdc4c481af073e2a3c0d58a810466202411783ff11a22dec21d843927be13d40e681d305c623620d5c1af151e00c45488ff713122da40d5833b07fe0e541c980fb045e43442a78b7a867710e49ef932909f2188c94f82e316f506ae0e681ab0875067e0048a7500622a443a18929175230e419d819f1fee1cc436d8ce8867724a45d48a75030639fa0cfc00914ea00c45488743125211b4096898908ea067a15ec0fb27cd067e5d48c390a8a1534398851f01b620042bb82bd0582192a004c1390012067c549410581de55aa004c031152218e454a846d148a469400487330c5a0cec6b28a8f14ae1cec6ce8741276a299c493840115d23f3c1bc822f298a4dac7dc845d08ae03bc56087dc801311b452280091aca295a004c0090652299a056c0c701de34e2004c031152211b45228639234a26241c3810514ce2afc49488b5126235744938ae910d630e42008ef527ce02b40048649089218ac36d86dd03a6030c44e83cd03ce1a42004cabf124e2ba49f380ad01f63bd420089311aba24a4435854103fe077c2118443083a0022211d3b501020dac84080c480130024295441d8fde15c4863889c870f00c4548846d157e24a445a89330fa6249c5748c390c7246944c4897b0c8a1124533840127ce0e0c0b480ad0d22209ca81821086730c9c362431b92e6039a0e2c70d09523ddc33f822f0d162bb209cc10502e5044e6f7926f126210d47114105838a11e40de80311522025c2968105151e044c0db813915190aae4c3877b28d507167ca8478837b09ac549803115222fac53341b78dd21aa410e96f5090241c2089c105151e00c434a8a90820b006c089870b020a3cf418d81f705564dacb5788a509550416089870b0036071408980311b061ed4089870b050e14b41ff8d8306720e1c36a82ab037a1f7424681af14ae00c45488533130e1dec2138105036e26aa1c3c01b24050ce608981af14ae1c2c0188a9126d619fc117868b0e8e249c5748fcf14cd0a1e385873b2a9607ec98d893a822715040188a91152a0ce41ff8387152646fc3a1892712662e643e9879714ce0a1c8b48112870f0ce41ff803115222a543a189271732324c2118a5714ce0e1c20e442380364f5c28b8097238e15d43cd848d0df2351219cca950672295c0188a6715220e1c3a18927083b00c45488b9915d232940948a81012e08bc7bb893b0e750e1e0188a91152a1be45de8ade86732a5400d83391e1e095c07d8393083a2a4c1c38a66883b00c454893d70a2e025c8e38bca870f00c45488743125224cc89a87d3148a0e7c8b48a1a850f0ca420b8031152226246f885b90e8617dc4938b9915d2107444441c5863607140fb96af06bd06be5338387050e06bc26580a3213629121c3c38708f20e7c50d81d5035e179c6c58336870f11e412b82870062) (q (ReplayFast.packedGroup 6 0x9560cb807710fe21f442a804514925c6c89a805d0531011641e880f032e28d47c891a90742287c3dd81d5008a438a0cbca352af601dc39e96b7032e02cc18c86bf152e095443f887d110221545f38e6b2b565e3c2d48759001e1be450f8d5118ed095618a807720ae477c5248759143d065e51a807f00ee5adc18a819720b2477c5248a1f094607d635f8758832f01dc3b1832910f614445cc801d19760012087c00d0ada01dc516869f17fa251c4a5894d101e218475f8d5d0fa65a8c03f8b33142e011447b951b021d04de03b807f065245648268c012cc1045e37d94f281ef0cdc1b78093145e00fc08b80f70d76204432b921118a2141c2e6411786de024c34b8337145e261403b803f000a1d9447e8a83022e5c943d7800f0bea1b64924894929d20cec2398e6b02c6058437e87e30e51045e5418077080200fc50c8117001e1ebc7788ecc822f034c36c82bc812700fc296859b03ea03cc08b813713fe024c15797ed032e15842f18ee109d20952049c59b0d760224049411781e63b4c08b434f8b362f8c84b92c707560d3c35d8a8b1dc10d3e2cd852d0aca4bf41da813686771ddc007433784ca0dbc03b81f5200609841e7832b8f5e3b320fac52d0b360cac07b808904da3dfc2b3865d03ea24ac75280b88657166c29686bf19562f9408b82af07625d846c442fd801e0034306425b962610acaf841d183a24d9c4f5825a85f30c843f342e3941e222c51742bd9da20012157c59b0a5a06f451285668517405c1d8941684bf224c33b42579482127448a80091a7e03749df810c846b29e45428a4908be2c6450f4233a62e2a0a118c6cd1596133c7bf806e83df13c42b141bd8b3646da0d7d39b145d06ae2748f848347097c007419f95060a2c53941838646058c41197dc82fb263434683708187008c012834e817b1a2c3a983a5199102d603b8a6c816700a455340ad922a1e3c86340a5841a4be40bc834703062272002c00508f100c618a81a3016900160cf80b31462001452b817d00622a443a1892715d21e2c0618a9314ce02f477a96a3045e2a3c3858c5a800b02cc51880a5033e1e2c0618a93066600145468a67017a0b8c1188235143500160028a1b016628c4171819e800b00c454880b31462067c0d78a8f0d3a0ccc0528a750e8624cc3e98927192624bc59a8929175202b4002872d0e560e7cad9836703fe0f3c0d5973c8167067c05680311522029453a80050e5e1cac4c481bd066606bcae1839d2f9a2a3c0ff8a8d0d1e34cc5c9847714ce24a4497893308de30e459a8ae704660ffc1e08405072a0e4c07d822f279607bc05981a4846700c4548819f037a06bc54780a514ea02b4be68a8d1a6624cc3e98927192624bc59a892917520ccc1ce8367079e1a3cae181ff2e7a0014396872b0356108421d41bd80622a440528a75000a1cb452b874312522ea411981bd0a8908ce2008a66837b00c454880a514ea295c3a189330fa6249c574892f196202b40618a93000a1cbc4c4837901f606f41e78fb50a9610ec21c84dd039207540e98a1b0752054402183130fc611d435684bd0dce2c220dec0a514ea067c3c580c31526299c05e84751519067e01880c3152606f400240ad818e02b20bec03115221d0c49987d3079e258c533413986660e5c6af92ea815b00c454880a514ea214c00240a580622a4409c80a502fa03bc2ae8a1b1b1a1d0c2f38931186202b407d8593033e3ee20bec0c315260014018817d037b1ecc3bf417d94ce030c54980a50bb23ed4617817d15020cdc4938ae9037a286c1718d2314625ec452b41bd80622a4405280c315260cdc4988d5d04e224bc5fc8e6b19c646943c58c2f055e17647da8a8d131227c451881bd08e618849cd95030be214e432190e50e1106f60618a93014a30bc2ec8fb513e228c418a80311522001419b89330fa6249c57489291872338c8d28a8d0e562e4c32281ff0db6527c1b58a57276a4f9c200810708864cd43e4417d80622a440618a93014a338c8d285d91f6a2a34002872b066e249c4988ae91aba38bc50d859d29f211945c981ff293e0dac52b93b5057a3132052c13901862a4c002872b00622a440be8a811ede286c0ea8743125224cc61c87d3037a15a40518465151a029489d80490f0e1a9c3e683cf0c8a48443ee8441151e1af4183871b062a2e5451841bd81e204e40618a9328c236241ac8f9c82fb04e40188a9102fa03bc3a18931186202b47c5819f86662aea0bec031152204e40618a93000a15a423280a3014a5bd43e684e70fba0cdc8d28b85151d029654680050e5600c454886d7066e469459240a38ad212cc24086552de901d634a934c800b00145334009814a01d2002c0311522028c522819f15260024203878b0e8624a4493893105fa2e645748d5d1caa3ec44ae86f91fa205f47178a1b000a295c11981bd00d601b44f69430837b0e7c1998fb510b237ea0bec03115221d0c4988d5d1c5e2a34004878b00622a443a1892717323ec47e885e7080e257472a8ae905fa24a40518a451436001452b8333023208cc0be839f037a2a3c12b89ad26322fbc07041bd8cc214f20bec233045e04640188a910a92206498c8a8f18da3bea002cc1b065205f40028736833f00c45f58a90801300240de40c380622a443a1892917ce2ff4533400988da29140048a8d14ce) (ReplayFast.packedGroup 6 0x2be00a809d0f5e36ec01f890300c2001422f92db033d027603b803f000a1d94030800f001a29e44c083d717fa251c4a48941129623c464b8e6b10d235747858a730eb2167c087868b133629dc47f8c172896486436c9249255a1be437e872908d2024431385e70bde1eb433b87e307fe211c0b09133079102460e989a0802b01dc0308029002a1b440158763000a17b4033cd9901e9005603b80290ec601840338cff000a17b4b69806119fe001400a8d471e4a00a42f680770ec603d40cf8955192e565cbb980af2561019e01483ad00c2019c04883df1fa2027417580eb279a261c8f59283300e512204ec077137a003a048cfc500c2019c03b80290ec60bacaab801d12b23f447f3406783ea018604e806701c21be403086b901221ad41d68dbb02ae163c3d78d271f8a00a400287cd0bda3f644a9886b02b250c4075c06901d643720acc07700fe0ca414f817113ca0f14a6283cf04f9024604e806701c2018435c8459012205643d7809d00ce038403086f908b2024435c81590e921d2c693800500ee00a43b185ed2d12146c31088e111be237476b88b31732151c2d789f5018e130403f95750a861b52030c6f91e76358434084a9276a3a9c275806081c302741d480e0812314b42cd80f301210386033809d00ee03840c48dbb26fa163c3d7807f00522b7c4ac8d5d1a4e03fc002418980ce012403b818907561ae41f4829b00e2342439d807f1f8a00a4a51831f0ec633020c4c067013a038403b8d27000a05643d780290bda188446e8b9919ad05660338d27000a532401488950bda5a22070c067013a03cc2cd852d02ae02461c38d650e763bf433d8f8880cf027439e815900ce024451780770f16101c0d183a101c228640c48ff31fa23062070c09d02ae390c033809d0122068c0d7890f1d7e055c5398a2f00ee2a0c757848d1aca03846a286f91a5d06be51786b102ae0c540d787290df21b5c72186cf1aca27940708d37279a31f47da41a380ee019c203809d012228bc83f898500fe379416f820b14320eb40ab86b114e634bc37c87011c862a0c23a8ce5000a31f47da81a310fe243c46441a388ea068a105c07720fe01fc2038de505be0c541058ff3286e21fc43e887b107a21844358b99209a306c33b8c25108e039c8999410821707548f989c91a810246033810b14e6027424d87af00524c3403b85a501222a0c23a86a3190e342435c848f09361ebc01483ab00ee179c7e9885b276a0af49fc8e550efa25540d1c8f11dae0f0a085c09d09361ebc01486b900ce055c247810b0bce3f4c2e8830127f24ed2085c0771ee623745cc89f519ae01fc37c8b9e813b019c03b800f001a027453980d302ae0f5c50c8f7311be23a45f387d32f1e41dc54189b9145d027608586b91f2202748d481a31146119a0d1c10b0d7202741d081a30f622f8c693409d82161ad435c8077001e1d7c04e802905c6332c03f8077128e25044308b990f12349a171c02900ee1d7c00285ed1475027608586b91f221ad4007800d007e027427b8a770db2179204ec10b013a1d2ca64409d807e042c35c81c70a5a166c35a94130139042e007800d00ee1d64171810b0756126c5f287b1142e594c01f904b00090b8e3ac83a11c0e2f9423387b082171d64085803f038e14b47c4873a8503003c03f80770d8e16ec5fe41c7801e003403b96530c15042e007800d00ee00a43d89097221d01f601f87250009019e03b807d000a019c0078cb317f9019e1d4856d0502019c03e81ad0b4a4c34b44862111c223a476b8c970fa63524a8980c708ea277c6e4810a82b3204c059406780ce06b403b85830293321c0144067875a01f400287af00520a042b682e31f8a019c07d81ad00ee3f544ac8d5d0c4a07240e3895510c2020c246807f0852185c0ac93cd02921cea0e3c6b91cb5056603b8155045e04a20a4c3ad276a056498686b91a121a14596814902a2071c142801907ea0db20a4c0eb029200640e34159875a3e4495287491e560562171c3330e760a042b6807d1c8203869148333075a390c4d680eb01c2261c230905524220fcc69b407d850206b42b6803f05c60ed41e0833307f24ecc6b28d53140a01f47c887492f2a183a1fcc02900ee003c3d8800d202e300c53b43c1835a00fc0148f6d00ed0ed601f82e3005206b403b8189076a3f520c4c1891ac90ed64ac8d5d007e3b0c01443a98d6a0e02171c029035a01dc1d0853f1fa90a06140803f005214bc0d680771aca3db2140c1570ada01dc00283a900fe0ed44dc86b50502003c98b88e111d2325c3e98bc505c50ed61d4807f035a01dc1da8d9d0f5e11ec01443b5875201fc03b80050eca055c00783b500e2332c2dd86c6876b001400783a900ee1d940d68a3b00510ea60ab856d1b69055e0ab85588727132c22743878a5a166c10b860286bb0ccc4d68ab925d50d5e5a4800e867703cc2cd8de8866f44f47d842bd8df23cec0a98fb6822f045c82c4299866a003a12ac255061209ee51a8a1f1bfa0c6454b425584aa28bc8b18a1884ab00fc72f8004811301147c8829904f609543d7808920350a66599829905f9022603b800f0b363b84abd9135121a022414e851485331ebc772425597c6425c43886be832f1bec69740459f22065c12a8299149246a40228e31143d0a6651a807707a241dcb3c8c9b143d)))) (q (q (ReplayFast.packedGroup 6 0x6b40a480768107017c00a800d001e05f41d381810052023c35c82510a062e7c721822d028a2b0c1cc848d0a1a12ac1ff8ac71f9600147e88083033d06060068813001d05f602f85a50a0600340adc00f1026023a069ca73142e0f4406941598646405450c410387a2490a067c3d106463b5c42a8545034e41b41a340bd80be0054520800d001e02f43d78583002a017c52080bd007e00142b58a42817b00547f78a4300be290403b80290ec6101c7d8804b201e25542468c9715864a5c524405f802a017c08180bd019e290c7f78697027a00a486b898e827b00545218fef007e042e96d800481a71d8c203906a819f01dc05e805f0206033cb9290b11da61a2c06980290f6234340028fd31f6225544ab88f1192e3654735817d1e161bec47e8a8317b60604853816302c22332069c05f019e42c43458ed32e4a02f403b803f000a1ebc3b2800f01a644d470488df121a251c11988f10c5a0dc436c92490e524d3423980910c4d033e03b8323017a017c08183a50092033c01f8005027a1d4cab8868b0216056450c89851ee623f454183d103aa238446f88e910aa36545f387d301920d1c2fa9197257a11040ff820707fe100c183829314161244117867082b314843b28f0b15ea223449e862d2955042e02f81030bce23aa067c0bd00be040c00a80770052042c3b18159000a174429781b30616033a0acc07700521d8c2f680ce827b01dc3d7800f01a646f205ec05f0206005405e8a48820748d4024815a817b01dc191805f002a1cf4095804902b626441848a85143e19440ac83d103aa238447188e901660c3c08188551d7e39ac3e98319022e148409e9545152e02f41ff8dc5068e1c7c853864309261fa20adc3a50d722ed20acc0770ec62a1450f95b127f904ae03b9725246a0c240a4811780ee1ebc8de800e80bf005403b812b022e1684821808f007e00143d7800f00be292451a831913b22a5a02fc00f01a60054b4c80770eca0e9c5fe894d0fa64b6cb8b8a43145e017c18a844129620724063951c822f00540ac9187022e00540ac8a1103aa289c0d68885062a01dc68283cf07ae0cac0074159822e06b4095825500ee00a47d890690ee5055e50f9005143904e603b83d1035a3a4a08bc12b002a01dc39e8a85148628bc08b8255016504ae095808e826b0054025412b80ee00fc0028765002a04ac35a813520861ebc0078ddb1966017a09ac12b026a1ce40b98bc7024a1d2c2c1413582561ad401f81770e160a1c2c189fb0f5e1d2489d81ee8257270c01f81770e160a1c33f815313f5042e0148015001e343c2cd80d3021636644d7410b866e01da047c0151979018619d806680a700fc00240418a3601dc03f83290eca04ac579401582160054024804100c2007404781c700ee00143b28459216a30243d78fd100a5042e03080150082007403b80050eca023c03f8329026e042c0e3813505a104de0fc8a1e826b01fc03b851b06521d9413780451c6204ae43088230c5a23b2085c041002a018400e808f038e01dc03f8329000a1d9439e8a791302285cb2981d50d2e096405987af221638bc48183cf07a60f5447088e311ba29dc47f878311e2218473588210dae4f9c7e782410a524d346ea86450202097a04ec5ed0051023e1d0807700c2010400e80050eca0054047806701261ebc007800d19964b6450b40938eaa3b942d2408f86660e840308041002a023c982813925060bf422c873b27420302033c01d000a00a42f680770eca019a020c01500c2010404980f30a5a11647ca86bf1aca0abc5f297610101024e0308041012600546ce87af013a01dc0148763075604d41998f9d00ce179c7e991c72bee362497a40cf8df603d44aa8959069a35747b9409d80ee00a43b1804900c201fc85a8fc52aae25544ab895912b621847358d5d0fa6257c37d8697013a0df47b9409d80ee06b42fb85f92a72261450c90a70215024e03b80411b3a1ebc0148763002a0184049805304ce065c18440938666302c1d086bf1aca0d743ab8553024a07c4aba4041819e010400a8093013a003c01f800501a6018413d812b188a01fc96d80f682570384095912a81c3034c96d409d801e034c03b875f278e0272049c00f019e034c02080770ebe0054030802901264f1c29180f512b235748b08650819f010400a80610b362f8c84b8c4507561afc0d982810009010602087b08127003c0698061005201dc3af801500a60f7c0028013001e0014030802900ee034c56989591aba255464b8f0b1ee5014e0148fc521b604da020c00f002a018401f800500820eac1d0809304c2034c98b8521019e2382020c06100a601042cd80e080831d5c02086bf043e08540b980eb0ace159489d97ed277503ae1ad853a808300fc020821d0ca648440b981ab0ac50386030874901c201044eb40e1801e034c03b875f0139014e00780770ebe0184029859b0e92034c408809da32a332a029c03f002a0184029818f01e2027469b836501261ce49da815b003202bc74481ee815f21746d6409d81e200fcab0835907fa3e749bf82c9044a0202029cd1706d20db439c8052802b0eb400a809d09ee34c42d080ef0da2455c3d78f91051e233c1b6817300a75584029409d80ee005401f80050eca018404e87af1b76240c79286c9015e179c0d6902f11d623f423a8de520c9) (ReplayFast.packedGroup 6 0x8d2020c077011e00fc0028765003a1e2c800801500ba1984032804528f651dc0d6804080cb023c01f80bd0009011601f8334803b005403b801d00fa012a00ec06700ca0114330801d00ba1aeca638f59038d01f60338065008a198400e810f0531019e022866100ba0054033809d0f5e01f494386bf0762167c655407d813a019c03e801500ba01dc03280450cc200740e18004813b01dc03280450cc20074002876500ba01fc2b68015001e0034b4c96312ca629044a3894d175e21843e992bd04ad01f63d792c680cf0194022866100cd0116032801500fa007453c8045292200142cf935708be0274958407d80fa023c03e8065007e0014a6487af017b017c007407d80ee005402e807f00ca01c40148fc500fa003c9be80bd298e4574067897501aa2842067c077002a017403f8ee900ca01c40148fc500fa003c9be80bd298e45743b186b90e7a0f448928d2d287e1a8c67280050c123424008819d019e25544a9895b10aa21ac61e87d3069242cc8829179078a03445c540cf80ba01fc67280770ec639547d88c1b23ea3cec0bd8623091a245444e90951d5d02f63b18a4108aa285c1e8888303aa4f0c2f0812f1aba4fbc044c17b1ca901f602e807f005201dc3b18fc500ca15b400a8ee9001a5a6452091351b5e217c43e8953083e095a032c56d00ba01fc032866101ee01f407987b1069d01f603b805d00fe01942b6866101ee04d2032c05d00fe01dc200859b00ca01f40229357022d01f603e80650c7214b42cd856d00ba00545b886b516262dfc2538089000a024c00780f313b62f7c2fe8f910ac230bc2ed877904362dca049c0770eca017403f83d10802005477491350e4a2bdc42f887d175e0efca3f81cd12c649340f0882f0426104c4138803227d022601f83b90f6101f6032801514921ad41dc80150d6a01f402e8cb91f22166c2968b1316fe129c12d8b710f62013c2c280872c360c14baa407d802a017403f807d00ed019602e807f002a01dc0448a4900ca01f607986b926fa003ca05807d1421019600a8a4700ba01fc03b852d1972289c046800f00ca258c1e7873b1d4a024c076898728c21aa405c406580ba01fc03b873d10fe21ec4308b9900c9023602e807f00ee100400a875f2d3212c2044c01500ba3ba403b83d1011202340228a33017a0d240638092817b017403f80770e7a214442a8b9915d2251c3c4978f06ae02ca049c52d0b36017400a81bd0ace3a94242408d80ba01fc03b83d1080214b42cd8541002a3ba439e80f3001e1d7c89a887d17aa451c48a80b3007e00143438baf128e250401180c710aa21a40de8567055e31fc242923502ca110c3f38a9681130994022805d00fe01dc200873d20ae21fc43e887b10c244d45cc800f00cb1e245a480b280c318b41e884010eca33ec179885f03a6310445a90910a521f9a02fc05d00fe01dc2008765002a003452088f91459017602e854100ca007400280770eca017c00a873d00c201149f880890165018602f8015189601742a08065003a001403b8765001a003ca6380610b3e262c08585e7257e00a2030c05d001a003c02f83a50a82019403087af0125019602f805d0a8202342c780150e7a02f40328a27148e284411583eb0107001401f80b280cb01dc02e805f0b1e02342a080bd19921cf4191912501062874507943f07a235bc20a87310c5e18c436d86dd00c9020e03b832300be005402e85411896035c0418dd7000a146c0814083817a017c00a8c4b0106001416e8609094e577c0908bd28107017402f858f011a0034007873d0a36020c70f86f90bda2d1c05940bd80ba003400785411c85020e28d8077064615041e880cf2486243c06b939b141d017602f801500ee020c02e8a4114f20c8c1e8858f011a285cb3d8a2d10fe220441e88551d7e39ac98781a680bb017c02e839300ba020c02f801500ee292418c83d1017a287c0ea8139074a2f943458136827359e4621971a817b017c2968b2102161afa02ec08300be00a405e95b1022e2c8402e83a706761afa08bc015149201dcaa2887d226a003c0798044817b017c296859b0e762cac2538217071e1652041c0bd0106198400a8697026e045c520413780be0054625810b007e00142cd80f3162a003c11b829d0eed045e02f8661002a312c04180bd021601dc50b81170f5e003c89a8d42822f017c33080151896020c05e810b074a024a085c3a50232167c562898b094a1d5205ec083074a017c00a8c4b0cc201dc014833b0ec6290400e86fb000a178450b805d0b3e135453b4083802a01dc025866100be0054044405f80be020c00e80bd14e63fb453c801d021502f602f8083022e01dc05e830908be052205ec00d001e017c041801d000a01dc3b28f25017a0c8c09b8b1d150604e4ab887af05e200a209cc077001a003c00a8335009504de02f8083003a4ba4002411780be01dc041801d06a6017c04180bd022e04dc2d28b14826f017c041801d1e4a02f403b813702b229ca09bc077017a017c041801d000a1d947928323035a04dc50b88ff03aa208c5b2413780be02f40418077003a00143b28f250646387c09b411780ee007400287651e4a045c0ac81ad0272387c0ab8a0e8273045c006800f0f5e0074481411794e6285c09c8a2c8107017c0418a73035a02f40a281170b05051602f808314e6)) (q (ReplayFast.packedGroup 6 0x95e2e8800484ab1754002423789ae001211ac4d9000908ce2688004846342a4002422d8a6a0012115c52f0009089e3b4801d07dd08963b4801d1bfd086e3b4801d193d0166316866480ab015402c402f8a6208c2001c003005d061e0c39242839f1d840e742178e66246a105c64d0c8d00f639c803c84031d8411341f982120bda0fac58d018507be1a280b483a3385404441c795b2030a01fd319007d028e67180a283871a5c9a641bd89960dfa0dac0230a4903f63b080fc8367213ca5441b18d323cb20d7c027108506b629684ee82bf0e8c0af41ab981e034a0d3c6ed0765068e2998172833f308406241979c02026a0c7cdd101850626558809a83032acc049417d8efe00720afc1190a924c641289487073203a425394c5060616620add2670111056634a866e81533ba405a8093018a1d8c7ea83d11aea36ac4a9895b10d61f4c08583c5122a10e405482b103ce2e2a0abc119203d00febaa803e801b00344b64153801a271a0a7c00d12dd052e0068f7082930034b0e4147801a0dca026c00d0099046e006811a828b0034918413d801a051a09cc00d029d04de00694a6826b0034763412f801a59c2095c00d15fd045e0068cd2821f0034aca410b801a55fa081c00d2cad03de0068dc081e70034ac540ed801a2422070c00d2259037e00683b681ab003451b40d3801a2652067c00d0f6503160068a5c8187003455240bd801a1ed2055c00d0b4d02760068a868137003453d4093801a292a047c00d1441023600686c08113003454f4083801a1af203fc00d153101f600686c280ef003455740718a321dc46f08947128207540e68ed7192e2e6460a85470af244c464e899f0fe1019e7ef85210156447c41288b10b6501960b9808102be56dc2b3406382a619fa030cbe70401017e45a9091163614a434892ee805b21143489133005901767859660808b2ff47f8404388b6197200ec01d04d501060068c48807f037c062402b801a5ab2014c72f15d9007601f8330802b00341fd400f865249f49f3400d8082007402e807f0e7a00ac0598015005204b4021800f001a29cc91a80f7150900a600a801d00ee017401483d100fe10048858a18802b017403f802900ee0f4402288550186218400a873d005602cc01f800508023ba40d689a50a423f3c02f8061143e08fc3f6406180be01dc02e807f080200a402288611f9e1cf401580b3007e00142908015003a0104774806100c6208c334812b00c9018e0d68e7080bf1cf401580b300e20102022c73d005602cc014807707a200fc002805d128e1a1c007807f080221fc8cb8043035a2bca021c01d1432005400e805d007e00140208ee900c21ebcb928b390916525c5398cc7150623f436b92588057017403f802900ee0f44200801d002a3ba4030802b10da25541e295571caa0a7c49186f91e76054c36a402b8052017403f807707a2100400e8061008a00ac2f685f70086286469f812f0111010e00e804100560adc007878b1fa217e42fb85ed008a017403f80770802218401480151dd20f4442a8349001241340968d0d0e6e44fc5398bdb100a42ccb6e402b803a011402e807f005200547748861260608bc03b904d01f600ac1e8885511de081c10781ff08020d2400480c701863afc020806113ea2e9c4ad812f075e1f4c95e891519e210e489f81c9060e20140a882951126010c61d404580ee06b4643402b8056017403f802900ee0f44200804104ca007400a8ee900c22a0ca9c898d194a121c6d5895512a6256c0848107192e21ac3e983c5253e079c24c86fb069900ae02e807f00ee00ac4fa804512a900ae00e878b1fa206cc015404580ba01fc01480151dd22184981822f10aa011403b83d10802010400e806113ea2e9c4ad805f0fa6018a022c05d00fe00a403b83d108020104132801d002a3ba4030873d035a3294243895512a6256c13b8109020e36ac42a886b0fa608bc94f83c50872079c183805f00ce06cc0028521192e0112033cca512b61f4c1e8929f12aa325c24381070212100406985190089017e35d8077075e2cc414a402980ba01fc00a801d14863fbc03b840100823ba4030805f148e019c01489af083236ac4aa8ed3045e325c520929723724e945244067802a0074521804100ba3ba401f81b11da6122c52087af0369018603b873d0eca1d8c041405f802a0074521805d00fe01dc20080411dd21cf402f80b3007e00140d883e1148248d409e8a4880bf005400e8fef1b325c52020c041011d01163f684988083010400e805d002a00fc002804500be018431c86b505164d9c3d79083001e11fc0e886d72936237c98b80931485018602f8015003a019c5238a27011a0182033c015003a01dc02e803f00fe100400287651dd20f4403392bd12c610e45178267146625c4189830d0a4201f400789b5013653a490b8631098901f600e827500bd019e02f8077003a21f489a806184ea003a02fc045002a01dc02e8a492d6e28d482b831921e9011600e805d007e00143308045001e0384130404580ba01fc3308077007e00143b28015003a01042a08ee90f5e01144658ecd13960f3c0ce945b21e21be42009003145e099c51989710a42230c3168061116a49dc08388fb047e052c3dc8e488083017c047804100c9017e0ad808f007e017c0024065803a017403f80150612) (q (ReplayFast.packedGroup 6 0x1a6055806880c7018c6ce81a3079e1df4051877b0116014c07c809d00a2054e72f808881f30ccc0de8016811702d405984070ec60ccc045809d001a25744aa895b192e1f4c6a0808f293e03bc1cf80f90a2e05cc2bc81f1285d03e62b4913b2421022e05983330a5a03e47ce8d890ad2023c89d8d4102a65bea00bc08b002d068e03189f306660a4c7ce81b703461cea0dbc78728c23bdc078814a80d3052c2b2845b1ded018e6ce8293019e06dc0348c2f0bb21de450380d500a601f409a809d1cbe244404486f900c61f7209ad4f90b3a44ec24284571f9a14da034c0ef1b3a03145018069079e0fcc3bd80b5026a15a49c8873a826b04fc06a807d20060224082c7dd0e16018a034c7870dae5184034805301de280c04e8521001a01fc06280d3027202d40828739276a15a422184652276115c56880890c5a2b9424b8e8d0dfa118c84c41058dae03bc501809d020a49e494580d500fa08a4881944d0036243c77b88610ad2055409a41b79b3a033c14981b7185e068c3be8779018a014c0478385013a02d420081d5009238bc47487d31fe610fc06a8307043e0b6415388a505fa4ed414b8f3d125a129c76f429781065d1414b42fd9f3a36241b541b79b3a033c14980b5018a100404781d51de2051c06294610f0e03c436b814b08ca3bdc89d845708b62b442b28089015609b40db85e70b320bde4ee923b0a2506de09c8629036e23844308ebf1d760dda0dbc13912261c7a07cc52d29fd028e37480a3036e3ed41b180f908650a4e67180a301e22fc4b7a8787090226c210ac333042a0a4a092c5d90156049421942f5819e3672124c3330e7614b40b9813f024b092409242938492347c1cb829303820bd421642f387e627c2178c62d0dfa2e22176c00901b90bae2f7867685d31024174423580de30bc2b281950f0d06fe11a86cc802308dc11993bb000a09ac0df801085c71c0c22942378e1a08da008c01106be5b6a084c109020e0132066c0d30c46013406684f885bf030c0068ed084fb146c58340379bde2e4401b4237846e1b32110c52d0cba0884617878706c615a201fd4f908fe4ed4296859d29f24e8c276827d2b8a063410e803e85bb370cb2489f8823b120c666811c85a311fc32b42bd8a5a422a15bc22d0e750ac60698677009a15541039108855f34b44d1808f02be035214ec26b2bfe001212ec093285203120e6c1d3039a23620fbc3c5079a229c0b1867682870e7c1998929124e2ea46498d490af2031c07d95b3072e054414281908243060404581208197032c0d7408b810e022c19987131cda1cea090c1e30302048405e8ee482431b5c00bcee50666014c14e87111b5a1e7c0a1860f02420e541ce825d003607dc369826f00d6076c00b80ae853b229419987ad11a2359499793190d9a264c15484cd00de5714b7a424f91a21c54265839083eb07d451141e383021b5c028c70b0d9e1f7419980530b0602f439d81bd08c2078c468824f04de0144b0241e38e161b3c3ee83330a0e528426695fb27725bd41808069274d060604980590cc225d4029878b0d5a1d1c494893112662ea46ae87d3030202f43b481e30bce17bc2f58fef1e7a0ffc14c86d727be0a745208eed03e618ac0e986e6853b0164999852d13a64a6a14cc6ad0e8e24bc735926f006e0a2e186870883c736cc049418181261ab43a389311aba0164a648fef0c41016614c8181148e024c55f892f1cd6292434780590e5201640c08a4701262afc4978e6b14921a3c4ba86db0dba078c0e98555039a08460d2872683c70604523828b01262afc49987d3087e11041dd8a3e80b30a2c0c08a4701262afc4978b35125230e4524868f2f7625d40298313061a0c540f186db0e3602445bd8c5903d2084433a8ad510560cb421b844500b108460c08a4701262afc4988d5d00a617bc31441e3862a0c341898093157e24c46ae897b03c60844413864f0c450a6e99a829a8517014c1458765147d0a660c08a4701262afc4988d5d0f3a014a145c181148e024c55f89311aba249c574892f196239ac4948a490d1e5eec02988b50a2e146c2908a4114860a6414e848d05161484521809312ea0a54315866b03aa0dec508811914790a760c08a4701262afc4988d5d125e2cd46588e6b14921a3cbdd897518b20bb437e862b222a07340e987e30c460a6e44e87288533014c0c097bb0126291c55f8929116a1484521851b148214a428b8a49212224c46ae892f166a1a3c4ba80fb0516123462c8c5705da1bf431581cd03aa10dc3f8428b8b322f842f3906080bf2afc49488b50a52424449987d3126235744938ae918721a3c1bb823f0d22017c5a996eb1139017e1bb823f0706017a0c0c093030229244ba80530e8e24a4497892712622f9c7358cb1192635747858a43052a1be414593250d9a02fc3d695892efd0a569358727061a0a3c24a86210bde19d43ed862b012207548e59682851f0aec93584bd096a472c59e428b8dae3cfc37542878a364acc343405580ae0152140c52d1df9000e192800283df00740f740a39932028a0d9c9c1036509f62d585e284f716ac30e42778b56177a00cc5ab0031005e2d5801682eb16ac0ba42758b563902137c5ab09b500162e5800484d7171400242678b8e0012130d4d90009097e2e7800484b7174c00242598bae00120b5c16b0009) (ReplayFast.packedGroup 6 0x29a00dc001000a0604029866100362634534876506460f4401b812715061d0c29085e91252249c62088b5192633bc1a481e5101a44c4228813f8e4618da01bc001000a060400d8a6907a2014c75282ff006e14b4136806b017204e4055899d143900de70e8a8280370014000801b024e1d0c4948c4102ee1c2c0c08053006e145c290806314ca568c1344037806e049e2968124806f1c2c0c080530a8205dc3a18929125e249c4988c39188221ac5fc8c931aba2de464480370eca0c8c1e8832f134622d41a480f501424e2404b8a2f00c6568a07ac62f0eca1f3c39187fb109a04fc17340378e16014c532880d091a4dacad1822f1fc61dd4515401b80020014752801b0a2e1cec03580b900a6149c29085290e621cb47748661030215043508abf1252249c4988933187231044358ae91aba1f4c5bc930b01ea02ac01b811387a233bc91082070f961a4442487fb05ce16b46c6921281eb2de45328a5507a233bc4d18ef5040e049a00dc001000a3a94330818100a61e2c2a080f50a5a09b4035809f017204e40558741125231045bc89330fa624c46ae8c391dd24c2c00d872b0eca00de5288a15003200da055c96b1de6280a01bc1d523e6020c055401b8e8224a4620930b16f224c46ae886b24a222d431787cf0e461c3c3fd884d103a052c4948c4116f222cc52881130a960d2431f82990c3e00dc2f5801a82270f9444e811282a318bc0ee40f5800200147528ee903021d0c4938c9302a2014c0b98097101a123407a415180a601ac04f81510eca04d2035c73b0e16014c0fd954b28621b54035850504dd05463a18929116a18bc9288c41261624c46ae886b0356014c2a087cf0e461fec426813502970f441738349027f38bc909413580d22992093d29f03b904960de84cb049e03a43d684a72926166208bd17902ca0be207ad36b0e16092c075c07d0cfd037e2de8b37048102ae98086290aaa0baa051c1cd0c55021e679808e805b0f9444e40198db634a2002c005002a471c1158019010e02d200cc22b0ec205cc04b8743005a249c5cc8c931dd62f5c7ab86f9091a125c6a295b0800b005400c8005016a02462f680879b32004a002c005003200b42f687610e86249c5cc80130f261be46c68a150b3a2b144c5850b04f6021c031cdd304fe1cea016c5ed0ec22ef47d64019800a000412b80190bce00b4031808f012602d40ea88852331018e00080050e86249c5cc82570032179c0168fb11b1a2852016c25714060af489d829c803713ec2da40198032099c135859d230a44ec0a54005802a033c0028257185e176c76682c9005a1d845de8eeb0df250c2002c0cf002a000476687811dfe0b5c4c38005032a062c3b08569227612142e4801b08ae018c64380b480c704e400a87431d1637ac4938fc50df22e64b9380f523120ab2016c0b5001a321a002c195031615a489d8004803308ac8a7826a8003018c00c8fb507e60fd42ec80a3000203bc17a802d0666527c1cf809101f602ac04b8d64815704e43a3892719264e240294091872a0e5c212910303ae0a140a8402d80c600647da85d900020bd47b7802d00d229542008a64805b018c00c83cf1f6a1764051800105ea04e47b7874712661f4c4938ae9125221ac61c805309ba10e421d8091130a2a0c52a8a651bca074c7e782e106261d941e383c509f20594016409180c60bd4034ce1d00a5000600088a300d1022e1ce824880d3006400082f500a63ed42ec80a300c604e405587470866249c4988c931aba022c03e86ef1f2a041404b8f0b00d1022e1ce8124810717ac314400180320bd403183cf1f6a17640518001071a04e4713400182721374041852d1f2a10cc04a8747126230c400089330fa6249c574892f166a32c421c843b206a0c4c0ea8091127a21dc50a82f1097a3f3c50f848d19a900b60f3802c81071d1c4988c31000224cc3e9892f196240d421c843b062607540488877098e2862040c92717322f5a02fc62d0eca100402f40699c5e287a032c43706ed0066031806904ae30bc2ec8ce30de20bd409c801901de27cc179813500fa1d1c493893115d2357408293172cc1006617a8069185e1bc43548ce300320ccc07c8f9d0156019200cc08100d2018c67182f502721d1c4988c31000235744978cb117f239ac2ed81db009230bc37886a91b3a21e412b808b063e4ed400c80eb022e020c093808704c604fc7c780df06da07fc16387bb0d9e052637c8294827f249c57482c50da61b3c89d80af0ace03ec04a83791c4a0e32093c5131b5a535c1539430822f4ed438584a728620a9c14440eb8156049c2b380af15950206031806919c604e43a389311aba24bc59a8e6b009230bc37886a910f215740408d65022e09b4075828106aa123422e84a70d9a020c37c88a10b523924611411780c601a467181390e8e24c46ae82570c4217a44a8408b86d608641b5821f029101a6a30917d0f0e03c417a811700d2228c045411785ea014c8be878702721b5c6ce80631ede1d1c4938c9302ea045c28b8173012e0aac09f81f100fa05542f49503290505d68be87870dae04e403182f51ede1d1c4948c39124e324c029846502ea066ca2c8e1d1509066e5418f0b152d05d68be87871dee115c89d8ad08117014ca3080f10f0e45f40db80690296115c13682f7291e021c0ec81750335))))) (q (q (q (ReplayFast.packedGroup 6 0x52cc40c81c1059d00163b186048003006c002800f00021ba401b804f04da00bc002800f009e09b42968001003600dc05a86e90126031475280310b3a01ac2ec86a9007a5d54b2a406b809e006c0008093001e001405a80c500621674752826d0a5a00dc374917d14063bfc0718235007a27a4b0a404f80360004002800f00d600de05a86e901261c2c01b86cf0a5a049439d81fb018a3a9401880b90b3a280c02782a7185d01ae044805300d3397c04e403188020f44885808e805f03a423f82d10442023200dc001001e060400286e900361ab43a08929124e24cc6208ae919261f4c017803104da01a41e89221050611fc24080e900d600f43d18f4280d706046208cef16f2014c2a080950b3a1004004885701ea441410b40698d5a1d044948c4116f224c46ae892f196239ac374805314d60a5437c8faf017d00c635687411252310449987d3124e324c435805300620f446778063022607fc87e9071011a11941328741126235744978cb100d212fc25a8a85092a38bc0b640319a4229aa017c18100a60c7c191826d14d63c2cb8b401b800a1ba40078001030200c400d83d1006e14b4092873b1d4a2efc620886b0506120401740378e161b3c3ee8105240a1adc9b5894502e233dc0748bc6803700040078031000a1ba438586cf0fba014c6f78069012e299439d8125003654f40fd8c2f0bb20a9c13785052a1500c60c0831f1dd20c8c0de8134805f014c3b2870b0fba1b3c137829f0a0e337c1e2401b92661f4c4948c41000a000400781810f0e0f3c1a3834903fe031c32c8a030d6e26a418a8a2a80330c9419c400f800a033c6414005803600dc03b800f000200140c080b500fe014c018852d1dca006446f806b0b3a27e46e182dd13ce10f44f482cb005d01ae717808e803300140008181003601fc05a803700ee02241e8832318820d1c103801880c71d940b194cc803300040c08c3912c221ac316832300a61d940699091116a00640534031811218b41e883230eca034c04e800d0a4222d4412881f10fa23ec4588b23257a044c506896100621b6c44e85550c46069424f8c58806318b441288b1116a24348fd93530e521f8c26f85ae801f006c01b8089000200140c080b507a201fc0298541018a100403b800f013a14b4752803110be21f49f38d3f01f6023c5f0859d0c2612b2018c0b5080218b41e883230eca034c620886b116a00c4085400f8112031405a832301be100431683d10eca034c29093bd029e4d1c45a800f030621ec428823f11f607e408389150692316406e87fd034900de002801b016a01fc0008181006e20ec42f887d118a02ac318862f0e1601ac0938177013e083482b877507fe08bc79e936b16c2018a04fc00d013a198402980ed26d612347aa406b816a06041e881130cc2034c0628ea512c64f9c77a81dd020e027c04e852d00d502ae00d8005006e237c08b80aa80c7018c39c839a822f049c00686208227100c90740ab803600040028181016a00dc43e885f07a20c8c0298765018a10044b18cf11a7e10e448a81c9011e0c342c1870b1d4a02ac428886902160f140ae829f0d9e50c43bc94f48157023c330832300fe15041a48347018e081c05580c50eca0274290934705da091441a88008193082c33b40378cc200040028181003602d41e8832300fe310443589a3068e03540ff803701da049c02987650e1605dc9b580630e7205cc0d681fd1e7a01d614f880a806f00040028181003601fc05a832307a231041a38207041e21ac029876501a60314200810b078a0a7c01b862f0c7e190438587d50daa1304272403790d600040028181003602d41e880530eca0c8c06284010216310403f80d30a8222d4018c16102ca10041e885270b5a0be460c919680370004002818100a6150400d803714d22a5c3b2832307a201dc3a09221125224bc49389311266310443590911cd62cd45748c931aba1f4c67792bd022600c406483831a020afc159840303aa01d41e5857d1002484a064ccef018e0f444c68053022e09b4074814b019228742ce81191899052e0f284b70dea0c54108411783ca263454185e9101a44c425b87b90806415a018d2bd07a20c8c3b2898d13a206e429481170f9600c433a82bf00e9045e2908a830eca077c0f08673079612342d68dc3134d00c637a869100620c72089ca69188233bc191898d05fe296407a91050012085a07ac3d106461d94620886b212222d4677834922f20f1429485ad02c207846c6870f10025c8a053c3230f961f5442483db0aad00de089801b000200140c080530a8201dc3a08929124e24c461c8c4110d6324c6ae8c85014e1d9419183d1006e4c2c1a486310c5a5c6c07a8165019202848bc8a1f27120ffc1d188fd29ba05ba053c001000a014c0c0801b00ee1d044948c39190a24c46ae892f166a32c47358c4114d63224041c62d052a1bfc053403783020f4419180530a82310445a8cef069214a429382070f961c3c40080370e860f4449889331aba1f4c95e843b0806020c33a411380023ba400d80050302014c2a080770e8224a44978927126224cc61c8c4110d62cd45748d5d0fa63214985811702aa1cb429485270226052a08bc72b0c5a18bc5358a5b10ae5adc1e8812d122a045a0aacc3900a622d43b2814b94a229ac12080a780320bc4051403783a6) (ReplayFast.packedGroup 6 0x2c0298001032e1cfc4988d5d00ca3b940de80170ef6261c42c8e25142d019698b8a728097002c0bb833300a600043858d6500a209d43bd86f1130e0ab436a84610182039440c82d4804f002c02980010096263453b8a5905fe29a43a1851b0eca0ca44948927126200e445a8ba915d2357400485451f9e193c3ce8027089207ac09f404b80160004025805f8016014c28d8e5280970cfc0298981032e294c531873f08020ca43b28929125e249c498805f10d639ac6588ae91926357453c8ef50f3a1c2c117936b091a203453981c528264cac14f828f222a3d7c0fb40278e66112c0324023a382032a010c3290226258c1e3816503b9004e7f78c9d1479002e06780270026008403f800b0112008c000809b002a02d42038e55071225544ab895911e23afc7358d5d159d004e0058077004201fc04480230002026c06780150bda17dc2fc8107012602d43168763080e395419183d112aa254c4ab882311e221546ca886b1cd6147428f896112ca0f1485382e50561002e0118021019e0054009800b123e024c35b80d52736245c3e990590169004e010801501ba027c4aa8ed7004201fc000809b1dda012c04f895510aa0084009807f0002026c04a8093002a02d420382af01510256025809f12b235744aa8c9712a60084009809300fe000404d8015013a431c28c87ff24aa02b428c886b0126034c05a91792056447c8b2862f124101561e880b48097008400a80dd004200542f6800d012a027c4ad87d312a621ac4aa88550026024c03f80010136245405a805506460f448bc825d220a0d1c1e280d1256d008e06786f90046012a04fc04b0042005404a80dd0f29025601080ad0029015604980b51a5a023c0af80f28097008403f80010136005437c86fb0e06004c025809512aa02b476b80150042022406e80930002026c04f8eed0042024c00a80550151027e430883d0112027428c900f24aa123404f8689045e13240764095802a008406e80010136012c04a40dd8ec602d204ac021002a0254056c407016902563cb801480ab0004010809b016a0abc42a8af28097024c381870101a617b42fc878d0f220b8c31180b50fae0f44696905b02f6011c21c89150fe61c7438d84771ea631ca009c021002a01fc000809b019e041c8118107002602d2010c0cf0042009e000800b0dd21e045b5819907ee0b4c38c40238dd21e045b581990d9e1b341648b4100dd00860118077019e0054000804b0e8230740568021004e291c777874112522ea462080bf125e39ac2fb85f901ba1cb404a80552396151206ec92717324cc43ca40bfae9653f202ac2bb25e1009e00080150046012c0678077015a00843a08c1d1dde1d044978e6b214e24a461c8c8512661f4c4988d5d124e2e642fb85f9004e17dc3a0892f1cd6429c4948c39190a24c46ae8a4916f6015404a80a280433a743a089291872321449987d3126230c44938b99125e2cd47358c41183a29dc53c8a41020a038c8538c89124a08b4529848d1dde179c2fb85f90b3203ec08c8a1703aa342c09d87e31df20082056c001002a008c02580770e8224a461c8c85124e2e648a490d70df62a5c055876314d5012e0118077019e005400081070096452474e404b8e7e249c4988b991aba09cc08b4023819e0004011800b123e1a2c35b8741009624bc7358875004b1ba436786cd128a56248384023977a00540128e5514d2009405f80cf002a1a8439f8e9d125230740838c391882008c77786a10e7e24bc73590a712522ea4056878f0156582a056c5f90bee1e54396960b29fa1fa2013c0ab015a1fa2012c0bf019e005437c870101ba02e439f8929126231044358d5d022e009452386210e0617e43c6879105c6211c0538a68804b1cfc4988d5d1252310461c87030e0204d436e86db0146008e0138023004a4e7c4ba41358e7e46bc49441178e7e24a4459817d020e104400985ed04fa48942c881ce81bb005438187010df202fc0678743125224bc4938931126631047358cb115d235743e980dd14b2103465d8107148e57947569105122a08bc3448139091a12d425e93e108e2008206ecc41187200543818701019e1a8406e8979022e28f40558c890f1a313c0e68628822f033c00a81070026294206ec7030e02103465d810701ba1b7436d871b087e0734085c1ab12e9037620686a11872198406e4107a58a096412a8fb51e0102fe00a8001017e5ba2082ca730e7e17cc60e8eee81c7260420684af0e821e541de85f9125e24cc0be8e6b0fa6290485389150fd102fe000819714ee005405f80e314a602143818701130224c46ae81050dba1b6c051410592623574a818a2d02be38bc50b40e3800200543818701130219842068741125224bc4938931126630e47358ae91aba1f4c9f0862305361c6c06ec1690e061c04a81872927c20c4c1718079105220dc49b8245260502fe539873f21e624c205cc68b18523322055c6a1187231046448ba918de10449968c3d0cee1d3c3db94fc814f0c8c1e8922319dd029628d94fc813f1464069812f018a33ec8e98831201a041c0a840978cee188c2aa889d08ee396204ac30d0e4d01ae2718d54809f07a4121402d957e24a46208c390c46029456a8dd5005a4a8201eca2d2d921dd201bd3b513fa4c82018c265011900be3f1889d0e41006e28d8ff6801f)) (q (ReplayFast.packedGroup 6 0x11dcadd801a8053258410783e31d9d009e19180b48033002c0008053002e0604001807f003e022404d851b01a630e45d48c4112c2029400d8b0f0a8a155c3e3846f003201541a340218112026c28d80d3018a0c8406f80230042237c327879d0c46009c27c80971766006a013c9611742009a010c09b0a360c8401180df0c5a034c61c8ba9030e226c4b08b0f0a8a0f4444e81af0f8e211411f82a4803f002c0018001002e0604029809b003e217c46f890d00420e4c98b809c8043014c04d851b018a0c8401181390041008e06c83e52485008606280530f3a193c190866100fe034c3c589b7214e1fa200fc053004201fa001c00b002e007c00181810046014c3a180290eca29a201ec51b1afd00a64978e6b00a624a45d48b63014a2a5c4988d5d0c9e130c28d854500ee1e7401486330c6a1bd40d2804a8053014c28d89d114d1008e02f800280432ea477640038002007c3a189311aba24a40058a7711fe29e400180210c9e014a010c0010016014c4c08017030231045318cef01ea100c10385810f3a19d2001c00114ee007c53c868f11fe005c3a189330fa624c46ae892f166a000c1b7800b0302014c3c5802103a624541f286250f3a06e42f780b10eca2742010c0010016005c0c0801f0e8624a402980210e5e008a010c9291262357453b80531872260453c868f1882322447f88b513a20c9c327892924a224c46ae892f1cd630e401086db0f3a260c0644021925e2cd449488b309f2155440b8691034a059c62c844d0b6d007e0018017001606040298021003e1d0c01c893101ae357450e93171506057c33e401f804200040058003002e1da4014870b01720604029874312522ea4052801b16c624c46ae88b3188230e43c58c8909f215dc40b88a9003e1d9401c864f0a8a1e7430f846f05f6179c79e824f0129007e3a189291752029461c801f24a22b3419381af0a1100860008003004229da014c78b0a2e049480040218002005c0058743124e324c4978bf900a600849b5848d101a0e4c5394021845e094401e4003802e002c000818100a61d0c0858929125e249c4988ba91cd62ba46ae800300ee008428d80a50052579452c8a970c9e1e7412084c30cea010c02881f325e101461f187f51e09010e8488361116900a6010874312522ea400d80a50a3601dc4988d5d125e2cd462080430e561cbc985864f09861514019846f0f3a08f45fd8a5b081208ec014402180ee1d0c4988d5d125e2cd46588e6b1252310461c8a5314ee29e4013808280071d0c49987d3126235744978e6b1252310461c892702160604029878b0cc21c2c010851b14a629dc0cb800303a6245403986248007149c294851b0e6a1cc4574879d0006429c31085ef136d000e0138ae909f2155434887c105d2000c1038101017605a2010c18100a61e2c010805100a61d94534874312522ea458f40bb8dae1b3c3ce829f0c4608ec3f540518cc21d0c4948ba9014a24c46ae892715d224bc08580432bca296432785450f3a26dc09c8e6b0097472c3f440438e8624a46208c3924a2007c45a8321033e3224019401f8e661d0c4948c411752006c98592510c5e06d41a5863b003d0086085805314a629dc010876514c500860c083210cc21d0c49987d3124e2ba4494886b00a622d4928862f0042298a013c20f07c6372a010c3d10802008477a402391fe16fc53140178016010c0118027066606f43748016804f002c0298001004e026c011851b018a02d40a38401009602241c0868b00a2035458d8239062a217c4318ba917f21514856827880a3009c00580230dd2012c04480c5016a10040298765028e000404d851b044641c4ac484650da61b342a2829f0df222dc45e8ba910d239ac46f83c51ac6499a025c0230016000437480368047010c00580530002009c04d851b067e01fc0288333037a048403b80891dca005c4c3877b10b2012c04780d51c5e238446f88f11dae3d4c49c8b530a8e080c01140ad9dae0612025c39d06660d9c025968c80a3002c0298001004e026c03f851b00a2022405a81470eca2c72028c0270016000404d80430e16014403e8f890cfe1a0439d84a902e24caa028c26500a601fc09e81391dda13cc45e8ba91dae32c446f8eaf097e18ac246887715a21b6c26087f880870004013809b0016014c04e80ad00160cfc05d81e3004e000404d809d001a014c02180c101aa0c54358805081835f3404280c706ea022205dc027013a002c02980010136010c3748037015b4ba404440518fa24c5a025c0c703fe151c5d98b528087009c03f80270016014c000809b07c20272013c00b00a60004013804b06661ba439d80f904ea0144021808d0701010ebe68223008602ea054c39d0f55027e4988d5d262e2a1204ad31714c90216199839d21fd012e00580530096146c00080270dd200dc1c0868b1c9e1194838806584460232025c0010016009c374803700a62604529818914f22adc4978927126239ac6588ae91aba298cb298ef52f0a088c8388465096a19ac14a40378e161f740a086cf02e24dac22e9589006e4812013c00b004e0ccc0328085126235740258ee5037a005c3bd898710b2308a025c0010016009c0328a77010a24c46ae80530a3605dc541804b0bd232a404a89a680cb017c03240958392050a025c00b0096160a032c0270666) (q (ReplayFast.packedGroup 6 0x4d3a06cc00b05cd033e00094268197002cb4f40c9800257d2061c00b265903060059036817f002c30d40bd8002477205dc00b083d02e600588228163002c41040af801622d2056c00b1f5902ae0058f5c814b002c4ae40a38016328a04fc00b1739025e0008998812b002c3ca407d80160f1a03ac00114bd01ce00080c280e30004526406b800202f202fc00114f901560008aa0809f0004554404d80022a22021c00b078900f60008a9a805f002c3b6402d80161dba00ec00114dd0066000800b003a00040218019044a2a8200cc0190302014c021868f0e8224a44978931187239ac6588b351aba32144b08082803300040219369003200f455040198016000402180770e8224a461c8c8512661f4c4938b99125e2cd47359369002a006c31682cd00321044311867510660134c128deb214e1e540ac802f0bce54ec146840d005a0f944fc804f20ee46aa026c00b17ce494c11386e28097002c3a089271732080433684f8808704e4000800b008639f454d40438016010c0c08be90002010c0c0804b00aa000455f892719262ba40298a89101a12340264055817a5322025c0010d422afc4948c39125e32c4021818100a6006c51c95f30e1601540e390b90e6611940bc80c700be01f44b5804a80bf00044938c931512203424680ea80ab1c2c02986d70fba1b3c26080550cfa05c403e868080ab000400588b316ae2a22028c001091a1c2c4938c93125221ac0c080531512481436a8f55053e179c79e83ff14de002c1918b7c809b00049b5822f04a200ac9158a5e80870004005802700862aa45f48a9c8087009c021804d02721d04494913514d10136005802717d2010e000800b004e2a6c55f8929124e31044358b99265a31bc2088079109a010a025c001147207d47b48c2c808700040058a6f2bea029a020c00b0dbe37b201ec00b17d100a600584170252306c0b4817e804f00040138a4680370004005801b00fe030ca28809a804b0fb4107925e8037002c00080250002002c00e801b005200e63a1892900672f9c10d401b801600040c78041126235744938b9912522664014801b00a602ac00a401b801630f44598c41175230e428d8039014a006c3ce84c31c9e00cc3f0846f15ce497436283d9103622b412640298002009e0058dff149900965208a7717d229f2011c001001602cc061800d00e2027200eca9b260e291a00cc00b0e0e5c2a00bc237037e12ac0748d4504621cea005c0010039000e3b190ab0252413419484170635000600080230136000c31c800b002e06043b480250dd20064014883b10fa227c46f890d007a012c15f831300a61e7405a802707a20c8c3b280890a36490c0898439176223bc06883ff011e214402186351041012e01187690002002c00b80030c7200943748019005221f444f88df121a00f4029809b1076060405a808906261e7401383d10646146c92181130872035c06883ff011e010c1508205058623ba021c313009a110c0749317013a0464a27839b01aa1a5c117820904f100f60298181013602d401e83d106461d9428d80d300861b9c27184e10c564c5c31085450392075404e85e7116e023c772811910d2221c2db815d015e1b3c03a87ac8087026c05a80890f3a009c1e883230a36034c921811301ae188c051833d0fae011c2388697097d00f61e881d3014a03640b080ac8053002c00b8181004602d41e880530006000404d851b175231042a28465166241c2013c64f00c621a446e40258046002c02980010136146c00b8181018a0c8405a83d10802490c01290d910be21f446f93e7257a044c3ce8675100e18842f4913e804b002c02980010046026c28d8003002e06045d48c410a8a42b46e540238002005c00581810e86249c649892918822ea400180530046009c28d927b0a8a119401286e920e207fc6778347079e2dac8be8029007a29949b28a15023213a413b818d032602bcbbf86cf128a055c4c940298016005c0c08743125231040018ba900a6009c28d854508ca41c40ff8cef003229aa012c017001606043a189291752014c013851b0a8a11944988d5d0c9e49ec62080bf0046599c4938ae9125e2cd400c80030f161ba4838811b03fe33bc1a383e3004a29443ce83e30072034432782410e9e4c5c3158f3908621cda012c743126235743ce89291752146c2a2803901a249ec4938ae9125e39ac52d9317136e00948e58554804f005c000800b03021d0c4948c410046599c4988d5d125e32c473580190006014c53c81890dd2009c1a381ff20e204740a48aca804f002c00b818100020f445314023802e002c0c0874312661f4c4988d5d125e2cd44948c411752006400180530f160c7c399873506420c8c1928027017e00e493d8b630c9e0d042a2846500521e7401182db061a4a7c21c83ff05de056450f809f20e20464a2781911be900a63278a5b0f3a008c34a81b8804f002c00b8181064600045314025900a19dc086831680471d3c058924680431d0c4938ae9125e39ac18889b70e3d007e03586e707c63d8200cc003002e002c00086e90e161f74ac48e3d0049000e000800b00a6005c0c0800300fe007c03b802106de026c28d878b003221f446f890d0c9e1e7401381d3122a0f94011844106460f72013c0530f3a193c044804301a6009c3f180290aaa06940ad40438db6) (ReplayFast.packedGroup 6 0x1a5404b802700a600f455b8929125e24c461c8e6b19622cd46ae894f0105007e004802700960144356808d0e8224a44938be715d2324c0ae803f281a00bc36b81a72776195c273801e807f0024029803f00620172028c04b181a24a45f380ec8097002401380530d5a1d044948ba917ce03b411189bf005e1b5c019c65d08ca2ff4019404780ee0106739810e80732f040ae4033a392298a018c009073e0ccca4f89f301de08740a492eb02e615a423f8110804f009c02a80eb009d009e00a802700622644535841b0e8500c60138fa912fa1a5404f8041029a103c0254027802a042c0138fc5013d009e01380210d2a1d044938b990df6033a015cfa91455009e7d48a6a804308b400d401fab1204cc241401b9aca0022009c741124e2e640718fb080170cfc004c0090016004c059801980d6160a009c01b002618e4005878b012601cc0048661018a04bc893885500320f9a00dc0130f16002c079800900161adc61486f9016a002c0498073226a545200cc03310f9002e35680190e82249c4998b990fa6002c51380190302293c03889af2c165a643c89034801700640c08a4f0e82249c5cc892f1cd624a45f380270036290c00580190302293c0ac807112ea002442786f91efa038408c87d88037002400c8181004e1adc5278741124e2e6409f89330fa624a45f3807112ea006c1238f7d01ca493437c89c103663a04a57819d0185006e00c8181149e0024148884e80331ab401c8031009a1d0c4938b99003601d405180390056017c018804d0e8624a4620801b00ea0c84859892715d24d7c5d48121012e006431c80090cc2007c010401b807200c402687431262357400d804f262e014a00dc0390e86249c5cc801b003100c635680390056017c028804f00a6011c03a8321003218e43a08929125e310473590b303e600c483d80970dce2af2018c0470e82249c574892910d6310401c80750642006431c80090cc200740ad80bd07a200c2028c6ad0072011c03a840d06420024015805f012e1d04494892f124e24cc6208cb117322ba43e990b3220a052c04a8ead0df20b8c117855523e21a22023c03900121ab40238393009d011e01c80190e82249c5cc801a805700e401580750642006400486ad0e8224cc3e9892715d224a44358c410c72198400e815b017a0f444b1803199de20bc021402b8072006400486ad0e82249c5cc80310036013c38580510d1200ac1c58bc68063002400d8127009d006e004801d020226ec72a40098182014c02c8063001201cc069812b0112031419080310036026c31c889902c2251c4a4894d020e050c319863510c2325c73587d301a2035c34886f5104e201402380610cc60ddc9f9840b05d2134c08640618c6a01ec109821700c2411203dd24d2836018637e82e8808f1b7c37081b4806300240448697018201640318009018a0c8404480d300e6014c030809d0a4202840538947129221544308ebf1b2a02e4735807b285609049af86330c6a125c40a8031038619d4084882b0f8a4fcc1098667283500c60ff807f011201cc36b86df0dc2197401880cd08ca20b40d887df008e12e2018c1ff042600c432c40a780120304029807311320162050c62d015e111a030c56d0a82030402c8063001203141908073025602d489a840110be21f421d90670342442c48a810705da4efc89f400980c2030402c80a100c6018403a80550182016419086952442018c030807500aa030402c8321156e249c574824100a624a409a886b1882025c00e815b017a029c004823f022902c6316978f015f02c44a040638182014c03180d902a60272050c3d10039018e060805900320dbc02980d900c2015400e804d0d2a2adc1e883230a424884494892f124e24cc0578c4110d632c464987d30dd64974031811303fe19742328151068612ec2fd80a102621fc206cc0c100d63b92030c0c100b203640608ab700c224a2060c0150182022437d812481d7032404f40c1802a1ab43a08929124e2e6406080eb00a9030e06186772e6215520a2c5ff00822362070c6e10e420ae401640d9a27229aa065c16512d1008e011809a81832f9c065402984b601ba012c0bb0051004e00980250d1601dc0358aac804b006403f801300a601cca3489470db2024c012812b24be081c03580730db2014c060808929920002060c05300e651a44a08869129239ac36c80d30c5a03d49a980b5064603043e586cb10920362009c01900fe006c05980730126111c4a08b99002600347d880b4802701cc059844712822e642b680b5028a01cc19191351caa101c7d8885f10fa14048cb8daf01c2002439b400b8016004a053c00b014d000600082de807f000401f416180160a1a033c00b00cd0576000903c82b70004847402b800200aa0acc00b07e1053e005814e82af002c2584155801637b20a8c0012c75039e00580e68297002c0dd4149800251120a2c00b0821050e00583be827f002c637413d800246ea09dc00b1b7104de0008252826b002c84841258002051201dc00b0075048600095ca823b00047fd411b8016530208cc00b23c1045e0008136821f00040f7410b80020742083c00b175d0416000944082030004ac040f980025ca207ac00b289503b60058cca81d70004b1b40e980022b8a072c00b2de1038e000953a81bf000408740dd8002)))) (q (q (ReplayFast.packedGroup 5 0x1041eb840502c601f2026c005001a021a024d58f0081011600280d28083001403940098152002201fc0850011002e00581e2807b2754004403b937e002201cd3b5001100d6a068008805705040044029af9a0022013c8190011007ea7c8008803b52cc004401b975a002200bc3330011005610e80088027088c0044007873e0022002c007000a014c0098e1d0099004e00f803d000b001c00e801f009e004c06e80050d5a00d4027400580ea1ab40278017009a1d1c494892710d62e64574935b23ea0014094904d0afa01e440e884d0029005e3568cb5001208b403a86ad009e504c3a38aeb1959004e003804f002603240408dee8027001c356804f003a008400940158652039c0f382a3056a015c244401180120e74128881902be53140248215023d001e0058041003e001c008874312522f9c028802e802300e40058009003e001c02086d703c6050402340078e8624a45f380150d0e5af4004801f008200443a1892917ce0054015802f0dae050435686df0d0e0b045d4851b06a222cc00d8006802b00e40048041003e1b5c0a0874312661f4c4938b99183a005400b8fc5023600fc37c81bf276a02ac05282b705c6261401d40178042005c37c80ce80371d0449987d3124e2e6420d8a2b027e0c5493180fd0289004635687411262357400880ff00290046004822b0082006c7e289e100221b5c78180f104b615a423f8655276a009a008c009003e08ac020801b0282004411b86ad00521d0423f8927276a2e6415b8f7d015a12ac37c85e70d9e05c4341865301ee0114164810504cd014636b81e3006f00dc00440478fba1c2c367804702e248149b54029801208acc1089b3005215a2025c08b001100ae4c0802a808f00242968f951aca1b3c4ea81712989010609c8040801f003c0044045801206fc9da86cd04661b3c022806f01d20aa405b836a808b06fc0b5961704c100fe08e945e807b01aca6440398e8624a45f3802e806708ac00d402b94fe106c5314011845601b412f8010804f4a2470d400780161a1c01782c10a3602fc594857700b62004457800701b5007e00f802700aa1a543a389311aba04dc31540278012009c0298047007a1d0c4948ba917ce00bc36b802b044600ca015c02700a6007c3a1892917ce00bc36b8687124e2ba44978b35007201ac015803f1dca170408e86f9087a307c1ff8116807f1d0c4948be701f201146c6403d8012011c01380530d5a1d040aa892912621b5c5f38d5d0c42011413693b505a2019467b401f804e014c00f809700aa1a54035803d0e8e24bc49389311cd632c46498d5d052a3c2c37c804d0dd6170201ec01f00aa) (q (ReplayFast.packedGroup 4 0x31405a8147002e053ca74804f03da18cc0654009800a022434b800d0136002400380c50dae004c06a8015011a0c5411c80530cb2195c0ff846504f220ec5d491c88027002436b800d00261974ac486d3053e005e0028041000e031405a814707ae10045fe9215008500560028089000e031406a82390d2e02cc09786fb027613fc04a400d808200140038103000a0034004803b011e001400380c5009202d2006c0050082001c081800500121b5c0098cf7007200ec0478089001a014c1368068801b00140038089016604bc37d809525ae2562004c0050082011406f805300fe1b6403b8007018a022405a81472f1e0f5c20094e90162251c4a4894101ea23c4735886916a64d4c02181e10d95001e0208005016a0134029801501362ff44a38c97107a3b5c28d80890d2e003400b873b0012027413a84971a9247242bd80c708ca03ec01492eb01aa023400383150cb602640474009809a00340049319011a00d200ac005008202d40448697001a005c5db826d0096005404e80d50062023424b808f0cb2196c36b8465231e433c44f404d800a022405986fb000a0492006c041000a037c029808900fe18b436c807706de51a44a389491296325c7358d5d1306014404e800d009a4d4c9c4827100ce04b43f84051800a01ac77280de809f) (ReplayFast.packedGroup 3 0x162404d4009800e0014020800900061c2c09e813900fe014c3c5800d000251a43bb801f1292252c0478e6b1aba18ac394879d03960a2a001c041000a001c007803f018a02cc006943b000e0014020800f016a0f5c01f80c501660034132802d229653a488c894712821c0c38081a910c22e64434857d00f2207441b8002801f0014059800f008200240028147018a02d409c807f001a0994bc7914b128e250438188f110c22e64012400f800e009c00e81c122a20044007400d8082001c00286d70db200ac03f40098cc2001e0268053000a010402280890d2e0024006809b005e2524735898303862504434851b000e))) (q (ReplayFast.packedGroup 2 0x3140a38417178a21fc43e887b10c22f9c5cc83bd017610ba006c005008202cc05a83d7001a008c01085ed0245003600280b3012200ca004c0090032001a004c041000a02d4059807f0006035420383d702ad000e00380030e16002435b801b1eca06cc7408457007a120a004c041000a01fc00180530012) (q (ReplayFast.packedGroup 1 0x14c0008007000a010400180d5062a002400680b507263f1c0624009800e002400680030dae002c0238036801b01040228005016a000c06a80b3001a) (ReplayFast.packedGroup 0 0x2800d0012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470730 : (runProg 6 (evenMask 217) (s2470730,get4 s2470730 0) p2470730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h44 h46 h48 h56 h58 h59 h64 h93 h100 h113 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470730 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z847,Z4004,Z847,Z847⟩,(R u32 Z1535 32),Z2398⟩,⟨⟨(R u71 Z308 71),Z3617,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z977 u28 28),Z4123,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1736,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z480,Z3791,Z480,Z480⟩,(R u71 Z1155 71),(R u7 Z1978 7),(R u56 Z2814 56)⟩,⟨⟨(R u6 Z647 6),Z3917,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1349,Z2197,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3467,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z4029,Z884,Z884⟩,Z1560,(R (R u48 (R (R (R Z2456 u40 40) u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3654,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1009,Z4156,Z1009,Z1009⟩,Z1772,(R u56 Z2658 56)⟩,⟨⟨Z519,Z3840,Z519,Z519⟩,(R u57 Z1220 57),(R u57 Z2076 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3940,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1405,Z2265,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3514,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z4052,Z916,Z916⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2551⟩,⟨⟨(R u65 Z409 65),Z3715,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u6 Z1077 6),Z1852,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z557,Z3873,Z557,Z557⟩,Z1275,Z2117,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3960,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1443,Z2317,Z3323⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3575,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z949,Z4076,Z949,Z949⟩,(R u65 Z1684 65),Z2594⟩,⟨⟨Z450,Z3760,Z450,Z450⟩,(R u7 Z1118 7),(R u6 Z1915 6),(R u56 Z2768 56)⟩,⟨⟨Z590,Z3897,Z590,Z590⟩,Z1309,Z2161,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z798 1),Z3982,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R Z2378 u112 112),Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3427,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z4012,Z856,Z856⟩,(R u32 Z1539 32),Z2419⟩,⟨⟨(R u71 Z312 71),Z3623,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z986,Z4130,Z986,Z986⟩,Z1744,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z493,Z3825,Z493,Z493⟩,(R u32 Z1168 32),(R u71 Z2000 71),(R Z2832 u53 53)⟩,⟨⟨(R u70 Z664 70),Z3921,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1354,Z2203,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3489,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z4033,Z894,Z894⟩,(R (R Z1582 u93 93) u96 96),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3661,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1037 117),Z4167,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1789,Z2662⟩,⟨⟨Z525,Z3859,Z525,Z525⟩,(R u57 Z1229 57),(R u57 Z2083 57),(R (R u56 (R Z2885 u40 40) 56) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3944,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1415,(R (R Z2275 u100 100) u112 112),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3521,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z926,Z4057,Z926,Z926⟩,(R u1 Z1649 1),(R Z2565 u58 58)⟩,⟨⟨Z424,Z3721,Z424,Z424⟩,(R u70 Z1091 70),(R (R Z1875 u5 5) u53 53),(R u117 Z2736 117)⟩,⟨⟨Z566,Z3877,Z566,Z566⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),Z3095⟩,⟨⟨Z739,Z3966,Z739,Z739⟩,Z1452,(R Z2326 u125 125),Z3328⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3589,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z954,(R Z4083 u93 93),Z954,Z954⟩,(R u36 Z1696 36),Z2610⟩,⟨⟨Z457,Z3764,Z457,Z457⟩,(R u7 Z1126 7),(R u70 Z1940 70),(R u117 Z2784 117)⟩,⟨⟨(R Z602 u5 5),Z3901,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1319 u122 122),(R Z2168 u122 122),Z3158⟩,⟨⟨(R u1 Z806 1),Z3986,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1496 32),(R u48 Z2383 48),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3436,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z4016,Z866,Z866⟩,(R u32 Z1544 32),Z2424⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3635,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z997,Z4137,Z997,Z997⟩,(R u36 Z1749 36),(R u36 Z2650 36)⟩,⟨⟨Z503,Z3829,Z503,Z503⟩,(R u56 Z1176 56),Z2005,(R u117 Z2846 117)⟩,⟨⟨(R u70 Z673 70),Z3927,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1365,(R Z2217 u123 123),Z3231⟩⟩,⟨⟨⟨Z88,Z3500,Z88,Z88⟩,⟨Z900,Z4039,Z900,Z900⟩,(R u32 Z1590 32),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z386 1),Z3672,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1060 6),(R Z1797 u100 100),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨Z529,Z3863,Z529,Z529⟩,(R u57 Z1235 57),(R u121 Z2098 121),(R u57 Z2926 57)⟩,⟨⟨Z709,Z3948,Z709,Z709⟩,(R Z1422 u96 96),(R Z2298 u46 46),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3563,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z933,(R Z4063 u93 93),Z933,Z933⟩,(R u1 Z1656 1),Z2580⟩,⟨⟨Z431,Z3735,Z431,Z431⟩,(R u70 Z1099 70),(R u117 Z1886 117),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z574,Z3881,Z574,Z574⟩,Z1296,Z2145,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u48 Z752 48),Z3974,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1482 32),Z2361,Z3337⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3599,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,(R Z4089 u93 93),Z963,Z963⟩,(R u36 Z1704 36),Z2617⟩,⟨⟨Z466,Z3778,Z466,Z466⟩,(R u71 Z1139 71),(R u70 Z1951 70),(R u117 Z2788 117)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3905,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1336,Z2183,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3994,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1506,(R u48 Z2387 48),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z4022,Z876,Z876⟩,Z1549,(R Z2430 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3647,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1001,Z4150,Z1001,Z1001⟩,Z1757,(R u56 Z2654 56)⟩,⟨⟨Z510,Z3833,Z510,Z510⟩,(R (R Z1213 u96 96) u120 120),(R u57 Z2067 57),(R Z2857 u120 120)⟩,⟨⟨(R u70 Z679 70),Z3935,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1373 u123 123),(R Z2222 u123 123),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3508,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z4046,Z907,Z907⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2541⟩,⟨⟨(R u65 Z402 65),Z3708,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u6 Z1071 6),(R (R u36 Z1822 36) u40 40),Z2682⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3868,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u121 Z1257 121),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z721 71),(R Z3952 u93 93),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1427 u96 96),Z2303,Z3318⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3569,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,Z4070,Z942,Z942⟩,(R u65 Z1673 65),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z440,Z3756,Z440,Z440⟩,Z1105,(R u117 Z1895 117),(R u56 Z2764 56)⟩,⟨⟨Z578,Z3885,Z578,Z578⟩,Z1301,Z2152,(R Z3104 u122 122)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3978,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1486,Z2372,Z3352⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3613,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z973 u28 28),Z4117,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1718,Z2626⟩,⟨⟨Z472,Z3784,Z472,Z472⟩,(R u71 Z1148 71),(R u7 Z1973 7),Z2806⟩,⟨⟨(R u6 Z635 6),Z3909,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z3198⟩,⟨⟨(R u65 Z832 65),Z3998,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1529 u93 93) u96 96),(R u48 Z2392 48),Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z849,Z4009,Z849,Z849⟩,(R u32 Z1536 32),Z2399⟩,⟨⟨(R u71 Z309 71),Z3618,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z979,Z4125,Z979,Z979⟩,(R Z1741 u100 100),(R Z2643 u113 113)⟩,⟨⟨Z481,Z3792,Z481,Z481⟩,(R u71 Z1156 71),(R u71 Z1993 71),(R u56 Z2815 56)⟩,⟨⟨(R u6 Z650 6),Z3918,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1350,Z2198,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3477,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z4030,Z886,Z886⟩,Z1578,(R u48 (R (R (R Z2457 u40 40) u44 44) u46 46) 48)⟩,⟨⟨(R u1 Z373 1),Z3656,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4157,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1783,(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨Z521,Z3841,Z521,Z521⟩,(R u57 Z1223 57),(R u57 Z2078 57),(R u56 (R Z2882 u40 40) 56)⟩,⟨⟨(R u7 Z694 7),Z3941,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1409,(R (R Z2270 u100 100) u112 112),Z3257⟩⟩,⟨⟨⟨Z141,Z3515,Z141,Z141⟩,⟨Z919,Z4053,Z919,Z919⟩,Z1640,Z2560⟩,⟨⟨(R u65 Z411 65),Z3716,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1079,Z1853,(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z560,Z3874,Z560,Z560⟩,Z1277,Z2126,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3961,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1449,Z2320,Z3324⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3577,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z950,(R Z4079 u93 93),Z950,Z950⟩,(R Z1687 u113 113),Z2598⟩,⟨⟨Z451,Z3761,Z451,Z451⟩,(R u7 Z1120 7),(R u6 Z1924 6),Z2770⟩,⟨⟨Z596,Z3898,Z596,Z596⟩,Z1312,(R Z2164 u122 122),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z800 1),Z3983,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1492 32),(R Z2379 u112 112),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z4013,Z858,Z858⟩,(R u32 Z1540 32),Z2420⟩,⟨⟨(R u71 Z313 71),Z3625,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z987,Z4131,Z987,Z987⟩,(R Z1745 u100 100),Z2647⟩,⟨⟨Z495,Z3826,Z495,Z495⟩,(R u56 Z1170 56),(R u71 Z2002 71),(R u117 Z2843 117)⟩,⟨⟨(R u70 Z667 70),Z3922,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1359,Z2207,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3491,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,(R Z4034 u93 93),Z895,Z895⟩,(R (R Z1583 u93 93) u96 96),(R (R u48 (R (R (R Z2461 u40 40) u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3663,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u117 Z1043 117),(R Z1794 u100 100),(R u36 Z2663 36)⟩,⟨⟨Z526,Z3860,Z526,Z526⟩,(R u57 Z1231 57),Z2086,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z703 7),Z3945,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1416,Z2276,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3522,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z928,Z4060,Z928,Z928⟩,(R u1 Z1650 1),(R Z2566 u58 58)⟩,⟨⟨Z425,Z3722,Z425,Z425⟩,(R u70 Z1093 70),(R (R Z1876 u5 5) u53 53),(R u117 Z2742 117)⟩,⟨⟨Z568,Z3878,Z568,Z568⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2142 u46 46) u58 58),Z3096⟩,⟨⟨(R u48 Z746 48),Z3967,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1453,(R Z2327 u125 125),Z3331⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3591,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z955,(R Z4084 u93 93),Z955,Z955⟩,Z1698,Z2613⟩,⟨⟨Z459,Z3773,Z459,Z459⟩,(R u7 Z1127 7),(R u70 Z1941 70),(R u117 Z2785 117)⟩,⟨⟨Z610,Z3902,Z610,Z610⟩,(R Z1320 u122 122),(R Z2169 u122 122),Z3167⟩,⟨⟨(R u1 Z808 1),(R Z3987 u93 93),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1497 32),(R u48 Z2384 48),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z4017,Z868,Z868⟩,Z1545,Z2425⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3642,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z998,Z4138,Z998,Z998⟩,(R u36 Z1751 36),Z2651⟩,⟨⟨Z504,Z3830,Z504,Z504⟩,(R u56 (R u32 Z1178 32) 56),(R (R (R Z2062 u100 100) u112 112) u120 120),(R u117 Z2847 117)⟩,⟨⟨(R u70 Z674 70),Z3928,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1370 u123 123),(R Z2219 u123 123),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3501,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z4041,Z902,Z902⟩,(R u32 Z1595 32),(R u57 Z2502 57)⟩,⟨⟨Z391,Z3674,Z391,Z391⟩,(R u6 Z1063 6),(R u36 Z1803 36),(R u36 Z2667 36)⟩,⟨⟨Z532,Z3864,Z532,Z532⟩,(R u121 Z1246 121),(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z714 71),Z3949,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1423 u96 96),(R Z2299 u46 46),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3564,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z935,Z4066,Z935,Z935⟩,(R u1 Z1659 1),Z2583⟩,⟨⟨Z433,Z3739,Z433,Z433⟩,(R u70 Z1100 70),Z1889,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z575,Z3882,Z575,Z575⟩,Z1297,Z2147,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3975,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1483 32),Z2362,Z3339⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3602,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z964,Z4113,Z964,Z964⟩,(R u36 Z1705 36),(R Z2618 u59 59)⟩,⟨⟨Z468,Z3780,Z468,Z468⟩,(R u71 Z1142 71),Z1952,Z2796⟩,⟨⟨(R (R Z631 u69 69) u93 93),Z3906,(R (R Z631 u69 69) u93 93),(R (R Z631 u69 69) u93 93)⟩,Z1339,Z2188,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3995,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,(R u48 Z2388 48),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3445,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z4023,Z878,Z878⟩,Z1550,(R Z2431 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3651,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1002,Z4151,Z1002,Z1002⟩,Z1758,(R u36 Z2655 36)⟩,⟨⟨Z512,Z3835,Z512,Z512⟩,(R (R Z1214 u96 96) u120 120),(R u57 Z2070 57),(R u56 Z2863 56)⟩,⟨⟨Z682,Z3936,Z682,Z682⟩,(R Z1374 u123 123),Z2252,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3509,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z4047,Z909,Z909⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2545⟩,⟨⟨(R u65 Z403 65),Z3710,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u6 Z1073 6),(R (R u36 Z1823 36) u44 44),Z2688⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3870,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u121 Z1258 121),(R u121 Z2107 121),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3957,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1429,Z2304,Z3319⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3570,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z945,Z4071,Z945,Z945⟩,(R u65 Z1675 65),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z442,Z3757,Z442,Z442⟩,Z1110,(R Z1900 u69 69),(R u56 Z2765 56)⟩,⟨⟨Z579,Z3886,Z579,Z579⟩,Z1303,Z2154,(R u57 Z3106 57)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3979,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1487,Z2374,Z3353⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3614,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z974,Z4120,Z974,Z974⟩,Z1724,Z2630⟩,⟨⟨Z474,Z3786,Z474,Z474⟩,(R u71 Z1150 71),(R u7 Z1974 7),(R u56 Z2811 56)⟩,⟨⟨(R u6 Z638 6),Z3910,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1346 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3199⟩,⟨⟨(R u65 Z835 65),Z4001,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R Z1530 u93 93) u96 96),Z2393,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z850,Z4010,Z850,Z850⟩,(R u32 Z1537 32),Z2401⟩,⟨⟨(R u71 Z310 71),Z3619,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z980,Z4126,Z980,Z980⟩,(R Z1742 u100 100),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z484,Z3817,Z484,Z484⟩,Z1158,(R u71 Z1997 71),Z2823⟩,⟨⟨(R Z656 u46 46),Z3919,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1351,Z2200,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3479,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z4031,Z889,Z889⟩,Z1579,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3658,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4165,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1784,(R u56 Z2660 56)⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,(R u57 Z1225 57),(R u57 Z2080 57),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3942,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1410,(R (R Z2271 u100 100) u112 112),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3517,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z921,Z4054,Z921,Z921⟩,(R u1 Z1644 1),(R Z2562 u58 58)⟩,⟨⟨Z417,Z3718,Z417,Z417⟩,(R u70 Z1086 70),Z1854,(R u117 Z2729 117)⟩,⟨⟨Z562,Z3875,Z562,Z562⟩,Z1286,(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z732 71),Z3962,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1450,(R Z2323 u125 125),Z3325⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3578,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,(R Z4080 u93 93),Z951,Z951⟩,Z1693,Z2604⟩,⟨⟨Z453,Z3762,Z453,Z453⟩,(R u7 Z1122 7),(R (R Z1926 u40 40) u46 46),Z2771⟩,⟨⟨Z599,Z3899,Z599,Z599⟩,(R Z1317 u122 122),(R Z2166 u122 122),(R u57 Z3124 57)⟩,⟨⟨(R u1 Z802 1),Z3984,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1493 32),(R Z2381 u112 112),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z4014,Z860,Z860⟩,(R u32 Z1541 32),Z2421⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3629,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z992,Z4133,Z992,Z992⟩,Z1746,(R u56 Z2648 56)⟩,⟨⟨Z496,Z3827,Z496,Z496⟩,(R u56 (R u32 Z1172 32) 56),(R u71 Z2003 71),(R u117 Z2844 117)⟩,⟨⟨(R u70 Z668 70),Z3925,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1360,Z2209,Z3225⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3495,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z4037,Z896,Z896⟩,(R (R Z1584 u93 93) u96 96),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z383 1),Z3665,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1051 u69 69) u93 93),(R Z1795 u100 100),(R u56 (R u36 Z2664 36) 56)⟩,⟨⟨Z527,Z3861,Z527,Z527⟩,(R u57 Z1232 57),(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z704 7),Z3946,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1417,Z2289,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3524,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z929,Z4061,Z929,Z929⟩,(R u1 Z1653 1),(R Z2567 u58 58)⟩,⟨⟨Z427,Z3724,Z427,Z427⟩,(R u70 Z1095 70),(R u117 Z1881 117),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z571,Z3879,Z571,Z571⟩,(R Z1294 u58 58),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3097⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3968,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1454,(R Z2328 u125 125),Z3333⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3593,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z957,(R Z4087 u93 93),Z957,Z957⟩,Z1699,(R Z2615 u59 59)⟩,⟨⟨Z460,Z3775,Z460,Z460⟩,(R u7 Z1129 7),(R u70 Z1949 70),(R u117 Z2786 117)⟩,⟨⟨Z613,Z3903,Z613,Z613⟩,(R Z1321 u122 122),Z2170,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u1 Z811 1),(R Z3988 u93 93),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,(R u48 Z2385 48),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,(R Z4018 u93 93),Z873,Z873⟩,Z1546,Z2427⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3644,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z999,Z4139,Z999,Z999⟩,(R u36 Z1752 36),(R u56 Z2652 56)⟩,⟨⟨Z506,Z3831,Z506,Z506⟩,(R u56 (R u32 Z1181 32) 56),(R (R (R Z2063 u100 100) u112 112) u120 120),Z2849⟩,⟨⟨(R u70 Z676 70),Z3933,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1371 u123 123),(R Z2220 u123 123),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3503,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z4042,Z903,Z903⟩,(R u32 Z1601 32),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z396 65),Z3706,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1065 6),(R (R (R u36 Z1820 36) u40 40) u44 44),Z2675⟩,⟨⟨Z538,Z3866,Z538,Z538⟩,(R u121 Z1251 121),(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z717 71),Z3950,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1424 u96 96),(R Z2300 u46 46),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3566,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z4067,Z937,Z937⟩,Z1661,Z2586⟩,⟨⟨Z434,Z3752,Z434,Z434⟩,(R u70 Z1102 70),(R u117 Z1890 117),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z576,Z3883,Z576,Z576⟩,Z1298,Z2148,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3976,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1484 32),Z2363,Z3341⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3610,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z967,Z4114,Z967,Z967⟩,(R u36 Z1707 36),(R Z2619 u59 59)⟩,⟨⟨Z469,Z3782,Z469,Z469⟩,(R u71 Z1144 71),Z1958,Z2797⟩,⟨⟨(R (R Z632 u69 69) u93 93),Z3907,(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,(R Z1343 u28 28),(R (R Z2191 u44 44) u59 59),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u65 Z826 65),Z3996,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1526,(R u48 Z2389 48),Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3446,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z4025,Z880,Z880⟩,Z1552,(R Z2432 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3652,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1003,Z4152,Z1003,Z1003⟩,Z1760,Z2656⟩,⟨⟨Z513,Z3837,Z513,Z513⟩,(R (R Z1215 u96 96) u120 120),(R u57 Z2072 57),(R u56 Z2866 56)⟩,⟨⟨Z686,Z3937,Z686,Z686⟩,Z1403,Z2253,Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3510,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z4048,Z911,Z911⟩,(R (R u32 Z1611 32) u64 64),Z2547⟩,⟨⟨(R u65 Z405 65),Z3712,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1074 6),(R (R (R u36 Z1824 36) u40 40) u44 44),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3871,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1263 u93 93),(R u121 Z2109 121),Z3052⟩,⟨⟨(R u71 Z726 71),Z3958,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,Z2307,Z3320⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3572,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z947,Z4074,Z947,Z947⟩,(R u65 Z1679 65),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z443,Z3758,Z443,Z443⟩,(R u7 Z1113 7),Z1905,(R u56 Z2766 56)⟩,⟨⟨Z580,Z3895,Z580,Z580⟩,Z1306,Z2156,(R u57 Z3111 57)⟩,⟨⟨Z792,Z3980,Z792,Z792⟩,Z1488,(R Z2376 u112 112),Z3355⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3615,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z975 u28 28),Z4121,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1725,Z2639⟩,⟨⟨Z477,Z3787,Z477,Z477⟩,(R u71 Z1152 71),(R u7 Z1976 7),(R u56 Z2812 56)⟩,⟨⟨(R u6 Z641 6),(R Z3911 u93 93),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1347 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3200⟩,⟨⟨(R Z840 u113 113),Z4002,(R Z840 u113 113),(R Z840 u113 113)⟩,(R (R Z1531 u93 93) u96 96),Z2394,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z4011,Z854,Z854⟩,(R u32 Z1538 32),Z2408⟩,⟨⟨(R u71 Z311 71),Z3620,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z981,Z4129,Z981,Z981⟩,(R Z1743 u100 100),(R Z2645 u123 123)⟩,⟨⟨Z490,Z3823,Z490,Z490⟩,Z1163,(R u71 Z1999 71),Z2824⟩,⟨⟨(R u70 Z661 70),Z3920,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1353,Z2201,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3488,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z4032,Z892,Z892⟩,(R (R Z1581 u93 93) u96 96),(R (R u48 (R (R Z2459 u40 40) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z377 1),Z3660,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1034 117),Z4166,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1786,(R u36 Z2661 36)⟩,⟨⟨Z524,Z3858,Z524,Z524⟩,(R u57 Z1226 57),(R u57 Z2081 57),(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3943,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1411,(R (R Z2274 u100 100) u112 112),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z162,Z3519,Z162,Z162⟩,⟨Z924,Z4056,Z924,Z924⟩,(R u1 Z1647 1),(R Z2563 u58 58)⟩,⟨⟨Z421,Z3719,Z421,Z421⟩,(R u70 Z1089 70),Z1857,(R u117 Z2730 117)⟩,⟨⟨Z563,Z3876,Z563,Z563⟩,(R (R Z1291 u28 28) u58 58),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z735,Z3965,Z735,Z735⟩,Z1451,(R Z2325 u125 125),Z3327⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3579,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z952,(R Z4081 u93 93),Z952,Z952⟩,(R u36 Z1695 36),Z2607⟩,⟨⟨Z454,Z3763,Z454,Z454⟩,(R u7 Z1124 7),(R u70 Z1938 70),(R Z2778 u53 53)⟩,⟨⟨(R Z601 u5 5),Z3900,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1318 u122 122),(R Z2167 u122 122),(R Z3129 u53 53)⟩,⟨⟨(R u1 Z804 1),Z3985,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1494 32),Z2382,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z4015,Z863,Z863⟩,(R u32 Z1543 32),Z2422⟩,⟨⟨Z315,Z3632,Z315,Z315⟩,⟨Z993,Z4134,Z993,Z993⟩,(R u36 Z1748 36),Z2649⟩,⟨⟨Z500,Z3828,Z500,Z500⟩,(R u32 Z1174 32),(R u71 Z2004 71),(R u117 Z2845 117)⟩,⟨⟨(R u70 Z670 70),Z3926,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1362,Z2214,Z3227⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3498,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z4038,Z898,Z898⟩,(R u32 Z1589 32),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z385 1),Z3670,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1057,(R Z1796 u100 100),(R u56 Z2665 56)⟩,⟨⟨Z528,Z3862,Z528,Z528⟩,(R u57 Z1234 57),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z706 7),Z3947,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,(R Z2297 u46 46),Z3291⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3530,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z4062,Z931,Z931⟩,(R u1 Z1655 1),Z2579⟩,⟨⟨Z428,Z3733,Z428,Z428⟩,(R u70 Z1097 70),(R u117 Z1884 117),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z573,Z3880,Z573,Z573⟩,(R (R Z1295 u28 28) u58 58),Z2144,Z3098⟩,⟨⟨(R u32 Z751 32),Z3973,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1481,Z2360,Z3335⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3596,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z958,(R Z4088 u93 93),Z958,Z958⟩,Z1701,(R Z2616 u59 59)⟩,⟨⟨Z463,Z3776,Z463,Z463⟩,(R u7 Z1130 7),(R u70 Z1950 70),(R u117 Z2787 117)⟩,⟨⟨Z619,Z3904,Z619,Z619⟩,Z1322,Z2181,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z814,Z3993,Z814,Z814⟩,Z1500,(R u48 Z2386 48),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z4021,Z875,Z875⟩,Z1547,(R Z2429 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3645,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1000,Z4147,Z1000,Z1000⟩,(R u36 Z1754 36),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨Z507,Z3832,Z507,Z507⟩,Z1190,Z2064,Z2850⟩,⟨⟨(R u70 Z677 70),Z3934,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1372 u123 123),(R Z2221 u123 123),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3505,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z4045,Z905,Z905⟩,(R u32 (R Z1608 u28 28) 32),(R Z2511 u53 53)⟩,⟨⟨(R u65 Z399 65),Z3707,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1069 6),(R (R (R u36 Z1821 36) u40 40) u44 44),Z2677⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3867,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u121 Z1252 121),(R u121 Z2104 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z720 71),(R Z3951 u93 93),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1426 u96 96),(R Z2301 u46 46),Z3317⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3568,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z939,Z4068,Z939,Z939⟩,(R u65 Z1670 65),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z437,Z3753,Z437,Z437⟩,(R u70 Z1103 70),(R u117 Z1892 117),Z2753⟩,⟨⟨Z577,Z3884,Z577,Z577⟩,Z1300,Z2150,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3977,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1485 32),Z2365,Z3351⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3611,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z972 u28 28),Z4116,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1710,(R Z2620 u59 59)⟩,⟨⟨Z471,Z3783,Z471,Z471⟩,(R u71 Z1146 71),(R u7 Z1971 7),(R Z2805 u120 120)⟩,⟨⟨Z633,Z3908,Z633,Z633⟩,(R (R Z1344 u28 28) u59 59),(R Z2192 u44 44),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3997,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1528 u93 93) u96 96),(R u48 Z2390 48),Z3390⟩⟩⟩,⟨⟨⟨⟨Z35,Z3454,Z35,Z35⟩,⟨Z882,Z4026,Z882,Z882⟩,Z1553,(R Z2433 u112 112)⟩,⟨⟨Z368,Z3653,Z368,Z368⟩,⟨Z1004,Z4155,Z1004,Z1004⟩,Z1763,(R u36 Z2657 36)⟩,⟨⟨Z516,Z3839,Z516,Z516⟩,Z1216,(R u57 Z2074 57),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3938,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1404,Z2259,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3512,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,(R Z4049 u93 93),Z913,Z913⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2548⟩,⟨⟨(R u65 Z408 65),Z3713,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u6 Z1076 6),(R (R (R u36 Z1825 36) u40 40) u44 44),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z556,Z3872,Z556,Z556⟩,Z1269,Z2112,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3959,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1438,Z2313,Z3321⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3574,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z948,Z4075,Z948,Z948⟩,(R u65 Z1681 65),(R Z2593 u122 122)⟩,⟨⟨Z448,Z3759,Z448,Z448⟩,(R u7 Z1116 7),(R u6 Z1912 6),(R u56 Z2767 56)⟩,⟨⟨Z586,Z3896,Z586,Z586⟩,Z1307,Z2158,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z795 1),Z3981,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R Z2377 u112 112),Z3357⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3616,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z976 u28 28),Z4122,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1727,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z478,Z3789,Z478,Z478⟩,(R u71 Z1153 71),(R u7 Z1977 7),(R u56 Z2813 56)⟩,⟨⟨(R u6 Z644 6),(R Z3912 u93 93),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1348 u59 59),(R Z2196 u59 59),Z3204⟩,⟨⟨Z845,Z4003,Z845,Z845⟩,Z1534,Z2396,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470730 ok2470730)
