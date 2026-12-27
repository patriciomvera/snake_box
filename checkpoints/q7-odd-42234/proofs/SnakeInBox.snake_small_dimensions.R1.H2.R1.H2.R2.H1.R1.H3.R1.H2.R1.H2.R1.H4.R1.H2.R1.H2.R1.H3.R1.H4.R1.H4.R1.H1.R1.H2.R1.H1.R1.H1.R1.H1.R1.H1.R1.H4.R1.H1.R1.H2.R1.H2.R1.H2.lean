import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2447683 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104060407996) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 11274616839) (lf 29139809902627) (lf 29139809902627)) (lf 1564859) (lf 68725987057693)) (node (node (lf 647199) (lf 3490073) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 136350717116456) (lf 129205167038635) (lf 129205167038635)) (lf 117111747289283) (lf 123710025212121)) (node (node (lf 7822230220957885309060) (lf 3195211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1482931) (lf 15906480325) (lf 16712016101)) (node (node (lf 6241361941) (lf 3539315) (lf 6241361941) (lf 6241361941)) (lf 12416622745) (lf 121510330671253) (lf 13503584176538449985582))) (node (node (node (lf 873787397950718084) (lf 70927023841401) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 16643981319) (lf 125906229469349) (lf 125906229469349)) (lf 12819341497) (lf 139103322218709)) (node (node (lf 663569) (lf 3227941) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 128655343566906) (lf 12684992683) (lf 12684992683)) (lf 15638077637) (lf 6778806339)) (node (node (lf 10330320810210796666888) (lf 3408215) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33538930286629) (lf 16040730831) (lf 13355929156955920744490)) (node (node (lf 6375612447) (lf 3506557) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051498) (lf 136904298930389) (lf 15638077617))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 14630469649) (lf 783718705347707014) (lf 783718705347707014)) (lf 1597507) (lf 8523620447)) (node (node (lf 10134659219) (lf 3375413) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 139652607492186) (lf 4228243495) (lf 4228243495)) (lf 12175328513094859710530) (lf 55531981545509)) (node (node (lf 7969714099905612644488) (lf 3490145) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 828761849185206420) (lf 15101206733) (lf 68726792478797)) (node (node (lf 14966841503) (lf 1089553) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 12765570287955625001034) (lf 1728691))) (node (node (node (lf 9887797121271134814212) (lf 3260687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 102264782405656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161600707) (lf 140202833862815)) (node (node (lf 83417800140907063963435012) (lf 3195197) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702701) (lf 6241755211) (lf 1044961022799544484)) (node (node (lf 120409073885339) (lf 3457387) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 14698569875) (lf 16980484325)) (node (node (lf 6644080675) (lf 15301640197) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 990912328639266970) (lf 136904768684216)))) (node (node (node (node (lf 548883) (lf 69826438225983) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 12482723847) (lf 55528357437477) (lf 55528357437477)) (lf 1564847) (lf 105181121531399715726983196)) (node (node (lf 1695889) (lf 3244315) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 116560312827956) (lf 129205167022243) (lf 129205167022243)) (lf 15369674949) (lf 123710025113761)) (node (node (lf 10256524826167014998022) (lf 3342667) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1532083) (lf 5436465227) (lf 1908905)) (node (node (lf 12684861595) (lf 3424633) (lf 12684861595) (lf 12684861595)) (lf 12416524441) (lf 972894631594852500) (lf 17114718415))) (node (node (node (lf 303109) (lf 1729453183866994808) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 17046683655) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819308705) (lf 139103053717709)) (node (node (lf 1712273) (lf 3424553) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 119860995244116) (lf 15906250925) (lf 15906250925)) (lf 1044953874766020804) (lf 811043)) (node (node (lf 10330428900450345582600) (lf 3359067) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464596172608782372) (lf 14966972615) (lf 131407411962059)) (node (node (lf 4228112407) (lf 3408255) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 136903762026649) (lf 130857723101360))) (node (node (node (lf 9739988966106397196292) (lf 3178761) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920724719606218145828) (lf 15301640209) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 6644342851) (lf 6376087631)) (node (node (lf 10403111059) (lf 3506485) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 138553498501216) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 1603336999258325028)) (node (node (lf 7969822190145161560200) (lf 3424613) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416508055) (lf 6107603027) (lf 13429788191944845590572)) (node (node (lf 53328528777241) (lf 11274616837) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860077) (lf 12765570287405265141786) (lf 2089207))) (node (node (node (lf 1286277) (lf 3178773) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 125354526933016) (lf 58827831877675) (lf 58827831877675)) (lf 8338874188302428700867) (lf 1008928926708908190)) (node (node (lf 99516071190675) (lf 3277119) (lf 99516071190675) (lf 99516071190675)) (lf 1450159) (lf 7315529805) (lf 7449894951)) (node (node (lf 120409073868947) (lf 3309933) (lf 120409073868947) (lf 120409073868947)) (lf 1405189058262794264) (lf 51132995624981) (lf 16980484269)) (node (node (lf 6644129827) (lf 16643981317) (lf 6644129827) (lf 6644129827)) (lf 12685058205) (lf 53332555817037) (lf 70926889361469)))) (node (node (node (node (lf 1335429) (lf 1720444884026638398) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 14630469639) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17114325151) (lf 139103322218715)) (node (node (lf 1433759) (lf 3244321) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 128654940913716) (lf 3020251173) (lf 3020251173)) (lf 581699) (lf 8302034753247350751392)) (node (node (lf 711652314142883974) (lf 3342673) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824083) (lf 5302214727) (lf 61030211084331)) (node (node (lf 14832378013) (lf 3539321) (lf 14832378013) (lf 14832378013)) (lf 34638710399027) (lf 6376022039) (lf 16040960233))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 2751782947) (lf 11274616849) (lf 2751782947) (lf 2751782947)) (lf 12685025441) (lf 9298167940976811344028)) (node (node (lf 3422724115) (lf 3244331) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044953874766020744) (lf 15369789635)) (node (node (lf 88520954929289) (lf 3178845) (lf 88520954929289) (lf 88520954929289)) (lf 11363464596172608667668) (lf 1712209) (lf 1071986469458690218)) (node (node (lf 10805829783) (lf 3539327) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 16711884953) (lf 811059))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 10920724719606218129416) (lf 16643981329) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5570650179) (lf 69825364451359)) (node (node (lf 1220629) (lf 3227961) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 138553766936676) (lf 12819226795) (lf 12819226795)) (lf 129206509461699) (lf 128108474425541)) (node (node (lf 50031738740763) (lf 3359079) (lf 50031738740763) (lf 50031738740763)) (lf 16577257623) (lf 680003) (lf 16980484331)) (node (node (lf 15100813471) (lf 12482723845) (lf 15100813471) (lf 15100813471)) (lf 11658617006051033448476) (lf 121510733439179) (lf 206716776947768))) (node (node (node (lf 1679517) (lf 3162391) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 139648178307096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 1843297)) (node (node (lf 117110136283283) (lf 3457347) (lf 117110136283283) (lf 117110136283283)) (lf 1450153) (lf 100344827939109294114947140) (lf 196819964149798)) (node (node (lf 2214830107) (lf 3285391) (lf 2214830107) (lf 2214830107)) (lf 16711622837) (lf 1531274456545771540) (lf 1957999)) (node (node (lf 15235063971) (lf 17046683653) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 68725718605909) (lf 1711438235534327868)))) (node (node (node (node (lf 1597575) (lf 140204243271870) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 15301640199) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866543) (lf 121510733455517)) (node (node (lf 1187857) (lf 3391779) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 116560715481146) (lf 7315234853) (lf 7315234853)) (lf 15637995717) (lf 1013430876934635680)) (node (node (lf 31337759301653) (lf 3473749) (lf 31337759301653) (lf 31337759301653)) (lf 31339638579221) (lf 7449731143) (lf 61030076801099)) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (lf 33539064487963) (lf 188021991850006) (lf 16040730801))) (node (node (node (lf 188423) (lf 3326211) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 12482723857) (lf 96218610196643) (lf 96218610196643)) (lf 104466222612640) (lf 1826911)) (node (node (lf 5570224147) (lf 3211569) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 125358956118106) (lf 7449485359) (lf 7449485359)) (lf 58829979623499) (lf 1053967672365564066)) (node (node (lf 119307817394325) (lf 3342687) (lf 119307817394325) (lf 119307817394325)) (lf 103915996881045) (lf 1712335) (lf 1941613)) (node (node (lf 12819095707) (lf 1089543) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 51133398278219) (lf 2023635))) (node (node (node (lf 368645) (lf 3326221) (lf 368645) (lf 368645)) (node (lf 6789194545579406164104) (lf 17046683665) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 29139004497941) (lf 3440955) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 139653681234026) (lf 16040583343) (lf 16040583343)) (lf 1053955576194228418) (lf 128108474179749)) (node (node (lf 10404369013426501156891) (lf 3506535) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1107986675349635222) (lf 14698586323) (lf 130307900350669)) (node (node (lf 8264866511433774596240) (lf 14630469637) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685107357) (lf 122610245001371) (lf 136904835801273))) (node (node (node (lf 385041) (lf 3293463) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 119858042454056) (lf 102816082665643) (lf 102816082665643)) (lf 11953940565910645915652) (lf 12987084341976450695200)) (node (node (lf 117110136348821) (lf 3227973) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 14027432133) (lf 1612349146315407398)) (node (node (lf 2214830101) (lf 3391859) (lf 2214830101) (lf 2214830101)) (lf 12416524441) (lf 121510330785989) (lf 69826438324303)) (node (node (lf 12013887651) (lf 1105937) (lf 12013887651) (lf 12013887651)) (lf 69823216705583) (lf 53332555767885) (lf 16980476092))))) (node (node (node (node (node (lf 155655) (lf 2089087) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 11275395112) (lf 55528088969251) (lf 55528088969251)) (lf 12819325103) (lf 68725718556749)) (node (node (lf 9961593105864873607174) (lf 3522841) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 138549740404776) (lf 102816082649251) (lf 102816082649251)) (lf 125908377182403) (lf 123710025212113)) (node (node (lf 1237015) (lf 3244363) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 15906611405) (lf 15638241449)) (node (node (lf 6241624093) (lf 3252619) (lf 6241624093) (lf 6241624093)) (lf 16711622837) (lf 990910679573217476) (lf 17114718443))) (node (node (node (lf 1089541) (lf 70927023841377) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 16644104312) (lf 125906229502117) (lf 125906229502117)) (lf 12819341489) (lf 123709890928797)) (node (node (lf 1187977) (lf 3162407) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 136351925076026) (lf 15906218155) (lf 15906218155)) (lf 14027366537) (lf 6778806307)) (node (node (lf 10330428900450345598996) (lf 3424599) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33538930286613) (lf 13893198023) (lf 13355938164155175485482)) (node (node (lf 2080595991) (lf 3539325) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051482) (lf 123709622493337) (lf 130857723298000))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 14630920282) (lf 1384489) (lf 1384489)) (lf 4765294659) (lf 6510338079)) (node (node (lf 10403094675) (lf 3391797) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 125359358771296) (lf 7449468967) (lf 7449468967)) (lf 12175328519692063703115) (lf 59930162274341)) (node (node (lf 7969822190145161576596) (lf 3514795) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846776247694688404) (lf 1843409) (lf 68726792478765)) (node (node (lf 8191210140627843104918) (lf 1187973) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 12765570287955625000986) (lf 135255098540210))) (node (node (node (lf 1286289) (lf 3293455) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 116558433779736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235342531) (lf 140202699612367)) (node (node (lf 83418980732527781374738436) (lf 3277117) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702701) (lf 7315497035) (lf 1062975421309026468)) (node (node (lf 102815008776339) (lf 3178861) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 981901281160872082) (lf 15906676941)) (node (node (lf 2886000675) (lf 15301910628) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 999919527894007962) (lf 2072701)))) (node (node (node (node (lf 548899) (lf 1720445434923434078) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 12483354682) (lf 55528894308389) (lf 55528894308389)) (lf 1564831) (lf 105181121531399715726917660)) (node (node (lf 1302663) (lf 3277083) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 119858847760436) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377247941) (lf 123709890961569)) (node (node (lf 10268893331) (lf 3457357) (lf 10268893331) (lf 10268893331)) (lf 1466531) (lf 5436465223) (lf 16712016041)) (node (node (lf 14832345243) (lf 3449251) (lf 14832345243) (lf 14832345243)) (lf 16711622825) (lf 990909030104334484) (lf 17114718383))) (node (node (node (lf 565253) (lf 3162371) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 17046757502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819243169) (lf 139103053717661)) (node (node (lf 1204243) (lf 3457321) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 123159530176596) (lf 12684992677) (lf 12684992677)) (lf 972891882010476680) (lf 7181459523)) (node (node (lf 88520954929301) (lf 3391835) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608782356) (lf 16040714439) (lf 131407411765419)) (node (node (lf 6375596055) (lf 3441023) (lf 6375596055) (lf 6375596055)) (lf 105016045559987) (lf 16711950553) (lf 130857454665904))) (node (node (node (lf 9740061023700435124228) (lf 3211529) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10920688686960707141640) (lf 15302008932) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5033746499) (lf 8523604059)) (node (node (lf 14161207443) (lf 3522869) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 139653010145376) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 13134568224772871192612)) (node (node (lf 1269787) (lf 3457381) (lf 1269787) (lf 1269787)) (lf 12819259543) (lf 5704933443) (lf 13429720636300764741676)) (node (node (lf 10625473221738958618640) (lf 11275378728) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860061) (lf 122610379350227) (lf 2039929))) (node (node (node (lf 1417349) (lf 3195157) (lf 1417349) (lf 1417349)) (node (lf 58827026554915) (lf 128653061865496) (lf 58827026554915) (lf 58827026554915)) (lf 1613893) (lf 1144037465621479582)) (node (node (lf 117108257235091) (lf 3309887) (lf 117108257235091) (lf 117108257235091)) (lf 11879686313) (lf 6241755205) (lf 6644359207)) (node (node (lf 837756402579759250) (lf 3342701) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515701) (lf 46734814781461) (lf 139104127590605)) (node (node (lf 87650737709102135901454371) (lf 16644087928) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 16980091061) (lf 68725987057755) (lf 68726792364093)))) (node (node (node (node (lf 1597573) (lf 140204310388959) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 14630838362) (lf 95119098552483) (lf 95119098552483)) (lf 12819325103) (lf 123709890977949)) (node (node (lf 1695903) (lf 3277089) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 136351522422836) (lf 7315234859) (lf 7315234859)) (lf 647239) (lf 1013431976714764448)) (node (node (lf 1253401) (lf 3375445) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 6375989323) (lf 59930565173323)) (node (node (lf 12684861589) (lf 3187075) (lf 12684861589) (lf 12684861589)) (lf 34638710399019) (lf 6375923735) (lf 16040960209))) (node (node (node (lf 1613957) (lf 3227907) (lf 1613957) (lf 1613957)) (node (lf 3154452519) (lf 11275477032) (lf 3154452519) (lf 3154452519)) (lf 12416589985) (lf 9298167940976811278492)) (node (node (lf 5570207763) (lf 3260715) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (lf 1044953874766004360) (lf 15369789603)) (node (node (lf 119307817394327) (lf 3277149) (lf 119307817394327) (lf 119307817394327)) (lf 103916265447603) (lf 1513254010252525584) (lf 1071986469458493610)) (node (node (lf 12819112095) (lf 3211649) (lf 12819112095) (lf 12819112095)) (lf 105015911276715) (lf 1117015867454554264) (lf 679987))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 16644186232) (lf 97318121824421) (lf 97318121824421)) (lf 6644392003) (lf 8523604047)) (node (node (lf 29138736029715) (lf 3277113) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 139653278580836) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 128108474425509)) (node (node (lf 50031738707987) (lf 3408231) (lf 50031738707987) (lf 50031738707987)) (lf 855785096216887446) (lf 679955) (lf 15906726093)) (node (node (lf 10805813401) (lf 12483338298) (lf 10805813401) (lf 10805813401)) (lf 11658900734477227884572) (lf 121510733439131) (lf 25233924152))) (node (node (node (lf 1679533) (lf 3211543) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 98967321215016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042086981) (lf 53332690051105)) (node (node (lf 99516339658901) (lf 3490115) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 13758980293) (lf 1612349146315407398)) (node (node (lf 1946378261) (lf 3309935) (lf 1946378261) (lf 1946378261)) (lf 1515689) (lf 1531270608053633044) (lf 8523735147)) (node (node (lf 11476983971) (lf 17046741118) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 51133398294557) (lf 1711436585126035516)))) (node (node (node (node (lf 1335443) (lf 140204243140798) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 15301927012) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866527) (lf 139103053766861)) (node (node (lf 139273) (lf 3457315) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 119859250413626) (lf 7315365933) (lf 7315365933)) (lf 15638143175) (lf 1859683)) (node (node (lf 18143619768329) (lf 3490133) (lf 18143619768329) (lf 18143619768329)) (lf 33538661834789) (lf 7449862223) (lf 61030076801067)) (node (node (lf 2214846491) (lf 3416479) (lf 2214846491) (lf 2214846491)) (lf 34638576115755) (lf 188022797156374) (lf 15906709713))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 11342766243) (lf 12483436602) (lf 11342766243) (lf 11342766243)) (lf 104466222547104) (lf 6510338139)) (node (node (lf 3422773267) (lf 3309873) (lf 3422773267) (lf 3422773267)) (node (lf 3154468903) (lf 128657491050586) (lf 3154468903) (lf 3154468903)) (lf 58829979639883) (lf 1876069)) (node (node (lf 119309428007061) (lf 3375457) (lf 119309428007061) (lf 119309428007061)) (lf 6936804533563976614036) (lf 15101206735) (lf 68726792478821)) (node (node (lf 14966579355) (lf 1106053) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 51133398278171) (lf 2023603))) (node (node (node (lf 368669) (lf 3162383) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 17046839422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161584323) (lf 140202833862875)) (node (node (lf 46731190542357) (lf 3506491) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679437) (lf 130307497435301)) (node (node (lf 102815008792731) (lf 3359083) (lf 102815008792731) (lf 102815008792731)) (lf 1107989974287171734) (lf 14295916739) (lf 130307900350637)) (node (node (lf 1335331) (lf 14630821978) (lf 1335331) (lf 1335331)) (lf 16980091067) (lf 999920078253867210) (lf 136905708339416))) (node (node (node (lf 647185) (lf 3375385) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 123156577386536) (lf 129204361732267) (lf 129204361732267)) (lf 13758931139) (lf 106390194929471084095471648)) (node (node (lf 6641530511650192507012) (lf 3260741) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840803) (lf 14832771277) (lf 16712016101)) (node (node (lf 4093911069) (lf 3424627) (lf 4093911069) (lf 4093911069)) (lf 16711622825) (lf 117112149942421) (lf 69826438324271)) (node (node (lf 15235113123) (lf 1187975) (lf 15235113123) (lf 15235113123)) (lf 69823216705567) (lf 68725987057749) (lf 16980345020))))) (node (node (node (node (node (lf 286727) (lf 70927023726687) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 12080021511) (lf 55528894275619) (lf 55528894275619)) (lf 12819325087) (lf 68725718556701)) (node (node (lf 1302673) (lf 3162395) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 139649252048936) (lf 129204361715875) (lf 129204361715875)) (lf 14295867589) (lf 123710025212065)) (node (node (lf 1677910035) (lf 3260747) (lf 1677910035) (lf 1677910035)) (lf 12148170915) (lf 8707854109071898132676) (lf 2040041)) (node (node (lf 10805813403) (lf 3375481) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 8117540287063797563540) (lf 16040943823))) (node (node (node (lf 73733) (lf 70927023808609) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 16912449543) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819341473) (lf 139103322218701)) (node (node (lf 1319057) (lf 3227943) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 138550948364346) (lf 11879686309) (lf 11879686309)) (lf 15638143173) (lf 876643)) (node (node (lf 10330428896601853558792) (lf 3473751) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638464533) (lf 14966972619) (lf 130307900334283)) (node (node (lf 4228112411) (lf 3359103) (lf 4228112411) (lf 4228112411)) (lf 11584834534455803985946) (lf 16711885013) (lf 130857723297968))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 15033171985) (lf 22542605918217) (lf 22542605918217)) (lf 5033730115) (lf 69825498701903)) (node (node (lf 12013707411) (lf 3424565) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 128657893703776) (lf 7449600047) (lf 7449600047)) (lf 120410416455883) (lf 1603340847750594628)) (node (node (lf 7969822186296669536392) (lf 3375461) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163456660) (lf 1728595) (lf 68726792429645)) (node (node (lf 1318945) (lf 10200743941) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 12765570287955624935450) (lf 17114800375))) (node (node (node (lf 1417361) (lf 3326223) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 119856968712216) (lf 1400875) (lf 1400875)) (lf 14161633475) (lf 140202699612319)) (node (node (lf 83418980840616371454885892) (lf 3162431) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702697) (lf 5436448837) (lf 1062977070777794724)) (node (node (lf 120407194820755) (lf 3195245) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 1744981) (lf 15906676909)) (node (node (lf 3422871587) (lf 15704342533) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 1810525) (lf 70926889492573)))) (node (node (node (node (lf 9518817198302440767492) (lf 1720445434923434046) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 14227767303) (lf 55528894341157) (lf 55528894341157)) (lf 2089151) (lf 123709890978005)) (node (node (lf 1433735) (lf 3178785) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 123157382692916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172895966150788) (lf 123709890896033)) (node (node (lf 10671562903) (lf 3178833) (lf 10671562903) (lf 10671562903)) (lf 1466515) (lf 6376005711) (lf 1925227)) (node (node (lf 10805813397) (lf 3473785) (lf 10805813397) (lf 10805813397)) (lf 16711622809) (lf 990910679573102740) (lf 140203773485231))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855876) (lf 10200743953) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685090993) (lf 9298167940976811344076)) (node (node (lf 1543675923) (lf 3162411) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 125358553464916) (lf 15906218149) (lf 15906218149)) (lf 1044949476048404616) (lf 7181459491)) (node (node (lf 101715094462613) (lf 3440987) (lf 101715094462613) (lf 101715094462613)) (lf 11363446580124630417428) (lf 16040845519) (lf 129207851638955)) (node (node (lf 6375858207) (lf 3473791) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 15101272217) (lf 129757943038128))) (node (node (node (lf 11342651529) (lf 3227913) (lf 11342651529) (lf 11342651529)) (node (lf 10920724715757726105608) (lf 15704342545) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5570617411) (lf 6376087583)) (node (node (lf 14161240211) (lf 3178809) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 1603340847750348836)) (node (node (lf 32437673631771) (lf 3506533) (lf 32437673631771) (lf 32437673631771)) (lf 12819161239) (lf 5704933395) (lf 13429788191944845393964)) (node (node (lf 10625756950164884652048) (lf 12080021509) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570810925) (lf 122610379350219) (lf 25233981561))) (node (node (node (lf 1679493) (lf 3227925) (lf 1679493) (lf 1679493)) (node (lf 58827831894059) (lf 136349643374616) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 1144037465621381278)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (lf 11879686313) (lf 7315497029) (lf 7449665575)) (node (node (lf 981871590655615122) (lf 3162479) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622761) (lf 51132995510293) (lf 139104127590573)) (node (node (lf 11208532131) (lf 16912449541) (lf 11208532131) (lf 11208532131)) (lf 16980091053) (lf 53332555816989) (lf 1711438235534458972)))) (node (node (node (node (lf 1204359) (lf 140203773386943) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 15033171975) (lf 99517145063587) (lf 99517145063587)) (lf 12819325087) (lf 121510733455565)) (node (node (lf 1695919) (lf 3293473) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 138550545711156) (lf 7315267629) (lf 7315267629)) (lf 13893165251) (lf 1013431976714698912)) (node (node (lf 18143619768341) (lf 3391829) (lf 18143619768341) (lf 18143619768341)) (lf 33538930286643) (lf 7449731147) (lf 59930565173291)) (node (node (lf 14832345237) (lf 3219847) (lf 14832345237) (lf 14832345237)) (lf 34638710399003) (lf 188022797254726) (lf 16040960177))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 3154436131) (lf 12080021521) (lf 3154436131) (lf 3154436131)) (lf 855787295642878112) (lf 9298154428528259072156)) (node (node (lf 1812127763) (lf 3309867) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 139652204838996) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 15772442819)) (node (node (lf 119309428007063) (lf 3342685) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447589) (lf 14027448525) (lf 1062978719843958954)) (node (node (lf 14966595743) (lf 57349) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 1794139) (lf 203416228479026))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 128104984289447) (lf 16912449553) (lf 128104984289447) (lf 128104984289447)) (lf 97322144410151951708749891) (lf 8523603999)) (node (node (lf 46730922074131) (lf 3359035) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226791) (lf 136355146301546) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 130307497681093)) (node (node (lf 10404224882845128286226) (lf 3424615) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1107989974287270054) (lf 6107586627) (lf 15906726061)) (node (node (lf 15100813469) (lf 14227767301) (lf 15100813469) (lf 15100813469)) (lf 12685107381) (lf 121510733373595) (lf 206716776947768))) (node (node (node (lf 918828892453732484) (lf 3227927) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380318609451) (lf 102265856147496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11953868503918561476612) (lf 12987084341976450695248)) (node (node (lf 117108525703317) (lf 3178821) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 14832738507) (lf 196819158614054)) (node (node (lf 4093878299) (lf 3482023) (lf 4093878299) (lf 4093878299)) (lf 1515673) (lf 12544200348022960848916) (lf 7449960527)) (node (node (lf 12013854883) (lf 139271) (lf 12013854883) (lf 12013854883)) (lf 9298010295745849426076) (lf 68725718605901) (lf 139104127525053)))) (node (node (node (node (lf 1597587) (lf 140203706269886) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 15704342535) (lf 99517413531813) (lf 99517413531813)) (lf 17114325167) (lf 139103053766813)) (node (node (lf 270353) (lf 3522851) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 123157785346106) (lf 11879686315) (lf 11879686315)) (lf 14564253833) (lf 827491)) (node (node (lf 31338296188951) (lf 3539285) (lf 31338296188951) (lf 31338296188951)) (lf 33538661834773) (lf 14027448519) (lf 13355938164705535475786)) (node (node (lf 2214846487) (lf 3441021) (lf 2214846487) (lf 2214846487)) (lf 34638576115739) (lf 1540282755110715414) (lf 15906709681))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 11745435815) (lf 14227767313) (lf 11745435815) (lf 11745435815)) (lf 104465954111648) (lf 69825498701915)) (node (node (lf 5570256915) (lf 3195187) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 136354072559706) (lf 4228243499) (lf 4228243499)) (lf 58829979607107) (lf 59930162520133)) (node (node (lf 119309428072601) (lf 3408225) (lf 119309428072601) (lf 119309428072601)) (lf 846777897163571364) (lf 15101206733) (lf 59930565189709)) (node (node (lf 12819095703) (lf 139269) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 52232909905995) (lf 1859795))) (node (node (node (lf 630813) (lf 3211535) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 92369177608216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235326147) (lf 123710025195679)) (node (node (lf 46732801155093) (lf 3522875) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (lf 5436448843) (lf 1062977070778040516)) (node (node (lf 120407194837147) (lf 3391851) (lf 120407194837147) (lf 120407194837147)) (lf 1107989973884518550) (lf 14295916691) (lf 139104127639757)) (node (node (lf 2885984291) (lf 15033171973) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 999920078253867162) (lf 136905708339384))) (node (node (node (lf 253959) (lf 3408153) (lf 253959) (lf 253959)) (node (lf 102815948431523) (lf 125355600674856) (lf 102815948431523) (lf 102815948431523)) (lf 14295802051) (lf 12987084341976450596896)) (node (node (lf 7822122132367603810436) (lf 3342661) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840787) (lf 15906513101) (lf 1908965)) (node (node (lf 6241394717) (lf 3473779) (lf 6241394717) (lf 6241394717)) (lf 16711622809) (lf 121510599237829) (lf 8523735119)) (node (node (lf 8338730055520019054755) (lf 10200743943) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1432179320012783646) (lf 53332555767837) (lf 139104060407996))))) (node (node (node (node (node (lf 286739) (lf 70927023595583) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 12080701492) (lf 29140078370853) (lf 29140078370853)) (lf 17114325179) (lf 105180088500219139439820828)) (node (node (lf 1433745) (lf 3195163) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 102266661453876) (lf 129205167055019) (lf 129205167055019)) (lf 15369609413) (lf 123710025179297)) (node (node (lf 2080579607) (lf 3293515) (lf 2080579607) (lf 2080579607)) (lf 12148170899) (lf 1695823) (lf 16712016041)) (node (node (lf 10537361557) (lf 3408249) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 990910679573217428) (lf 16040943791))) (node (node (node (lf 172037) (lf 70926889590881) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 16912539772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819308721) (lf 139103322218653)) (node (node (lf 1450129) (lf 3408169) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 139650460008506) (lf 12685025453) (lf 12685025453)) (lf 15638143185) (lf 811075)) (node (node (lf 10330428900450345598984) (lf 3490135) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33538661720085) (lf 16040714443) (lf 130307900334251)) (node (node (lf 6375596059) (lf 3383707) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 14564368537) (lf 1071986469257216176))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 15033573472) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5570601027) (lf 69825498701855)) (node (node (lf 14161191059) (lf 3473717) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 136354475212896) (lf 11879702699) (lf 11879702699)) (lf 129206509478091) (lf 1603340847750594596)) (node (node (lf 7969822190145161576584) (lf 3391845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819308723) (lf 696403) (lf 68726792429613)) (node (node (lf 53328528793625) (lf 10201636888) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 12765561280206010400794) (lf 2040055))) (node (node (node (lf 1679505) (lf 3522835) (lf 1679505) (lf 1679505)) (node (lf 32438747504683) (lf 123155503644696) (lf 32438747504683) (lf 32438747504683)) (lf 15235375299) (lf 1144037465621479630)) (node (node (lf 86321931657363) (lf 3244351) (lf 86321931657363) (lf 86321931657363)) (lf 11879702697) (lf 6241787981) (lf 7449894983)) (node (node (lf 120409073901723) (lf 3244397) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 51132995625029) (lf 16980484301)) (node (node (lf 6644097059) (lf 15704563818) (lf 6644097059) (lf 6644097059)) (lf 12685058221) (lf 53332555817045) (lf 70926889492541)))) (node (node (node (node (lf 1204357) (lf 1720445434923302974) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 14228185172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325167) (lf 123709890977997)) (node (node (lf 1695879) (lf 3211553) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 1013431976714764496)) (node (node (lf 10671546515) (lf 3211601) (lf 10671546515) (lf 10671546515)) (lf 12550824099) (lf 7449747535) (lf 61030211084363)) (node (node (lf 12684894365) (lf 3506553) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 6376022087) (lf 1144045712696787118))) (node (node (node (lf 1220741) (lf 3195139) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 10201735192) (lf 1368103) (lf 1368103)) (lf 12685090977) (lf 8265136760400524181660)) (node (node (lf 1812111379) (lf 3195179) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 128657088397396) (lf 15906349229) (lf 15906349229)) (lf 1044953874094915720) (lf 15772459235)) (node (node (lf 119307280507029) (lf 3490139) (lf 119307280507029) (lf 119307280507029)) (lf 11363464594523139899412) (lf 8781650092566125297862) (lf 1071986469458690250)) (node (node (lf 10805829787) (lf 3506559) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 136904298930329) (lf 811091))) (node (node (node (lf 6198790635083801870468) (lf 3178765) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724719606218145800) (lf 15704662122) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6644359235) (lf 69825364451407)) (node (node (lf 7748434236364146507923) (lf 3211577) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 136354743648356) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 130307766132963)) (node (node (lf 50031738724379) (lf 3539301) (lf 50031738724379) (lf 50031738724379)) (lf 16577454231) (lf 745555) (lf 15906726117)) (node (node (lf 10805829785) (lf 12080685108) (lf 10805829785) (lf 10805829785)) (lf 68723570810909) (lf 122610379350171) (lf 206716776947768))) (node (node (node (lf 1417373) (lf 3277077) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 138548666662936) (lf 58827831861283) (lf 58827831861283)) (lf 55530505150531) (lf 1144036915530023070)) (node (node (lf 117108525670547) (lf 3547567) (lf 117108525670547) (lf 117108525670547)) (lf 1450157) (lf 7315628109) (lf 196819964149830)) (node (node (lf 1286173) (lf 3211631) (lf 1286173) (lf 1286173)) (lf 12416622745) (lf 1531274456545771588) (lf 9298226494919463764140)) (node (node (lf 11476967587) (lf 16912523388) (lf 11476967587) (lf 11476967587)) (lf 16980091037) (lf 51133398294605) (lf 1711438235534458940)))) (node (node (node (node (lf 1335431) (lf 140204243271902) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 15033491552) (lf 125905424130211) (lf 125905424130211)) (lf 17114325179) (lf 139103053766869)) (node (node (lf 927837191354318982) (lf 3359011) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 139650057355316) (lf 4094009381) (lf 4094009381)) (lf 113263053914246) (lf 1013431976446263456)) (node (node (lf 13745439023113) (lf 3424597) (lf 13745439023113) (lf 13745439023113)) (lf 31339638579237) (lf 6375989319) (lf 59930564976683)) (node (node (lf 14832607389) (lf 3375485) (lf 14832607389) (lf 14832607389)) (lf 33539064487979) (lf 188022797254678) (lf 16040927409))) (node (node (node (lf 73735) (lf 3293443) (lf 73735) (lf 73735)) (node (lf 10846892702916925472774) (lf 12080783412) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 104466222612656) (lf 9298167940976408625308)) (node (node (lf 3422740499) (lf 3178801) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 123159932829786) (lf 4228259887) (lf 4228259887)) (lf 58829040083011) (lf 15772442787)) (node (node (lf 101715631349909) (lf 3318163) (lf 101715631349909) (lf 101715631349909)) (lf 103916265447573) (lf 15101206735) (lf 1071985919098699946)) (node (node (lf 10671579287) (lf 1105925) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 52233044189211) (lf 2023651))) (node (node (node (lf 237573) (lf 3293453) (lf 237573) (lf 237573)) (node (lf 128105521160359) (lf 16912621692) (lf 128105521160359) (lf 128105521160359)) (lf 13356277955) (lf 105785658228184424664121374)) (node (node (lf 46732801122323) (lf 3391803) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 138554169589866) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 130307766132933)) (node (node (lf 10404368998033204142098) (lf 3457383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1107989974287270038) (lf 6107586579) (lf 139104127639781)) (node (node (lf 15100813465) (lf 14228168788) (lf 15100813465) (lf 15100813465)) (lf 12685107373) (lf 122610245066907) (lf 136905775456441))) (node (node (node (lf 253969) (lf 3277079) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 116559507521576) (lf 96218878664867) (lf 96218878664867)) (lf 11953940561512599404548) (lf 12986944728738600452128)) (node (node (lf 117110136316053) (lf 3195205) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 15906480331) (lf 196819963920422)) (node (node (lf 6241361947) (lf 3359091) (lf 6241361947) (lf 6241361947)) (lf 2039993) (lf 1531274456545656852) (lf 7449960495)) (node (node (lf 15235080355) (lf 1187847) (lf 15235080355) (lf 15235080355)) (lf 1564735) (lf 68725718605853) (lf 16980476124)))) (node (node (node (node (lf 1597603) (lf 1148553160883421374) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 15704580202) (lf 125905692598437) (lf 125905692598437)) (lf 17114325151) (lf 123709890928845)) (node (node (lf 401425) (lf 3178789) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (lf 14564335813) (lf 7181475939)) (node (node (lf 18143619751945) (lf 3359063) (lf 18143619751945) (lf 18143619751945)) (lf 29140480991253) (lf 14966989007) (lf 13355938164705535475754)) (node (node (lf 4228128799) (lf 3473789) (lf 4228128799) (lf 4228128799)) (lf 32439015923739) (lf 15101272277) (lf 15906513073))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 14228267092) (lf 11745419427) (lf 11745419427)) (lf 103366442483872) (lf 6510338127)) (node (node (lf 82814444134824463330082835) (lf 3309875) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468971) (lf 138553095848026) (lf 7449468971) (lf 7449468971)) (lf 12175256455500821782594) (lf 59930162520101)) (node (node (lf 6789122479188201341064) (lf 3440993) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163571348) (lf 1712333) (lf 59930565189677)) (node (node (lf 14966579351) (lf 1187845) (lf 14966579351) (lf 14966579351)) (lf 855786745484361882) (lf 52232909905947) (lf 1859763))) (node (node (node (lf 630829) (lf 3244303) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 98966247473176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 140202833862863)) (node (node (lf 46732801187861) (lf 3178813) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369121227842879504) (lf 139654889193596) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 5167996997) (lf 1062977070778040484)) (node (node (lf 102814874558611) (lf 3441003) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 14698569923) (lf 139104127639725)) (node (node (lf 3422855203) (lf 15033475168) (lf 3422855203) (lf 3422855203)) (lf 103916399665309) (lf 999920078253801626) (lf 136905708208312))) (node (node (node (lf 385055) (lf 3424537) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 128654135607336) (lf 129204227498147) (lf 129204227498147)) (lf 15369543875) (lf 12987084341976316379168)) (node (node (lf 7822230220957683957892) (lf 3162443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11289668610479358230546) (lf 14832738501) (lf 15638241449)) (node (node (lf 4093878293) (lf 3506547) (lf 4093878293) (lf 4093878293)) (lf 12416622761) (lf 121510599237781) (lf 8523735087)) (node (node (lf 1351717) (lf 10201653272) (lf 1351717) (lf 1351717)) (lf 1432213954964602910) (lf 68725987057741) (lf 139104060407996))))))
set_option maxRecDepth 524288 in
private def p2447683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfdc61981cd111a20b442d8bc298db1d7c4e6802b0052009c31087fb0fee0f0439c87610ea20cc44f089e5118e1a7c636475f937e008c3af86250c4e01d4642c76907e21fe23afc9bf00461fec3fb83f307e21d7a641c6af0f851ff63a886110ff932065c0832d13a20bcc5fa840116cf0dcc1ae89c9045e2d9a63fc7cd130a261c423883d134a251c4068c550ee627844f282210dfe31f6357874f0dbd2efe4c3883d128e31545df4c7b90e2264c4464c1d8a1a30725e1c30111960fdc1ae8357045e0db45e14c7986fe2f025eec37f17752f5e015802717b92f2e18183d5067921961bf8bd69077020c41d886496b7040c5e58b5a98ef1f1c3ef4c37878e0e8a601cc5d10152d6e0818b5b139a0ddc3e38bf513a20bd40148027065a2324421891b18052d6e0818c3106ee1f1c0898bc516b60c0461b4b3593a226fc015802900462cd43fc87fb03161ce428180750d961db44f04c758a9e18ec2e14c73908a0cc2638c7bf0e6131be0b485e298db21044a586ca98d71ecc2b94c69880210e2633c77d1015319631c880e98c705a41df4c618ec601d262fc3eb0ff522a64c588a898bb2e6c4a24c5b987e1fc262cc35f0f9a261c41e8915128e26644df802317e6275462a89e104420cf41f383e900ea0fac24589ed0dc6315e39c87ee98ab00ac0148b8c989b00a4012830106d631341a94c5389121b72628c7670f59313e3b187ac989b08bc1264c4b91023126421898f0fa5311e20083b8988b0754621c76715e931063e4840d178930fe57488c4987b2ba448b4c3b8d3a1bba61cc69d0de92f2e1af87c702262f2c4e68361183227225f5cbf313a92f2e3e3830116b62fac5e58c3788121f7438589b70046090400d81ed067a0d041f485a501f92fd62008bf4986b0c2420b83b8986719044074c318f8e2df2617c9a5108e30b64c287cc98572e6c49d4c2985aa025a613c83f127d309648d87f110862682611c5eb0cf130864128645183f19f460ec50f1015306e4cd88c298331c1c3ee4c179336251a60ac129131e304e4a1888098231dcc37c4c0f8c3e30362428582981720fc4c4488593262212604c80f0a362032603c08302ae2174602c995110d300e5f987df0b4a2752600c36b087a2d9c5ffc2f113912c464df89b70052009c19688c11186211c41e8977130e1f4441289f10f92206440d87830f162c444f289d90d4a153c3da4bfd973a203a5fdc5950a32202a5fcc83d17ef261c3e94bf586120d5a5f9c02b004e2fb259ac9bf00462cd25f8c65f16512fbe245807497db151c2b94beb8f8e0c041b8835697d321044554be78f6a23044d389769767206c40c865f0cc22eca5f2c3db17c70c241dc4be18902160a5efc76d00e92f762fd857697b70e2c3ee4bd98c521fda5ebc2f108692f563f88bd3930e2f464cd8998979f20f44cc87f0979b2e6c4604bcb86e21f7a5b4c02b004e2da25e4c40715e12f1e412863d101d2f16180836b06ad2f0e5b389c897830bc421e4b67805200945b3824c97172e2c45548cb937a26d43e88985108e2694407880d0a36232a5dfc9e1177b088419e4bbb85e210fa5dac55917692ee641e8bb7930e1f425dac60d0bb9232e3bf8082908b21144654bb38f16025a5d8c3ed00e92ebe3838b86975b210c48d4bab8d922ea62b98ba7929625d448c4ba592362e8e4a188c89743266c48a4b9f962e231a5cec9851737269c4d24b978d3a2e5a5cccb5313092e5e01580290d922e5659387d2972717ac3f84b9185e209825c7c98d0fa92e3634e86c8971725d44c64b358ff60ef43fc86270a062cd25c3c7c7170d2e264d28847130a1f42452c98311492e1e1bb87dc970b0e8446ac84711a92e0e3b087f897030bd45bfc029004e0cb25bec3770fbd2d9e5b388aa96f71bf45bcc48909652dde3ab87f896eb10344f84b738926165428d86ee96e3248c5b7c98b13552db635287b48c93153c32484930b292dae1b58b5c96d315242b94b67908226343e94b658ec220025b1c84716c326143e94b5f8fa62c9659288c296bb0fac21f4b5b86021f1c1b8835896b30fac3fc48b392e222ca5abc2f5078e0ca25aac8210f9d2d4e4d3895096a313fc03a4b4f8d3a1b1a5a6c0f10b0d2d2e1f38074969315243da4b2f89ea2cba5a3c44509be12fc23b88ff132623d25a2c6e10dbe14043b28074967714ac59d4b4385121cda5a0c82110192cfe34f873b0e392cf64d3895a96770b6404b4b398f8a205a59bc69f0e452cd6151807496671d9c3fb4b3185060efa597c4f70fed2cb62b7848f08d611a2595c7690ff12ca63c48816964f251c592c99b130d2c8e53380dd15192c864ba895695df2bbc0064b1f81a215c258ec0d106592c6e0b485dc963311c43624b179082252a58ac5970ae22c3e587891e96270ee43dd8818962319943318096961f211c4894af7801a083457b4b0d8ac2157c0104b0b8c3601d2584c7310e6e0abc27b8074960f1d743fc4b058ea21ffa581c85d106301844188850960320ac0064aff8d6a135439a4afd8d6a1adc0104afb81be2be60068af780c220ac4c9884e95eb1da403a475f8ece01d23aec75f0eba01d2579c4d30cc6176a578c30307aa0ee2577c083105e265442e4aed90ba020a575c7ed15d320fc4ce4ae792ee269c4c24ae588ba11643974ae381ee1622570c02f0186061c0b5808500e9) (q (ReplayFast.packedGroup 6 0x293c686c69f0d8d33f626c85e2995b252c39c8a4f0e761fe452b494b949e252c39d8a5707d6343452983c101a20dec51b836516be0cc24a5cd0d14a60f04068837b149e1a7c67e8a3706ca32b419848419082252c3634cfd8782293c34f83370d8e252441f899d07d633f452b85e50fe5344635c87c29a1b044c6864d0f8f1e1eaa686c7050d7602a4051808913f6019c03189c30b4a03f400e8d0b891a125c2564d098ee61bba683c641101533c661e87f286f70dec5298cf107160e0c519820b146d34163e387dc99e307fc1bd8a5319e228cc1058a370d76029c052806700ca10fc21e83eb0ede02a40538089010e1ea4206878e99e3029c051870704c52ba6574894899370dc4678437b86f620f44c3895303fe293c6618c9b14661a7c1b980a7014609641178cdd14b6340e3b986f09937029c052820b146e0fac64d4cf386d610fa661ccc314ad20b62f2858a86f70dec519882d041633ca680c551160120b61bd8a33041628dc0ff8cf106f628cc4cc8a4f078220b46808a570e761fca680c20b19bd20b61e0837b1466082c51b882d14a626642f283eb19f933fe180834099fb1aec52780a9014e0294033806514ae1dbc67a88271042291c52d8695087a33ee40a87a8909f33ac427857108e233a267cc301068533de39c880099eb1cec3f74cf386d628da678c301067933be2a5854d15f133b61828307004133ae34f873d08e61b12427c69f0d8a15dc2b7873d19d520b61bd8a33041628dc4bc8947122a07fc4168371109d33ae2a58ce8909f293c4278a3f149e1a7c36287390e76295c3fb86170afe290c1a0854f19cd213e34f854719ce15cc0688340905b0dec519820b146e080c1048979122a07fc527869f13ee26fc04c8063138616942d585b1147e291c517847308e2151c67485710bfa0184427882d1056003405580fd19ce0dc41a04ce993ee26fc04c80d501b62be2673c2f30f6933961e0833c997f02a40538cbe905f26544174b039606020a671c7230e3e138c25f437b8152029c1bd873919c31c243d64cdf87d628da66ec0a7014a32ca66dc0d906552fb606e8bec86f7251c0ff8a4f0d3e1b14235837a99b31f24379c40d10310dee05480a701461c243d5825d095a098c3b8822f091e0d7c3798951108e26143e9837b14a5335e12e8771045e1bc266ac84f00c1334e31c869499a3100421a4ccf86ca1f42575caeb13113336203843a9997151c664c0dd0ae1331e64386c4998b261c3e64ba997521b12580c82d1601330e05380a50f9a1f4c410835f196933061af83c1087d32ee65d898e997f1ce43d64cbd814e324a65dcbad0ae132e64ce8cb7907e26243e84cb594b632ce206843c996303741954c9b8fa60d7c21f45d1974e15ba232c7c308ca326c2e887f6995f09a413785c30b82053c0a984bd09722be2656cb9f0d8d23fe4c988fe99571164279848c869307b41a48340995315642ee4bd9994e2ec43b38bd8994f1fec3fc862b1885313e2a08c4e97630fbc5d84ca589fa13e436e4ca386e60d5264ecc9d194318943b587f6993b2f7c64e4c9f83aa189c3494c9d8fee1fe43138bb099372cbc26b4c998a0601d4313876e992f13fc2464c9380ca019c054876f0f592c2e585876b0eda324a64acb0b0ed21d9c649c95b00ea32461f787fa96171fdc3fc83ed12b7187458545bd8fe6265c423895b12ee1c742de87b4991f103440d4c8d8b5a1a5a5c7c3eb067d22ae4558841171d322e07b85a302852bd60c8850315e932261788436990f2c9c3e64c818a8612c263fc7ad059a1e8a636c21d05d6098a62ccc0b0f992ee65dc88c2989b1ce436e4c0193ca1cec4f04bff9742261a5e6c2ab00e90e1e1c387de9787211c4d28810977f211c5d9c91f0b292dd6206835696cf1fb45adcb9b132d01664f487c700ae27141c687dd0fbe01642d48bea966b2f344054b1196e216524dac98b12452396587859491c3269c48f4059923221044a580588ebf2d4c4a240598df6232a02bc10316b627a402b836706ca27244e68c4113e21d7c4708bc500b22dd2470c30106be1edc62c87cd07822efa465cc5513c101665e283f718fd015e5ad89e90052009c02c87bb0f9227c447089cd00ae209441089dd13da31b44ea8bf31232246c420884312962324196833117021ec41e08b3480af2d6c4f488e1139a041c02c87c913e2015c4de8029004e00943e88985130e263c423883d108625444d288c311020cb45c081290f6226d40e6888d105a216c47288cb07fa0b0416286f90b26202a4dac9bd136a1904619880b18ce1dfc474c08307fa21844b888e891c32d6c02c87c913e227a4470875f904a20844ee875f13d923865ad810700b21f244f887bb13d2040c01380250fa2263c4218881025207143e8898d108222ac1b58057137a23840e6888d105a216c46583f7189a2ffc21e48e18fa2261442389a506d630cc1fb8353045e300243ec2210dfe1b7a02ccb5b13d2041c08189bf136e01644f8840d10fa2ecc4ee487d881a2f144e68b1105e62d9c1ab405980b2015c4de8029004e00945e18825104227744f6875f139a31b44ea8bf3122a246c41e884310fa23240948331170207341e9888f132a2382636c9ed18da27725e1c029004e00943e88987131e20f442188c3110204a45e18c8113992f0e3e88985108e269402b89bd178a) (ReplayFast.packedGroup 6 0x24ea6aaca4f1a9f1e0c3d44cdd94ae029c052840d087a10ec1af83770782294c423cbd50fa104d66a68a571a9604d431c85e5014e029403280631a9e294c4138a470c1a290c2a78cdd1aaa211c48f89290b86052c206843b0b2e040c6ab836b07e9355e3e4808700ca0c2440c83bf0f060d740f9828c9aab0d7c5b04d538f061a945274d518dfa1a745254d4f9a56352a6a6c1350112021430b86210cd1352e09a8089010a19b4306866e907b02a4053883d0f9d352618183b89a8f029c052843d087e0fdc1e0880f1a8b2d6c3f84d438fda26965ad880a907b26144c38847107a26944cc880b0fda1dc46a0c7390f5134fe05480a70fb61ea437d87391a6e292a69ec6790fe22f4449e4c27984e1f3269dc309076d34e61fb88188aff123c2bf4d3784162d3a69ac0a9014e1eb2699c773101534c605480a70f5534a63b8880a99871ce43624cb381ba0cb25b5c9ab12ab262c4aa4b2d8ea21e3a1bec375028d0cd606e8cbb0fa504ee05380a516d504d60448085026a0df4336413580ce018c09a86370cb618d209ac7c9010a02241be86690b9a28fc6948335026a04ec1858a530f7e18e42f289fb13860c340108d2d0a8e26144c38847107a247c48a8b2d0b2904ee1bb830b0fba1efc4fd89c309361294234830d004104d619a87c3010a02241be86690b9e34a405380a513f6270c66186b10d66008469585b3196604ec09a80ce9a570ddc66e4cc3998634ac3828a529a570df469487cb0b6632fc52580a5014604046958d2f86ea04fa695c0a7014a04d46594d0f8036007435c4d0b9242266c4bc4cc38152028c340846308ba12b2340c0a9014602244fd80671386342a1bec6811a5228fc6188a5306fa17946878a2f1a56330c696cd250fa5330e04480850cde18446614d2b814e02944c3883d122a266468f80dd146e0dac620843f14b60f041f58a5710421fc2694ca3f1862294c1be85e5011202143368d0f145e34943e98987107a2454693cd1f01ba310451b4d25814e02941af8cb29a471fd421d4d0f814a028c0a3814106be33ee0688ce79a3e2fe65fc8914984f309c4c44843865a2324421891b1a3d23964728d1e962b082c19846d784162e321c3c48f09550df60818a3f0a8e18e42f280a501461b5c51b837d14a6165c1c3891f01a203744238a2f130a33ec0a4437d947e179431c86d7146e040c2a3837d145e037458a437d814a028c03189c302160df407f81488daf1b5c08185470b2e247c42389130ade11ac673801d1a1d34861b387d29a1f02a4051808913f6125c2554cfb86be1f4a673c0a5014602144fd8d2302211b5e08180d1070f151c58a4335947e151c31c85e5014a028c03380630b9618d43178ce70d020cd41c381031a4e1b5c1b7814901a22c5236bca3f0a8e02940518d211a4a0522232c8e113090e1e51f87b908ca0d7c05280a30dae28bc0a080d11a42347c1c3891517f2294a36bca3f0f8211943fc86d71a3e034406e8a3706861fe403289c306da1d8411346d79226211c48f8639147e151c05480a300ce270c2ca848f095612c436b845b0919119605380a5087d0cd62e5806700c618bc3408635010a02243378ce714861f043de87b9147e18e42f280a7014a1fd467d8d0f145e349c21e88190ee202242328d29123e211c4898335199628da19ac921107a24ac2a389f7137e0264043806507c20cd451d828b0e6a293c6578921107a25e44ae891f108e2514489856f08d61b8c525869f1692213e38f82fb0e7e213a694c5470152028c04389fb0b2a123c1ae824104ae12c2693c08513f6032c0884d0f947e151c05280a31a1e34840a08149020634961af837d14a6165c624cc49124d343e05280a31a1e348e1b781489a1f151c05280a301a2343a67dc0a9014e33ea687cd1f066e244c0a388470206343a690c0631386031c07f4d0f923e165a673c01f0036172c2b14cbf8152029c3c187510f5132d6527869f06f61c1465f86c7128a211c4bb8951196a1f1435d80a9014e028c03389c30f561dc4377848f0b4a12b451f848d08b6151c22e8ce70f8532d638280a9014e02240438d0e92971dc43d3483f8cb61a523ecc5470add15fe3b886ee8203040451785b1020228bc41f8a53020228bc09d80a7014a15fc4128cb48aff293c1bd8101145e15fc06887d914ae28fc34f87cd130e20f448a89471a3e1b1c2f28d1c8aff03443ec8a5702761a7c2d485a30afe294c523894b130e20f44a386c71a3b1ce43fb4cad8ee21ea24a5c7cd104a337452d47d98d3e1cec3ec8a3f0b52168c5298a47104e34623ecc5b114a61f6441fc5ad148d1f6641385fb0fda267441f89171a3d04061bd86bb129632b40808d1d0fb2294a68fc5470ae1324e0e3867c8fb3029c052843f0fb2324a68eca4f0d3e029c05286c7087e251c1af8bf89a371a7c68ccc870d8d210659386c682031aec089894b1082018c4e187fb0afe040407e801b003a031c18386b91a2b1f243e14ae78f6a2b9c3e94841949e0dec656869f1296210468c87fb00ce018c68a4d19949e1a7c1bd8113129632b44208089010a019c03189c30ff615fc07e801d018e030c26c866d0bc521064208a431a2f18443fd48418152029404480850b6a21042bf866f0d2921062da80d1015202940448085147e152433786950bca15c442089189a2b15fc3174d1386f6))) (q (q (ReplayFast.packedGroup 6 0x40c3848afd14c6247c55585b306ca220248fc5430f5522064c78943110226144d3891f1312262c49f86410b36123c21e81c5024e19f4023853109612bf6384830906e62fd41aa823d04760bc46ea810b009a36e40108afd04c6025c24a8b090a7212b4140847f045537561ea8af1086a0edc06481b7030a0a0457e80971baa01d43a9872e9baf208455982f107b610da586c37306120d5411d8b0c9ba728fc4eb86411ba62aac0ea854318c21eb25dec37306120f545de4b0d86120d541178a0f13ae1f346b9898d0c9625d455489570de21a6c5864dd5898e134403a802107b2057c1dc4dd3947e275c31c86410c962aac554843907b20f5c03a85410c1e1a526e8c4870db9373e4c4898b1356202a6e6c22f02060d4a584c3bf076e06245844dcb87aa10d2630c76518c137262ac86170ff632a41adc5db055e0624597807486a70d6c3dd83529b8b37143e64dc78fa23716232859a9b1f267449f86011b1e1fc26e1c62b0c5201d26e0c6250c4e01d26dfc63f0cfa142c2ca4dbd8f9e2e6437a4dbb86820cf40c980fc9b73102c08683569b6f00cc3704db592f21ed26d9c2170dbd30a60218c289b631e2c6d7c419103136b6173878b0f5536ae3c5841d103136a601780330b11369e37d86e497b71c1c5ed4da587b61fea6d0c20b1b4234da6d1ca23012d216e4c9885a9b432e7c1944d2f88b21362685c5a515791d7e377875f0d8925b601781931885251e3da8d0b0b29245601780330b15230e4c9896c90ef020c084886112e221da1bec13b0c2e2cb430885e5026a294c523837d122a247c4d389850f9a20944618a5a922b04ec30b8b2d0c22179409a8a53148e0df42d98a3f0a8e029405188c314b6209432087cd0b2e261c081899b122a15c40688d2e9187292c34e8a531a4a1f4c4c3899b128e230c65f837b0d8e1ce43fc83c107d60f6c51b8a3b1b030bd41944bb38ade2d265d386c886fb28fc2a380a7014a028c04280631386019c5d98a5b169228bc6c0837d1b321234655801d0abe178c0b5840707b610ea1bec37d020616626c0c921123e266c4d38915130a15c46c087d286fb0294051837c9b2f105c1ae4bb38a8e209432087cd1afa261423589a71b322eca596cd971aee292c5968cbf196a3682596cd970e0a2cb26d0c7c516f9365e6cb85a51b2e1c143eb4d9f949e367639d87ec9b371ce43f64d998152028c1c34d97826a02a4052806300ce18dc2d586969b2b0c241ae4ced938627ec6764b798b4a2de248bc98b122d25264c58948961b2c343e1487f931621fa6c9cd2b14b535360438065138627ec6a64d9199721fb26c7c17b0cf1360e39683be9a9b07ec57e828c9a7f0dcc21f4d3186021f0a647c7710e612dbe4e189fb19da1f0a5b1c389086910864cd8d82827704d405480a500c6019c09d84210d2e18ba4a8cb2112491f5e05480a313f6022425884b308fa125a319cb6312a110862108a530c6618845238a4316de1f5c3e48a5a96df108452986330c42291c52181350fae323c52d47d7904a18f46c68d72884318cc09d81350fae296c3e2881b0fbe1f6c40b879108421fe2596c0a9014e021c0448d31165a1eb23ebc6330c42291c6c68a430c7a200c5ae881116de1f5a5aec0a7014a35323ebc9490c6604ec05480a70fae1c143d647d796ba28dc05380a5010e02243fa8751087e1e3c1c58d3114661f5c69f4d8d8152029c3b887a90ea2362e3b98a4e9b132dac4054633826a04ec03180670c65361e1e08bd49b0b0fdc1aa46338152029434b863296f31c045bc4d8393321fb26c0c0d106be05225bcc0a901462de26bfc48f0b2935f63e68d7b97fe15ba6bcc6fd18a535de3b080a9014e1bec3d64d758c7a20946b9cc2f101535c63b080a9014e35ba5d1c76116b1246e48d8ba30655348e3b080a9014e1ea209dcd23027616ac5294d6d9a56294a5aec0a7014a0e0c5ae48878036007c2b1413b9486348c03180670bca04ec3258a5b110e35b431a4d6f8dfa1eb26b6c5ad1ad9217e42f80829adb28fc2a78a2f1693351c05380a5066a28dc1f5840d0875221e2cf8d22909f2bac3e6483d97a61f3209dcd231486153c4fb80990bca213c52d8b4902761f444c38989130a266c4c589a7122a24ac4bc89ab123e17042e1880b101e16542cb82c50a3206a422580b5010621744ca8887120235b451f8621107a295a6b6cd1f0ade05cc26f815509820e7438c87b4827717944108a570c4228fc2d68a2f066a04ea5a4c84f14b6348c5a48d6b9a8e35a62d68a2e9a8f0d9409d4b4986be179452b88211a8d213e6928d231486018c033884f0b3e18d2427c54f0fa626144d3891f0b2a123c4c3899b12f225744958915128e04d44fb80a9014602644df85e50c4228fc2b7846b095a16b451787c9102e206c3b887831aa6105c37e8a4f169228ec5258caf109d348e521806300ce18bc31985a71a45359e3b88d659712202a691cd230b4a294a6b0c595124a25d44ab86ee9a47348c6b08a5a9a4728bc523863d1a45358e041886112e2224c0e54d4d87ee3532691cd23027704ec51b4d23904a02a405380a5199e26244c589ab1016203c3b883f71a461ea26b0c1351abf1f246474d5d8f92206a4a0c943128133f600e816919f9356e081859a9a9b0ddc21e4d4b87821fc266ec3c70fe104d609a8d4d1a96179466e4d5991c2) (ReplayFast.packedGroup 6 0xc401783408ccf19ac0498666944f023c045866c9447156c35a87c2943f06fc0884a1b890a12aa50bc47d0955284e19f8345060a089a507c5590d5e120c26a858b0e5e269c2f0875915c1280e56185eb157126564ca8a030fd9282e2c481950b05281e183855d0f85280e3f783c7151a17ac54549ff853a1cc24ddc01b060e26ea4fdc04100860d4a4fcc07102d5266e0f7899a9387082c5ab49bb81e226de1a0833f0556089a4cac9950fd9269e39782a30e6d266e14f8224932b2a742f58a9a932708245a7498b9046341a010c9d7004126064f7898092ff277c4bf497d93d625f24bdc9f312f525de4f3897692eb273c4ba4971938e25c24b2c9e312c9250e4e58942926f274c49b492f93b624ba4c1c40117c9025e4e180969257270c4954929938224a201fc02d007d00d64dc803491db008c476404f805a013a024c09b0091012e04d804a809300dc024404b806e012a04bc9bb012d006600c8096802f005c04b4015802a025a010ca0f00412606513802092ff285c010497d944600824bdca2b004125de50f802092eb281c010497193fe00824b2ca1b0041250e5018020926f282c010492f94260082495c9fb004124a64fc8020811b0234010408b81160082022c0450041010e0218020807f00fc0104035806a0082476c9b70041023e047802080830104010406191da0182006c8ed0019020e49b8082906f24dc41b4907926e241a44ac937112921e649b887890ab25c442a483992e220e241ac971106924164b8890491f725c447d4833930620ca468c98311a122864c188a090eb260c43a486d930621b2426c98310990bfe4ca82fe924f26544b24901932a2402457c995115d21ae4ca886a915b264c45648a39326228a438c99310e122764c5889c9217266c6da48639336218a479c99b1255235e4cd88d69137269c44d4859934e2162477c9a7125121864778860817f23bc05f48dd91de2372441c8ef1105225e4a1889691e3250c49748bf9286249a278c97509e111564ba845483d725d40f547b593021ed245ec97f0f6922764bd87b4913725dc3da489992fa1ed2278c90b09e111564788454912f23cc22a42ff917a0bfa433c8bf05fd07ae44d81ea90c722640f54861913a07aa42cc89703d502fe43380be8107218c041485590c2020a030c85900c1214e429806090732154030400d9072003241bc837001920d641a800c906720cc0064b438d6e2d0a3afc69d0ebd38663e88ac695eb029457a4d57882e355a19ac365066933f62b08cfc905700a44154dbd8d3a36f21a4c30b069130463528c109b730dd46dc42df813e0b7a0e5c09d0395073604e81cc81c7009c07140e5804e0392108c0290421083e014820e821300e40844237807608da23bc02b08ed2d1e0158b4688eb00ac23a4479805611e2024c025009114ce05085328097009402540e1804e038264bc033192d125e022849681f700bc07d40fd805e03f2027c03f009d076605281d89677011459d411180820442116c031045909060218240891b00cc246422b806208aa113c031044d08a60188228844b00c41124989814a262207fc02f01fd34be2798d2e995700cc655482b8d3a1a9c354800d041e20ac4c9889e910310044404147809a051a5b6c4d30e6925e64cd897916d9385e0ea843e9c2b1d443fc4e138a5a147c3d54e118f4a14843d64e0f971230ca706c04d096125864ba8960933326643e84e0b832218ba704c04d029137e65c48d06918b262c462495d9336257242ec185087121466fe8779010621744ca88511bf21d0c3a08060933326644c34e0783760ee257ac7f915ea1fea702c7530eaa01d2701c281076d38060c087f090b7216c0414dff85460a326fec6011bf70f3c3f84df98fde1fb41e783cd0bfe01826fbc647101d37d606c83cf065537ce0c0832a90af018449b88569be3192c6f7c54f0b2937b62f58aa889fb1e9427e87aa9bd706d421e4de983aa10ea6f3c69d155920be417800c98e331c41db4de580c211d442988f9930623e26f1c90f11ef265447b4de187b61fe2491c54f1316248c2cb40ff8186061c07f4ddf809a04fa6eec1f503e60eda6edc7bf0d5e1acc14683b69bb317ac3f64dd783fe08bc12d4999933626643f74dd5853e0eda6e9c289076d31be1178260931306bc0c281d892af0bc437f87a49103376c55683731bb20d4c11d823d11021f1c55887c9156a375c3dc87030f9a26244c5893f12ae1dc43b98aaf05e2374c48f874f15561e9c298843d038a19f24abc7cd131a25d44ab8353045e283c51f86f11ae61bdc31c86410c96123c5558aa918de025c0e88167038531be3528aaf141e275c6ea84d318de00826edc8810d3a0dcc6ec8353045e1f1c55887c9156a375c3e6898d131225d44c58957127e1bc43b882f10e12247c5558641087a071433e85310f553766440835106e628fc4eb8dd905e21bfc21e843704c206c40c783d7026201d462781d89bb322041a88373141e275c178843d086e06c41ea83d70e12098412d804d0456006c0884c198a6212aa440c373110230645584dd58d361a743528aad155e11fc586c4d108d122061b9830906aa08f45fa8a0f147e220455a8819103614b40df809695fb153c554488186e6375c3e689d7147e283c184837317ea0d5411e823b1bae2c343b88773155e0bc46ea8a890f96)) (q (ReplayFast.packedGroup 6 0x2a1c54d85e70a9205c45d088f30ade347c2e185c108e2037c06b89fb117e23844d7893b101e202c33c819f0a2a0b14725ce4b02a927ee2cb869d0346242c0aa82f7106622220b8ca99153a2a6c2a485e714722824490893d135216542cb86750cf2203c405850b033a0b1441d88551222222c0b885c3125a245c2b784730a6505c60ce80b502e2055208dce3b02362a5c5448a73151a2a3c4e68a05146a2a2c2f3854913f62e84479856f0b861704239847102a2053c0a98e6b0b2a22fc4d7880f10160fe41ce851515da242c351882e9cd7305c288869d12160bec419890310a61304732c73f132527ee5448e651519046e17a8e3b02362ab45598aa90a9e38fc4fd4e0b8fee1fec1f7875c93f72aa42a789d7147e27ea08dc2f51c76382c4f08a7d14322b0c5698ab90bce153c08d8ba111e6242c2b78d1f0b821124734c0d709be399e23b88f50d522c0272ac3f910ed046e2a785e7149228644538921127a26a42cb8679101e040c0e2819d07f239441bb843d06c2046c1a982dd045e093a705c2f51c7639542a48e0b1c7e29ec732c5e70a92248449e85970cf2040c0e287c706ee10f41a983570592398618582409c17152471d87cb18f62b244ef8a471cbe27ee49085950b2e123c08187c706ee0d5c3df87c106160c344fd8e6117621fec70584389cc32cbc234850109fe1fda63dc54905ea179c7308921127a165c33a867900b20674732836118f6170c496869d113931ee0ce814f02a6072c63d81089ccb1a74050820b0a920bd444e88bd0f6a24b45d688450b86170468f8d81029e137406e83c31cc7072c41c88929cc3152472f49058396130448288929cbf0bd471f4e559c762b0455b8a79157e395472ec35f06c2299472dc7c70b621f7a72cc5e50fed39562a3820b1486276c5208a1113b239344538921127a26a42ca8597101e202c08183fb07f214641bb883b06a62444117824905ba10f421b81c5176219f426d85329c9b0bd45d08c1b12160cb46c086a10d46037c06b83c316023354724c5f91c8b11cc2b74e439066240a71fc69d1215210e6ae88429c7b18ec54548439c76395c71f8ab113d22b1c5408a21159e2af45518adb1526179c2a482f51caa2a8c17a85e7041629445108a5313d627a471e835f06ea29b406e88429c7f395c71d8e3f153a2a645048a39150e2a6c2f385490f9a35d44c38985131e2e8447988e11736250468f85c30b82165c407867501be035c7264e3f9cae38ec71f835f06ea1f444c38985131e2e8460d88f311c22e6c4a0880f10160fec1fc8e4305ea2e047228a7b14fa29dc5188a0114f2153c7244e459016306c5d08e59155a28f45068aa914c6082c2a78595065a242c28c80d30d42391272cce5901ba0cb41058ac31572179c68f4e5993fa28b45338e5114c9395e71d8add15a62b2c4f88a2914b22a145538ab515822a5c105854f0f9a179c1b182f5130e35f45d08c1b11e6242c23984710ae20ca42e186a3015e05cc1e18af89c7f38fc55889e913d6294c5638a81144229445678abd15462b6c54985e70a920bd471e8e55935626a44d78917113a23cc4a085710d421a8c2e18679015e05cc06e8b0102a2394e44681ca9c7b0bd42a485e70416203c40583fb07f238f41b08e51127e24f448b89b5113a23cc2b885950d421a8c2e180af0a322bba728c5490bce19d433c8c1d10aa224c0e5817102f2393e2e18571122e24b271ec80f1c9e24fc49e88c511e638f46c04e4f901e0fe41fd82f50cea19e460e81c515da10e448083c11762360426d88c111de226c2e086a10d3e130271fce3f153a2a645048a391536179c2a487cd1aea261c4c2898f174223cc4708b9b128215c42e185c10b2e203c33a867902f202bc726c1a302aa14241628e4b980a2bb271fce3f1c8e29ec53e8a7714e629e417a854f185e28044e48a31101e0fec1fc87cd1c93179c4c3898f174223cc48589410ae2170c2e086a10d4619d4057850915dd391e1b18a89151a2a2c2f385490f9a35d44c38985131e2e8447988e1173625042e1880f02a20fe47214e3f8fa2261c4c2898f1742306c47988e117362504407880b07f60fe472182f5170238fc53d8a7d14ee28c45008a790a9e16542f385c10b2e242c28c856f0ae211140568e458d462bba721ca89151a281451a8a8b0bce15242ca85710cf2170c2cb851902f202bc08a8aed10d6038271fc7d1130a2e6c40783f907f6202c4c7894111c2261c47982f51c7e2ab450c8a4915862ae42a785950bce242c2e085190cea114c38c84dd15da24042604e3f8fa2261c60d8b8105ea26145cd880f07f20fec4c7894111c226345f4820b06520f041e283c3087210dc0e282dd04920944117803b01360d4c0818e3f155239062a785969c7f308455b85490b2d308633c8c210bf22c0a71ec3950b8538ee71d86410c962ada71dcacb0c762b0213dc27b0e6538e656385eb157938de28f8529096138d61448b089c6703e41f4833e9c632b2c2f58ac09c5f06d40ec4e2d98c201d424586e29c570b4c16b81fc9c530a2470287309c4f381439749a7812a149439b89a70515389629484969a071a946814e23958a17ac55d4e1d9c3a388656c873b15a5387e0dd816a9c3b2b645f28ad29c370224042866c9b6f04045254db58d3a1cec3624d0792ee25945f2c69f0d8928ae0188db68cd7) (ReplayFast.packedGroup 6 0x28fc64a4e1b85ea0e3c70d8dc89d9b14946974e1b8c2e1fec1e08e1b19522d740a58c331d9a0e8a6e4c6170ff61fdc1578559122a372476b819300ea2cbc2f08ed98186387a76bc5590c2e3b562d285869da724342994cbb99761f42768c6ad105e3b445764e7f8a921f444c38985174223cc5cd856f0b861704407880b02a2137c28a8e7e9da30fe43bd880c9d9f17bc7224ecd91ba26c2765ce8d15853b2623585729d8f082c7264ec58bfa17e44184ec386c617a617a85e89d830cb475fc7af0ad61b2275ec201040e33ba75dc69d11353ae604882409d6f245c2b74eb58a9615345804eb39d3a242c758c55710653abe105869d1a6e319c756c6c915da13b44184eab8e721fe2754cc1704161a7469b86c909da39a4753c74d00c225aa752c26f10c53a8e1fd880e9d07082c34f83630f9e261c4c28c1718362e6c3638e831b013a866218e9f85de1ea20f5c7d1130e07ac4c64e9d8d563a6e2aa890a9d2f072c33f41eb96420bd4352890b0aae155474a86f10eee217c419826f040207aa74ac23304622bba728c7731ac931ee3b687f8977f1b8436e82ad044917a61e182070651046e47f8cd480b338ec08d86bb0bd201645598abf15922a545128a5513da2a0c56f85470bce0bd45b4880f07f60fe47468adb06c61f444c3898f174225042b880dd1ca12da62a389ab135e245c4da8b691139016635d8e3b1d1a016456e8acb13e228a45428ab5158231ec54b40599c763a3402c4a438a8e3a1a504cbbf1309016602c8a8d15262a2c5218d7515221dc474a405985ea3a5c2a7805914122b1a74bcaa9157a151c504c7cd130e261448588e117361654373880a80b30bd435d854f00b2203c40583fb07f21dc47438e951d2e28745268e9b15a901662a789ab135e245c4da8c0b113a25042ca85970f9a00f402c8ab10bce282274dc7cd0bce263c19a89411ca13a5635787570e5e1fdc3fc8b2f1d293a6646c892d195e0e8274bcaa9155e153c7434e95832e18ba749cb7110153a4606e8e8f8bce15c22f4c11b0bd23a3637d8b869d0f1a943b9890b1352202a2f4ce3b0bd22afc54a8adb15062b7c2a782f506c61f444c3898512162e6c74345e98bd2273c51b8bd894871dcc6ba45e98bd2296c4f98bd88bd338ec52185e9139628cc0b886a514fd17a671d8a430bd226ac6058e7b1d113a2e4568b010d5609ca744ca5313d62f622f4c5e91d0f0d8c40587af0fa226144708e858dce1652521c2f514862a0453c854f1ce7242c6624a4385ea39cc485854f13b6290c55e83630fa226145cd880b02e21dcc55d4e73930e26a473d85e990161dcc73c411b9c76199c1c7811b0bd22b445478ad315720bd42a78e73135622744f18a4b02e239de3528acc9ce7278c525880b02e2342e3b98acc8bd3199c1c7811b0aca38ec72f8d0b157e2b2454a8adb13da2a0c56f854f1cf6082c2f44d0b9c76342c54b8a8d139a281451a8a931516153c73987cd1aea261c4c288f3121623845cd82fb05fa16542cb880f0a3206a41fc839d10be172422588329a1738ec17a8d0b0d3a39dc56089d9142229044ed8a7914862af410583631cf6261c4c28171182e306c5cd8abb0d8e0ca4741c80f10161de439e873f078a3a061fd8e7f87f22c0a73bc2f50a9e226c4c28e7715ba39ec5424e7785ea153c44d89851cee1f345404e7d8f7e0d5a73bc2f50a9e226c4c28565041639ec4f482f50a9e242c4d4880f117a23c445f889b118224ec73b89469cf70d8c3e845e9930e26144c78c1b11e623845cd89410b2a165c2f4880e9cf327ac529817115a939de2f485969a170bd44ef8a4714f62adc563854f06c61f440b88987158a1a7c48547df8f8e0ddc68587de9ceb1f1c72e4e73946e273c34f8171152139c60a98af89cbb16a472e4e6b90da214a2f4c1a91cd200f41fc880b0a32215442d886f112617a42e18679029e39aa2f4c2f50bda17a466a83c3065e3604056836101c539ae1ca81cb06c23602734c0a1013a19f2733c7510fed397e3e383770c5716943ef41719c1618ac314875d17621fe208dc11b07ee10340b84e579486006400a8017125d31ee1b182f50a8e179c3e88987130a263c5d0890b11c22da64a085951413210c33a49fb88ee003447e4843889e15c42b780d709ca399a0b8ce3b02e2210c72b880f135626a44d78917136a302c4a089fb18f639a42a785950b2e2da453b8a0915612da64798b690bce15c42e0856f0cea19e40bc80ad0896137c0508e5e9cd32b3c5048a7c9cbf00f4735869d14e6391e17a890a98f729e455e8a099c8e1f424fdca7b158e391c70c41719c762a7454c8aa713a2282454f8a871536179c40781710a9226ac5d088f3136a1f6468f85c308e2037c06b89fa908738ec63d8ab5155a2aa4544880f0a9e210a63dce3b18f539761c687de98f7151c63d8ac1156e2ae44ec8a11148229e4545880f041626a472e8e4c98f7151c63d89e114322b0c5478ad30bce0bd440789ab1352245c4da889d11e615bc68f8595089e39a42e04c7b8a8e31ec54b8a73151a27345028a35101e179c4d589a9135e245c4da88f3128215bc68f85950b2e170433c847308e205e40568e6a98f71f2c72f880f159631ec5424e5f8a8e210e72f89a88237210c08d8e6f8f8a206a736c8ef167a32bc38f411b9c76046c54e8a99154e27445048a39153e)))) (q (q (ReplayFast.packedGroup 6 0x91c6c043a991822e6c47082f50c82151c2ca8efd1015091e2da8a8303ce2b6c1e089ed14aa28943208547048e203c4d48ec71db9091e2a3838d13da295451283f7086e10e416e8c31170e04cc37d835315a208bc76388a70491079e3e889871836044c4f68a55144a3c046c089ed14aa1f444c38c1b0bd228940898f0107520fe41fd89851736263c4a08e1b1842191442d88491dfe0dd41fb898d17d20bd41e08547121610dc0f382dd0092091a780c7d1130e306c2f48e1b131e25044c28b9b04023c1478083fb07f220246104b5d8db62d7402c4e4d81be035c66a885316022134118804904992d765ae8e4c97cf0cb434f8be69e0f246c68f4ef7913625143634e4d94b627cc64a4b5d9b9239345ae83631e2539365ae82f50b6a37247838f130fa2261c4c68985131e306c5f48b9b12822dfc70d85e9065a03747268f0b1e1a0ea41fd83f91842191442d8849116e012416f825098433bdc0e58c2087530bd43e8898718360cb406e80d70bd2386c5bf8985173626345f488d7101a203c32386451e223bfc42d8aed109222dc60281570752078c02482df048d393617a8c1b16fe3c5472680370076093278ac09b013e0942789ca5313d63252788c2b905860922783c5b50052082c10082071e0e1f444c3898518362e6c70d8f0b1e1a3c3e7808f0510120fec1fc8c671dff1f444c38ba11dfd3c364dc89f716162862782c7d1130a2e6c40786450c8e20344c38c1b1c36235c5d0820100520bd4782820700523b143bf8aec9e17270404c8b0b14913c1677d8f050a9615bc784c44912153c1641a88331116217c0ab8f049e0f27ac5298b0b159d3c1615f83a89e071f444c38ba1197615dc75a847319a93c063e889871836386c4c28b9b1742202c40686470c8a0fe477fc85b10be2bb466a8ec508da3bec4194e4d9836305c17a820b1d82393277dc54d01ae32ea236c54b08da15ba77cc46b0dc53bde446888f10b63b146c6cc1d0ce92d765ae86411b920d846c68da7145d363617a8dc91dee0d8477d8ef91b1a3c044a288e10a8e165477ec6e711353be63fc87f707da3be277dc1ff04160c946c687f90fee151c1f685e512b6347c01989e312261b8c34d889a9def19041b0835f101626ac4d788c5136a250477b87fb07823bec19780d11dfe028c0528a2f1dfa04fa77fce8b19293bee014820b040e0c944da89171cd2347c2a385950bfa17e444e8573089e018447e84769def202c4d589b5122e25241b08eff0bca3bdc780854717e63bea780c739169d3bfe3fc87f707da2cb477cc95b1d17271c6d3c5b118612d766e48e8b1b4e19046e48eff1b1a3be45968b5d0ff6203c1e089ab118a360277ccdc91dfe1ce417a8ef90ff60f046d04ef99b923bfc77c880f07ee17943fa854706ee10e421b81c5055219e44ad893d004626e44e08ec69df31ce477c82f5135626a44d78949118a25045bf86c70f5e1a7c7348e4d13721d7450e4eff8ff21fdc1e085e51b02231c46088c917d223845cd8941101e0fdc1bb8679038a10f416e8249045e0d4c77ec1031ddd369e0ff820b1b4e363677a8d8d19293bee2ca803d16d13a2e3208e8a9df318746484e8b9b920bd440589ab135225244628b7f0bd23be403b807d1d1636041e087fb0ff2179439c8b690d8e1ebc7264e8b87f6202c03f807d00ee26ac46285e91c360bd45bf89af128226a446b81ff041608046d38ef70ff60f0419583a30742035c0cd86790bf215a466a8e8b11393bde1058b2d1ded369e3fb8b2d1b4d3be66e4880b1356231470d82f516fe3be45ae8efd1b020cb41e087fb0ff2179430e8efa9dfb07fc1058da71def3bf43fd83ef1ded3bf630e8ef69b4f1fe43fb83ed12b600cc6d389e29df316d46e4880b135626a446b88c51c360bd45bf8efd0782360419583a30416080406b815711120fb41f78ef913ee2cb452588330fee3bcc3ab8a4e9df33bfc100820b03fe26ac46282f516fe00cc4dc89e31066152c44e8ef90d361b8a77fcc4312b61fda77ecdc9101626ac4628e1b05ea2dfc3fd87f90bca2cb430e8ef9065a3bee06e8739135e25044d589491dee1b342398e691cc619e277cc20b1def310c77ac76113c53bce2a586ab11393bc635b827f0e613bbe2a385969daf151c44e4e1b85ea0f1406f832a9b93272c70d46db80b2372476b86db15bd3bb60da843a9dd7006400a80428db7190436d4ea9865605cc1d1411f823e093a741c71f09c61c8a36dca8315b63a0c5688ab315060d8c3e889851736202c4c38c1b05ea1b6c7544ee998ce2bb2772cc05115e09cc1d380af02ad1b6e3b8855914ae27bc0ff832d01a21dcc56b86af13361cdc39884cd0eb61b6c03a86190b153aa6405877315ae1abc7548edf8e9e1b8a754c48915653a0e56d83630fa2261c60d8ec3131e25044f68a55144a3b9c74183c51d513b5e76f8ed69dc71a7c39e871e9d5b082c34e8d370efe3ab276fc5590c2e245476f8ee506c63b8a772cedf0c2e1fec1e087f71dca3b9c3b085590c2e24545258c949dcf082c5dc8d809dcb156430b89151dc7294c64a4ee184161b3276cc3ef17622cbc28085e11db2162a76fc6170ab2245470dca331929372602c8dc91c353b767468ad09c37397c5594dc9871e386c52d8dc91569386e70d8ed6980f0afc603435b8ff61fdc1ad85dc9db734345574ed793ae) (q (ReplayFast.packedGroup 6 0x81c1498295074e055c05e889b0dd2092278dc5b513aa3c6a388c99d19ba17fc1e387ef1bfa26ac46c83f907f60bd45bf8d810bd238641008cd5074e22b413987111315371e6e3899d18163cd43e88a509e6b371c4ce88c5134225044cb8b9b11aa302c79a4f3d89121b9279dc77904e53cd61e382f506563cd479cc60102f2190433c4f358fa20f1c6c0820105ea0cac2f485b51e72179479a4f3994420fe41fd82f5078e36345768ee51e5f19046994dc799ba17947978dc7118a302c79a4f37956215642c34f3585ea0f1c19580d113861f445588acf0ab23ba2799c0e31e6302cc05685969e5f0bd41e38a51147a3b9c2ac8a491e5b1f444c38c1b1e570cac0688ee98912162a6e3c2f51b8e3ba4013802500ae2dfc4648c1302493ba66e389ab11b233742ff83c70fde37f41fc83fb0b6a0bd47748039000a00dc51087d1130e263c60d8c130bd238640938857074e19cc45a880b0e2209ca774c9ab078e1fbc39c8cdd0bfe37f41fc83fb0b6a3c8c42289910fa219044c5877110a22b547748747159e3ca6357873113363c9e37e86de9dd326ac1fc83fb10623ba2791c9ab11b233742ff8dfd07f20fec17a83c71b0217a470c82011062215c1d38aed116a191413988511015371e17a86411b8e3c8c4f48f2597722dfa6e3c03d0072371c5104f2399ba17fc1e387ef1bfa16d478d4f218912160a78fcd810bd23c761008af89e37190446c83f907f60bd443a871b106217a414988c1074e23840ab80b58aa602d42cb4e1985ea17a41958839015e222c0ab471b935624fc447871b15d92fee5dc8ec290eb26ac49f888b110a215444686450e3730740e5867c848f16d417a8059078e091c56589f11452296454285fb19ba26744cb89a1122e26d446a894104ce0d842a387d91a3e2f5c44e844901be1c6c1d183a103d220cc44481570c86066c33c471b8e36210e0d6819f0cf11c6e68f80df0fb211245eb854705ea1c6c15e83a702ae222444288751066223408486a303961664421867e8e370ffc47588950106072c6df42678bf633744ce8c0b118a245c17a83c70fa236044e18add03fe2b4c2a387d9113a11ac34d87010dc1091e17a8059078e091c78d89dd148a099c03f85470caa3c7440742679c3229ec5238a4513ba16d417a83c70e360acc5fd836114ce1f1c2a3877f101a26ac4d4889d17a2235c34d8cdd0fde0e8c1d086030c0a1ce438a826504ce20e45628aff11161cc40ab87350156149c4bf830b1b72005a5fdca4513ba0bd41e3877f17f6203238dce1914f629144ee85b505ea0f1c2a3871b1e3b26ac4d4889d17a2235c66e87ef0742180c302871503d20a4c42b88b504e51c6e50a89dd148a0f1c4068c0910aa020c42d888b116a1c6c66e87ef0c06181466a87471d951c6e17a899d132e231444e88d507460e840f4871b04e6016c103815701ae0cba5fdc9ab135223145e888d71c3617a466e83a30c062fec4428cd49dfb0bd41e3885510b6222c77e8cdd0fde180c3028cd5170b17a41498b8511813bf617a899d132e231446a8bfb0745386653d82f5078e2b1c1b18ee7158638644c3898517a2235c5cd87ef0742203439c871104ca1dc477e873115893c6e2fd8cdd1e33265c5cd8c329e1f037c1974bfb85ea386c19580d702ad2f5e2a680d70ae1091e02c83fb07f23c3c1238a7b17ae0d846d38a6697af29ec52289dd142a0f1c7468ac31386230442288e11736268c66e87ef0c0618143a38cd510b6151c588c65317f523363298b1118cd091e1fc83fb078e17ec66e899d132e268448b88c5136a2e6c4a0824717ae280451887cb1b1a216c4668ccb06d12f5e50089c914620fe41fd82f51b02386c19580d717363c6c102820d1db1091e78c83610bf633744ce8917078e2f5c4cb8b9b134225046c6899d136a231448b82f51e36082c19780d70c82151c2cb8e690072091a78dc6410a8e165c33a8595113600e44214f198bf633744d08941132e2e6c4ce89b5118a245c1fc83fb05ea0f1c5bf8d811c3617a4195820101ae19042a385971cd200e476c4f0f9e1e29ec54085fb107a3372787c3f907f616d47878a1513ba291456383630fa23c5e1b182f5078e261c4c28bd11836235c66e87ef1d86360470d832b09de080406b856919aa214c419889b110a22b4355815704e60e9a787c3f907f60fdc3f1838f0bf633744cb89a117362504782835f06c60d845108a510c823c2e33c880b0cea07142878439087a216c153888d07ea05bc0e54f058bf633744d08941132e2e6c4ce8c0b118a245c1fc83fb05ea0f1c6c08e1b0bd22dfc195820101ae1f445108a511db3079c6c6c6451b19079e42d8f0b15d9016602c81e71e090d6e30b87f70ff6156476c835a9e1b1fec3fc876d12b53c167828a949d8b216c5768ec51e1a3b1c65d4f0d81b60354785ccd508da20ba782ca37139e3252780c90115d93bfe35186a1105d1b6e3208eee83cf01640f386db15913bf63578edd8ee62b12610c4eb0ae52d7637e87a48db7291c4ef8c9483cf016436d8b5d15062b7c0f38c2114dd3b1e2a5854d105d30866108e5b95b639563828b86984303741b089ed14aa289417a85b5199e261c4c28c1b1736386c2f4832d04023c3a1d4c1f30515091e1fd8e5483cf2a0c0f3836315b60d7c72d41e78b6a2a0c0f38adb048e082c76e42478752) (ReplayFast.packedGroup 6 0xd7c320880f1356302c3e68a810f8e18aa374c017128516a64e48a3105ea0f1c43f8641101e26ac4d488c517a2235c6c0832b19ba0e8c1d0829103ba02bc2ff885310ae20e445088b51116083c0ab8cf500fe09ca226c2f5078e1ba4459836306c2190440789ab135226bc46289b511ae25041d183a117a216d417a83c719ba37f43f785ff0526237479a8c310b5239a44e2844c91bb16d44f48a2114a2113246dc01712f922ce2da82f5078e21fc0cd899d132e231446a8b9b1b0217a419583a3074220344078201015e0afc3238157111622cc3b98272833721fc17a83c719ba1fbc2ff88dd0c82203c4d589a9135e231446b894116fe0e8c7348831033521fe17a83c711b5066e70c890f0102066c380c5330cf91ba62da82f5078e275451e8a0d0dd21c041b08641186626ac4d488c5136a2f4446b8cdd1bfa1fbc1d185ff10fe113666a883910a6221443780b501c6055c19781a30402166c2cb844d1065236e6fe899d132e231446a8ea88e031f1c5068a3d13aa16d417a88db170a283c40789ab118a270c1bb8aad0e021f725c2cdfd187e37d2507c6450c8e0bd41e38a0f133a265c46288d517360cac1d183a1101a034c6034a0f8c8a191c17a83c719ba1fbc2ff88dd1062215c5768969141e20344d589a9118a235c70c83a2941f0bd41e3877b057e0e843a588d9118a270a46ec2f51709236e51e89d505ea0f1c3208c33135626a446289b517a217a41958cdd1bfa3cc42ff8e6b01c51ba651e89d50b6a2ac41b187d105ea0f1c4c3898517a2306c46b8b9b19ba37f41d1880f0bfe191c70c4125848e01640928a770dd2397c54048719342250433c46e98b6a1ba41b283f907f620f43208a01139228c417a83c719ba37f43f785ff11ba202c4d589af118a26d44a088db10d620c414c887091b721cc4478aed0396236a46ec7391bfa190450089c914621dc44288a7f0e3620c43a38f2914f91c6e439871b15da26d428c80b98b36165405c81088dd328044e48a3107f20fec17a83c70dd21f444c3898517a2306c46b8b9b19ba37f43f78d81065617fc14c80d30c8220e466a88571016222c456896910a2055c3a583a7040a09ca374ca01139228c41e387d1130e26144c78bd118362e6c4a08cdd1bfa1fbc6c085ff053226c2092c24700b21ba472f812490e33ccc1974125824a0d841af8641147a275479a83f907f60fdc17a83c70fc60e3c46e899d132e268446289b5173625044058f0b0bfe18044d88207065e3cc4071886910e2216c08485190b3526c64188c1f15d923763208a3d13aa3cd41fc83fb078e33746fe87ef0bfe21fc4188873111e1c6c57681cb136a319c4d7894111b719f46df850b0aa604242cd487f8e8e21d67468aac8dd301641c78247024a0d8c558836114da19045288a2106be0fe41fd83f705ea0f1c3f186e9118a21d44cb89a11736250478585e50b4e0d8c558855910fe082c19788a981a2161a43ac35f06c60d8455886e9136a231432083f907f60bd41e38cdd1bfa1fbc2f285ff115224ec5cd8875101522a61b0836314da2ac42d3836306c2294451089e910fe082c3a3832f106220e44478aed10de072c07185531b7d21fe1b18ab10ab23c845674875871e0f1c3f7873919ba17fc2f28dfd15621ba44da88c514da19045288a2113d20fe41fd82f50ee2214456a887f0b4e21d243fc20b0e8e0cbc418883915da21bc28c80e3015a166a43acab10ab2294c4f58acf1e6e1abc50780f501d6160c398897d091609fc03a46e994da19042ac8a511442294c4f483f907f60fdc2da82f5078e0e3c46c899d1356363c38d8cdd0fde202c43a85e50bfe1ce43b8885110622b541498747074e2b3c0a581570d5e283c65485e101561cc4292897d03e60a141a9810d002d04966e383f7024a027404d809f147a0ddc3e38e5d145a1904734893f10fe22a40938dcd049d04961fb85b5024a21fc45486e9096e00e401b803b024e0ddc0e2843d05ba093a25bc3c705ea231419580d31bea360410085e916fe0fe41fd88db133e265c4d0896111aa2e6c4a084b71016237470c8cd5074e22b479d885a91bb202c1fc83fb05ea0f1c2ff8d8d15da1dcc77244b787f20fec17a83c70c8a202442f8aed106620c477284b70e821aac38e48db878e0bd4462832b01a637d44e185e91b022dfc1fc83fb19ba1fbc2ff8e1919aa215c78f885b12d2191446d83a711ba26c440588510e95236e4628b7f1bea17fc66a88ad040219cc2a8889c8dd323141e382f5065616d437489a112823cd479c86e9134225044cb8b9b11aa23142f482f516fe0fe41fd88db183f19146c68c1d0bfe398c33e48db878e23146c0820105ea0cac2f4885515da21bc77280e301661a9444e46e9878e23146c0820105ea0cac2f48b7f07f20fec66e8dfd0fde17fc70c8cd5106220e4456888f10de072c07180030166216c44e86450ce60e9c46d88dd128226c460f46738e2a09ca092c5b511b226744d58cdd0e22231c46088c917d223846098f1b024a00f401c8037024e19cc2cd4125804a19043744025804e009402b81248dd3202c2da8c6707f20fec42a8aed11161ba278dcf1b1e6b283473a89fc9e3716d438888c717d223044ce8cdd0bfe0f1c3f78dfd135623641fc83fb10ea190438d880b1e361ba473a89c48dd333742ff83c70fde37f41fd82f51062))) (q (q (ReplayFast.packedGroup 6 0x2a34539845306ce1f444c3898f18162f444a08641101e202c6c783fb07f21dc423685ff0e222bb441883c90fde1ce43a38743151e3ca4548471198ce2a5a236c80f07f20fec3f887ed0cea36341e484e91605114e549883d023e2a2451a8a05139a2a3422985ff0c021904407880b07f60fe43b8871b10620f243f787390e8e1d0c5478a910d5e1cc44cd84890dc5114e5498a35140a273454687f10fda0f241e58641101e0fec1fc8c2708a5047e2db811f151a29cc1b38711185e2a342fd8a35140a2734406880f0c8e1f344c3898f17a225043f887ed07920f2c2364711907a0fe41fd85fb146a28144e687f10fda0f241e58c59127e26ac229411f94e6047c2dbce551525142651b80150032005c4ba426784121d1c5a7411f951a17ec51a8a05139a1f444c3898d130a263c5d08bd116422e6c4a087f10fda36341e483cb04ce203440786470a121dfc3e8898f128226345f48987174217ec576885b1d8a20c445b8007001613a427682df0cfe15dc74a811e8a131f444c28b9b130e2e844c68b21131e25042fd8bd10fda36343f883c90796099c4078647101a28d450289cd08db1dfc229cd8d10b626c444684e91d2d099e2fd8a35140a27341fd83f915da20c423684e909da19d42b788090f5e153474a86f0824b016409285b7150a099c55a8c1f150a38c466e899d181623144e18ad30fa23a3456e42679c6233744d08941132e23bc4ce8917158228a44f88acb05ea099c2a48361113a38ec2e085c3029e054c0a884530cf219d40e58509111a1c443568b008b6f04941c780590fc6066c2db8a7b1462280453c85eb0c7a371c66e83f707f60fe44ce89971342245c4da8b9b12821c6453b87df150239d452e8679023a39023efca7b14f218f45008a3106be0d9478547198c7a0d7c2a48cc91e1516de0cd812500b20d8c1b085b70fbe2adc5638a671cea38ec555880f0be21c623efcdc7157a1f7c71d824712651c665ad8cdc8b6f066c1b08363024a0bd402c83fb07f216dc50a89dd148a2adc5638a671cea38ec55585f10a9233744ce8997113a23bc5cd85c10b86202c28a815315da3bfc76545b783360d841af812500b216dc72f87188fbf39d4532471983360d7c1b1836100b2049432083f907f60fdc1c787e31c7228845288cdd132e26845cd89411e1516de1fc83fb07ee0e3c3f1824719ba26744cb89a111de2e6c4a085b70c7a202c38c8a3d141a3c2a38cc63d122e0fec17a8549113a17042e185150e32114c0a787118ade19e433a84e5120916de5088a411c763c2a123c5fb1bd9066e09282f500b20f1c0cd8a7b146227245008a790bd618f46e38cdd07f60fe44ce8997134223144da8c0b11de2e6c4a08d810656202c3e88a81048e29dc73a8a5d057f19e408a8e40848f152406b889d0b820784123419b824a0bd402c83c703362adc15f87111182211446a8b9b13460e8c40785b719b91c4615f83c71b0217a41008711156e29144ee8a1505ea0f1c1c7899519ba13bc2fb88531c76203c2a789ab1352227446b83a302a61a9c4194711932e2e6c71d880e889b261c4c288d717360e8c2db880e857f2adc15f844d1cbe2aaa226c5f119ba267446289c31d950afe563844d158e0afc26ec99d18162d5215fc3c71b02080417a832b0bd22b1c7738ab7148a277450a838f132a337427785f710ae22d44b484b7057e3c7c74e874a896f261c5aa42bf91ae22ca0cdc12500b20afc78c8dc703350afe15f88750f9612dc42289a319ba17ac3ef44b7857e21d41fc83fb05ea0f1c5bf8d810bd20cac10084b70bd618f466e899d132e26844da88ef173625043888b8501a618f4734867909ba045401e859a8e2333744d08941132e2e6c2b28f351cd2363433c885b02f2394a25bca1114821c4473a84b714c921d61fc83fb07ee0bd41e387e3071e21d42f58cdd133a265c4d088c5181623bc5cd894116fe36042f4832b04021f445108a511cc62e1406984dd8c7a363433a8aed106220bc26e85550b81398e5288a210c7a29b41ba8f0a90eb2af465c8a41142227645dc8cb71e450afe17a83c710ea371c4ec8a1114822aa42fd8cdd132e23545cd83a1101a203c60482bf0c8e3bf26e3c5eb0c7a24ce66e8b5b101d21d64998dc7155217ac66e899d118a270c43a4dc785ea0f1c2fd8cdd133a265c4d088c511de2e6c4a08b7f1b02386c2f4832b0402035c6e3863d0a92202c2e0889d0a2a1c642298e190982242403089f50019386626e86749b8f035c2fd8cdd134225044cb8b9b133a245c1fc83fb1422290476c49339e0a2aa455885eb141d091e28a845315dd04961238125150a2ad44998c1f86c60d8456e8e7514e1283e65c8cdc9267091c0928ab50ab22a1417a8059078e24cc56e8a0f133a231419589c315a6034455a85a509121622507cab5150a15644998add078e337450788c7162e2ad42d28c1e9b7f0b0415b824e983f17942c1846b1e421b5c5694a0f8bca0bd419580d11da924ce65c8cdd0bca2ee41e38ab51dce2b4c17a8f2a916702bc05983a712160af43394125848e16d402c812514f62aac459836306c22b1c73a8a6691672aac4598e5f158d23763038839126522ce65c83c7148a277417a8cdd0fde16a443fc1810c572ee419545a989de181c49a80610bd21136422899116a9049612385b500b204942268a770b52) (ReplayFast.packedGroup 6 0x10ec59ac2ef1b810e563258ab883d70fdc17a805903d60e544f58a5315b62c2c1e08bb10c4a15043b3868f0d3218e421881d70f5229b43b88b3519612c2e7a28a6d01ba0d8452989eb192a382c55e8ad50a922e0c567820b17cd0e561fb82f5071e0d8c1ca83c11ed22c2c5378c2183ae0dd421e82a707ea065c5bdc5430d312c2e17a836307823da47738b7b1e76278c53483ed1616075c6e08bfb8a821a625bdcf3b05ea0d8c1e08f6913de1894585cbb1005a00bc4e381d706ea05224f7c7610fed0e561b183f705ea0e547738f6911262e0c454cf4514d10e561b183f7078a0f0c23c839515a2224c73d8987130a2e8460d8b9b1996179445449319d02047c2758ec70ae522a61fb889301ba0bd4196820114ae27bc28788a9101618e42a1868e915327b452a8a2505ea1dcc3be8ad71d02047c3578ec718423b2a287c50f18c10e5623c83948a1f0754287447986c60bd410587cf130e305c60d832d1d7e38fa1cacf3b072a0f0c1e284790c722e0c4f08a1913c6292479f8c95193e310c55c88010a92193c2f28e810972171c5fd892c90ab0bbc21d447986c639ec1ca83f7130e23cc3fd85e50c22182455c876108f118262a485c288f3276c42a41eb83d627ac5298adb17b22ac20f5c05906c611e431c8609156628fc4eb8c9f03d63b9c64e8aac83d72acc1b183c507860e4c0f58aad0f9e261c4ae89d7147e27545068a3d101232547058aa9155e193c7718e8083d7275c51f89d5141a28f41b183fb1e662c2c5578aa90c9e07aa304c3630c121ff43e7836305ea261c60d88a9065518261b183f70782182410587cf130e3ce417a8c1b065a22a60688f510c962afa304c3c11e72295c56888930226013c435447988f2270404c8a5517b228f223cc36307ee016423c8ee70c122acc51f89d7155a1d84795885590023704177843b0d1a359c3d4460987ee01641c786090ffa215453781d706ea10f415383f50c4603d434c86931ea2050c29d810d0cdd21561b189ed144a0bd43e78987130a306c4708b9b06560ca440580d104023d442278abe8ffb3d0c79d8bd88c130fdc17a87fd10aa182479c88939e8a29ba304ce7b06c60bd44c38985183623845cd832b0652202c0688201089e1822435c54316f5113e2a785970b2a113c28c811e88f30bd41e087fd10aa2fec23c485586c63c923feca251e722832287c43b0f3e1a6223cce7b08f226ac405892d072a0f0c1e2836305ea261c60d850f0efa047c740886b132a155c2aa80e30fbe20ba287c3f7078211e47a383c307f20fec1e289ab0782143c4d58d328a1f261c60b850f1d5e1ff223cce7b135624b41c9839507860f141fd82f5130a11e442a811f1d0226543d785570aaa20bc1008e9510b121564d58c668ffb2afc7918ad08e930b7c124450f9e76345a23cc3c3078a0f041b183f907f60bd43388479023e215444981cd0a1e03443048ab3147e275c64a8aa88c1313c47a887fb157d143e4c78c13130a23844c38c1b065a048c100844e88f32614470880b0ef2143c28a85190b36165408285450aa211e45598aa90ffa2aba23cc987183626341b186710c1211e419680d10b0e13c6310860d157d11e6100820b10662c044b3885311ea1d2423c84f08c13261c60d85e50c1224c4580820111520cb27b4c0dd199e2c941954f6783ba0a441394f6583c2083a7b1c5470b2e11943e84f6183c609227afc98717a233741e387ef09de306c1b1887507f60fe4740864f1e2e16a27aec3f907f60d8c2298e7b0e223c5c2f88e7e9eb718143018e809eb3265c47785c09eaf2eb445e4f5583ae1a4a7a9c54714ed3d462ac860d0b0d3d3e0be81cc9e9b0f046c04d179e9a345c55d4f4d9c161fec30889da9e7f278c5668e0b9c16189c79f4f4b962e22625efc76b17bd3d2678a820b14913d1e5318f4583ae0dd421c4f419e662aec4f38b0a9e673ccc3578757006200cc3714f3b9e823cea7a1c02f0066275c310858c9e83029405481350d313cfe7058b0707da370279dc0a501521a5a79cc6210ff50ad601e80390b310936128824d056a0b7a79bc06112213cd62e485c102a6053c2f78af89e1f0bd41e28f0e9e672ddc795c3ef19393ca62cf8f238c1a15647904f1b8dde1ebc2ca4f198c023c2e1e587f0920b0c2c4824f0591f2214a77ec9b5122e3bbc08a8d1e9df30a643f74ee58e861fba76cc6a904621bc2438c87119b93b564a0867a9d970cb42bb81ff1df13b162a4856e8ce723e423a41e983d219ca6bfc5471afd3aa627985e0987f30fc66e4cb186c232c274bcc3f0655398e2a885949cbf009c014832e9ca7151c2ca4e3186c21c6c2f4883092d325a42ed4df38dfa37b63a786dc941f17ec5074dc78dc6266c39a4cdb8ac20c343e14b5b8bda2d6a60fcad50d3e2b3a603c5831e4211ac36b8ace97f7302c73d4b8586161adc3e14b5b829e170a4cac5c309c217224b4c1bb0bc124ce33e84e70cf1113e082882f0aa2242c2278594920b08fc1aa48b7830e030c07d487585ea21d2459c2f506560e8c1d080d7034e301a43ac3c51be51f7e100832c8e370bd41e28cda8e230d8c3e88b251c35114e1b18bfa824b0f243f782930741047e1fd83f915d901660928059152e114c08f8e5f1511114e09284531356302c388471986ce1f42388c7cd1525114e0928a9300b22a5c51a8a05139a)) (q (ReplayFast.packedGroup 6 0x1ec41944c21882e0eda603c4df08e92fbe7a586c4974b291c00b801512fd2d2e35182f711392bde1028af6966b0f344edc7470fdd21ae35182f712150dc61b883548ffb00f441884f08e230f1c2f885a986562e942b8450f87022f2a278c517035a2bb226ec0d305f20caa23cc5870b12065c5f744539c662d2a227c36105ea150c227845301ba11e4105832d118223244228b9b175a264440786390d1e179473d857115b615243088abc88f33cec5678ad113c639ec4c28b9b101e203431c87710d1e327c7508dc088a7150c79d836108a62acc55889d7155a082c3e78987130a305c5cd8d17101e203431c87710d1e2cd43d444538a860d8417a84790bd21c6c26e84f108a63ce451244f19e762b444f186211002311434c44dd8782360410587fd15a111e64608845173626444078e7b0c722b6c310868e88a7150c5bf8f3914aa2b6c73d8987130a305c5cd880f101a302431c868f09e21944756444f8a863cec37e886b096611ac0198487089e2b6c55980dd1cf6261c4c28ba1173615dc40785e50c721a3a227c7611762200459a87ac889311e41e38059089e112422985ad1861114e2298acf078e0bd44ed85a888a70f1c3388c071cf6114c4f08a1914923d7c7ae85a90a1d112626e84490e2124c600b8019008111261e382f50892167c55844dd87f20fec73d84dd1cf2143e2d6859f14c513761e38e7b130e2f443f7873905ea306c72f89851736114c1b186711ed2150c2cf86fd0f4628f450687711ebe202a227c4dd00b20e3c23c87e3089e0f1c1fb850f184230c2287c4dd08f20164691850e89bb01641c784790fc6113c1fb84dd1262308453649a383ae0522454c2a7032e0fd226ec05908f23cec1e382f50226013c4548cb1108a268c26e48a980b23cec089804f115221ac5584be78c9e319a454c47900b23cec089804f06c232e426ec3c709ba0162227c479078e0bd402c844f115232741b08f6917ce276c5674c9d87ee32741fc83fb1cf639e62d6898717a233742f882f5078e306c72f89fd145a3c5a5f3c3c705ea0d847b4844981ba32c446088c9108a2eb44d18cdd0fde180c39c8b9b14a2288435d85430dfa1e8c2a387710ae6226c405844908ee194c47b811e9153113c23c83c707ee01645f388a91a470f1c17a83611ed232c44f48a2114a22b3c46088451736268c2a18cdd0fde179430186050e8e1a3c740863918cd2f9e1fb805917ce3274498c36308f232e402c8f3b0a860f1c66e87ef0bca1ce434c81d7009e24c25f3c44f08f20f1c17a805902260d847b48cb114a6211402789a309bb33743f785e517cd113e23c8059089e1372618ca6d14d2301e1b18ee68b530f1c1b0859f1a45113e1fb844f0b3e3d1a227c3c705ea19c41b0859f156228f450689d51cf6114c7af8987130a2f4460d88e1173633743f7871b16ae202c2d48201089d137602c8479078e0fdc26e850f115322a46188ee71939143e02c8f3b08f20f1c0898361009e348c2878c070bca267466e4d2395623b9c5564c0786c2231460589c30fa22b3a287c54306c23cec1e385a10d1e1a6431c81d503a2143c46388c1108a2c5c5cd89a31322202c3f787710e721ea41778b5500ea301c50d855b1c49143e31c85a106c20f1c17a89c3065603447a885870f7a1514337852d0a4a389c7438acc89bb01641fb84dd0a1e3d1a64ecf4514d930c61af83630872075c53645a1805e00cc2c6450f8dfa150c79d886b005a013c28781d70f5a1a6417786230c3e01d226ec47906c21684017803313d6275c2c685e509ba33722d0c0591e76044c02784790b4221144d18cdd0bca0f1c3f78be78e7224c679d85430dfa12c434c87ad0f4624c429581d105d20bbc00b82248b43016479d8113009e0d8423c83c705ea2d5c72f832b03fe080406985a08a1f3cec63086230a1d168679d83fb07ee150c37e886b096228f450689310e721d3c630850f0b421fbc557861303aa17944ce899715521a5c44e88ef173618e435585c11016145476849318f5a1e8c36f82e90a561abc3c745a1941a28f479d83f70e721d3c630850f0fde2abc30981d5132e2aa434b8b9b0aaa18e4417880b0ef2047a23cc05906b607aa1f7c5a118610e56235858286b716ac61841eb85ea01640f5847907820d6c56d83630b3e2acc7b485ad14dd0d6e1e082f506b60fbc7448ab1072a24c456749db996223042a38eba9263294c4f58c951c162af456a85490d3e226c4608cb10e2316b4536439594a627ac64e435b87820bd41b18e7b1dce261c60d832b06b603741ca85ad14d10e561ad876106c60bd41e08e7b130e306c19580d70e220ca41008b7f1742114c1fc83fb07da1fdc2f28611027637044dc89c113b639fc32781e686b70f041b182f51cf6261c60d832904022dfc4c28b9b11c23b9c1c78931155a28644f18a491496168c1ad8a6915720e54227880a926327bc31086250c2204ec4eb8bb091270224043878f1a4511e61fb82f508f2289452a89ed15b6224c1b18e7b08a6261c4c28ba118362e6c38d859f156603741968201199624c4585c65318cd11e61fb82f5071e11e45f38b0b15612f9e52989eb0c4239e41ad8801157a153c39c8761159e082c34f8ef688f32f9c23c83f70ff61a2c308813b08760bbc6e08b8313c5345e39c87511db52f9e1fb87fb0c421a2c308813b13ae) (ReplayFast.packedGroup 6 0x2c844c382f30f7e27044dc8033004600c47b589e30dc21d3c37f89e71286340c35287730dde08cc118890b1682202c76384f09ed7004c008800f1dc625f44c0882106be1ce44cc87d1130e2f443f681830c06261460d8ba1182e0bcc7a58f2b12853d2e1af89c11372004c0088023001e0dfc1c4897512e22cd406e8cd5065a081475a889b0d8215ca795c2f31e563b841058d078ada0cb2199c19b002600440078ee312fa01b462f87f712ea1ce43b0875113c6279c1b98f711285066e0098011001e3b8c4be806d06be0bcc2f2819b104220944c089df0c4218444eb892f0a92341c4f383330ec2278c7a3c69f15cd0cce0098011001e3b8c199897c9a0f01b40098011001e3b8c4be875106671fe4199897506ea0cd44b84bf1926e155e3a88de0833717940098011001e01b41af82f3138226e40118557130e261460b8ba117a2306c0cd89d717e2278c68389810fda1fc414d87451bd63d1c361857702fe0c9c66a89cf1d6a0dfc10189429e8f01b41af82f31d7e3bd61968f2a9bd72e8448586bd0add341e0098011001e3b8c4be806d06be155c4c2819b13ae0bcc68387f907820ccc4ba83751e95341e2f2835f002600440078557130e2f445f889e3130a0bcc39c875113ce1a7c44d8549125e18444ef835f002600440078ee312fa155c4c28b9b131e25046c682f3130e2f445f889e313ce1a7c44d854b0a9a305c68386c719d615ac6f58373139537ae1af89c11372004c0088023001e21041018209139e3c0c4178381121e25c46d4c533039219fa5f8c7bf0066004c008800f00621b8c39c87610fda26022abc0130022003c77187d112f9066e2f280130022003c771897d00da0d7c17989c11372008c5cd8bf11b52260430b8f470c4224bc407880b13be0b140cd87390fea3bd43a889e70fa21a7c3bc8987131e226c60b8e9d1282155c33c81c5033e10ec57682f1105e250c10186c68337004c008800f10060d7c3fc8de10666274c4ba8373033536a65cd85e5002600440078ee312fa01b41af87bf006600c43e88987131e302c5e889410fda1fc439c829b0dc6278c39d874512ee37ac7b58da910153dae4778b9b0bca1efc4e089b900461dc440482c50e5e12d47b589df0cf236346c7819f16053dae2f280130022003c306892f1e73153c2e04deb80260044007880f1b5336a4306864b125d36a632089de97e31f046d485e5002600440078ee312fa01b41af83f7084e203c4068f470ee226043e8898717a21fb439c87a9094e1e92036c0130022003c771897d0f8200cc017830112ea01b4010858b0bca2fc44f98deb130220843e6898717a2337479c4deb8022004c007830100da00845f889f31dc625f4019802f0f82162c2f28f470c42277c41287cd130a263c5cd8941101e19e41fb81c5087a10e417883db00b2274a5f8c40d005e003c00980111dc625f418089750f760bcc016881910361e2c3c48783012e279c35281b50cca06fc497813f0a9e25c4128c89b06ca2d82036c7bb04a227cc036840d1032206c3c587890f2a37ac04b406d84a227cc2b28f730f7601a403687f717e210346af88191ed61e2c3178665012d3dce7b987bf006600c437189e304a227cc008800f00260c044ba8ee312fa01ac0348f7506c6272c1788309081a0fd421b4f75802600440078ee312fa0bcc3e9898718360ca41058a2a9ee709444f98011001e004c18089750f760f043fc8981078e24dc2038db11032206c21c8789036a025a128c0130022003c771897d060225d417987bf006600c4128882113020d2c4a183631ee61b8c3fc89e30782082c5af83289ee7004c008800f1dc625f439c875113ce3bd47b8c36304163dbe34f8f6d972a1b1a128c0130022003c771897d060225d412883631457272c1a5c7091e7d09461a587090022003c009830112ea3db44c38c1b17a20bcc3df80330062250c12883c10652082c4f186e30e721d843f7898084a300440078013060225d47b689870696250c60d82f304a225c406e832d04161bf44f142518022003c009830112ea3db44c3898d17d20d2c4a18251087e200c7b842519836305c17987bf137200cc011803105ba1e7437189e304160cb412880dd01ae3afc4858eff109601221a5c011001e004c18089751eda261c60d82f30f7e00bc0168a2b13c63cfc4a1820b06520cb41e080dd138e3dbc0eb8439069604fa7b7c0130022003c4018f6f12e93dc60eb8f6f83363ce279fc02d00623cfa7b6c0130022003c77187cd12f9210610588410f9d2fc6034806d16522fc4331862e9ed71eec40c881b1ebf1e2c3c48f5d8cc2025a7a5cf6912e13d1e3e08033005e004c008800f0b16185c310892f0c7a277a791c78b1e453d0e35086a316013cfe17882629e730c2449b4f2b8602273a792c20b17653c8e3c480969e2f1bd40838e949dc71c141bb87bb0fb93b6e06f8ed188e63b2e2388af89d77226c4cb4eaf8a4a1782750c02f005a073c086813e9a1b1e4440c475b841a34323acc75b0eb201d2748c0f7067d3a26038806f0edd25462cc89510de939fe230851d092d39e6248849315dd0fc61f883f300e92d463fc87f707e20fcc5a84bcd8ff21fdc36f81971799397e2a48e909a47151c06e891b0ae5345e22b849699730ee415083be85770aec0f18270993f088436f4c9d92922314622c6c71863))))) (q (q (q (ReplayFast.packedGroup 6 0x3a844c3840117ea260c1ed81b7012e262421c425584aa1c144f542559f0e27cc7b585a10faa261c4c28bd117362384750825513be24547e2840113a61c2402c49159f0e27cc008800f00263dac4ba806d08160d5c08181b7122a1b6c4eb4f8780da3b9e2068d5f1f7a06fc1ab42558b421f544c28b9b11c23a844c384e113c6004400780131ed625d40368097081607441aa8439087a0f041ed825513a63b9c4a140978026003c008897118362e8427089e31ed625d42d080970b3e275c088854701ba2fd42b989d305ea3e1c19640978026003c008897100da3f347d08011001e004c7b589750812025c29b868f0c4218447c64fcd8c723f141fb880e9f8b01b40078fa182220d5a750cea11f7a268c7d04fbd80da10346af835510320b5c7e24fa193be0044007801300da27cc7de8357020639d436d892f1f173e2c0104f8185ae3e8248ac00f0022004c73a892f1f1626040368fcb122a24dc2f284011f013f2e0098011001e39d44978f8b122a26042f28cdc9ceb153c73a4eb98022003c75c81109f930d541ac840b02213f0e3b9880c9f8326e401182f905ee2c027c9c4ad0f4614ac24b4e8b8c221fda73ac64b0b2d3066036841710320d5440d82d71eb9272e325880e938f16843ea470b8a9e18ec2cb45a180260044007870b004239d44be835f1f7625d41b289c70b4e13844f180130022003c38580211cea25f43e6898d16420d7c7dd897506c6272c34e802d00620d944e382f104b208bc37a848f131e250474589df006600bc0a485a1038a179460c867e9d17168c7c94e7586be004c008800f1f7625d473a8fc88e173a2c4ce8997136a302c5cd87cd13d63f2c385838d1f791c2e7e089cb0e163f0a7e5c011001e004c1af8e8b133a302c3e689eb1f7625d47e4c97106c23e744e54fbd9f7a277a7e3c1b102213d2e40c80111e953f1629680969f7317ec3ec4e8b8022003c009835f1f7227ac7dd89751f8a250c1b08e8a9f8b3ee44f5870706be3cfa7e1c35f1a093f061af806d0f8e0d5c0818011001e004c7dd897506c2271c1c689df0db627cc7778fbf8c72206a7ddc06d0cd53ee63e689871f72277c4c28b9b1f760d7c008800f002600c4036802f067625d41b189cb19123ef61fb840d186627ca7ddc0130022003c7dd89751f7a26041ed89d305ea13844f1869d0a8e242a7ddc3c1002600440078f6b1f7626027dec3c11f7717ec3f84fb986be01b401780130022003c01889a312e20d941a089ce9f6f151c2cc49a38b5a268a7d7c5db1d6714b43974d0d833e068440744e1802600440078e8d12fa13847db89811f5e20844f9840d0f9200cc0188eb30dc634343704fb7806600c43b08fb685ab0b5412044e189c23a344f54f4b85ae090276fc2f912153ace3db806d0022206440d8f230f1606fc120835c89c3004c008800f1f5e250c7a5803300623ecc4ba87cf130e26345908edf1db23acc34d86af0dde1bc44f384e11f6f1bf437244e192ba2f440098011001e1ce43b089810fda26641e3871d079a0f3c288844b09c13ace01980310dfa1b82270c4e11d653b7e3b88fb71dbe279c3b98cd913e53ede3b887b70d5e279c3b986f313e53ed61e083db1b02274a7d9c06d005e00c41b583409e9701b41af83631e953ec60d688e89f5f0dcc37f8f3e9d6725744e089b90046214c66a88ad11fe0aec39184bf10660be4759450d8cfe14342994edf806600c476f4cd3838a334a7aec65f1eb93eb62f887f09cd739ac0704fab8a9217c42b84fa98dda165205fc0d7017d3e9e14383be9f4b214c450820e9f47145c3774fa1859e1cc278ec2071e39246e41784f08b5f037448d8cca871b16bc1c64f9f9d2e1fba7cec7071e7d3e6e3bc885a9f331d147708f9789d61fb27cac0af02a93e4e1c489a29f231f447c7c4650b313e364eb800f0026004449785490bca0cd27c5c033005e185c7c4c5590b15238e31e880f0b860fdc0a583b887a70f4c41c88e29f0f1b04485438d871a268e017802d13453e1628a8f83888a12fa7c0cd4b07713dfe174843a8e23152438849158ab224527bec83911c60f427bdc66510353de6330881a8e2303743884f77904e1f427bac89b13093dce2038f7187b60eda7b5c06d005e00c41f583429e9719ac4e74f2b87aa0eda6fbc3fb1bed139e27284e70fb13c0e0c1817f1a3d3b8e1e389988ad708f4204835286670a1c398419b85e62b9a036c06d06be004c008800f1dc625f43dd82f3033627cc199878b0f121e0c04b89e70d4a104440d8665125e0d1e2a78ae686671eec1a38818833701b41af80130022003c771897d05e61f043df89c1137200cc0118031033624544eb8333130220843e88987130a2e845e88c1b1ed61b8c4f1856b13960dfc1c4897512e22cd406e8df5065a3d2c10286031e0515ae4f180130022003c771897d10420d7c3e88985130e306c5d08c1705e615ac44d8ef51e56181430186a30d420d7c17989c11372008c3f587470d7e1af466a83290ae62c044e780d50702271a77acbd11bd61fb22b5c0130022003c771897d10421f444c38c1b17a22e8460b82f31ee61fb43f887470e8a3dc4361856b1de93dc63d789c11372008c2bb86c902fe3dc27b9c7af138226e401186030c0a159c36286c90e8e3dc61018cee9ed7004c008800f1dc625f44c0882106be1f444c28b9b131a) (q (ReplayFast.packedGroup 6 0x66e00787e1070625f41bf835f1256325449783eb1b8600842a487f90ea2310c3b08977032a2594113869f03360d0a44bc19103b11f8649583eb0fc20bc417787f9001e310c3b08a13032a1fea3f0c00f07d62bd421f47d5801e382a335c6410ce9158e239847115ed07963d880b11016203437786f108860794160891a89c32dcc24884c3112d0a5634e806b00d20d2c14a4069969e264c03442959d2a2bb4124829510610d2e1198f110de1082608385970342048a036c59719a6048a035c20900d3080c57c402f8a8e15cc105802308e20cb419887b105f23c0c36388330536214a016c00f0086010417982f5126e1f246cb4023840a0bdc1964013881a00461b98352801f003c1b9834a801f0044007801300d201ac4f9802f1caa25f47b58975104a277c2a184e113c61a744a183630fa626344c28b2111c2008c016848f1c4a1bbc34788050c4218442ca89d70a9224ba011c011001e004c034806b13e600bc72a897d1ed625d427089e306c61f4c4c38c171a6e082c5c684ed18362e8441289df1382008c2cf85ad13ae25c406e8471065a0cc47e08f0305363352035c06b0f92357c206866a80d71f2403680130022003c4ef856312fa01ac1ba83731abe103450f881906ba1e2c120456399b21f24270806d0026004400787050f063c8c3ed86b9083e16943e1881b0cca158a16ac2d506ad19ae7af8818871b2ffc2b9406b805e20947c389f280d3003c0088013130200bc03489f31042208c4f5835b13bd01a633589df081a1f2400780110026260427089e31f6625d41c6897d00d20d7c1b9894304161f4c4c38c1b16ae24dc6d88f5d103501a633589df081a1f24036806b00d2003c1ab8c1907ea10e47a28fc6871b01b41bb838d1f3a0d5475c83568cd710343e4800f0022004c4c0802f00da209c4f583771f3a3d2c1aa45a18e0e1f822c8cc3f16ad113e0db811080671e4c34a402d806600b419dc5430955095617a8da0812f1944407402f80260044007802f06ee25f41b5897506e61f344c3898511c20dd44b8809713e60cec12a892e867710343e48f7b081a1f24007806d02223d2c1ae4255881a1f2427089e30d3a153c435890b05f20ae42cb810704a90ae620687c91f7d095603689c11372004401185970b2a040c73c835d0566090204bc4e113c6004c008800f005e0ddc4be87cd130a23845cd898706d625d41ba8971138226e40118255101e202c1628097125e153c73a886b0b2a041c0828e78812f13844f180130022003c017837712fa1f344c28b9b06d625d41ba897106e6250c105869d0b4221044c38b0b04aa305c5c684ed131e304c470898d1642306c5e889c10046025c15c81071a1a166c7778123092211d406c8f0484ab004c008800f005e0ddc4be87cd130a2e6c4c68b21130e306c5e88c1706d616841b9837512e2194c3258655125e025e27089e300260044007897d0d3a25d44a18841041627044dc809705720954378880d046623a215cc4e113c6004c008800f05362cd4198898101ba3e2a12ac9c113721dfc57689270ee613844f1820b171a13b40118ead0e9a07ae1e780d90661025e40180130022003c4be84e113c6250c4ba89c11372008c224871b1d863ab4406402f89c2278c03680130022003c01787c90f8e19ac4f9897d12ea1f3434e8987130a2f445cd88e1012e0fdc20089d305ea203c44d85470b223f2c01040978026003c008802f0f8e25f43e689871836305c036866b12ea168404b8981145613844f1820b1a6e1ce47da87f8812f004c0078011005e13844f187c712fa1f344c68b21130e305c036866b12ea1f244f987b70696250c69b80970e72040c0f58352812f00bc3e489f30026003c00884e113c61f1c4be87cd130a2e6c585898717a2305c4c6806d0cd625d42d08d3704aa1ce427089e304162c845f4869d0de2092415c877105ba025a12ac011001e004c036802f0cd625d427089e30f8e25f43e68987183616844e1898517361f244f989c1137208cc12a86ed16823ec46e742558026003c00887c712fa1f344c288e10f9227cc2d089c11372008c7c8859b0aa219542a98e9483d7004411780311a06279a017c06d005e3b9c4f9402f8696004c008800f005e250a04bc9df0a861ea2018cf81048100be04b85a109c2278c01788c7131a00c40f589d28063025c0098011001e2fd44e3810313d6369c3ea8970805f025c2d0806d0026004400780311b4e25f412a87d1126e261c4c28401005e2f445cd835512ea08bc15c89a313bd00c65f480970b4213844f1806d002600440078971089e24dc2008bf506aa040c11787d512fa271c4c3898517a22e6c017897504160ae412489df05ba04440e8843c805f01b4017803107aa0cea15cc4e113c62fa458b89c10046082c7cc8b351bfa092442b88bb05be0ae415b8b408fab004c008800f1f7631dc4ba85a50b56275c4ef85fb0db62c3c665444f812e16840098011001e09544f58fbb18ee25d42d285ab05ea0f1c4eb89df0bf616ba12ac09709c2278c2d087d1130e306c0f5c9c31f76273a04bc5a109c2278c01680130022003c4c08f6b12ea3e1c4f982550fba25f43e88987130a306c5cd88e11d4225c404b89d305ea3cfc4a18059041607ac227832d0b3e03744eb40978026004400782550fba25f42d08f8713e61f444c28b9b11c2) (ReplayFast.packedGroup 6 0x1a6c3e68987130a305c5e888e10d8a34ac2358d77147e32542cf8d55148d1b5605480a30d621bf436a8e250959139e5be8d350f7a02a405386fd09ce35dc6a744e796fa34d43848a330dfa292c3de80a9014e1c6452384e71a9f28fc2c1858b1a9e36da38cc68114a61f6c79d85ad138228bc575871889cf1a0452986390fb61a6c04c89bf0f9a261c4c68985131e305c5d08b2111c2250413386750cf2151c68f84e716e605e60bc8f379e6e14ca6ccc90f0a6535de0438085011217ec2f88a470cb6395a6aac4eb0fb61ef404c8087010a26fc04485fb0c0228fc23a858b01e223f42848b3500c134ae3ed87ec96fb1174235868114a61f6c3de869b00ce2df45258d4d1a6a1c242528a330b0e1f344c38c170d8a1b2439d820b149e28dc35b80f112552df63688d348df718e431d8f868d031a0452586fb0152029c3d5868114961abc04380891a561e3a340c6810b4a2df2340c6bb0152028c0338d4d0e0a1a0423184ac9a9b11742464cb582d217825bec7b716f9270605480a70e721cec6aa4893814e029466647db9382295c4498a53165a1fdc3a889c114ae224c5298b2d0fee1edc6a68791196a1f6a6a6c89314a602a40538d4c9ad3305c4904cb59aee32d45254d4d8e0a1eaa626c2f506c23682449c9c114ae31346a686af112535366268a5b104a291c79f89c114ae1a6c04380850112292c1be87fb0fee317c1e083db0e721d442848a3b06f6353434d86c69a9b0bd44a2894f113621142a38d81147e0d942d18a2e989b270452b80a9014e31343b08d6e989b270452b837d0fee1ce43fd83c1197e343c6a68a4b0f7e1a6c05480a3010e02140448d2518be3dcc2848a3b05ea36845198b950d8a1b1c235837b0e1212ca4e0c9c114b631345298827148e3cec6b48f3b0f6e029c0528087010a02242cf8a3f0a8e103421e881b06d6196c2848e570be20cd2626c9c11b252d4621e840707e92706410882314a6291c3efc5ab1e751f5e2ee8e568af70bdc3ef445b88d61b721cac46b189a1fb20efc0a901460e5422d898511c2077c2bd8a3f0a8e165424786fd0961077e79f8a4b03be3cec2f2837d148e3dac52b457b8dfa1f5a22dcf3f0f990e5679f87cd130a2d4c5cd8641148e021404380890c96395c052863901521a443068a3f0a8e184452b85e50ca6195479f89f7013226fc3e68d7d130e11ac5d08bd11b3215c43f687f102fe13b414d883115da1dfc37b82c11681077e79d8a470c823cfc5258f3b148e1f344c288e1130e2e8460b88030112021433681df145e116c1ca80a5014615145a885971b32040c2bd89c0872b1a741ca86c91ebe2b861058a330e121f5a0efcf3f14961f344c288e1130e2e8440180850112291c336845b1ef63e041ca81130f9a263c4a089851736261c60b8c0b0d3a27dc04c8087010a26fc04486c50d921ce414c81df1cae2b8452b898b1b1e1d14585877f1f170184418891115da34343804ae180ca019c3ff8ca915c20f8445b41df8f9a26144708b9b130e1a744fb8099137e153c4e58e751aea242c2ca82c5020e04140ef8e7888b7021c042808900ce28fc2a385951b3211ac2468cab0ade116c2f38f878bb6395a7c0cf3f0b0e3dee3e6898511c22e6c4fb8099010e02144df80890a8a15742ac855b16a2165c4958e57020e04140ed89cb1aea0b1473c4f6b8c8227dc04c89bf0f9a261c4c2898f18162f445cd89411b1e1fb44c58b0b18661d1c3a2877f10862c0a7afca371ebb03dc2c34f4b8d921ec41964d178962345c2594f4588d6366279fc8251e76291a6e5c0a7014a372a791c4011e36061c5784f1b86d60cfa78bc2f10f493c363f8899d122e302c44e857106321f4216ac2d506b13c1600e80fc9dd70a2439a4eb186820cf40c98eb09dcf0f741ef80749d730c143598341067a1b7c37081930a023ac615780749d5f207c3db87309d431eec1dc83bf032e0a8403a4e7f96a6238473185950b361df43d785510aa63c5a731cb5311c23c6a0f0c299063e018466a890b12d61afc0f0874b0d562c02725c503032e01d271ac5551d61389e7138627165627ac716c3e30ff138a62e485c1034a05dc7254e278ff61fdc1f289ea8ebb1d741f987fa9c17150c2cf868e9c0b0bc43d646cd805600a43664dcf80c225ac3a54dc38d7e30c26e0c5591d5e32a26ddc0cb143d334e5178017003200544b84ca78f821ee47e44c99896639fc25740c78682031c57b4c958886398a5a8c087010a02242a285590b2a18ec72b400f801e2d42229c00f08a50fc600783f09263003c4984bdf801e2f7a3acc00f0eb12c1e0078b0682e3003c0b84bcd801e2f3223cc00f08f131de0078f0c98c3003c7754c43801e38b261fc00f1c5130660078e34811b003c0464a27801e289a5ecc00f1c4d022e007808a8083003c020408f801e023a021c00f00850116007804495eb003c57a4bb1801e370a5a2c00f18c12cae0078dc09613003c5844b0f801e381257bc00f1b7528ae0078ca693e7003c64c49eb801e310a4f3c00f17b1278e0078bb093bf003c64a495b801e256a4ebc00f168901d600780748ebb003c3ae483f8152029441f49d3832e062c1dd49cf8c96202a4e3c5a701f527062d38140937313cc26b49a3801e24ac5ec491b831205aa48ac6210fed22ee14f828a83370fac59583eb03361fea3f0c18d0875))) (q (q (ReplayFast.packedGroup 6 0x1f8c31b87db1afa353405480a301121f344c38bd11b3a293c35a8497095616b45178335146e2e842b880d102921efc03287f10fda0f0436183431aaa089a0a0c023011204ec3068a470282292c35884970152028c24486fd095905063408a53004617943ed8f6b0f9a296c4c38bd113821fb207fc1690779008e3408a530fb6321c3de802301fe28fc2c184e71496117423581410d36021c04280890d921b1439d8a4f0d6e24ac0788ae10a11139e3de8f2081ff050406884e70d02294c3ed87bd010e0214044806701fe1abc35884d90bb6395c0f08faa81ff139c05280a900461a4452385fb028203443408a530fb603fc2b881e19742331207fc7db0d02294c0a084e7014a02a40118691148e17ec2b28a4b18b226743de8087010a02242a487ed1cae1cec2ee8a4f0e4a03fa0a0c4e7014a02a40118691148e1a0452987db0f7e1ef434d8587147e17ec0a08a2f03c20d7c1b28367146e28cc19f8341078207fc1108a4b0fe21c944ce8a4f12921c9e39d86c683c3050451784e7014a02a40118691148e1ef42c38a3f0bf61a0452987db010e021404480670a8e1f4465d898701ba2e845e88a370ade052439387290d5e078426c8f868e53008c39387250d711c9e23580a90146118c25541498fb61ca20a0c4e7014a02a40118691148e1ef42c38a3f0bf6028c0a4814106be040c39347298d661adc6cf8a4a8e4f1a0452987db0fa2261c5d085471f223d143ec402389ce1ef404380850112019c01186af0d621acc26c892b0bb6395c3938a2f0e5228fc0758ee899af2e643e84729945e153c35886b3125602ac3578a4f0d02294c3ed8099137e17c43948cd70fa232ec4c38ba117a225e43ec8fad0fda13b4781831d0e8639aa66bc0a501460d7c3ebc10b027d1ca62f8868114a61f6c34d8087010a022406880e91f5632ec28489131e1a0c5444d472780461a0452980a701461c9c1af836506ce28dc51982210e06098a393c085010e02243de84e700ce008c35786b109b2176c72b854f0d02294c359892b00ca0a3452787db0f7e1f440f08987147e25e4244858b018603c428482f5147610041df41e18a9217c43408a530fb61efc34d80a9014e1f4465d8987131a034406e8ba117a22c8451b856f1f5a1fb427683c105361ce41a186d304421e9c51987711db21bbc2218ce880471a0452987db010e0214032808914961c9c35b86b512561f34055898717a21f5c1af87290a1208ac66b8f5f147e34ac3408a530fb61f344c38bd1166a306c5d0802301ba0782695c6030e8a34aa0f0c68114a61f6c3e689871742306c5e88b350046037c2a3898d17d227dc04c89bf03c211c42b18d551c9a28ca0f0c0df182e1a6c4fb8099137e1b140f086c88047151c4fb8099137e008c68f85730c0a180c7654f5f8112021c04287290a12019439386b70456335c3408a5314961f6c3e6898717a21f5c1af8b35130a23844c68b2118361ad449580ab09ce1ef434d858b01a2030c06080231952395c2a7890b05ea28ec7af87450bea34aa7afcbd10fb61efc3db869b0a9e3d7c37a8595045e192c1ae841714b53d7e4fb8099137e1244580859f19aa37f45234cd794961f6c3408a530f9a26345908987182e1a6c05480a7014611ac36286c9094a1ce41058a3319ae1e9a394ca4b0fb61a0452987270f9a26145cd89871742305c35a86b712561ef434d80a9014e3d7c392858b08d61b14252859f0e72291c3d387710f06262c52d47258d6a1adc49587db0d02294c3e6898717423d7c3eb8bd109ce1efc3de80a9014e021c0428065011228fc1bf822706860f047d68e570bb61c9439487a89aab1f6c3408a530f9a2634590869b0152029c0518d190e723dca3ebca4b0fb61a0452987cd131a2c844c38ba1182e1ad435b892b0f7e1a6c05480a7014635543eb8f5f068207fc68c86c90e7211ac7b9c709095a15fc3d34f5f89ce1ef404380850112034406180f10bba28fc7d58e568faf139c3df87bd010e021404489bb136e28fc06880c31f561f5a6aaca4b0fb61a0452987cd131a2c845f489871836305c4c886b50d6e24ac055870d0f7e1ef43db869b010e021403280890a1208ac6aa87450e8e362c519824106c6270c10586c9069611ac7008f3f08e228fc2c580c106b13cfe4df809910a627dc79f82311065380660d8bd1079e38041984f3f93ee02644df885319aa20cc45682f704ea21826c5c0a701461c241314d558fb61a0452987cd131a2c844c38bd1182e1ad435b892b0156139c3de869b13ee029c0518099010e02144df80891a5634643628d37041a081423584eb1466096411786f508862c0466a86050bee28fc72b858b01861772393ca4b0d02294c3ed869b0e4d34d61bf822a8e4f293c1bd873b1a31139e3408a5309ce296c69a8a4b0c721f6c05480a70f9a261c4c28c1717a22e6c405880f18ce1dc43b98a4f0e4e1ea26a7c7bf0f6e0dcc1ab472787ee1f6c3df869b13ee02644df87390e4e1fb43f786c50d8e0f040c1829709d60edc7408a3a9a6b1a045298a5b0c721f6c6b986af1b152df651f87198f9a17ec57546d58b821c3c40544e78fc6019403384e70daa1dbc35b86b50e4a24ac38c8f3b0f7a02a405180850112019c24b8669095617846a680c30b0d1c6627387e300ce019436a876f0d6a1adc495868114a6292c39c86390fb6) (ReplayFast.packedGroup 6 0x263437d8a531a8e1f4a38cc13b148e021c04280890bf617ac6a88a3e8e0f1a746c9870714ae026452d89c10d8d1c1e6c98a570132296c04380850112270465e87190a12082c519870714a60d946cf47199b26295c04c8a5b137e1c6409d8a471126281c52988271b6d281e3c1813b004602140318089165a1f1459c8a070cd2387c2ac8b6f0bc136de6c98a570132296c4e080a7014a1bec52987cd130e2f443f783c119e5224e1ea889296df008c2ac84d516dd367e09d8a47104e3b8c4fb8998937f364c52b8a4f06f626fc39d813b148e17945968a53146f209c42749bf9b26295c527873b0e321a7435d80a9014602244df8a370d89364e38c8d1d8d760df404c8a5b197e26fc3fb87390d3a02a40518089169e1b141bd8a3788d6125c25547198d761c641be809914b61c6434e8cbf0152028c68e8b4f0d8a0dec23584b30e1228cc69b8c5f146d1c6652b87190e0a32f604c8a5b0d7602a405387ab0f0632f238cca3f0132296c52989c10276291c413871893ef28ec1e088928df702646c94461803627da22fc547091e04ec5238087010a022424b859508c2117c37d4cf7803607d44fbc1ed15ed26fe2ad847d0b0636dc2c54257881a328a04cce5514a60224043808504ae142409d8a47104a200c7268059147628cc6cf8987182e1aec69b87390132295c1be81df87b6200204cccf71b3e261c60b8089010e021412b85091c9a28cc69b820b1caa294c5c684ed0d3a077c517813b148e263c4a0898d16422f4441289f7013226fc6fe8b3510d6242c66a806105f22c0448884430dde1df47568533038e191c33e4cf79b3e261c60b8089010e021412b85091c9a28cc69b820b1caa294c5c684ed131a2fa459081df145e0d9434e834b0276291c412880300b2306c4c887b3088e0ca419683c1053603640698f3f19ee1cec52b4e4d9b3e26145cd8e5514a604ec523882506e6029c0528e4d101e0fdc21e4e4d827619045234cd18c8a319a58dc77f16820b046a94939814e02941b98cd083bf077c51f8d9f130a23845cd8089010e021412b85091caa294c09d8a47104a19042a38eef1866202c392893903520b1417a8b1a9273151c6cf8e3f130d077e2d38e5503be294a12bce5514a604ec5238825198a3954529825714ae04ec523882513ee02644df8bd11c9a17fc300836b127228ec3e6898517362c2c6198e8113b70f244ed4e4d97a23954529825714ae04ec52388250fe20f046cf898517360dac05380a5086a3954529813b148e20946e5c3f71865361e6c387cc9b3f3954529813b148e20943e642578d76095a67bc6bb06fa33da6bbc01d01f534163828d049ae335144064d6b8bf61fb26abc4731af93556113833c9aa71a743784d518ab2395a1b8c30106e134ae6178b409a4f1cec34f8cf50d8e0f040ff833c9a2707b41134cfd935633a64da8eee99bf098c13081ed0455331e31c8d6499830b0c5764c6b82d232a258dc9f7013223a209dc13b147e167c79d4b11901e2b860d48596927310046e5483f8a8e35f23efc6050fe116ae1ab8e6106a50796206881c827704ec2d68f3a827728bc0f2813b14ae1f7c529882114b634940438085011216ac37e8d510e121f4c5258a33130e270460b8ba1169e1b144c9820308e211cc6748fab1a3e395c2f2883e8b57079409d8a570fbe294c4108a5b1abe04ec52b81e50fbe294c4108a5b014e247c3c18a4f01521eb439c8d530ee2151c4fb80a50132021c04289bf011218e432d8d77102a395c21d83c10fe626744cb89b511de39b42cb86091476040c0a58d5683cb079452d85ab1272294c69287d0927307946c945ab83ca296c15c85aa90cf3bd423b45ab930a23844c38ba103ca296c2a38a2f015202942cb81030b561a542f28d268b572e840f28a5b145e04ec52b8d771a4d079679d8547145e04ec52b89f70152029c0528099137e079434a863915c2203c4058771058a1ea43d587390b56294c49c8d510e121bf44c389851466292c60b8bd1121623843928d1904ce34dc3f687290b2e080c7ad8083020a219a570cf3b1356302c2d5893883cb04ec52b80a7014a17945968a5303ca26ac4d48c0b17a21f4466087f083cb2cb42a3813b14ae079449cc7cd14a507962f289f70152029c04c89bf130e26345d08bd1164215c42b787ed0e721eb43d48d510ee2079448547db83e60efa32bc83b1272195a394c1070caa165a392c8e117362c42340c56116350e564d589a9122e2f441ca856e89cf03f41a1446389aa176a09dcf3b0fbe294c6b584e702761fec66f87df14a6292c09d87fb0782118c39c8f3b0fa6261c60b8c1b188a1d441bd44e78ec2118e3fb813b8c2204ea09ac34101822bda080c3651ed203746354067838e19e2011c08908c604d408080671a9a02a405184ab0fb604d4525868114a61f344c38c170046295c1be87f70e721d44689446388c6125a12bc37d18bd05261ae825706ad0406080846b0d02294c09a8a4b0046295c1be87db0d361fdc39c8cc682831f3459386c8820304d4525802314ae0df43de858b0b06399c0804135804635c452b40238d02294c3ed883d02821acc358892b004604d409d87bd00ce022435784d90bc6030c67e8a3b0bca1f6c3df80a9014e1fc43f68cdd07821ce451b83430da61eb20a0c68114a6008c0a08a3f0bca151c525806700c6)) (q (ReplayFast.packedGroup 6 0x58426680749fbb329c11d80429fab28ac7ea87f90fee18a41f84b9f973e270a7edc2170dc136263b98d891a053f663118b0e9faf085419e4fd58ece0fc27e9c48b04361b8a7e8c98717a20f1c17a844d19b93de62088f789f9f013c2554285850a005a7e6c403002d3f2e31c8d329f930f641eb80749f8f0f941f180749f8b12e45814fc188020d527dfc7850f0e0052725ce4b0d6a1adc4a14e4b8e5e1cd416987850dd1008e0118e4a9d43008c7504eb180463ac2713c0231c4d3ae60118eb88fab008c3ea400f8046003a229c02308a50fc601183f09263008c4984bdf80462f7a7a0c0231e811d660118758960f008c5834171804605c2799c0231e652f360118bcc88f3008c23c4c77804631da621c023188530fe0118c3e9833008c60c4bd980462f6200bc023002d005601180148033008c00c4bb180462ec25a2c02316892cae0118b2a9613008c5844b0f80462c3a4b6c02312d928ae0118a2a93e7008c4f949eb804627aa4f3c02313cd278e01189e293bf008c4ef495b8046256a4ebc02313ad013e011804e9677008c59d4075804601d27dec29b1ef93dd62a38f750fa13eee194832d0d9205fc7dac4ed10a53ece1068b4f05360ca27d0c69d0d893e7e01186190c2a01d27cec36f1f0d1c9e34f872684570aac1154f95855a0d0a46dc0230032236a6d1c0230cc619946d14f9190322de41ae4c9f8046088464f86e10a023ac22d0c7b70f7216827c6cb8913953b9e0118ee69f0f008c2298e909f030abc1568344942703cc1c08a129ef720943e6898f128226145cd898717a219042a385fb131637f433c83351b1a203c68682c5149d3dce2fd8d9c9ed7208c6b546e9804600643744e078382381a7b4c0230c3e188c03a4f5f8e6a1cbc169828a9e8b008c00b8015003224da79fc72f0e661adc168828a8ebb008c3ae87f69e77008c4128821151a1f5454a4f3580461d846e88bcc8b43008c2448f210dba1b845058503055a01d21c5c38b0b413c3600f84d105193bae01184cd00ea184c0ae85dc997b06dc65e4ebd8be21fb274ac17f10610bb617682609cf31c242584e6b8ee62a425bec70916f939860eb86969cbb22b466a4e4d8b8e17040d38f949be70bbc21f4db780461e943d182ef0a822cac4f188008cd717ec3208547135626a44d78917136a2f444a087d91a3e16543f687f10cd611cc0bf84930e8e3cda6cfc059150d364e011868903aa2c3c3d44d8b847a328a6b6c0bb02a9358e132871e9aa3242c4d48810934b26946ce4d4785560eda696c655101e06a42ce4d25982e2e8436287e50add347631d86749a13151c676cebb0fd932fe54f820b14e932f6064816a98c3008c00a8930848f091c55585f1156d311665585e30bb6062c27f8636985308f41aa4c218046005c00c80151301301e026826296fb01341304b7985ae27de01189f696df010c020835c9363208c4d84449862611225a8c3651ed1295e1898a568eb71cfc3ad46318046061c03a462d8c5a01c43184b398a923cd2224c243089101ae014806a8ac700a42b14b2d807a39e252dc0291d79295e401805894a700ec74a471185ea1c42420c3631081293e04e8d62941f209c50749a78a5a269a525c6a51a1113c601e84f0948f1adc775456b86e615aa51fc445180d28ee1848c2083d30a4c0f443a9859e0ea245dc1ef117528de23584a88a3b12bc28e84b2889f03242274a2f804630a24fbc01718c1220e11286e28153220c48e406583fe11ac372402380ca008a053c98718363602011c0a9014e008c3d6493986d610341aa406580ca1bf4525492b8036086c57b47d7861e1f0a38cc63d0bd619d209dcba10fb102963e48309082e0d52011c06514961ce43b0802281470c0457b813500360b52011c02314ad02260f686e0804727dc529813b148e209c0118b7c810f208c3f64085904e17ec6c84063878e3e7a011c0651496008c5bc8a52804704ec5238023145e0224043808500c614244138ccf130e2f4438c87ef14660f0449c8a3a80471c641c480651496008c38c8a37042e24ac07580a501461f5a51bc7190712362c38c438581ee0e141a0406380ca292c09d8a47104e1c64110802319da1f344c38bd10fde0f04503402380ca292c24187190046018c11087030dc1018e0328a4b0906156c51b858b0b06007403189c6946f179409d8a37148d28ce1e387ee940f0dfc19e4719946627dc5298a3f0e32281a51fc13b148e209c0328a4b00461f2452d87cd130a2e6c4c58773091237cc5274a0780461f0c09d8a47104e021c042808906120c0451d850906c63b8a38cc13b148e209c38c884e93ef01947468a4a8df71f1472e40658df601924e0c1ef044d224e1f087fe8e0f169c2c3437b85121cc2032ca530e0e28bc09d8a47014e02941bd8a571382209c0328381087e0f0404cc83d0fdd019604c8a5b0112021c04285091a4a04ec5238a57104e1c1c5178065071228cc4498bb680cb029c052806500c62d4421f489398362f444e0809914b6270c4fb87ee86f70dec529445f84760d521becc17183631121bdc09914b632fc527869f0d760df405480a31126261c4c28c1711c2347451f87f70e721b14363846b06f6117c2554893813234b452d47078132296c09d8a470e0e2c5c4c6889314ae26fc6b649c18132270452d49bf904e1f32449c707162e) (ReplayFast.packedGroup 6 0x317621485e295e70074214855f0bc612660e088150cc6403c00c4429831606e40b543e58f2e0ac21d6c6fd07590ebe7738342875b2bcc1d6855908521ffc1f183e5075e3aa403a442988520eb48428af318ba3cfc852849907ee11f48544429875a42145798c5d1e7e42942ac8429093211ac40a86630cb62b941da84a1099a12943fb89650d3a42bc6108965215a161a79fc41315e531761d690850ab22bcc214849908d6118c3408fe1195202344b2808f00e60a041d787ff094a12846108c5d1e7e1cc434d85870e0a236c70590ac9e7f25ec046808f18420fdc3b8870511b620846954c5d880e2bca1d6caf3085212641fb8cab20f232d462e8f3f076a205429680192152420439a83ad0ffd42a631c8705212242a21dac72f0e661ef41da85e09e7f0b64572808c98bb176c2ef87bd076a1cd2579c6fd0fee102424c842918ba42142ac90ab15e6005479f8dc095e718e42048499085231748428af307ee11f4047897b144e0fbc848903d11b52bce204849908523174842855915e6308424c842918ba4214204855915e6006400a89650d3a11ac85588150cb6128425284850b0e42b4857c70512f942b600c8ba5002a209c0a087091286082c28480f9213d42ae2ac85dd1e7f41f48394c5d995641e413d89f918ba176c4d3852d1a9a01cc79f49f9995627e400c85e1091a1ef40398f5e84f70b6413d8f3ea15325f481e897aa14f1a0484e85daa14b00542928cb58ac232d2229c30106d6114c19e5091a0c619648048019002a424461044298dfa10a2851c52d0a3e108c3d450a19fca0d0a84acf570fb12e065518a9305ea0e8a012c025138912065c089d0885312641fb846b085215648429095203e05a41d781610ffe42742ed86390806101c240865920120064610897712ca36d44a28bc38ee62f0a240c66d144e14b428f8481213f3a7c03a509d9a5e11640474cbf997e2a1a84dc36b136d426680f907d1ea1411e4109046a12f1dcc56b50958852407c0dc907d0ab241ca849c229056110a62008428a11f32ac34085db211e157c4c0897b212320844be508f995611ac34085db0abe26044be897712ca2e3e3e68b271b6910a624c84090fee10a22e8c301171d10a6655907907ee11ac2e8842913f231742ed908d8e0a4232214c4a1195617842ef87b90f82157c2b08041144e010c252842906b11746655908f08d627e42e8508f8cc6176c62ec55f0ac2023a2e8cc5d0bc2177c00c80151842151432d8021174a25dc4b285fb0ba236d24fcc019002a27e4246508d8c7219648299049101e26ac4d48c0b17a21f345588acf15aa2b6c7b98ac6a0ff246c3ff507d818641d2214c4290d313f3670e8ade893341fc24c907d210a3f32845c219056141fe24c907d210a41fc00b5085838206e4654507fa0fe4212844c1d500e9421e0a08ad2a10b024483e8559003612942c39075203d41fe35b907ea1070a0c0fe50818f7a1ffc1d785e0a0fb1bf483e507f85b20b44398507d893212846559079002e41ee16582d90f5141e60e081b90bbd12662008499094a024c2ac801b1b8241d42c3505594ae2a9453a8a9f20aa2a8283bc30b20d203e410c8074a0eb061c0b55063a0922b748318adea0e712942c34c3785ea30da838c6b3061634521c6c38d0f9941be35286f0a0db3624557506b93c61ffa834cfe520cf0dac19e50658a8e2a62831c827159541863e68ad489331bf43828498a06f40dc55644998802024c00d801f091a01c40b5849898bb198c2ef4499891a01cc0388cab07ee11ac24c85df0bc218e432c852d0f7a151481789df209e412462e505f9cee41763648db51522082c53f4c5da07a3172824d05b20922b6a82dc821104a2b2282cc3811d21415e56e8a8515b22b7c5698a9720ab1cec4204c5d95aa2b3c56d8fc318ba36d2829cadd15be2b2c41387cd164e3872828c77315a9413e56e8adf156a2b2c4139040a09b413454b44998cc61e2424c504d95ba2a14569904b84160502824c823158d411e56a8db5159d411656f8641159139de34e8e76a0872b2c7dc8ab4a08317ec6be503f8c822b1a81ecc2f101d40ee11d81fca073190456150378bf62b0a81ac69f028112662ed8559091a13e424c852ea0670d7c1ac50318c1a382a817c075099a2f62816c1bd036e0efa815c07100e60fd266bccd71aa5118e2af8462a05308cc3bb86f08e9308c43a45009802e4022813c4f909fe1a62812c2e52047102421e502192b60fb430e8611130610040b3843708760dd40ec501f8ab2370469785e0a03b1e143c38c609fd701d47f28fea991b150c646501b85fa226a80cc21d06890ffe04188eb07fd39c60a78e70a02f06ec18483bf1c0e0a841465015910a0552809c37506a540463c5881884b30b9412c500f85961ea2806c18d03b1402e25a8468a013005400c897aa00f102c517830106d610246308358a00b2284429500387d20762498c78b0f1224c2800caf701fa01bc1134fff97a237627fec21b06813fee20b881e9dd719747754ff985ce1e9a7fbc547128d3fd6399872f03f60a2a7cdc77b1f353fce1ba8bf49fe3104440c4fef904a295a7f6c5471f1f3e3c3e64fe99b6220643c48c608feb1fd47f44feb81e60cfa7f4c33f01e627aa7f3c5f10b8d3f961f483e700e93f8e2a485e719753f7e7ef85dc9fc315646548fdf8bb6)))) (q (q (q (ReplayFast.packedGroup 6 0xac2871c04100860042759c4d31d6543863208a9ca1bf0c0450350dd834a055a861c7c10f720d744fb90c3008509ce1d383a3057a09ca86dca891f722a32864c783103943165bf89cc90bb062442e504191b6005c5d28c2120820082861c7c10f7208fc1ae50ab904e30823f0c1930fc1426606e838ca11339a452242458dfa091282ac38d030235f2060c0c100813efe06e802e995b1cbc169873498bb2acc54a8bed14dd2bde1af843c903f2ba45194285903e0a142ed49f9843a0cf2142c5271a5d09164ef824504f611ac4fc87bd0f8215642b08c97091a32ac03987090e5e1cd47af87830f2e1e140f7828515ee19748694af7997e0dac21e81cf15ed27e613d846b18ba27e427f8c971f3e431438482ef197e3f941b5843693f33174122846b13f225a42668cab0e12129465687970e56407465f8fbf0b0d40760e88b7a9f7f03e40788fe500ea422c0454cad848a27e44b484a5099a1c246558c5d08d6057465485870cba32fc07c80f1195932fe65f8d1ba0c6016265fcaa3153e29d465f8aa5150e2a9c1b18d1a996f0f1c1d349f998ba091413d90550ee21e1c7df878516f2407400b9009184225f44fc8821215618e465b508586be0d4a82ac2450942129462e9055090a42ac2c38cbd09a619b45bd8e9f211141b635b82850e6141562468cab00e61cbc39986b7219a0a2a68dcd1b16a9059635b827f0e6905760ae8165195b32b403a4d1b964e2e3265ec5db18061782656cef101153176122875f8f063362122c27b08d642143af85450f721f042ac8561192e12342508cab094a1c244ef807118ba18e465e8d1b0cba1964690824512fa236c1ba823f02220d72122c35f195a1a641ba81c5048932b66b28b7b21b632b2690c35706aa010411f8c609a3718e473b9063144e346c82a835706aa08bc1a4906d01a2435c5678ad515b61cec5d44cbd9a42414a62ec5df02d632f40d78691178a346a3afc9df0ebd300e0dd907c8ebf421413d90c318ba129425087091cee431431c846b1a42300c34c81c503ae09144f48a2114a22a8c5678ad515022b6c823873b0ee625143af8b9b16a62cf4248849310223b6438f811f073620bc2a98bee848b39dc4108aa515a227b45128a5515ae2a0c537877306ce1f4c4c3898d130a263c60b8b211736238473f8c130d92354c4088491092609141fd8a531e6204a2601c46b218a348431c9099159e2b5456d8db50ee6300a84cd0c50cba426423590c50cba19646908d2f091a17840388639197a432417487a90ee22de465bc80b06a626ac1af8cb6a1b710cc1748c6106ad348656e8fcd150a2c5c4c6869903ae348453850d996d62042694cb9b1a513176861908504f61c2431c846b21b2121486d905521be31747ce8d1aa0ab418c82a8aa306d6016282ace7720c6415486e50df88d6317468d89bb144e287c1a981ed0682160407c8e1f203d43761af87cf130a2e6c405836b1cd5436e2359052a1b3325c2468cab0bc201c470f8cbd0376006c336809504820d4c1b58d1aa1af151c1c650c3a10a1c2486190c521a543565698ad915be3f345748d9ca1873114242846b18ba346c7f2836b2186160419f50d3894a128434750d184162a52867c617192d433617487a8a197198c33290a8a19300540b550c78cb61a3c862c60d192d430e2ed90ab012634ba860c949181636d4830508584f611ac3e4881b0cca196c33186f30f162de4630835d13be3176842830b061a25f4046808b18ba260285fcacf155a40dc41f50bd841640d21d5c3ab216f0c0c85b50bb85021cd285cc429156909ee200827aa16f0c3c11443af86060eba85ac6fd192d0ece0de8c6087570ecc1d582b0a1672a8c66e8a92a1631f24698509b80b22a9a834c61300e9403e2a38ab29d533aa42148ab29d53208454b8a85156a0d8c2144bf997f21fc45528ab315b62a5453782f516a12fe64ce899718162e6c3e6880d15b92db641f8ab2934f06540cb8342902b0db467f427b8dfa09ea24cc30120d110a65fc87d8875b0dbc67f427b875a10a424c81c10b9a09ec40a8ae50a5a006240ac429075a12642e6827b03823aa47cf86170b02183423584a103822db43828709102a19b484889a7210a1a6c84d8059153e2a8c65f8140902b205474f4ea989fe325c6a6801f134e006224cc429075a128475485810932403a5b6c27f002e1adc5b6500f9f3e185c30687050e12418c74f87870f0a102c7a2801700b22bce180909a89330eb421484a109fe1e0c572900f091910a61d684290c1a3e7c24c8af3038219b4857c51f211942b67f2833ea01f3a7c7cf4af38e0a10a423e8499075a156430b860d081216043848d1b09fe3f9457990851e35346e831805915422a7c5528aa3197e1cec68d4499875a10a430b860d08d6126425087050cc620540e0900f215330846d18c5d8032005c00a8ba512ee25945c7c827171d12662148559075a3e7c250849918ba2bca842c30b061a023a62ec7891d3d2bce5798d2f002a3172579c093037234bc2f14499894241ea214c3ad1956128464b801d0abe10a457985e3093207044ad9085003242362968e9ea10b070430880950cd92ece2a38bb2a1032ab441f8acea0f3253458b8bad131a3cfe3e687d915612bce1d68c97094232ac1fb846b15e63cfc0e08409211a006279fc3ad1d53325c2af8cab003a) (ReplayFast.packedGroup 6 0x360e32c865d003132fe84e8ac4986b075c5384b9f876e0b1c21b406b8e0a01aa0c2c059154901ae03584590abe06142ed454d814e2a8c56d8acf15022a4c5cf9046814f20843e98aa5152a2b4486880a6830b01ac22c855f003a15340c285e112d241fa48dc1ff093106160c28663094201ac2af845912d2345400c418588d609ec035854d0abe11644b485e1003a246c70f818508fe2dbc21c870906d632fa5b7c65916dd2f8e178837308692dbe7bf80188f872a241058a768e5b00642508d148a9b01ac22c855f0bc225a40b0827b0a9a0c0c23d80751dce0edc13c829d085e00622a6c06b08b2157c2f0896908fe0584250847b0e1201d47e4801f0452423400c827921c910be28f852d0f510a167e482b08507157c4b48faf195a00620fdc6d10f8501ae382828503f601ac122827b085e0a0c13d824500d607ec142842f12ea153465a85e112d202341d887330fee1e0c848454d89e63f22217c893100215343408fdf12fa26041408821085e25ea2a6c8930a9a32d44b4897d1302023441390910cb625fa2a6c8930bb20ee41dd8311050e1cac0458b1321210a16396827b048a07ec142897500d615324baca470bb20f922a6c54d0f6e1efc4ba8cb516dd25d63df85d91b051cb60fd824504f6224c384872c91270c3c6e9472d91260a140fd824509ce09ec2358be30d361efc1db83b91c0e1cb40b48e4b12fa25d4825896497c7129414281fb00d60914273827b17c61e0c39785d916252f8e31c8e2b09e617641dc83bb06220a04513807503aa2dea449c6ff0db21b4414281fb00d60914273827b11262f8c18782891bba07f25f1cc350c7238ac2ec8be29c5732d44b4872f1c9625f44ba897b0ee238aa61ac7830e5e176461a48938da20a140fd806b048a09ec2a6c54d09e60c242a685d9077e0a041ec80748a9b17841d8873487cb0c3c44942858e120a140fd824500d63f7c140827b07ae0edc63890b707c910be3c18eae850b09140fd806b1fbe0a0436887310db20f940fd824500d60a0e1eb8fde83f71fdc122806b206a3b342f0816112d207ec1429085061e1bf4273827b20c6196400b828305d20edc1eb807509f21ea45bc870920c6006c11684a516f607f421787b71a4107ee85f81fa8a1f1dcc53f41fb8e120a1437e84e7048a01ac81a8ecd0bc205844b48639210a0c3c73b827b08d6415c252850f076e37744cd827d03f6420c03a8659090a15342a590f321a243043e6899d15aa2b1c7b98ab08a1f3b342f083c11cee415c0b08969061e11ac1eb822d00ea121484787b71cee415c31c830f20821964287508f878218e400d908f208339dc2a6854b21e643443e6904115a9423e32c8bfb085e348281ac245210a0c3c035827b20690a1684286fd094a128414287f7218e11ac8658d158f164332142c06b04f60a143db8d14a10b01ac122827b214e18e47668cb512d225f40468977206642144bd87731aca077c8485085848a01ac37e90a71d9a32d4046846b0cb61fdc8655035a06a09f41eb83b69a2b0914035830f1a2940d62ed85dd09e6058403a50338082010c8424e2b86c63592663d03517ca1cec868406b8e0a09140ef806a966325f44ba8965128642f44bb406b8ab21bf4252848d09b632ac25085610f821ee43de824504f611ac3848b311c56291c397897d008601044c0806b12f61dc434790331042331a715c27b048a1bf45988559091a01cc2738709045a129465584a10a8a11ac73b908f1c56418c86d4e2ba20a38aa86dce770a961534868905f128a253444d8bad21e2436c18d9040a1a343445414e2b8f821ef487a8e2aa11f1564384856108d625f44ba808d12ca022c4a1908f2122412a598c5590e12129424684db00e601c425085610f821ee43de846b218e206c880806b0bae2cc4865510392ba1c7a85fc1df048942d613e807491270a241df44e7848a09ec18184e7112613fc2c08f9f1dce37566ea83ae91271c142528892971f0c0c1ea905891270914273855908d609ec449858701f203c485a8489090a0c0c7738075076e09f4140897d12ca26044bf8b8f12ed42d62738245112609ec4b8c5590b0e03c407c8f5d06061284242870922063b9c03a83b71a920a0413c827d02ce25f44bb90a712e2250c4bd863921220d9c72844e7a16a139a84ec5fb155d139e37e824504f6427438484e6a08336d45748cf489cf32d4246807300e244242734e2b802e420c71582c90f5115362a586c9028241e45588adb0bf62b1a2a5d0bf15a101ae4be8021128602344b2803512522604047808b12fe1a7441387cd0bf641044c381410a9615345d08bd100d615dc0bf87f0a2130c0c11381ef1e55441e58d8b02a20b059c32e85dea1af2b3c86b8aaca107420c00b450f802e0a0c11f81fc89cf0c0c1ea850f09cd440e32d868ea2031e0c817509d860613cc6558ee70db20edc6a483af02d218c4140827d213943fe2ac8cbd0b0d43f606082d49a5f156465e901f1a5e024c83e42458e0a091287dc48f149543e67178d5ea1ef294c37a50f58cb21a3a096c355025a0d72877c5df21de05aa879c987130a2e845cd880b0ee643c656b8ac51f722aba877c5610bb543b64bc8bf6a1d727dc6308352940f3f9450340c981920102874caa5153a17ec54c504fa1ce413a81fd03f15b9439e2a38ab49f5f134c7d750e585c2)) (q (ReplayFast.packedGroup 6 0xe6c529844b166d0bfe48088af05fd42464ef86fd14fa1dcc07d9091218e0d9c534830120b22b8c867cfe52197140403550c79aca18e48189038a1231dcc848836714d21f344c28b9b101618e481c90c183ae3232848caad15a2286452489e10ee639dc5aa8d65130e26344c28ba116422e6c52590291db23f0c27881ad11ee3b1c4858b2d155a2b4400480b11a3e435c847c60308ed3b7e10583630f9e261c60b86c908e226345908be90696123214ac36310b6258c3a6805b1f660be414a448d86c61f3c4c68b211db21bbc37889851736261c6b2880d0a2e06b42788a531d8e3b7a07dc9df01f50bfe17f8009097e1c74391873f057503ee37e80fb144a29545688ad71506425c54a83630f9e359466b898d130a08cc5908b9b211e292a07dc6fd1cee12342b29091149a27945668a9114fe210410583630e721d1c3a28b5500d6261c4c68985182e2f4460d8be91642238482e89c306962a8485c8771217a03ec5628dfd00c2325485fc8fd08e903ee2ac85430b3e183480e8b7b0f52382c2c281d503ae0ba485280faa17b18e43209031158942e65aa8985173626345908d650dde2d042788443214f23dc23a509d92221c02848c5651cee16d43b99091198a305c5e8895d20ba1c9c62a8d9d19ea2cfc2758297030628fc47a88fd11fe018403d8f82a1231dcc5248a1914fa2a3c1b18b551aca26344c28b211736292c814908f9f86145c842c1ad089223a2246ce77210a293450e89e5159a2a4453f8aaf06c621041058b550e8e1d144c38c1720ba11c47ba82f705f2380457c427586c617ec6fe8efb10ae214c45a883304ea1232756c77d1d5942163b98e77210a3314846c73b182e2f444ae905d0e4e367467a87c307821c7c2b3826512160bcc18d8397150e10041db50858ee627845248a7d151e2ab41b187cd1eea151c6b2898d130a0be439286551642340c525849114a5420e10587269ca325745e88d9d1ca22cfa83fc56d066141e617c8b2ca0d3401c1ab50618ee62a8282fc0f11f1126b64b089ac9d171d84745482b9056242a827c10516592b8e2d38ae2a097042c020504786021b8c1a087b70d621acc87e50418d4e1bba571c55915c506ae4c38bd118160f1c519873903553a86045808d06d643aa647c55901f23a820d5c8d913560e844068265191d06860d581a0a06b0f1c17a83a0a0270d8c1b38a5e834306840934faf8caa2042741c3c907960e4c7418e809b9b0fdc6e64f7f89de2372151c3d705460eda79fc1611dcb3f24623c309188d3ace7cf8ca89653198c5944ea98f121ea207fc31101fd2d9e5b3880c9d433e7c2c54e518bca12d42ed4e4b82d21a0465c83b90bc63e7c6a4819709ea18da716cd490d271a5425386929ba70e047f54d4d862225f246dc01511b50cce3c383329a93183c8344d479a8e0892622c4d30f0a1cba5d9c40120252dbe2018f7e96633f2421c48598c1a160a42ac3cd1dc91b5e7de87f089cf10041a944a599723e7a250c7731ac1123617b823110b11176320897e854335241de82d1051909ee200872c83f7292c56a41af8abe00640b385e280d7117413d8d5d03f61bf4655806b09fe12342af845d035e178c00e861d094a05ac048809312b6128457f82a10ff1128625084e6894b01ac0d78e2d12b509165408acf0dae2a4a0d7c70503f61bf403584ff091a157c00e84a5094232ac22e8c450bc6184c0d7827b00d613fc0fd86fd091a157c22e88551956178c0b3824500321e2c40e485580d613fc0fd86fd091a157c22e8c450c2632ac2f1801d094a128442a81af82d606bc34b485580d613fc0fd86fd1a9a32ac246855f08ba311430980752176179413d846b0e123f24177843706be0dac73b88551d522ac45408acf1526082c5d9485596da41e482f90808e5b184c345885500e91b663e085d31971172e346843a83f71c140fd44e78f1e3a7a122c789103907ee13d81fb08ba35720fdc47d03f601ac306861720c63e7c27f827b08d6091427387091f92153418483b9076e05a413e8b308a9b3f241408893045308a414241fb80d63e7c27f827b0db2120c12281fb050b0bbc14241fb8c2e120c30690631f3e156427f827d050207ec750816912fa25dc4bf897b20661904728445d8e0a11722a5cfc9077511764ef806b1c96153422e85cb0c7217942a586630cca1cb22a5c46b20c6413c5b6847f0a9641e46da90f320c1153632d806b09fe184c03a86850d06172c6c1865d1c9611742f2827b08d60b8c3d487711d661c246e98f3f16de10f47f283c106be15347154f3f8cb6197431c8b6d21aa202c4d48bd10fe20f045b74eb388fe172a6e9c06b09fe184c03a85cf04f6374a757c9a51521392e23e85ca9c3f0c0482c4dd3861232e22e6cbd50f9911762e5845d003e01ac2e684ff08d62b9457f8eb3195a1dc46c180191ba6387c7af806f05421fe431b4e2ba1722b7270fc6650c721794140895b20c6413c40589ab122e302c79f4b6d96da2b6a6e9c5cb00d6173422e8cad1d66006457f8f9f053a0a840da827b0875172e035827b048a374c2e590cf12b60f8c63b45cb89fe172c37e848c8b9713fc2e78ea10b963e7c3068e2b19720c4423581fb1c3d38ae187827d077d387e04690cb144d07ee18481fa9ba701ac13d8245061213fc2e78ea10b960efc0fd82811f3e325a1b8c7c706e1) (ReplayFast.packedGroup 6 0x1f3c4c288e1131a2fa404d809f147a093c2a38fa91ac935f6773830319df0ee41db81611d29017e4ef805e96130a3c3a649a59e222d0415b82c104911bde10186c30aee35f40bf8cee82b31d4c0358b0880bf017c07d8159139228045188a7715061bdc53d86450c8e1f342fd8987131a26144c78bd1052a2c845cd89411ed62c6c3a38aed10b64394418890d1b511bde53b87cd0a8628c434e8639130e261460b8b9b19862c247da8f970ee20a3c4d28b4082b31f340ac86f700bd439632286470bf6216c4d887f121ab24340bd891b8a6619fa37bd045131e250437b8987182e099c14a898d1642421434e8ca718aa263c4a08bd112362aac322864715da216c418890d0c0214cc3f890cf82f619fa48dc987182e099c14a898d1642421434e8ca718aa26145cd8bd11742269487246f78142027451e8a450bf619fa0acc7cd0dfa150c02f869d0c7203ec4c3898d182e2fa466181591612246c37b90bd9fca3ed43cb87850f0e308485cc1d119e54216119877f1aa52db6559847316da264627786c48def150c58490850ded246e2a1891b06ce2644516491b92363c52842c987130a2e6c60b82670c72269440690818ee23ed62a18f970eaa3a7a7cbc07503aa38b276fcfe50602100479183b71d2b0a0403a4b098ea6133430785048def261c14a8985173626345908b1b182e099c62a869d161226145cd880d0ee2302451e898d1642329c2a1865515da20c40b78b0f1d3e352437b4b09947a1a744c68b21194e261c60b8c55101206b476c86ef0a2e020c596858f11d6242c17e83fc852b2f4460b87451f2e3e820acc69d131a2c846538987182e31545f48c1b0e1a12340ac8a95156643441b18edf10820d2c364877d09da11c432a829482b31a744c68b21194e2c240ac4ca7807a00ec37a4b09930a2e6c4c38c1704ce2694604869d1b9226345908b1b18aa2f445d090d4934b1a744c38c171b9226145cd898d16422c6c62a8bd1174220246a986ef007643ca246ca3506c63d220acc985173626345908b1b130e305c5f48c1b17a2150c34e863915121f0c51e83631082270c7cc86c90e722a6485c87710f523a7c16e8d491c5a09247ef868103ae10cc1178ca680bf1bf407d8a7d13be017a05fc6111ccd017e3e6898517362b4405f8aad143229244f0898717422f440ac869b0f5e123402f8ac3206e19143238f6b0fe215bc2b88aed053613b474a405f8d36123435486a70f5e1954585805e891b0acc3bf880d07ee0fe454f830307aa2bc4791836b02ce2c3c62290ea80bf150c5568a191492278431c885f091a23e4419805f08ee0e3406a89a482b3056481c49a594d226462d68e6082b327845248a19155a0564406877f1812150c4c38639091a0a3c6a48e2d21a6075458786f780ea1334282448d97a22e845568a191492278486a8603210206ae27687ec82b326345908987174220240d68ed90de21bbc11984f111ee3b1c5968491121602c468f908f071902fe5688aad143229244f08a8f06c61f344c38ba117a212343d786a70d521f7c05f8ac3206e3dac77d87f10ade20cc1e68fb4817f1f344c38bd10fbe1aa435387b10f5e1a6c4c68b2117d22e844c88363143229244f086390b6a06ac4048449035a2c2c8428233056e36fc37b8249040e164c05f884919aa01243018cca817f22145808159017d1f7e1e787de835720340d58771153e0c242008b09050238b40ea902e891b2ab43e6898511c22634590898718362f444c78363143229244f0870d0b6a12344068c090efe19542a38f7510be20ec17b82f912122694419805f079a081c270907f0fe1269632a8bd11742435402e860303cd123640486f10dde08cc248848c81f71bf473b80fb134a2b3453f90bd21fa433c4f389851736441456b50cf94fe1f3c1af836714d60c0457190cf1d214416405877f18ce279450e8a4d130e263c6058c1717a225041338cc310b22b146c78f8b220317fc3a287ec90b315642cf8858998711ac661806a92e315642cf860d0b0611f44b850fd94fe2b3473b89df21f9270614f89c0a1fb1f344c28b9b155e2b5c40783f713ca28745268313130e26144c78c0b182e2f4447089411b921b5c56290fd06be0d9c53585ad03ae2dec21c860f1fc943f65268a1d13ca319c407880b0efe43d67778f750a8e06a405b859501062cb447582fb07f91b5e7b585fb1b1e11b436b50bd934a1bf45668e7713be1f344c3898517362b5c53f90bd131a2c8458d8c1704ce2f445d089e5143a29345578dc921ca279450e8a4d10121bbc879c51721a9439660490d58caa2bb441890918c0a3c0c3f84dc988e61d143624b378a263e0a4d2c0fb0dfa1dcc8488b371b9235ca08dc80b135225745e889ab129226943938db519ea2cfc27582970306144408d8f829b93372451889c9150643543e650d79a4e1f0472850d5930e26344c28c1717a22c845cd87271b6a367467a8a4b16363f0c14b84eb03061ff259bce7721aa277c1af90db166e435c52a50db8ee635ca59bccc51cee1f3460b8c55131a26145908b9b1a062cdc52550d786023314693cc1717a2349a86ac9df21a92cde7e18773166d43563e7898517363f0c4c68b211496261c60b8c5517a21dcc66b8d6521aa2cde0d6851712ba08cc01d808311d60ff42c78b371215435652a90c786020dac6934b3785fa))) (q (q (ReplayFast.packedGroup 6 0xd4a246c859207d0ed674a83031dce35f422e84d30f0a33941da445380be2b6c37e8acf15022ac4246845315461b5c56380bf14a227a43358c670d3a2b1c07d85fb14a228844f4880b101e1dfc5b6899d134225244a08c2c8daf017c246903e817f099c3a380be88a70c0c1ea903f0dae35f457883b7099a114c0b382870d6a311400c46d7958e2ac456d8a5113d20fdc335880e891b150c246865d0cb2236c3c390cc891b150c0ac8fe51f2e3ed417787850f0e42e446d445d882a104c46d4453948e05a44be40fb8e8a372405fcae91ad5017e37e80fb00be123453e80bf0e721d443aa8b0f15a22c2454783630f9e261c5e88a33163a2a7a05fc48d0dfa03ec02f8e9508a6185c05f86d7160a3a12229c6fd091a29f402f80fb1d5a114c547805906c62a7c3e7898517360eac37e848d14fa114c54783630f9e26145cd80fb00be3ab402c8a9f15a23a5431c845d0ee22d041fb854d1f3e3f82229c48d0dfa03ec02f8ead15862b440358a191492278474a87cd130e26144c78c0b17a22e6c4a090391b1e319c40783f71afa2a7c23685e50bfe3e245b6845320ee0a3c113427f84fe422a246c05f13ce03ec02f848d0eaa1e6c5878f9f124e2c2402c87390d3a2c7462a4c6b964e330a62aca87108229d258ec16107b2311a584cf9f0ab2323c07c9072924f167c34c818d1ea1123607d805f1d2a321c0358ead091a2a0c53d892700b229d457fcfc9080231aa1d5c80b101e1dc41fb83aa924f28c450089c9137e261c4c68985131e302c6c7829516422e6c4a08b1b18ce3e2c1478c8f00e9123637e80fb00be3a54643806b1d5a249c3e680591d2a261c4c6898518362fa45cd848d1016203c3b883f715fe0eac0c2898d1642421434e8ca7130e305c62a8eb287573a547e48cef0756153444987bf06223f8439784d5144d2bfe5468a9d04160d8c7e48cef07560bcc58e8f88924f1f347f2869d0e1a261c4c68985131e305c5908b9b12823154653908518ce203c1fb8d7d15fe29545648aa5023e0c041b58453124e10e471981ff038a01d45a7893316112bfe4c28b9b101e319c4c78941130e305c14a826715fe4224759c987182e099c14a89851736319c4c789411816363c7c54aff87ee35f45228a9d1d0205bc1b5845300ea26ec14f821915fe25fa756c06b10b1321e07d805f190e3a563a984cd0a7e121430a8504990f03ec02f86391d2a1d547cf8eb30c62321c34e8cc31f113a5602f863920623a543208a7a9d2b30bc3e6806b0d3a1bf407d805f0c7240c44c3898d130a305c5908c55194e421474a8ead10123b643778f3f0c82291279fc517035a020c47583fd0b1e226c17e8b2c9d5b1a744c68b21194e261c60b8c5517d22f444068f3f00b206142468a87153a099c6fe86471d593cfe4068771131a2c84842869d194e261c60b8c55131e250431c815d0bca3e7c14790451e7e028404e867f14893cfe6048bd1052a1fc479f864715da216c86a88309e7f2a741e588310caa2bb274acfc908ba1dc440683f718d70c24677445d9f9218e422e83ab1fc20bbc1408ef121250eae7e48f9f19ca153417783aa82bb32a4231905f1f12057483a445d8c723b9c1818ce508c631ac7f08ef108b933967cf828119ca1cca02fc9df00bd2c167e38b049d0b016454f4da9802a1ba2672c5d5077930b633c86751a1a216c486853308e613a436247ff8a7e141236bc3f10ffd017e02f86fd01f61b5c4f08a4914322ab45688c2d158640dc3e68987130a263c6058d8f17a22e6c4a08f6b0fe2202c633867505361dfc2748f8a985b30b450c8a4913c22e6c470880b18ce203c6d4877f0a8e3a1487a46d780be03ec36b89c9140228c453b8a8319ca29ec3e68987131a26144c78c0b1b1e2f4414a8b21173625047b58b1b18ce1d1c7c54ce594ee1a746728c2f1b530d7c2a181591016203c3b883f721ca3ed40ea865d0cb210f417490ea99cb28c450089c90f9e35944c2877d0efe2e6c4708e948daf017c6d486d7184e422236bcda900be1b5c5068ab313aa2aac3e68987131a26144c78c0b182e0a545908b9b1282363c133908518ce3e2a5b6cf191d011b5e3e68f3f06ce0d8c1af8da90d3a017c37e80fb130e26344c2898f1816305c5e88b211736250462a8cc3194e202c407877107ee2db4038807309b61d4c266853f205e14143db87bf0d6e1ad42f282270dae2a54537898102162f1236bc6d70fe233945464b6d80be3cfc1b1835f1b5203ec4c28b9b101e0fdc633898d1642421434e8ca7131e25044c38c1721022b2454a8edf1fca2a9421c8b6d1bee071442d8ed30cf942064c28b9b101e0fdc4c68b21210a1a746538987182e31544c7894111c22f4460582950dae2a346be85471dde165454e890b035202dc17d8b2c9e7f1a7402f87cf1aca261c4c689850efa1dfc60b8b211736238462a8ca71d293c463028f0a9b53017c07d854302b236a41af83671e22197432c8c2f0a86202c407877107ee439430981d516f610f42d682e919a53c462a181590f9a26145cd9081101536a607d854302b21a7402f87cf130e26344c28c1716422e6c62a8ca71b523594633880f1e221dc4559829504ce43940b78e811e7e2a62872cb0f213d3ea63c382e90806364c21d4f118f9e263459090850d3a329c4c38c1718aa26144708b9b18ce3a5687a880e9b53) (ReplayFast.packedGroup 6 0x17c831827b0cb2197446d82e90f0e364c204843a84f7017c831802f02b23ed43cb87850f0e236c0e8840b087500be017827b0c2f185c4b6ca2b1cce1fdc4f5896d0312407c7c4427b805e017c41086fd20c609ec5684ceb86e64092672c5a31ea9324e204843698d722dc7c4427b8d3a183452a8a2513da1c2481885430b3e2a0c31c869903ae29bc1b387d3130e261460b8e7f1986123c053402f93be00ba114cb5f1b01029e34381d71f9d00be11486390dfa017c410906315a22acc32c865d0d3a30842a382e904f62b5c84b8d610e12150c24784911506102463583c1005e153454a8363014d15361b58fe5087a1a1c0eb804f219612aa017c54714aa28944f68fc907aa136c54a83630fa6261c60b8ba11836242c435875b0a9a00ba635c43b086e1a1c0eb835f009e1f4c63584aa84f7017c11490630cb2208432e8c2105d21bf413d81590f0e364c174838710421c245bd8a830b5a29bc1b3840908760f047f280a68453277c11442ff8ed20fb4400422980be208417f8228974b150403585050f5241ec262878e85ff017c410906304f6056417f422995ae1c2402f882104522a9437e8ad10d3a2acc52a89ed20c609ec541869303ae29bc1b385470fa6261c4c6898512162c8447082fb05fa4214525872916590bfe3498fb503a21e143c38c2084531c241c7805f10421bf4568869d15662954512906304f616d4541869303ae07540e88a6f06ce151c3e98987131a261459088e1210a25f43948aed05fe05641148f9685ff1a744be895d18362e8460b854714aa28944f68ad7212e242c6818ceb1db23efc17f422980e62c3c1408469217a08a213dc9df04f5256e00c8ba484f709ec37e805f1042418c32c865d0c1e352434282ef18421c241c38409087610f41e08fe506be029a1c3cfc9080610ea13dc27b0dfa017c4128709070e256c3088c8514f62b0c5558a8d185a1a74643c20b06c62fdc396cc1718363b0448543878bca1bf402f882120c62b44559860f1a920bbc34e872d15ae0e1c2d6868b14de151c19a8a951fca33ca396c60f0a8617944108fb50f0a1e1c61081d1191a1a5c537840b0a8e1cb419a8fe51e75315600d80fc84f7161437e805f1042315473b906315a22b5c3078fc904f60e1e2a18709150639840278a6f06ce1f4c4c3898d182e2c8466183871495315637e85570e12418c2a181590c2635248728b0f05021e143c38285184242dc0b3840503a240b40e1431f863e0e32616ca9d05ea2a3260cc0a1013a19fa5fcc37319112db614b87ee88bf0c2c22f4b6b8ab213541da81610c3217825a5cfc919dd2c76102827295d30c7c2b94a0793b62db20acc54102b1017e384805e92eb1d6c5748b349223354c160880c903f01cc10e8303140d145e59a8cd488d31adc62280170f0e41b21dac6b509aa11a42bf8bd887570e24199c1d7087d09160c78694835f1334523411b832a01d207dc6b509aa311419981ae80bf277c02f86fd159e16d456d851700be046c5518adb0dfa09143c8879d0e722a045678a5113d21d54587875302de0eac40f8ac700b20ed40e280fb16122ac207dc69d1ad617ec07d80bf132e26844188b9b1282243c33d8c670a65207e5518a811a9207545bd85ad14da0ed436bca93078e31321dac3e919e50eae81f86391f69046e02f8adb0dfa2a0456785b50dae046c1da855907551b5e1228b1d161d067e0cf867a8b0b256c1779020848b277c02f86fd159e16d456d82450a2f046c48883b4875716d408d863915aa1dcc34e838f1ca20eaa08dcad50ee629444f4811b10162dac0fd43b595621bf45678adb15aa1cec54083b51546145c549881f1a6d145e31c89e91442294456a873b0ee61a742da836b21ae254c4d481fb20523b647e184f11d8e06b44808b2d08a70bf45f7889d08e62cdc4af8b3e876b18e45408ad50ee61a741c783ab211a0dac86b43ab95aa29445108953135207ec8148fc30a2e3ec2122c05f15b61bf40358a81159e0ed4549820b08a6156448882451546346c1e382f50b3e183436b858513560344462832e848b1bf402f83b515022b3c549845312223a542b28adb0d3a29444f48ead1f922b1c1d589ab135225245e8824504ce37f47cc806111fa11d4223889d05e6100467749118c7240c481f445380be0ed45498adb0dfa2b3c34e8a8114a228844f48ab108a625d456385fb01f602fc4888917136a255484285470cd61b6c2ca8bd71696203c0d48b2c960b1adc1878c18922324fc4ce89ab1bfa319c405806110621dfc4888aed0a662bee686867a92eb0ed437e805f08a62ac45498adb159e1a7454085470dae26ac4a482671b9225d236bc80f0dae1124551497595262b3c34e8a51144227a44d589a912922d2c44e8bd1048a0be43ef8eca8daf150c0ac8fc91016203c3b883f70f523ed44ba8cef05d2360c6a6454d85f22bea229c453207d12361888e4a88a718e45498adb1502150c0ac8fb51f2e1dc43c2878708a6236c55181d1078e11243498c8d0bca2fe2229c45d0a990ed602f8adb0dfa01ac567869d1502294451089e908a63a54571885914da2b1c1da8aa3091a1b5c4d589a9135e25244aa8bd11282099c8428f1912fa4404493c06110622444493497d8efa124c377492795da14cc64946d79fca203c1fb830106d638cc21c833f03b206c483b80910482)) (q (ReplayFast.packedGroup 6 0x418c0dcc7cd130e2f443f8870902cb2b2c55a8add0f9a261c5e88f1915a61a7460b8dc913e229641e48cd50fda2e844c28a29150a1bdc843847101fe0bec2a38ef481ff3ad480d8b0081f71c246a482ef0c1e3f942f2802f156a1bf4569869d15ba2a142a18cf303ae1a2c538804f06ce1f4c4c3898d182e2e845908cc30956123c377836b0ee21ea468f80d11f01017e02f9063206200bc56f86fd01f6059471081b9005e2b7c37e80fb02ca3884340805f20c60f5407f82f106fe100421b40ff805e1bf4569869d15ba2a1434981d703aa29c407e83670fa6261c60b86d90d8d03ee02f9063005e2b7c37e860f1a9203ec71080ff03732a5c3848ad315ba2a140d7cd3706c62e5207fc02f15be1bf402f90630c1e352407d8e210c1a2ad4177828f1f9217941c7881f0dfa00bc5698add150a03fc1af8367186a10fa07fc3130d3a27c452c87d3130e305c5d08bd11b921fcc7818f7c80bf00bc37e8ad30d3a18c402f80ff02cb1a040dc84631f9225ec3a981ae81ff1c2482b405f805e2b7c37e8add0bca017c55a8f9f0c2a117407dc3d70eaa0a0407d80ff050a05944bd8213216e0ef202fc5e5005e2b7c56e8d870bca00bc318838f15be1bf4569869d15ba017c56587cd130e263460b8bd11642330c6ce8ad904ea100462388930ba6062c0b483b5206509d65698add0f9a261c5e88d9d0d3a305c6e4898d16422fa44c28a97145227c452c8b350e122a14826820b08e20d2c13a4631871e00bc56f86fd15a61a7456e89f114b20c4c18183d50c622e3c53886d70372388456c870920622a145658367137e26644c38d19182e2f4414b8fcd1b3a13ac3008f7c8daf1a742f2860d0c323e7c56589bf130e263460b8bd11642330c6ce8ad916d62c3c1408165077918c61ea8313071e00bc56f86fd15a61a7456e89f114b22ad431881b91c422b646628c1717a237243638d9d19ea0a5c3028f7c8c6300bc56f86fd15a62b742f287cd130e2f446ce8ad907aa100476f8c471126140c0b480fb12f5017e2f28adf00be11722a6c4710ace242c17e82fb160105962ea816902ca25ea0aec5590bb61334654846300d605743cb872b1f12417c318908b12f506e6340846312f60a241878893077a06e40b08b0f08d11176710884e80bf184c6a48b0f00be0a0407d87850f0e03fc804897b02ce0b4618783bc80bf0a0407d8ef101fe25ea017c02f1e26017a122c79b048a27aa0fdc1c11dd9056616883b880bf1bf40178acf00be418c56d81fb0dae197432c88db0c720f0434e87090a862a040ac8ad50e76117455189710a9a075c5368a2b174a31345494ba59fca121442c4a2b94da1dcc39d869d14a228844f48ab10a8e2e946b0895f133a26ac249871f0fe620441348f5a8a9b196432e88db0a861c24540815915aa117455182e907822dec24d8409087a15341af8255152525c61e085e50c1a183c3f98ab11fca265c2a38a930f230bd444d445d8ee60ba434e83d71f920f5422e8d49152634dc4a28b53167a340c38e871f045e12d413282db0f2201ac28241598e122a042a1865d0cb2236c17483c102b21e1c2468fc91fca43943d48aa31526184c39c82f516f636842d6836114d91b5e0fd802f00be418c37e8acf07822b6c34e8a5113d21c248188a8115621b5c56a873b0ee625c45518a2b03ae07540e88a6d174a257c4ce8b3f0fe612d42f290ee974b151c34e8949136a255444e8be516e61ca468182fd08e2294a515d03115621c2454083c10d2638b464685e507ce29b4549836105ea16ba4b8c3c107ae0f547168a9303ae082c69b8a6d129e03741b08c728daf40c455881591f923f947da8aa315261e143c382f511b607442a38693191a226c2f28a6d04f7244c66541fb80be418c37e802f159e07ec13d865d0cb2236c174860d15b61c242a1859f15021a640eb8a6d091a2b5439d897115461b5c1b58c9292e31dcc56d873b15021a742008971152634dc1848945076e2cf46b1448d85d21e1c6c9427b80be418c81881fb805e2b6c02f90630dfa2b3c13d8ad50e761dcc0fd86590cba236c384854305d22a042468aa3081210dc1af836b1455123655885470cb218e434e845d087607546b0848f014e11ac0358bef0a020bcc151807483f71bf40178acf15b609ec56a873b00be418c3848a81091a2a8c0fd869303ae29b436b802f00be418c2a186fd15b609ec567848d154607ec34981d503a21a3c24d8ba706d62e9421b4ba78f2e0ba417788db00ea13142974ba580be418c2a186fd005e2b6c13d8acf091a2a8c0fd868f09361a4c0e881d50856102446d8ba700ea2e942628cf8974f0dac180807321de149c3d482ad1d6107ee3848a81159e2b5439d85e51a920bbc5d3868b03ae07440278a6d0dae0bbc2a18ab106d610dc20488db03f612ac0358cab19f31e4429741fb85de123c29581fb0f52254c7c08ba119df034468f4ba7887e33cc1af8a2b95260f1c12a448d8e122a0456a877315b61cec558869d14a227a424686930d02075c0ea80fd14da10042a38a2b152634dc4a28b5311c2226c0fd90851db21ca483c4a2b8ee61cec34e8303076e099438f895f12921c9c36cc1ff19f112363848a8115b62b5439d8ab10bca184c3078d4905de28ac0eb8a6d08021b6424680fd19de2a4c6658ba71a6d33be1818dd49457100421d427b805e) (ReplayFast.packedGroup 6 0x18e43318665211211742ec8c2088bb173c3938db51b3a0bcc18187c30ace226a0bcc7cd131e25044c288e1131a2c844c38ba1182e39dc52689e5155e2b5c5628a271b92151c2b8870916e629fc1338d5f0c7219e40bc86748427277c234802f0f9a261c4c286931cee16d422e8213154a2acc2a3889b05ea2a543e48d5f1882336459486650f163182109c7cd130e2f444c288e1131a2c8460b898f0e761c9c6da8d9d19ea1b3487484eb052e0f2c1098a3d00c223f423a82b9192911765e88ba1182e293450e89e5155e2b5c5628a2721e22a846e485470fda11c478c8ef50e8e0bec22e4469805e1a4c73b861708d2129456885d7094f2b0c2538a9f1abe198c332830915ed129e3e6898717a2286452489e11e321c2453e8d5f0c72198c33284a7151e0dac20690eb0bb31e2c66c44a78f9a2614470898718362f441b18a33078e0bd47618b570e82216431544a5805e175c662802f0bb2101c38484690c2e15643498e77182e330c3748a831abe198c3328c211b621eec25284a70db21ce41ea884115291ba65e88c17005e101c1c785590e761c9c6da8d9d19ea1b342f284eb03060f0414b86f30cc6199436c90a50032005c374892904163df2379ce510ee220722ecccc50d2600bc30b870908d2159473b8c170bb22a945418e650de62a0c52a89ed1836305c6638a9521a20d8c42082f51f761cf448588f90aa211d22ecc02f0c2e1a4c73b8c1719862f44234873b1b3a33d42ec85e50782198c33286d918c2310437b46d9805e103c174872b086e10ec71781371f1117665e88d9d0bca1564728877109c21b62234c02f08d2175e32d903088d31a4c017861715ae2b342b28e7710061f344c38c1719861c24498840712de0f545c78af1131210ec3ce87970f420bbc40e84690bae1764282496f8f9a261c60b8a7f04ce2614470898d16422fa44f28a4d152241741b1820b108238041a58745106201844b788fd08ea111c2218b730f021bba498ca7f1836185c56b8acd15422d0c54886f38f92357c620836b0de619944dd893096870d8c4e14b09880e139a57bc4170f923fa47c84a2b802e00644b245cf9b3a36d467a873b0e4e00ac27583c103060a5c1db8cd504ca23fc38f8f850e4112962e784a4944f32fc56b497b8f923fea4b8c41f184121661008cd512163cc4680481f83aa1a523cdc40f09cd1bde37b8c208e5715643f090731f111c1e1c4843c8def3d14284883d1465129e68a84a70b051b662ac85dd20fa162a36bc65b1abd0a0e35a84d505051a4e3af802e8d0301bc647460b843a437a2ebcb0900e9174e3dd833e89cf1f2440c44e18822199440e42138a8e0ad481b85fb21d229141094469880e20742e78af0876b1a745a785630d890e5e543836514c109fe4aa8d0284eb169c2c142598f6615c211cc5590e0d07f611c82588373018449a860a835f157c2b08fdc831b0a240fe4165831a063c19f402f93be1c24017415d86e6139a07cc0b301c5017e23287cc805f00bc56f805f0dfa2b4c34e8add150a057455381af20c62b2c68d81650aca15642e9863114e226fc1b38987131a305c5908cc304ce13847c4839701f23a5458783b51fca01d451382ef04fd05965658aa715ba2ad42fd87cd02ca2f520d7cad30d3a196432e854320120ba40dc8275035e1f4c4c38c17198621620d7ca2913e229642da8ab521ce06bc3e9427586ce29c40eb840915ed06be34e8987131a26144c78c1717a2242c59088e104ce37247d082fd042611c43f983cb00d1057637e802f150a2b7c02f863915a61a7456e89f114b205748318acb035e159413a8a9704160d8c42087cf0e8a1d1c4c38985182e23843648c951c02379213acacb071e18e4569869d13e22964189830307aa2e3c7038a71137e0d9c36b8987131a302c60b8bd11642330c133905f0cda149429682751c42363c4cc87ed0bfe3df213acb6b168625ea0d7c38f00be1bf40178ad30d3a2b7455a85fb0f9a261c60b8bd11986367456c81af152e0d8c13a41af8f9a2634590830307aa381c0d785d702c205a458783b508d225ea0d7c3d5188d057601786fd15be017c56e86590cba150c80481b9150a2b4c0ae81af152d06e617487391c421e1c3d4415d8cb21974804840306060f541b58b9e80bf277c02f40fb900210fc0e989ea80bf1c2401781b9159603ec2ac856500be2a9c56f86fd15a61a7456e8a851a36174c3188a71137e0d9c4c38c171986099c7c480f9072e3a547f2815c872f2b2c56f906317a23c644ae8add13e229647108ad920a626643f685ff10a623e451f84750e42111c1cb890a82bb2c3c0ae46318b4e3d722e9c6fd005e346c831855915be2b4c34e8add0bca18647cf82ef07ce1f344c3898d182e2f445908cc31b3a1fb456c8739076a138413f897a89c30dac4dd41b9a06203ee017805f154e2b7c37e8add156a03ec8318acb0bf606e207dc0fb005e017c5538adf0dfa16d438484e08a9b01d410e849889c32ad4569869d15ba28a44f88a59150a1a4c0eb8a7106ce439c3e98987131a26144c78c171742242c59088e11b92099c17d82131c56347c23880db08bb03fc66a42138d3a242c17d82fd182e37243028cd511fe15345808db509c103ee0178ab500be2a9c37e8ad30d3a2b7407d8a9705ea321c3848a8481f71794017805f154e2b7c37e8add01f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19943318b29002e1ae25b1c1cf16c539be56a8acf0e762b6a594c6630cca00622e7c015003200fa1bbce6f0f8a2ca42e78bdb18c21f1420683770b5539be33284111cdd3ab680089b6935b26b43914ea18122022c1888cb89a8b35144054e97853a0a3265cccb9077d21464288ab49d0b0a043aa87309ca31c744d6880c9c972ab456990391ca5390e352871e98c70c4463143879bd22d12170c2e1070d38b635782810eb21cd2715cd491fbd3836203881a9c0f082c3964ded81ba0cba6e8c2e9081237424f2c9e5143a29345814de593c228645248b0285cf0b9c11e82608faf1acc3eb415982b20ef26eac73b1521289e3f887ef144e1cec81b4c298612104c6144dd1887a10dc0c781d89b573a5c3f84d979eae332267eccfd1a6523962a388e49b271d8c6e84d8780de088c4eb406b8dc601ac36f4d8393ee31841848d96997332e41464d0f8922410263bc41b103526ee63b89bb1f8d336e6878cda9a0b00f401c803b12a131fe3028d1e960b203c40583f70ee22c1232dcb0f0f51084e1098b291b46107c80846438d5e37b21c1c3831a0911a65d08bd11216352c61a4047808e39545588aa308d2197432c865b11b600bc321869d0d4a2b3c56a878d85d21d3c3c387a48c87196c01782f51dae257c4ce89df0cb62b7432e865911b618e456d83c70a8e391c4d48953144229444f482e90a86247c3d687710f0e1ce44088ad50fe61c7c301860504d225f474044699caa2a8c558804708d21a743528ad50f1a2b744ef8ac7144227a456d90490c851e365678da30f1a0ba43a78b5c88d339545518ab10a8e011c2348add13be2b1c56d90491955301e2a18c7e90a3332c53845cf8f8a36aa270c0150032005c01044a397ae0ed2166c5510922251a023c5cf059a1384023869d159e1a9456a869b15621d3c25188c9175a4304536845b17d9128e56a8acf0e9e2a8c2da8f4115b60f1c17a8ab1218229b406e8cb106560cbc540835f03fe0bc4372826309461eb2023c4e1059a011c56788b3059a214456d487b85d6087c33f4851859a2ac455182f50a8e226c4608913078e011c56784e10b9e21443a78d8300cb03745f68065065d214627082cd15622a8c17a8547113a26ac4af889b1182265c4898047144229444f48ad510a22b743b9887b180e360e8608a6c980f0f1c17a80dd199632c419787e50c06181438f829104de3e9243dc3c70fde1f7c7e18b0b0e861d047404851859a2142023c4e1059a2a8c2e789df008d04864b08898808f0bd456d83c71562151c485892111322c8444d887b1182244c860854314da03746588bed19960cac1978a8108e61794302835f03fe301c1788695020a098c0e28047024135ae243807491eb16b42a18e0c90a31f24109c213103513861668ab1154621444ef869d159e1a9456a86d9158e28844f48adb0c86418c3c184e08c8717ec1e386a90d4e1a742a387f1133a268448b89411f7235f45eb8b01111a23d432184e508ed21461668ab1154621444ef8d6a98a314fc6284d7d81be17f42b84d6b9abe418a6aec0df0ae1214656385471956277c56d446d904611b2368c77b10a102fe41180be8d9f1b44367429590420a526a6c6711fdd34860e08d209a5f1bf479a4a1387d2284a61fc5491fcd0f7e1ef8c3e994332145958c5e91672e0c65089e288db39a4236451b8a3622ca493ce69124d281e4118a0680d31b34034485190462142335c8230cd511264018448919b124c46640a78d12029a5d2c36b174909160118244973f100c5cf42a186060a82690c091202d284e0378a12850b01cc1424d09811e3a82680c5811a5d33e635290288e33208c38c4cc78bce3472031c2f500c5330e3b48e9e996f0bd465b42578f92095a2bdc3630af530fe1808f22966f1adc61f44df89be2cda2e8c36b0ba133061828ffc995b025478649b989be3e0a22cc4591371008e157802299570bd42fd8ebb19b9301e5b98a51144227a40ff820504160834540883119aa0bc4580867f092229b437a86ef0b32041c660467f8712301a321c547199219d433f864303951b663a786d8995302bc1394c9386561e444604c8f84de338a643c5531a0131ce10d8eb8946f123c51b4c3d99ba30f46654c4d89223042622c1ff06891f7665688bb0e691f1e3d687ab0eaa1e3a166c3770f8e173c3ee40fd859a1e3a061c0c3030e03f261ac2f30f662c7c19f4bd587d206542e940c5855a3e0419e80c501f91b4e4cb87f28d9f1b4c367904692570c14495472b80e201cc266860f0e5643ba515c01514552e9e45f88bc974b0c048038d2096d726743f745cf8e0a173a57bce6b152d25fe6858ad28de70a94155843a89c3207437484e10de6005c00a801912fe209c46d49bb8ed6186c3fb4991954a209c54e497197ae390a20fc40f083d25be2fd8d089263088440a485989d626423cec69d151d1cae6a48eeb0bb51bde1bf90ac8de7103c4b8441f883e236a374c7c9083a206a36cc6af188905e637e81788d2710f421c82ef07e9173e6af802e894f14241e38f44894b0c047ce445d982e2f444ae85ce82f305e4017845d1aba11a62ec8da288bb103401742138f92107c20e8b2911b505e601786931cee05e456689df15a21b5c2534179805e1b5c4ef802f0426101c23487cd131e25044c2898712ba2f4460b86931cee16d40bc87091abe) (q (ReplayFast.packedGroup 6 0x1fdc1f18b2a89f33d0c355874a896321ac17b874b0d5a242a257ce3510bd11ee0df866884a721ec6b540fb88162cea021c0fb008504e6205835281f70fac5b184af0b4e16b41c482f10e12277c4f580fb1c0a13ec3174043871204e40688043060e1c24258833e80871c241c4813901a20134129821500862e421a8c69d1a3104be23d84f90031010e0978389027203446ef81cf16c632d4026804308f60d4451784f9892a368a1a8c12f027203441a88bc4896304e40688351025e0e246ef84251789094e09783891bbe0d14218867e83fb0bc45be4139895e169c2d685b1025e0e240fe848f027224c41788b7d045e3104831825315622b6c563903f0bf62392172c7cd173230e2129c7cd131a261459088e11872392a09cc4af03fa126c1c4804d01d204e427c85cf042a0ce4022849500322e4412982e483fb07f40748b630712013438482f104c219fc0f684b083fb2d8c59481fd0712013465a870905e214d457184ac96c704bc1c480f303a6377a594c12f009a0e240e7813f0e120bc433f833905cb102c5b141fd871201340fe80e9002a32d4172870904c22de429f8b2889f304bc0268389027e0b9466683390cfd07f6384804d071207f4258c389009a31b403a8389009a0bc429f8b7d095a11ec02144af8712013466d84b11d621c2468b84af09f231b403a4eb1825e051c0268389028a03a425881cf03fa3ac402244b1825e01341c4814501d21c241c4804d05e214e4130867f096207b424a804283fb08540fe80169d6315ac00c46698cd204f43364d838a0618ba66dc38901e632f60e98e08825f1c2409744fd892a12aa175c13d005d0b9e2a38d830ae104be086812f071201341738cbd1e26318424a810b09f90b9e0978389009a03a4079812b19b6030417584af092a0b9c6304cdb803e13f2175c0c108f63f9403a82eb19b5368e29a84ac965312b428087a6825f04cc1c4804d05e21c2433f8cdb1fca0854097810b008211ec02687090a7e2ca42564d83848e179c55f4cdb84c20d3421a4ccd812a02441728261145e10d265ec389009a382425884af03a613e465acfe5203201d2594c351071201341788261060236e4085823d18c2125427ec04104bf085411d825e86a30e240268b9109fa01341c48351027d13f61c487bb0682094c37b804d039e08f44fb853515c612b429584fc95c714043d649ff86ca0be4069832c92ef305c39382050eb62f4434f8d9d19ea216418d83cf1216214c71a88dc92db07fc3ee869b0d911486290852d0d2d250e058817f15f122ee2a48ac090272a6c5198a8a80c72a8c0318a928fc31abc3ac86e30446086c7af84f500e91c1e1fb81d70e0d1dbe308896c8daf1d544ff87a48d730aa4157843a8d03088c36f466582ae09ca09ec6d70279198e3a0874310a518fe3e48e0c8c2f006400a801712ed175e0e787068b9f0bc433f450b8f1225ea270c15703ba0e9a09ec13d1abd13660ab83a688cf124c233449f807a00e47db44678c7e394a22ec03d00723fb220ec74f0d5e116a20cc9d7043e01d209ece550cca198c2ec8017165200544ad813d09c2368c4ef8c211b061f247a28ba5081a14248198a0e86ef00e443b42778bf6151c4c38985131e302c5d088e11282363c68f8e531dde0ad433a86790a1609da19bc19d10ed0b8e21b843d1f923f9415782db831e0fd213bc19d022a293a109c7cd08ba261a09ec5d70ebe04f46af41799586209c568413d8c2e0ddc09e86630cca3364409878b02f104de21d8137086d05e67588212827b357c09e8179091209da0bcc13d05b61bf40bc830720be03c47cf8ef1083105e609e82db0dfa198c33280150f1605e430c8f9f168a0b8c3d241798dfa1e2c00e801b0ab205e47c480ef197a2d1426c86e500e614fc7fc822485b704f413bc7c919b505e600e8cb509b214fc27b8d14827b1994331861706ee05e42358489215205e423e813d0f16023413b847d011a156431887e082f304f4332866306ee1a0416d8b29002e01142e78179095a14fc03a8eb9066d106611186e4866f156435c90b085b704f4340866515c6076416d8f9f05c6103c1f3843a85b704f47c48ae3143e156416d8cbd2162061c233808c85b7106418187c906ae0d7419b82cf076d04f633286630c2e0ddc09e846b091242a409e847d0f16023424f82779f3e0b8c13b841d047e0b6a24fc78b027a3b3424284890c2e0ddc174840f02f21eac40c87a5093e1eec3b782a321fd1f8650f81878f92107411f830b06b904f633286630c72185c1bb8559027a368c594895b1842005c2848977008a173c3f08a2b0dfa12bc25685a70a6214fc66984d9199e263c4a086750bca178445d81871f111f8600b85cf008a142434f873b1082250c38484af095a169c2988cd3199e0d944c7899912820f04253867d038a0bc4666413d8f160ddc2ac87e10c323e7c1718179081e1e940118437087638bc09e81370b113c4e1bc804d05cd3c3651a8f4914611f8645d8f8905d2103c3f04ef180463e52776cc3b15a131ae3818fda828f0e240a342758ab209d46354edf89d6139433a4ecb95ae1a7c56849c7809e12b245dc5590b06271c7c442c7858e22ea635c55918d61772760cc8712150b3635382cc9d7743741d34d838f92360a75cc2230eca1b924a5c53112953ace3e68b271f413ac6855895a8d73) (ReplayFast.packedGroup 6 0x39d21f0c8bf1ce90f4e4178ec7088615ca150c7130b810a2e40582c5101d09762f883f7034a10e42e183c111e226847d6420787122f020cdc70318a505ae32584a0807f1abc3ab87f70dba13fc5e64035903214b440d402f8a02160a016c9c10679008618183e10ff21fec5bb8bdf0eda062c4d3821b05410066196832902fe0a6c1e940179dbe15ba00ac02d002e006400a802f130200845f8402d8032005400b8021126e395446d80131b5200bc4c0819b0a120d8c3e9898517362634590802d2012185c3b98cf919b6359401a8fc28043395446d80131b52005400c8017005e26040cd850906c61f4c4c3802d2012353417a895b007e185c3528e471346277c01085491cad00fe0b88f330042259434e8e06805f00b480480131caa236c00c8017002a20843e68985173600fc010816b094e0c046848c9f174a0dac1fb895b0f6e1ee412e880f1f861dc431c8617139624bc017872b0dae374c1458ead0e9e1cc20b5ce5511b600b480488210f9a26145cd816b04ba3f0c3b88617101e18e4630801913ee00542008aff1866430c3db895b1d0a38ac4e58e5682d7005c00c8015007e008472a88db002636a4016900910421f344c78c13130a23845cd8987183624a44768c6113ee0fdc0b5880b0efe34245d9850919a6404c06e857b1ec6151c104904f1ca505ae0169009101205ac01ac1ad071e006400b8015125200d41fe88eb0ca6020a0b5ce5511b6004c6d4802d201220843e6898d16423b641fb816b11f2005c00c8015007e00844c38ba111da00d463089f7210a08cc37887af0d4e34245d988330a12404c06b8efb211e15ca0b5c0170032005401f80211caa236c0098da9005a402441087cd130a2e6c4c68b2117d2261c5e8892911da31844fb816b0a120d8c3ef84a7071e163c28d880b035a239c11982b70de209243d78bb3040e334c42986030669239e47383fc8a37395446d802d201220843e689851736005c00c8015007e00842c788e1125200d43be877f1012217c0d48eee894f395446d8821130e2f4428487df002636a41b189851736235c60d8019002e00544948035126e129c2248fd104ba146c407416b9caa236c016900910421f344c28b9b002e006400a8929006a05ac00c8017002a0fdc684458f805a402472a88db1042006400b8015125200d40b5c25d101e30243bf865510bd01161fb8c64807f163c72a88db002636a4016900910421f344c288e11736263459089870032005c00a892911da00d463089f7007e0114585816b08022ecc6848cd320261424394862b12161a7468b8a2a8c571ec417b82f91066294c42f877f0de105ae00c8015002e01143dd85651caa236c016900910421f344c28b9b126e05ac28482f50c5505ae00c8017002a327c1b58d0912b638cc1fb816b101e272c31c8bb5125d18ae00c8015002e24dc72a88db002636a4016900910421f344c388d718362f4449488ed0a12129c1b1862a808b006400a80170b1e159472a88db002636a4016900910421f344c388d718362f4449488ed18c227dc5d2850906c601143d88aff126e129c315cd4d08923f4461b85e919ba3b8c31581731efd2bfe2008d94808b242c72382f3126e10041ae403f8b1e395446d802d201220843e6898511c2006400a8017005a402472a8045007e12442ca864b0c8224bc4ad802f1901163e2a985511caa236c016900910421f344c28b9b0b1e203c1fb8e5511b6004c6d487cd131a2c844c28b9b1b76185c01690090032005c00a8d090a12153c224892f126e3a5457f458f9caa236c0098da9005a402441087cd130a2e6c4c68b210032005c00a892911da19543d78b0b0b1e43da640c59f190136ee01690091a66163c5254d2b98c227dc6954d358eae1abc6e3402d9caa236c00a89f7002e00646308d2b0fa6261c09e8e5718821f242068509005a20642a7878312f2185a695c35f1b75247e3c88b6084bb395469588da802709744ad8e5511b6004c80488250f9a26145cd825d12b6395446d80132012209400c8017002a372c87147c78a8639e212ec25d2012004e63089f7002509861788709123d09764018017003200544fb8e4b007e0bc42a1870904c209743e38d349c971c0c1788019002e005401f89f706e60982710ce750c963a4a6efc9171cbd36ee20683529b4714f450d4d17811e022c0468cdb09121bf42d086430b3e185c3e8895b173a3cba66dc0150032005c412882112b626043ea86170ee620944ad80170032005441089811942336c4ef8e57004215242848e27126e0bd43ea86171166259434f890b130e22744d5864b0fa620441fb903299b7006400b80151042279c4c046ab8aa21aac4854c9f8032005c00a8dcb1a112d360df81111b762d32636cab50bf62b7a5ccc301193d2e4606d857096fb013c259477589761dd438e4b6b8ab6120c2c580230dc52c9e3e98b270e4d219e09e875f157513e6520813d14b112c65e88ba10a923eb43f6856f053605fc2768cd51072018443788fd12d6219c070831d096213e44854867801202c443344b1974215bc2768bd709622c025b1cc9d16d504ee09d89209677151c5554b29a1ce04f45174afd9c422b7a571cab9157e1cec55d4a2f8a8e2bf2054c0a90251095e11e825693f327e403a48e5844601d22e7c1ff066116c61238abf1592179c55943e38ff2))) (q (q (ReplayFast.packedGroup 6 0x19e25f8c0f7075926062f58980960705445814af98b8617040b9844515f12f7e4d4880e969b040c73a4b4b880e10e250fcc5b0651225e76e8aca836710fc21b81b3112d05661de81590519274e31e8d3292d312ec7e2490785ea22f2475c35706aa334c50f48bb8d1621da44ac62513c521e657a843e8b570054086840b0b551e660df8fe88cdb08c475242ff80e601bc31782fe8ccf153c56045858f0e1ea228cce771215144e04980910f1d142e53a82f514e5033e067808a89bf104421d41f98316274c1dc81f90519043e55382f5152d0106087804087fb22ec55a42718a2609c445a89070106194426f43378122374209ac6fd1b25042e1af8bf50172042c542882119422a0a085c10b01720d7c051c301081a1f241aa8135174a20743c48b79048207440f6843d0932028c3cc861f0d2904d63e4840d18820c0417486e918c2241421b86890d0e063c3428d15169a2d1446d813484bb176432f410b8172042c53d835f03ae09745428821150621dc5ef87610eb9097605c810b14f60d7c60441c585d2103c21e410b904e2a0c1f587f91746284c4f540b986be09745fa825d06be02e453a8bf100b102e60e28a7904ba29ec539836506be28c4500838f0612100431d854f02163dc454185eb066e248449e89a90e1619e408180b906ae1f24542433797a223cc3f885c30782052c1dd410b86be29cc1b28a5d0802042c0e28a790a160cdc14481f307f90cde20081c504ba29cc1b28a5d06be0cdc819450b859e0a1c1fec353014a29fc0818a850ee6388219bca7904820d4c0528103021a2a1433380150a72125471087710ee614bc2688a7e8217006c0858336838b0974539836514ba0d7c09e805914ea10040e2801b0216318c19bc35304270b3c12041c584ba29ec09e8a8500b229d420086410b6a071419b8c4702c2084c2858a7f027a436c542421388020c2451889eb161e2d145418a7f14fa1a7c1094337838a097453d813d150a29cc02c8a7506ca1f2c1e08fc907b62a0c19b80990e720ff426684f3099229fc045873b14fa1acc17586dc87fb1ce42ac813d0bb617844b4866d0a3e14b41d885050e66122c0e5ca7f0e7629f205cc641131630cc1458d0d07fa23ac43c88950106072c28c8d8f136a02e219bc6411462280453b8f530bf61fc44ce8997066e26820e2c25d14f604f45428a7300b229d41b28641146228042f28585150607141e08fc90fe218544ce8997134229dc7a98337922e26d45cd872512822f5c777828b066e19e20e2c25d14e604f402c8a750b0a2a0c5428a7b1402071430a8f7b14ed071612e813d00b229d42008309188e05842f28a7b150a0d7c320807516960bbc53f8435038a19e449d8b9b1e5d163e24186e28547140c01182a28a17224c141903289431f246af8db9054f2f0440c425d94e60d941af8c6b14ba075c6308c9f04ba168c7b482ef087e10f4011840b002a14ec217869684bb29740eb8c9f10ee2a0c2f28c6114ee163c00a853b04ba040c250807300de0bbc31a843f087a04f41e0802307ee2a141538e9e894321dc5418d4914f2128421c83c1032e3eb41fa899d136a39d47778a850c72142a250c3f7081a1284542487799022caa12eca5d03ae327c2f28a731506097421c843f07ee103420082ef150a29d46a48cdd14f2265c5cd89ca84bb2a0c52e81d718c2163c00a853b193e17941e0802304ba0fdc2068423150a1ea4153c7711ae109760cb83c1150629740eb8a731462280421e82a71a920fd453c8ff30a923eb43e48997150a2e6c43b864b04ba272a2c7ca5d193e075c5398a3114020664205810d0b1e10e421e8a830782065c15383f51a923fcc53c87c910ee2a1264fc5ad193d334e00d8240993f075c5bd48778c96153c2f88fad133a265c48b89b517361c945eb8eef051621da635ca7306ca29740eb835f18122a144108a8318c2163c00a853b19022cac635869499030fb46f94c6b8a7614b46618b2b0fc12cce85188008b1f075c205858f0c4a2cca630c2e9204530260eb840d087a0ba432fc7c91abe3de432f4bf594f620945428bf19abe10343e485d919b21e2423d85aa97bf075c1c083eb17ba10fc50982ef13d62cac3ae47e183ae16b434c475d87d620023abc7fb1b061fe232fc65f00290c1e71e8641027a2a5a182c305060e022a010c0f306de0cfa007c0210eae1d745bb800f032e1f82076c0ed01152e9632f8ba4979b030c19f4bc18a5a19a25dac8e506792ece59784ff1a692e96330801486230c4404540e5824e04a405680e4858f1e8c3d2853b08b20b1c39947878f0a1e1c00a4b719dd625a2237c82f08de20c2515c40b002927e639885270e6927de1b98bf4934f13fc2c449a388263e9a251cc171742128a4c0c8230c7a350a151c3b90546062c03a40ef81de022a0ecc16503b10b4614482d092cb1dfc1fc880c926f17ac7ac8dd8925f1a9c74d49298822103c00a48ed8aba156c04587bd11cf122463548db855a089a063c7c1018d1f1e3f68ade8edb3eac2f88cf08ac31eec19e455f95ba388455e408d8ac2157c045c08b0119023e1bf8e331fca27e2046c08f011a0052395cfc9080a10ea389c1d70b5a051a36bcab10be22af236ac5430d29185e08f8faf15d9163e4f184388a372b6c6a28adc8a1326145cd898711e61b52253c5ad009a1f1a250c9cb16e2) (ReplayFast.packedGroup 6 0x39dc6538c010a7204dc1f08cf91599322e617823f0a8e364a617cf691c15308639c8bbb85e2150c6704b9d8bee37ea5a6c53b07492c468608739169a2c445d24b4d8e72075c31c8b4d047e168c3f587e315fa2e740958d650ee2150c34c8e9f1ed12e7639c81d705e2081c21783a4969b430431c81d70fd61ce43f18b4d15c6150c2d68e9315fa11444cb89851f5a2d541e0835f177604aa228c5490be21fac29c87e3173623bc405880f051618242e08771034a14541308137025611425a6c6390f961fac39c87e3027a0bac32e865915fa005417487cd0f4a34a44c24b1f9ed233923f5c7e31caa39bc4108afd04ba1faa588c5431a2928ae00a8a278a763aa2387cdb1174a205a228c0510bee211c0ba85c50b86114428a870f0982287478045398e8a1d045664509904237e222ec821075b1f445ce89ce87071e94708878e8153037405442c98e1e1702123c2ef1ed107161d68ac2826f04dc566874713c904de3a1873b1bc904ae1c181371caa39bc0e2830106be14246dc8e7708ba04f42068c4115c60d542a7853907ce344c0958c611a561e242f687eb17e2091c164823e8fd705e441383ad8e762b12095cc4102560eb229cc439086e04ac1778ea488bb04dc72a8e6f1cee0714189838315fa20843e68987131a26145d0895d16422e6c4708539047e33c422e854719a60d3c51387eb1e0620fc1f084ed159a29244bf8fbd1d063f0a513c82117a21fc451389b78bca327a29cc1371caa39bc57e88210f9a2614470835f07060714284830117e23a441e083e70a72344c2ac8359169a2b8a284c3010f721f2457e85091d220f0429cc8210f9a261c5e887f10bca18c2284c8211cee08fc2a387cd0592261c2f287eb17a2327c51343e18e761d1c5268d82869f195458842c99ae21f320e2c1370706072c0e28c9a847f2abc39d8aac826f0e0c5418137152a07161b18da71cdd04de1af83831b4e39bc56b8739038a2bf41a78137021a3084630909703ae35ca09bc3a51b4e0c041a9822f1a06254c5908ba1131a04dc04881cf048210e40f68fe506822fc429f80d115661f3468f8c8b20c504de1d2835306022de4610823f059226dc09b87a90a7e3f921d2c40914550dc61809068869f07141c1834f15fa369c7378ad7163e14221a7c539038a2bf41c18da71cde1ce40818ead07c23a7c3d1834f212e0bac5098ae3036e2bc4552854f0c9639bc5688ad70e7e1cf476589ed14aa289473a8d7502d62484564849112160dc41e083a4963f14b48608ac920c630bc79745098a722bf41af8da706023b2c56b87390f461ea484b82eb15c6192c2a78b1f045e0d4c1fb84231aa2204474889ab1566245c2848c35191717943f04b1f86be340c6c4895320c62e840eb87e10b5a322c2f28143163e2aca1f0c53915fa0d7c6d38e6f06021ce475687a30f520f8484b82eb045e2b8c1aa864b07ee108c4088e91135633a45594ead8ee214b48608d73a0c641146b943e18a722b5c39c87a305d62b8c68183e112b107161af838306021ce409e87c9081a31045718db906aa040c0e280950f1209042f683491592034407b870b156624845d082e6838b2de4610881d038a3454344847a9d4b344c1a2438387063a840e583671bab39547374c9b9baa2a3a1c1ca8314de0d9c737836107062a521b8c35f0872075c64d81cb06e23a86535873b14d1326e5418a6f06e30d9c73783711a26326a74dcfe5087210dc0ea871785de01d22f6cba510390e9617e82fb11e6235c3d98e71105e172438b84bb023e0e92284cac91cde1ecc5688ad70e7e1cf44f68a55144a418c57e87cd0a1235d44c389850bda1de43bd870f11e62e6c4188aed0b92069440741b79d3606dc00d4e9b819206dc00e4e7d8f6e39f274ac1d109bd3a4e7308e799a2a2e9272fcc670efa3e8a725c7cd17a61f7a71ec2050d9138ae1ba83329c43075c1034d078d82341a703cd1f0ade2f5c76d41bd837a04425cccb99126231cc6f9c6b10115378e48985709ba30814396886a9b8f075c1ba843c9b771c246d64d5790b2355a6d4c4771bc614ca6cac2f1081a31044f98c790362400a4f9c40d06e610da009c2f10a861c2413087ad0ea21d843b489eb13e6207c0ea852d03f610ec16c80129b27181406d8cba83571f444c38bd10c0606ac6404d83852a441a6bdc64715f3343433c40678c8e019a258cba109623eaa396c7af0f661cb2237ceff0d8e1b14102846e815302a42b849a3804e2be2173c56505cd250e013894282d71a940b547758f9611222aec6a50ee9156e0b18ea080430c04010430d8612268a0b6c55b061903c6185816c811703c4045415f82be022a0b1c1630115039e073808a81d703ac04540e981d2022a0b4c16901150336066808a861b1574045416d861a022a065c0cb011502ae055808a803b00740b6401b803605b2088c01b022135c623489869a87298c5328fad14dd34d610b870304b5188e07a862309121632641c3111905345e6368aca9a1317ec6644b719a922dc2678c9d503c22fca66dcc7301da0cfa504c54714121f42669c5470e4932062a38d7b0fa10c4618783108d23075c2d68690932b17244ca84c085531ebc3f685670d8906462818439086e0644154807498d7317c28187f898c71edc3df835903ee0b5262dc0f30ba109de4c2827717360a2a5fac17b0306)) (q (ReplayFast.packedGroup 6 0x39544f48a210472235c81a8c3704da053c581441f9caa04f42dc87c5104e0bd420f896715a9107e5e883c71caa04f42dc87c50bd61fcc39c84d1104e2b3c357841f0f06432439784598a4a11643714a038dfe3cf23e2cabd104e2ada2dcc4d1027a39545e883c70fc60bd451987f10e7217942d88a031c7216e43e28baf12f215147964baf827a0c4c1b183650172299437f82f1081a3c5c70885d70f16395a3e2c8670b7304f45e883c70fe228cc39c88d705ea1f242a78979175e388a273c8d71d3a1c5466e44d78b7638d40ee8cb689a304f435d8bd11caa134455e8ab7104e28cc09b87830e72235c27383f7206a099439887b70f89134635d88f311ae2f441e382f50b7217ac3f98739026e1e0c5ed84b50c763ce220fc2f5078e235c3c18bdb027a39541fb841f206a134426382650f8a1edc26b4bdb8e661cbc13287b71a720e822dccc1717b616e41068b4e8b732f441e38bdb0fe617d42fb89dd142a04f411c895d05ea214c3af8e230d3e242c2dc8e3504de1c825edc6bb17b5337673883a697b71d7c09b4baf8f061f124b3c54f12f122c614c90051b4d1f1640b881907ee070481a866904ca149439946fb84ca07cc6c283a08b4b01fc0ab43ef8bf6208c66e438b8e761d143a3823911ae306c1e382f51c8e21ac35086bf1ce209cc7878e5c8473259c51e823914a2306c1f78b57071628c41058dfa871716941c543ef8df629641f78a4510462ebc52b46fb8f8a1bec5ed8a2d06c228c211ccc1b078e0bd411c80d1065622c4410882714b237cc52248b198360f1c17a823901a20cac1b28a2d00aa014403c807b00a601dc6808de5065e08140ff835f168628c43e58967147a27d44de88d717a228cc3f88cf50e7204dc35f85e512160bc47418a410b7638d445882729d070a0c17580eb0476096a11cc23914820154028807900f6014c03b8d011bca0bd4734c69d1c63153c485423992ce28f45e883c70b6a156427c88210fe217942c382391c62167c5224e3190421f444c789410c8239a2680c7cb12ce28f460d8bd1078e0bd41c78e31148213e42ac882114661fc439c85e505d63404774423986ca08e45164d0181a20cbc0ff806b0dca1abc6804e79904e2e4a718c54f12ce28f460d8bd1078e0bd47188a331042209c52c8a451be62d5c19581ff1c9b03446c94e3185ea242c34d873912ce35e451e4df386c60d945188a2d05e210346e3496797a20f1c17a8df30fe6337472a8a51104213e42a48deb0a92242c4fa8055137a014c5d0892f12f21aa45eb874b1066259a6fdce8d149137ce6f98df99caa29426f9c54705ea0f1c2f884f910422f4451987390f96290460d8ba1121637cc06b832f03fe1afc52482eb1d921b926f9c2f512162f4427c8821146601e403b805111ae37cc44488b102ae07a465b4df385ea242c4fa89bd0d4e1aa44194da78d7e3d926c9c4890b3e16242c687bd0bca2fd4371488f86c20f1c26e871b04860c4c7188f1f111e364c3e9807d00720d844c78c13039a049a6c9c7cb0fc619c44138d1b172604f45084d73888e3c226b8c4ed09d61fca695c5f7108d34a61808f1a8afb3954542836315b911e62c0857d08f1344618e825899e30c048334ce997a21f7a670c6a319530bec44d4c9b9072214c4458833088a3932645c0eb0b1131de00f86b709ad30c629e8c21890e12ca600c0f708f12fd639c87f29773074439544d78e621cd429384d6882b0edc209c415082600525b5c107020a2bba588c8f708ed04ee09d8e5295c7022c19f4a1b91d60d5c04a847a923711c43644883879a3be461844799106088c23c8589067e120c18248838682220c1a248f581c6001c65448838f7e2dac18247fd8d6637ca3f5cbb906610afe31d82be8ed701cc3b588828dc32e9463b801482b31b8437286b30d622d143b283d902be05623cdc5f710a519363c58ba4819b033468843b385b20eca29cc8170f362e92258c1d10029115e53280dd155109ee3c8827a88a326a479743e18a9e1934083859684bf17c42584145809a097c2a185ad11ea12cc22b80e920960512161c52b0f1d08fe37a82c30ddd04de3f181371ba9072e3c481e4838b03ac0a241378fd61f340e587e315fa04dc0e287eb1cee300429c8987131a26144c78c0b17a22c845cd8941194e334411f8acd14921d0c6998d031f86292c32382c10ffa3c64474423f826e07143f181cb15fa1fac6688bd1180214e439d8747149a08fc6868d830c0205ec3f8423f9636334411f86471b06216c300890d123508fe6c78f370cf9072e09b81c50fd639dc60085390fc604f457187cd033b18ec2f58987130a263c5e888e112821fc414d88f30a9e165c5fa86791832242c2e1819d016e33541cc9014826f1ce409b85431cf21ce42a187eb0fc62eec09587cf130a2e6c588804f026e18e43e58afd10161dc43d487a31d3e0ba41758ae308a208fc7b4859f0d3240740ea801500ea14a450d413784ba1f2c3f58e770e721f8c57e8c21039604ac3e78987131a26145e88b211736329c72f854307c20bbc74f87ad0ee20bac6b2880d0de22b8c64d8233026e01442fb8f0b11d10f8661085430fd61f8c09587cf131a2c8473b8afd130a2e6c72f898703962c4475087cb0e7230bc11f8c8b026e326c6b2845107c1326e3e58739035a194440683e195c61dc417587a2826f) (ReplayFast.packedGroup 6 0xd945a88df516aa28345548e810899046629d80e303fe2f441e38119104228cc3f887390bca38443d182ef0f0a14b409b881f1ad61b9208cc53b1caa306c5e883c705ea0e3c5368119156232c454082f10f5a1ce43f980470dad046672a80e305ea14ec0ff81191502082c56781e90cb214b455e87a30a9e13420f4c53b0db2384437282ef09163da440f8074823314ec1788e130f561e14818845915a9038e0988e5518360f1c3f182f506260e3c6c0832f06be038c831811903d20e2c53680dd06c22ac454082f10dfe0b1c7088e130a761b663b28b451ed2207a1c5c1e90262395417a83c71836360419780d101c6046456e8a210fc6418c013835f11e62f445d081d70b72318408680150a0e0e2c558854712161b641758abd0dae116432585c10fe61a9c35484e312e2130236ccbd10d5b14ec86087e10a5a17945fa87a2871714ec2d18e610a52122437e84a883d30bd472a8131078e306c6c0832f01a2038c08c8acf14421f8c831802706be2f4460b81e915020d8453681d718c216e408680150a761f842f287270fe62b5439c87871d3e35247b4838a8b7316b40a1438b957a2ac4517838a842f075c019833283d304c472a82f5078e306c6c0832f01c604643f190630ce2009c1af823911ae2f4460b8313071e0bc40f48a6d01ba036410b82c70a7638443d587390b721e1434e87f30d960fdc56a890b1ae240d461b82690ccf16ec46e42c785e20e942dc8bba842f0bac7348abc83d3395409880e305e20f1c60d8d810fc6418c1af81af9c42075c19983a50e1200ca08cc7e320c60d7c189836306ca208405c8a7105e238840eb8333074a00cc17586ff0cce38fc56940338a7638443d58e13004600ca071c2f503d208e45e883c70fe228cc2778c1b065e009c08c86bb0302038c4bc8dce824b2f445198e5511ae0bd448584490e2a40d2071cc1b05ea0f1c1978bd10fe206045198d810262395446b8293024a0e9c0d280af01c617c46f68157111223440d7883715b906be60d82f5078e0cbc5e887f10302235c5198293074e02bc09281a501c617c40ab8c051bda17ec2b28743051e07a408c8d8106be04c411c87e306260d8c05c86ff042e299c5358d430db206bc3c68b710029085e1fb8e210bf62b2c50a88cd023d038e60d82f5078e0cbc46b8bd114660a4c1d380af029604940d283f70e8607a408c87f103021ce40688d8106be1f8c18986fb06c60d9448580b901c61a6c434888502ae16d45c9821714c638842d842178dfe0e3c35686df0dba085c24180f1019e412c0208a6714d61e1c16346fb9caa1bec558483788920da237dcbd114661ce408c8e550e862b543578d788abf010400a41e98232306c17a83c7065e2f443f8818114661ce46c08e550472235c2b480b303d21d0c1498125074e06942dd8157111221b4071836515aa2ac455e86af09b30bac62941e9816615a42a281810bca13bc0688027107221bc07183651dd22ac208ccc1b05ea0f1c1978bd10fe2060451984ef004e36040988e550472235c09b870d03d215a405984d901c60d9408c8a2115ba2b3c59a8857116a145c1d18cb704e63a040f1877d0df616d42af46fb8efa1ebc46e8cd1092626ac4aa86f88a2f20e44458ab10a8a17940a585bb11ba055c55e8671033217746e0866889b32f441e387f1146613bc098823911ae0bd4434886f110a20e459a8293024a2b4c1d383fb0b76055a0f4cc1b05ea0f1c1978bd10fe2060451984ef004e360472a8239121607a41b280d314422b3c7a1851683d30bd44858bd1146604dc3868c1b078e0cbc3f8818109de009c098823911ae136450c8ad31b9e0a4c09283a7015e1aa43538835106e222c43788b503d23eb407144d997a20f1c3f88181146613bc013823911ae0bd459a886b1072215c445886f116a23d413985f109b11ab63de87b90f8205b410b86fb2075169633888dc80d71abc03544d997a21f7c1e387f11466235c17a856901ae242c0ab81a50b4907a61fc83fb03d213622d2d035186e16940f444d797a20f1c3f885f7146613bc11c88d705ea135c35646e99ece40d2356c8b1121517a611c8bd1078e28cc3f885f70bd2198a01bcbd1146615943a183c719ea1fc42f284ef0ce208e460d82f516fe2d5c195887511ba03443318e9d0b0e22842d185e9000a00dc4fe888f041d17a6277823911ae0f1c17a84e709ae242a273c6ad0e86139a2dcc43720560b8a258c6e90f1212c401944d188b22b54485874f0d3a2b3a098c25d026111664b38abc883f28844f48aee85b71edc40d4131827a395446b8c1b078e0bd4268841f158e2b0c16d8131175e2b14357878317b61cc413283a107ee11648644131883e04c453d8c1b1caa2b1c1b18b570bd2134456189dd142a04f42dc87c50472235c5e883c705ea1ce43a78b450fe6388c0b785f510a6135c4bc4131881a1f8c72a82f109a2107c5618c1b158e0b6c1e382f5062604c419589570ec60dcc171495b891223b42c5495785e21bfc78b8e1114061e2c4ad8aab0bae2c8a098c2f10dfe0d7c1b28263087a299c09881d31a9e275a16dc3c70fc60c4c1c781ff1b020d8c1b280b914ce0bc410f840d13e60b6c103441f9caa04f42dc87c509a22f441e38313104e17ac56787f30e72107c5d78ad50d5e1e0c398895713352ebe72a813d0b721f1417a89669607)))) (q (q (ReplayFast.packedGroup 6 0x3b02003c0e30052306c0988e55006e2b740028a851d8608e466a83130fc6346c33883c705ea15f419582011452237475a80d712161a9c78e40058232024c12181311caa00dc56e80e3005208e446b8bd1078e1f8c17a8acb20c639e451987f1053213bc41c88b11116242c03e8005000e077475d4119826200dc1788e5515ba04641af8365035e29c208cc131006e038c0ff8c1b17a2305c1e382f5065603441788bbb0e121ce433f87f314e2179406e8ab51b26167c08c8ad2824b11ac7d041199f4211ac2c641018b3e2dea049c131006e395446b8c1b078e1f8c17a809320c60bc4080832b0e3605cc53887070745040609880371caa024c17887e320c62b7446b835f06ca29c471083f7074a30dc10b814f05d62b02049c131006e395456e88d718362f441e382f50fe23c640bb887515960e8c1b283f71c4229c203ecbd1078e1fc407188d7206a30dc0ee85bb000900de0988e550fc6024c001803720c601f472a81d71502081c080834d0e25040672a8a81017b0e240fe407d81260dd472a80e30006082c56786fd078e2f440498e55006e1f8c098906306260e3c0eb87e30b5a1ab45bd83a51b8e22a421c40379caa000c510809301c600a411c88d717a20f1c51987f1053213bc01b807d206a077405e82430416373c38a80e300522f4451983c70fe213bc14c823919aa04c472a87e305ea0c4c2f4890b1a363ad42d240bd97a228cc1e387f109de038c14c80290472214c72a8a2105ea22c426b8005121501f6071802917a228cc1e387f109de0a6411c8093000600dc41c88d310de39540898c1b05ea112445883690656242c2b480f8806f395446b8c1b078e1f8c17a8313071e05bc300817710ea2b1c1d1835f03ae0fdc34940038126038c0ff8e5511ae306c5e883c705ea0c4c41087f1000618042fb817710ea04941d180b907ee0bc46e38ab705d619fa001cbd1104228cc1e387f109de038c14c80290472235c17a883910a6215c44588a1116a00dc52b82431162242c0018119000a001c0ee83a1074e0fec0ab400581c62f445198299078e1fc427782390052215c45a8853114220e444588d705ea083c67a8273017a055c03f81a50dd1000e001807d000a28541078e7919ea199201bc0e300522f444108a33078e1fc42778299047220e44458cd50126235c17a83130ce2075c09288b1006e242c05c820707ee40d461b81dd017a16ec46e815700fa3ad2049ce5517a20f1c3f18093209207a452b824302020a0c5c98a1502310a0e5e883c71caa1f8c82487f10b62159452b8243146613bc0718299005208e446b8c1b05ea299455b83651bea1374667883910a60a444c2888b114233d41c54101812639543f1904903d22f441e387f114661ce407181ff174216d417582830d761b9423581011e7a39543f1904914ae090c5e88a33078e1fc427780e3053200a411c88d718360bd45558a63058e37f41b284dd199e198c41c89851142222c1c5cb9b041e37dc27042838b6a07a45e883c71caa1f8c04990490fe228cc0718ba1026e1c3414190370d860b1c080c5fb0202299a163cc1b078e298c1b284dd05210a0e2b28bd11caa1f8c049904914661ce41e387f10bca04dc141870d03d2295c17585b505e213bc0718299005207fc11c82f506e6096c11d80ab052227f45338a691bfa081435f885310661544485429197a228cc1e387f109de038c14c80290472235c60d82f506ca37d441c885711ba373c44588b5199e0814139898502ae2e6c6fb41e997a239543f18093209228cc1e387f109de179407182990e7200a40ff81310472235c17a8e39158e0bac1f78dfd1562215c45a81e9150222c4178890b06e6096c11d8f3d159e39bc1028cf5050609cc055851683d30c4c1218d1a8127038c72a83c705ea07a40498a6d17a207fc1058acf183632c455883611c9a0caa035c74f00d5024e72a81e901261f8c189838f15020dcc16341e9812619c460d8bd1078e1f8c1c788210fe204940f48875006d07a6189835f058e02e201bc2f50472038c0148bd1078e1fc451984ef1162242c2a2829910ae22d433888d718360cac2b488dd023216ec0028a0d006e09ca092c0e317a220845198299078e1fc427780290472235c60d82f516861dd41b18c37065621d46e781250ad2199a08cc0e317a228cc14c83c70fe213bc014823909ae1e6a049c6711caa2f441e38507023207a404987f305220bac55e42919caa288407180290472235c1e382f50bee17d41c583a3196e0a44740438b8bea17dc72a8a2101c608e417a85bb02a60e2c54086ff159e0834415438b944200a44978f1c812714ec08c867103d2113472a8a210a0e024c3f282eb157a11640a7838b0e8a1bf4567445981c600a411c88f311ae0f1c17a83a3196e201c1fd83f903ba12bc2e1438b81c60a6439c8e55144200a411c838a889b395451085070126038c014823917a20f1c51987f10e7213bc14c82eb157a17dc1c5ce8116062b546e7878704161ea41788a8083d3141c07180291caa08e45e883c7104228cc3f884ef05320bac0f48565071627f453285e90bee373c429820b09ad0e2e0718bd1104228cc14c83c70fe213bc0148e550472306c17a83651bea2d5446e898d089a2c842248e811162329a0f4c0e317a220845198299078e1fc427780290472306c3f182f51a86) (q (ReplayFast.packedGroup 6 0xae4081870b09f22094320867c857301f45188373042e29643e48b74842f263c4128941013a0284148867c81cb01f4518804300fa28c4003809b013a28b410b8a4501ca292449880d10252304c4c78f7717462952072ca2d060201f4518836d05720c4c003807d013601e402a809d00a21f4c34e8987131a263c60b8b21182604a407280d110d221bc1a088a311f607fc36484750016124411b8c388573085c52282b9131e2504148809d014219f433b88250bce13e215cc217148a01f4518836d000e3ddc1c28a54842f01f4518836d042d05161b686ff1731001e0a28a4500fa28c41788007146a0d9451682b9104a29641d1cd5f0f92103440c85d717810ae60a28a45052202b604e80a101590a4631c8d5f0c822962003c007028a01f451883011b2a1034250400794b201f4518835f028a0ae41c28a550602291441287cb00f601e403b8055013a01440508053052217942f585fb148228f41758b991bca26fc4c3898f1a4e2504526867d0c72001a148c145052229121c2c2f10ba20fac644843f0816403215cc07d008628c2148cc27183105161af8145145a0d9451a8217852201f4518825d042e296452a882105721f341a1c2f1130e26145e88b9b101a0fdc63c8e9b086e07441e087870fde04dc163c6ff189d0ae603e8a3104ba296410b8a5510420bc414887cd130e26145e88b9b101a0fdc74d84370a820f0462b87a8852301f4518824f8ee2098210bc2f107fa0fac10e8cf3165607544f5875c8423103412b85ec828b08441af8145146a1f2c03e8a3100f601e403b805500a2014c1788e21066637cc1fb8401074a0f0452c8a39042e0bd437f82eb0f9a37945208987130a1a7446b8b9b1c8e0e8c2df880e84230d7c0a28a3503ae01f451882f11c420ccc6f983a514b214ec4108a5513c61d9c43b8b330d29083e1c2821502d9051603e8a310e1201f40a28a3080fb395452882b9013a028403e8a45104a1904056cc270cf901f672a8a5100fa0d9c516835f0572075c2d680ad1042295443b8b7a815b01dc03c805300f6014402a8e5514a202b44f287cd1caa294403e8367145a0ae44c28b9b013e34ca103c3d518d102b672a8a5100fa0d9c51682070faa29543e685ad03ae2dec2f2898717a20d7c05683f71a9610e2103ce5514a201f415c8821040e2952056ce5514a201f41b38a2d05721f344c28b9b101e027e31c90c080fb08445168e5514a20ae41488a551042083c0ff82c701a201f41b58cfe80fb0ae472a8a51052229545aa898511c2027c04d898d17d2093c05686ed042228b46f88a41058e1dcc5268243146a3c3406e807d14790c9e1848fc084230ae472a8a51052229544108b55130a2e6c108880f0c7219048608a448423027c04d8e5514a20ae41488a5516aa26345f4824f015a1bb4117898511c20fdc40483751ab60d4a056ce5514a20ae41488a551042359431c8509148a02b48608a2c815b014c02a8e5514a20ae41488a5516aa26345908d0f1042359404f809b17d2093c118898f1826083c4fa809d137a0b1c09380ad0b262c043778a4b113e258c34e874b04220c9c4cc4291874e28d41488ca114890a4615c8e5514a2209445583a7146a0fac04d8e5514a20c0478a81ff0572209404e833d06860dbc068829087fb0c041f59066874f090c04f809b06260e9c4c3898d130a263c5f488e11282093c78682b91caa294412183fd148a20946a68a391376290431e908887fb0ae47458e27148228e42a78df10dd6391a1d3ce550fa6294215cc3fd14aa395452882b906be0e9c1b18367146a28b462f83eb0fea1fe215cc3fd14aa29644f38a3d09f2113452285e71caa294404e80a10fa6263c4a082b90ced0ff672a8a5107fa209c522844d84ba2962051c36b1812028a1fece5514a21f3452c8e5514a2027c04d898d130a2fa447083fd146a11341b38a2d188211246af8103045e18e41258eef03fe2fc451e444d87fa28d44c68be914b2027c04d824f045e11263e4830112710ff64c68be914b23954528809f01360d8c0ee824f147208bc20b83090f920d743cc8e0c8153026c04e8a3d0a92179c05443ef88fa160a1d3c363060228d21c5c6f304490d361b187d2858f0d9c625809b013a0d9c09442918fa2305451642838f9a2f4c67a420f841e1f3a11cc36316a9083e5c58f14840f0d9c1b18a2d146a316c1f58b0684032b7c84b8eec83fb162c235896c83d31abc34041dd800a0d8c5db41af8a1a19e20abc1d10d1a161208cc3810665038e0028cc481270a041de407d8d5e1d3c26c406b8b3e1ee4607403780ea3da460640078ab2118c2ed8305099a023a002c3c70fc60bd41898bd11836395409880e303fe00dc56e8005150a15f468d8b4306562b4c06880071c3601f2003cc1b078e0bd40988037000a15f419580d11caa2b745428b4315a6038c1008ec306261f8c68d8a29005207fc11c8bd11742001c03588531c6a242c04987f30be201f2049c4e71b9d01ae2da857d065603446b885f51b262ad41fe856e800f306c1e382f5026200dc002857d0656034472a8add150a2d0c56983130fc6346c07181ff17a22b04003806b0fe6180c03ecd93156901ae3a0806b15b1001e09880371836395456e8005150a2d0c5698ac105d60f1c17a80e304023b0c514802903fe08e45e88cd5000e1fcc39c86df0d36) (ReplayFast.packedGroup 6 0x1b6613682690db120ce0f681bc8617018447e41bd861606f239bc9c10e6d201e40384c090631ac48258c62905f11947694815842a2052415c08b0b0d202607b8c01198205b2107c7c1041d06ce4f5880117620bbc0d94807920212823fac8e509311f2e35787dd0dc51e9e37e8f3c8f371adc39a40e98d621acc07447998a3e1e9a3c6c18309c51e0e09b87ec85572b6c67a8ace843b1f5c641855a81e303c41558219043a0dbc074904b0ba60b523bac7430e820e8a3b7cac7207e18ec09e8abc8ec72d6c36c474b880e015238ac7bb0f723d7407b89a71f0d1c4e4e087308e1f12dc24f470789b2222a314c6291762278c63d4705895e0e8a37dc46507451bb63dc8f69005e01d220fcfc9086d001e003841e8dd7001c6e7400f801e001c64d425f801e001c12f46e9801e001c5b546e1800e003c70346d9800e003c4b4446f800e003c23746d7801e001c47446d1800e003c6c146bf801e001c4d14271801e001c13843d3801e0f4a251c00f000e128a30bc007001e185a35cc007001e3c72356c00f000e250a315c007001e18aa34dc00f000e3b42349c007001e25da00cc0070031195e00780070cad198e003866286ef001c1bb4691801e321a340c00f13f519de0038ea681ff003c07f466b800e003c50341b9800e06e21dac007001e0ed2333c0071ef91996007892687ff001c00783fe8beb003c0038e708bd3003c0038f9a8b7f001c33545bb800e3ef22d2c00f1ef5167600780071c51164e00780071cd916260078e348ad3001c0078e7e8ac7003c003856280d3001c007806889e3001c2784537801e001c59c4517800e2cb2286c00f1d8d13e60078eb4823f003c003811e89df003c0038a5a89cf001c0078e8089c7001c46e44e1801e001c4d844dd801e293a0f3c00f000e079a236c00f08d90036007800c89b3003c41a44d7801e20ba268c007001e3a6225bc00f106512be0078b008943003c0038aec893f003c003885e88cb001c007885a88c7003c003883a8107003c003808288b3001c41c444d800e215a030c00700c11076003885287c7001c41843a3800e33521d0c00f16d10e160038a5285d7001c00786d085cb003c0038cae856b0d3c6ac8842852314b433742778b5a271a0dec359037a0d52110c7090951085e182821682eb04f41c083d506062f24203817510ba073c00e801b042f03a419f417587aa2d2a0b8cce7156500fe4128276807b0c1466d403b8442437c37f82211fca1d8c24386e48073001c41185eb1bb21fc42e085c30536138c0ba8dce801f003c72a8a20801f085c508854f001e00e4506849f1a0a2484352869d1742287450c803b007e289201dc5f1083a1f6201cc2910072285441382b480730a4410b8a110a9e00ec01c803d02e228a432588210b3a289449286211cce2c846088a1c856b279c5124171842e28442a7809b056a28044fe836702e10ad60eb85a32182150c0808ba51d263da420786b88523085c508854f007200f47c74217807200f409e8a29042e28841488a150c8220946e242918522277c5124291842e288409e8a29007200f441082911fda2832148c13d1452085c5108821007600f479482e51431085e5c3800f801e1c14510400f801e28143e582eb1422153c01d8039007a25440b8869d06c6286437f8a00801f1f2c1758a110a9e00ec01c803d056a254445f86a50d3a263c50e8a190f9a003c5128821104e28a450a86ff0145064e35986b1191505c63e984650569056e1838a8c81cb0a24140816302b6132c03a40478ea239545ac8a930ff2278c3a88e550a7e0394567804715021c2470240e58d5e34ba023ce5513c614fc072804715b903961f689e307b61d443c18d15165e3fd2023c69d02e2278c1ed84db07821c340038e551546082c17a8ab113d21f8c2a38ed7008e226c72388d901ca2514460892112a6192c3638f0f19620cbc842897d1d4e035c1498eef074206a41bb40e59caa2af2056c6031c89001e0038df8815314ec709868e814314ec00a409d8c3e2fea04dc7090a8636b45d2826117760bc43c4801503a23a54011869480fb1c3c6d887890dc101ee4768f2080f300145db40139776004c03bc76713c501561ed87bb1b4a0a8c3fc405382be01d2028c7bb07b60f8c15187fa800f039451a800700fa28c40288a45052202b4413882514aa296427c82f113ce0e8c0548a2c80a301440728a35000e01f4518809b013a014c51687d3131e304c09480d101ba28f447684890b3e1622029c05100fa28c40eb83730b5a1c0c389804d1c1221ec0868c3100ea064c0ca8ccd002a14dc71b86908007000c25b405181ca28d4003807b00f201dc02a805100a63794050830914721f4c4c38985000a295410b8a450faa279434f87910a9e151c520876f1479085e050800700a6015403b807900f601446f287d3130e0bcc10b8e6909f1028600387d3070a29640508a45130e11340728a35080228e40028a5500fa28c41b982f108b21d9c4f589e31c2d116603e8bbb146111364c78c13130e01f4518837301ca28d422c844d14a911660728a35000e01f4518809b013a3884516812901ba279c51e444d800e01f45188821000628e41788437087a0f047e481d1133215041d3c7390b0a04da1c2c0a1148a01f451882570cbd0ae60028bf68143001c3e9809d014226144c788e11282))) (q (q (ReplayFast.packedGroup 6 0x7bc3fe81350fe907be23e816d03fe03ec72a8abd02260b9c55c8227164e0a9455d86b50362125458641b186d60c041d2843503b206c4048886906a503ee1b583011c660d6c7488d29067a013c0f790770fea01d404588db054a167c23e89250f520cec07d8e9a83df167c30f836b060238cc1738e55157a213c0f681ef0436112455c8ac110422d544c38d27157606f430f80730f721bb42c184f30f350d6e1ad804f1fca0f9c7b4859f109e007c29e8da31c4a1a3a1adc3e71ed23f9407b85a3090a1632173c14705ce1af41ad8aa906be395455e825d15821294532836714f20c0449282f1028a023c55c87cd130e0d0c69387a90ea62aea416c301011e187c49284a517f61a3c0e8882d084a213c11d811106a5213e0b68be1105520b6180808f05e210dc19e83a5042a10bc0b6802e894b075c2d1809d09491af61738e55157a1736410857784ba2b021adc1471caa2af42bb8ab906b60d9c01d8a7886b72994173835f10ae261c5d081d70aca327c1ad85e519de16e22bbc2e71caa2af42bb836704ba2b0453c82e7028e0d7c72a8abd0f9a09841a1c771068515de3f1856505ce051c53285770146216a2bbca650086051a173c1471caa2af455b87c512ee29e41b38a6505ce138455487cd0aee05d45608e3b007d15de1738ab9028e25dc72a8abd14f20d9c2708aa906be1f8c2d88ab70f8a1f344c38c17174217342bb884f0d7a11c45e887450e8e26144ec8a9b1e320e8c07f8a2f19c117361e085cc89c3395455e8ab9060229943e28ab713b22e3c07b905917e22bcc54d8fe503da136c2248ac11c761f344c38985131e302c5e88b9b1282363c4ed8df705161382173ce55157a25dc53c836714ca1f1455b814706be0b9c1e08fe50b9a2aa442b80f70916261c6608bd102da20b43f845cd8bf61732173c1471caa2af44bb8a7906020d9c53287c5156e0d7c3f1833f20b2034455482e717fe215a4bbc14712ee00ec55c4977956e39543e2897715522af43e6898717a23dcc4d38f6b10ce2b024d3c7450e8e2adc72a87c512ee2aa455e87cd130e2f444c78941130a2e6c4c68b211742305c3f185b1028e0d7c4ec87f1078215dc35e80431b2a2b0458d8e5f124e20bc86786d08aef15bc2bb80d1188a3afa4bbc14700860c040a28ab91b2a2b044bb8a9b07aa10041dc89a393122f8a4bbce550f8a2adc55e89d90f9a261c4c6898517a22c845cd81e19e32276c0e7cdf7038b1a7472f86d0828f395455e8a8b06c60d9453c8a6503c203d62d380f5028e169c38481c4828f073c0a3465f8d8e0c843f741e183c2395455e836514ca0d8c53c865f1caa2af4710840101c62a6a32fc1d71caa2af44108ceb0cbe2b024b8c2f10665078655487e30b6239543e28abd18b2395455e899d0fe20c8c0f08d1e92d3245c44e83191a3d05fe0bf86668617105c3e483090f122f0423d81bb0615258e218843306890c3e72a87d1157903862b9905501c104fe41087d1130a1c940d586fa81cf0e24073813e831b0c3c0c642758c7238ec7cf827491cf1acc473482b82da20aa4abc98f1282249c6c686d68fb71ff437142a1930e23cc5e885eb1bb20a840ce45bb8d3a30e411f883488db24fc4ce89ab1b1e19d43f687f108da13a42dd41938b4e064a153c7c9054e357a268c89d09a10c2e69087db06b90026558854912f100060048001061514be1b280dd196627fc19882f7095e0f341d1449b961e1e1c3d18e9f093601d4263852e840f075c1b7820692a3276c3e78d65130a1df45cd84e7101d1eee17487950bd914e63dd85389287150c2cf8d15174a30bc34b82ef03a228aa49cc6fd0912167c2a1807b0966087c027407b8dfa12242cf85431ed201ec5be41c5838a3c4c00a4931897217bc2e04927931e25044c28b9b1af524961b585410a760e9474d487783ae0dd443b48fb99862caa47ac20b1ed90eae17883aa870f1bfc17883871e2d23a66998a7e91cb087c79e48e38bfe1d0404348dd85161b5a46cca9101ba29aa469c4b71205232619688c11192226c5d686bd0ae913660a780e109b221ba468ca1317b10c2e1858476916318f45cd88ef101e0a2c66885c3034a1b5a057c0af02e60552455c0dd04bd22a65cd88ef11c522861e584e68ca31c7438f84bb097a12e4136826f04d2227c44d89130ca20f8c2f98b908ca3047c25086511aa1227e17e839b09ae204432884a0911f2cf444d871d0e3e0bec25e84b904d21c120b1c163077122264d488f31356245c2f9857102e6170a417cc1d105d21d649882d490d307b4120441b8122106c65c485f831206da2ebc0d701be1c120f4c75503d114d620885d685db0bc42eb40f581ea0bb21bcc7b105ee0be4364800d217d064e2448d790f7a064a176c3891979051e0868146838b01341bc853500ea147423e82ed0476412c0e24535890a14d4259435b90be0d6c55e85ad03ae2dec1ba887718122afc4108ac090bf28bc081835b157a1f344c288e1013e165a42dcabf1caa2af4560882110ae261c4c288e117362f4472a8abd1042075c5548c8d0b5a2dec51786390bca334c1a78ef5101e0a2c3f883910dad215e72a87cd1579214e3d4853b0a822ee400a484380e60bbc1408c772125208e411910090631acc418483b9336351a41cc3031e5520de04a80910cd10fce0ca83f3067d20d624f88a5046d) (ReplayFast.packedGroup 6 0x29e41b1854300ee1dc486085ad1d2618e4560823990423592114caa91caa2af45328a2f0669077672a8abd022e2a2c5dd834d14f1051e72a8abd022e2a2c5dd8a7906c61f4c2a187e1024e2afc5dd8a7900ee051c4a181011c160744148414794ca045c54584571caa2af4554898f18262614470898d1642261c60d811715160d8c03b877113b228bc6878ce700da180c30281050d7214ba093ce55157a045c5458bbb14f20d8c2a1812710021f841e083db14ca279c54d8aa905ea2d7c65841279caa2af408b8a8b177629e41b185430bca18845958aa907da0bbc3d686fd15721f4c08b8a8b0416395455e8363130e1cb419a8e2b14c9039617882c680ef045c545807701ca2afc0938147070e077455d874f0d5e04c44c380051536224c638872f1336014c1dc831115ca1b8a0eec0e5157e077409842118a861bf43d141dd83ba01dc0938147070e29e40728abf022e2a2c72a8abd130e26344c2800516422e6c54d81f7158220742f68d150d122dba0fbccf90d4a208472f8fc31a6606b436b41dd9caa2af40728abf00ee049c0a38b4503aa10ec3dd8ac110421e7c39c82e716aa36444c285e517363f2c34a41479572049c0728abf05ce01dc72a8abd022e2a2c33889d90a86098453c820b028e261c4c68c1717a2306c0028be921062a6c55d889303ba2b044108f99166a07dc108843b05ba0924114873906fa1b1c77087ed0f62341c3c64229845e224c6388309188e014c39787b70d6a03241ae421184c2150c03b81d503a22c3c00a87a91d3e10cc03a8241098e2f643db87bf06a907de1748b6f08fa1ea20eec81d1f5217b20a3c0e502622afa093c0e5157e045c54581270a823f2454d8005130e04c61738e550fa62af2093c3c101ca2afc1738e55157a045c54581270e7204c455c8b4507b20ae454d413181ca2afc1738e55157a04c453c899910422b0429c82108263039455f82e71caa2af408b8a8b04160df45fb41278782039455f82e700ee395455e8117151619c44ec87a30f520bc41748a790bda2b044108b55108e07744c38a9b17a2306c7e487ef09b61bf455c820b166a370c3f58e01028215b427140e581ca22cc55c40e580ee0284093813101ca1a243cf843a8263049c03b8e55157a045c54588fb10021ce43a889eb1576075434f843908760d7c17888f514f1049e72a8abd022e2a2c1e083db13c62a6c2a087670f520bc453c8363041608a2050c0a113c618942a087670d2a10c43d440a1814203944f5879f1bd103962a08db720d61e842e540a191f6200440f89ea80a70a1c14080e5002a131c656805280ef395455e8117151602840a3836306ca2afc53c8a65074a0bc429d87a900ee0eaa050c1171516395455e8127158204c455f8821014214ec20980791535028672a8abd024e2b040988abf1042028408b87a90e722d544c38bd10802204a098c127158202841fb8e55157a2d343d488fb0ea227ac55d881f0c721f4c5e18984824f02842038411081e2e9454d8015024e14ec51387ab11f609143fd41279caa2af408b8a8b157e04c45fb40a18596049c0fb8411014107de0938ac10596045c5458e55157a0bc429d87a10f3e29e400a8db7080a2afc54d882103b9049e21182cb07ee045c5458e55157a0bc453c81270c722e945608401153607dc55c8239157e20840028bde847323ec5b241f79caa2af408b8a8b041607dc55f88fb10021ce43a88f6f157507de4108bfd0471049e1788a790856109c72a8abd022e2a2c34b869511762afc0f28ac1104239ec4c3800508022a6a08bce55157a07dc2e6857703ee0b9c72a8abd124a2d544c3898517a22e6c08b82f106861ea427986bd17ba0fdc0ea8fc3161e2aea08bce55157a07dc1738b55131e304c4c288e1173626345908be9130e2f445d089250ce229e407d81ed1552299402786ed157228bc3948cd321221bf40938117071a11ac256864321f62aea08bc0d1022e34a47f68fe5091e30c42438276824f0dac3cd8465111a07340938129020603446318d29026a3f923cdc77f1b7e2032376c1f701f607b45328a791caa2af41738b55130a23844c68b21130e2f445d08c1704ce421455482e71caa2af44ec8a2f0e52424409f46bd85e20dfc21b434386fe0d0a279c3c11fca1fbc2a08d4089c31d141f1447d83aa2c3a1adc0c3188d07de6508abe83df395455e82e70fa2302c3f189d9156e16c423641ed9caa2af417380fb0fa2261c5e88a2f03da352c72a8abd05ce03ec55487d1130e2e840f6857101a234a20f6c0fb0fc6179464f85b081f70dac07d81ed14ca13842d3880883db395455e82e701f61f143e8898717a20dac18081ed067a33fc24c83c1090a1fbc3f887390bca07bc04587db0e7204dc26587fe83df1ce472a8abd156e1f1417387d1130e2f441b58bcb15363c6424c84db130a044c4ec81ef089206f45608e3b0f6e1b8c4a88ab883df076c39c82e71caa2af44ec822f03ee1b8c55c87471b7a1a741d1841d09221a4480d84b683db395455e82e701f61f143e8898717a2044c1b581ed1a520f047f287f1090a17942c587b9106605b20f6c1ff1caa2af417380fb0f8a2adc3e889851736261c5e8833903de41dc0f6821b09b6112455c8ac1164e2aec6e58ac11caa1f1455b82e7157a27644498a9b1e3238ec4a841ef86720dac1808e330116)) (q (ReplayFast.packedGroup 6 0x15de2d386228acf1c0c43d453d86fe32d229cc59f1b4514be3848f1285c301cc170417982f208b21cbc39705d9146e4c882ec8a332e5c1c3410b82160f4205cc0b907a113ce3af807c898f176c03b44b98bbe01da258c5e300ed126e0c984890b4e23b45058b4488fb01d407690a10dee089a1aac35506d60dcc02c44619caa4142004ce550011115e72a876e8557395415540079caa001a219ce55183d109e72a851a80c7395403144239caa418a20ace551701104672a8d1a881f395485943f19caa41221e8ce5515010ec672a8ac6870f39544f442d79caa16ca167ce5515a90a7672a8ab0848b3954536422d9caa2b3a10ec28b06ed06de015883f13a9069e2e085c7034e35b20c4ca950bd62a320c3c7451ffe24dc49e8e18816b39042a780b7016a22f447885c2827b124409e8d0e828f20dc7fa413d847e1e02093c53b0d1e207c24d40cd9caa04f403b854f0ede2b6c71c85c0812304f403b86391c8101f603e841706121f2409e81270122051c1ae8187059e0edc1df80cd031200720a3c127027a025420b814705a63362093c127161218fc0df8ba51781052673b87cf130e257438f8a7f159a21045484127824e1f24184841706ba04f412081f3048a0efc0dd863e814b14f4256407d814a0c2420b87c906ba01f46ee8a3b059e37fc146807300de0a7418484170f920d74120814908321ef4358821d002a1e243cc897a80fb0c2420b87c9014a0d7403e81f3059e0ec465c407d814a049c3e4807d0612105c1ae81b704820b5c41b897a836f1f241848417077e04f412281bb1035049e3e489f6814b105c184813d014a049c1db40a5814a105c18487c9027a06dc1698dae836f32e4146806f036d029631f8309027a105c11680a5037e0e1a1c6c92313390e1e1ba8110848b0edc12283be86fb0be416e41638622058a029c73100a61cba02fce5515b62b7c82d904500be16521bdc78b00290dbe2b7857101b61a6a1acc13d00ed0d3638f86d90e390c2e35a8f5e805f140c01742ff8a9e2e9c2cb422d83e6049c6ee418d8d6e08b40c642ed9caa2a8a173ce5515b90b7625e84b90e090b56180835908c20b5211bc3e31b31078e35b837a822f145c17c8116801708dc0f1800b19c500861b7830107e200845da40e98d661edc074904b06de21d2165cb1109410b1e3d786c10719038620e869b10da03820fccedf08e906be358858e82630be425b40fb85160d3c39286d680ef03ec2008131157e06bc07d807705fe0f6c3ab8da51c2a2bd45b781f883f70f6c203874b103620645e081fb0f2a378207dc0fb15162a6c17a82c715721a740d78a2f05ba2b04165886685bb01dc55b8e55157a209473942cb835e1c341638ab90d3a395455e80fb15162a6c17a8077156e28bc28c8e73130e20943e98ac106c60d942068a7914ca0bb415342c781f62a2c54d82f502622afc72a8abd035e27bc3b087f9145e278c59784ff09f61f2c55d86a51216261c37e87d31c0a0d8c53c41d98c5227ba0d7c2c7026303ec54580771caa1f140988a9b000a261c16e41319caa01dc3e28abd01f62a2c55b89d903b22b040988987131a26144c78bd116422e6c4a08dfd19a206bc55c8823166a1b441f186471a1a243c38041ef85821b5a0d7ce5500ee1f140d78aa903b204c44c28b9b158201dc37e84890c862aec71d8d3283db0a2c4ab41d980ee219c66c863f0e1a0c2a0d7c1ed1caa2af403b8ab701f62a2c3e282e71eee261c5d085fb17a206bc2b289d90fe20f3451781d883db395455e82e700ee2adc7bb898717a22e842fd87c50fda13b43ec41d99742242c2b886a90d4e175a0d7cd110fe105ee14d88df121a0f4402e817b035d03ee180836b069a2afc1be831300ee2adc4ec82dd130e26146058bd1173607b45608e3b05962c2c0f7846d05160fdc07d85ff00762ae43358a9b0dae0f54207819903b221920f6c1ed10cd0d360f6834d157507b672a8abd03da2ae41be87cd130e305c5e88387218e2afa1c3ce55157a07b455c837d0d3e0fac1fe81ff1d5634621bece5500ee1f1455f83eb18be3f54635862f032a17420f6c0771caa0e1c1be84111582112411787c9081a0c041b5807705ba2634590906f0ee200ec0f281ed1435104603b8ab71caa2af442b898517360c3a207c3d506060b9c3f180771caa2af41c08b8f067e2aa42d88cfa87df17fc3a08d9087db1d0c1e48998870f1f141becba3157d0d361f58e1486870dac1808354861f209479742dd85ce0c3a165c2e700ee2adc72a8e0f15790b1e4f38abe8523276c36842458312006a11cc1a9035a3bba114c70311c907760b683ef1055051e1848415024f217c1df41178aa6242a03bc0771caa2af408b8a8b0ce2276409387390f26077455f82e7028e179411484b1103e2b045878b4510421f3c55d8ab91cee266468c8987052a25d4759878d0636159c739422980ee18e4114864d158108a603b812703ba2afc17387711caa08e455e41dd8f261e543b389eb13c6189c0ea843b0d2a0b640e0852d0029051e03b81270f2a395455e814710422b043c58789174a005425880231d29051e17381270e7239546c88abc824f051c2f28127157e2eec2a18e55157a045c54581dd130e2f440028a9b048a08a44a18f6915820bbc1eb88210fda1eb437e8843026d09160938abf1caa2af408b8a8b1776) (ReplayFast.packedGroup 6 0x1ecc3d8846909f6248449e8df71b1a04263d98457043a165a010c2ed05ea16dc1ba82fb05fa0a7408983b1070e0fac2e883fd0042034410d82170882135c439845702120234264861b0cd504263d985e71a3e244c47088ef1dde170c0d1810888f30ebc14e806707620b3c39c847906b20b9c6f08e5b084617ec1ba8f2f09f71ecc3d889ab1352245c5e884690ae21fc418e85b688f31ce46f083b1075e0a742f3806708ae044c3d987b1070e396c03e82e70846097c490893d135202d477783bf851636341a78376875f019c058822d0e72064a142c6150c3201d4111828504fa0ebc0d7808a819718f423640678f661ec417980b1045a0b3c39c866f1cb6019c1b580cb0bca0b24316829d06b20b9c211846905ab26a422b8d3285930dac71984790fea13ec6bc8145828a013c1b586b10d9e3e4a065c36b1cb60bcc39c82c90f7a032c719816d1fa61fd2065c2d712561ce43de887d009e1ee416a80cb08fe1bf464c42c98e720bcc164836b0f620e1c01d804f056e0a7449583bf0fea3f940b783df1a5230d43ba82ed01da244c17d844101fd0efe16b86fd05d714fc61042b786d60ada164c36b076217ac2fd829d080e0ade71987f5091609262c587fd1af1019e3378e5b0f620bcc058822d07620b3c2db82f505da01f420082e70846092403385eb0bf60a74203829f00ee0efc2ee84b504ca18e423089ad1a65019e124866f0b6e0bd4176807d08460b9c72d82450f6602c411683b1059e0b240338cc9053a101c14f8c470bba0f0431c84611a890a7e20388b71dd1019e1d8838712262e8448b8b9b127a267403382eb08ae202a124c66f0b6e0bd4176807d08460b9c2008e5b048a1ecc058822d07620b3c1c385e5053e0a74684891312322e8448b8b9b17d224f44ce8d8d00ce1fc43ef82eb07820c5418d8775101a311c232898905820adc5f1824907a10a7e2f284230b6e0bd4176824505e60ec439c82c90802185430c8fc91dca01d41db829f04fa06bc0b442c985ce0be417b82f51cb61d0c3d983870c7a0b2416e85c111e624f44d480671b1a237440742c99cb61ecc5ce83cf132e109c47782c88cdf1ce46f0866f05d902c639c86bb1baa02c46f082ec8d2f10041db8327173e10dc6ee8e96882f186c03a40b18d7602c46ea8739082e0ec4173863d08cf1fe43fb861b13c5105e35d8dd5059e1a7c39f80b105ce105c39c873d0cde11845ac85b70a8e241c6a88bad117e0ec41c384671afa139a347c5490bce22746a8892d07f20fec3b185c08d1317f45c8468182061b6a337c2f516b216da20bc6bb082e3752335c4c7180601da28fcf2f059d106e65c88370bb9053e0a786fa81631aec6ea80b1082f279c14e40b1859e02c422b83b106b2179c2a4873f0e7a1a7c1c387390f92206440b8ff1106e005428f87a30e120f4433585f5082e0bb2058c3b106b2179c167873f0e7a1a7c22b83870ee21e2c3c48015033202c449089530cde37bc05a864907a212441c286f081630d642a782cf070e2e84479890b0bea347c2b7860905e60bb405886bf0296076c20d466f859e0d6422b89210a9e165c08189530f121dc434f86f1045e24a4008466b86b2115c4908def0922192434f83b10bce02d44a9838719b21dc45e086f103320e122fac8f30b8e12f42e0413b892211c409d45c791e6242c30482fb0be915de06a85b2873f315440a435792ba23cc3d987b10e420e7c2e342bf857e15dc5a28192857f24e403d87650f4d07ee3e685f115d507d612e8a8d0b6e2734401840d0f921d7c54882bf104e2a544f381fb1abe0a9c40c8b29150e18e40fa81990ee20d7c1b986a514e643b43e98d6105f60bf44c68517164233e215fc25d0b6e0afc3e883571abd0afe1ac825d0ebe2a4415f8a95151a16dc4e6815b05410afe4c78941130a23844c38ba104ba2a341ac89e71abe2a240fa85e71a3e0dd415f8a5e86af0d7c0fac837081a1f24335866908f606d41a98357087a07d417882408cd71f2401ac40d00690a86413854f130e0a843a08ffe8cbb0c4c1b28397000a29ba1f7c2f519250676413819c834f1ecc0d3403f8c8200fa0c2c4230309078e41383ee818b01bc062405383c6014a074c6b101d119660378e2c8b6b16d433746358b6a18d2317c5b50c5d006e2da801a803b16d400e462d8b6a18b22f0c5b5110d01de2f080768bbb177403b416982d201da267c4cf00ed185630a80768c33186403b461d8c3a01da2eac5d500ed05860b0807682cf059c03b44c9899201da30dc61b00ed193632e80768c27196403b46118c2601da307c61100ed183630780768ab3183403b44d389a601da262c4c500ed135626a8076899b133403b408d811a01da203c55900ed084e3e4840713ee0c241ae83bf03e6084a007c027001d061e2ff818682b3190c0ac446f8d9a11ba314c8230cd511f6182847c8c47152444445ab87922282153c40d054d0dfe1bf882c82e305c472d42af86ea16aa0d5c821035505ae2a7816a818b0abc06245ed8846426a0dbc1b7070d00de2cf803688331bfc20c44e589ca36a22f1c5491261177e1c087148baf009c2eb427784ee12a202bc0570dd1176e12e8d948b9b00a435c42538e06094a2d9c02b0d3516c601586808b1f1f3472d45798812362a074c30501d107ee71381fa88f315e423c437186d60dc20c8c0230321))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4432e87ed152903f603e8aa48193104c1dc40a186c21d742db407b82d21772032cca901fd0146039806f0c69008643486e28037008400d829d0e72245400d80fd0539006e13e802100361b5403287390042006c4008dd503ae088c1768051081a102421586fd070501460eb81d50aca01442db836b06020cf43fa821b1a523c140608e7d0269014616786a503ae09144008e5b078e2eec1e885470141006e0328021059e1ce42f2807b0c1e2cac313854905de065c0e181d103ae09140e5843706be0dcc1b583d10b6e037437e822d0416232417982f505da260c7b880510036007413c824101922bfa0e5c6a503ae091420082ed039632842db41cb8a9209ea0e1c02100f62cac177860f0a92179403282cf087633cc21f84010b6e0dd4176824501ba1a943c88de2832f1eb4708868d08210556306861100e901ee6ea827d00420b3c39c85430dfa08443d682e900f609743c7407ba18209143b887391776150c3528e5b0e821d0c2f283870a0e072c29582e704ee01ec235816f0c221f643ba83e30c96244c4428b9b11c223bc40883e1016a182408f8154814303741b083ee80cb09f4010873900ca14ec0cb81c30d2a3754212843113c6314405090d30a4e14120cbc739004201940cb807b0dfa22546ea407b8a7638443d182f105de14ac03a84ff04ed019616786a500f6151c032407b80420a741fe83eb094a0f9c03d8dd487fb0a7401083fd0c4203f21fec29d07fa1ce4010841720d603f220bc91520550ff613e80211f920f5c30f8b1f044503f601082bf1ba90196010825d00421ce403285b707d624947f280fd1ba9070e34a84311add03f637e8c4f01fa1e8a032c3c104fa008439c806505da3f241ed8dd501ca0f448608245044603741b085e509fe332c48e86fd108a173c372406586260f041d2827d00421ce41c782f50f22244c46083fd1baa019412281d706ea371c63082ef002a0fd4086885d038501960328cb10dfe0f421fec3c113c61504312869503ae2eec1228cb107a109f6010873904fa37541fe880116561a1434188fb05de14b4208c3a508750ff64f186250fed09f637e873900420a1413e8c0700290a1629d852d0f4509f633085130421088e0108739061210040ef8dd504460ff41428c47076e0584208807505de09e413e8853002a02342968527098d1046200830907fa0edc62380730a821044146842d1bba105a111c73903be3754010822307fb3f241fe842d8f6e04d21fec07d06120ff437f82f10af20e0a1fecfc907fa0ba437e8c4e87fb3f242a0807d085a1a540e8843107f910b67e48401061211a421688ea88d315043d4842f0f1d104617482d30f51088e010873903be375411184010612311c1db841105e20bbc174899b1bb63c9a20bc44f06b91046200843b086e07540e883730036266c20887b71e4d1046200843b03a207541fe8b5d012a0c245bc82d306ba0eec00e80c887fb005437e8e10844710041b583d5179610dc111821b05d20a3441c43af8c1a184438b8e110f5a104c2e542d58c9a074436a42938a76184c34a428582ce19341dc87c10bb906d62a18d6e82a7037c2d440b18dfe0bc40e88c4f0e55008616786a502a60b9c1ac8021016208b41d881b5053a15242f382850fc62e0c4f184570526425426d82cd10522c444d9428582a60b9c0da82cf0162008472d8359050a13cc17642c9826a361c7f542858e820ec414e85e70a921a941c384571dae4254166892d08ee2d6c14242b78bce15246cb41b5816208b40a982e703b21ce420682b70dfe0bc401d8f17140635e410e83bf1c221e2c10f87bd0f7e0b6c00a81bf036a06ec2ad84df019e03bc1fa42b782a60b9c20680b1045a1ce46bc80418f921efc35886b3054e1764120804085270ec414e85e70a92115c76b9095059a24fc4a38cc709261392142c8f90cc50106020835c81cf074c07342358dfe1eb41c187a505b20b4c1dd83b702c21efc652841882a71ce4058822d004208d40a98285059e0a74401829304d50a661fc8463000e2424647429388ce108a142c2cf10060a741d8800912420bc437f83830d0215aa0a9c15305da200c39c82851bc2108a142c2cf046a0a74010826b88ae290a0a9c2cf0762008411a829d08c20f440a9873908ce09aa0a9c6a5070e152431e85e7113a1ed46a8868f125a0fec1fc8299052618242e08153097a12ec1c28861000d09ae4018235053a02c411682cf0e720fc4208836b04d6318c081845719f909ae1b586fd0dba121c23f8fe5007a1fd211ac0b1045a0b3c39c89e7046a0bb46bc83f11cb609ac01d85b7000a0b52135c80308221efc3de80e905920ada11ac9e71cb60fc4058822d00420ec4167873908c20ebc2038457046a0a1418182b6846b3cbc4d4895d17a226ac4aa87410e8608b41c387390b6e37f43558e870eea228c47f869104d6002e3528d0312fa08d4005426b8aa63cbc4d78941135625544d486a5070e173411888631822064c13584930cca09121dfc6b31b650ebe1f883b113a6259c4d4421d8d62120c36e42178c3a105a033c07d05d900863d987b1016208b41d882cf070e019c08983af053a11e417682fd05ea16dc0108e5b0e861d042fd821708ae17d4490893d13521c2c0818c4105ce108c1df42179cb60a741ac842306b20b9c1d885fb05ea16dc1ba82fd0226) (q (ReplayFast.packedGroup 6 0x2a2454385491e8e338417e865f1cb20dba02ac7d3130e305c7328c1b0d3e082c32786c90d8e2a6439e82f50e363a74339841c808f298c52f864f14d100a6023830106d601540148c5f16b20fcc281862e80ab0fac82c8e330365011e4f380550762011c10b829d0bce153c2db87611bc20bb417a81f3059e1b0435282b7212a1bf4122846b06ea20c436e401d859e1184352801c80ab011c3b08de10d82084c08781f500a9043e02381d9008e084c0f987611bc2085c360810f081a27bc5c1804113c613fc3b585e120e1084e0f987611bc2085c3608a7b151a30b456283630a9e43b202ac055152d07ce3608b771cce2ecc4f1410f8386084c56c810f03e62ad2109cd4d20c235d20f9c54921d90156543882500b1011e109804707b610044c183090d56015435a8375089e26241ae8b6f087607cc74b4047842e084c02386c1075a10343e4901113ce33640fa82a70a9e1dc43c481c3033239dc15787d30cb2261c4c689850a32242c59088e10a160be46878d5316e60e121d6c6c108f60eb45698ad9152e15f4087868288f72b0c53d8ac5151a30b41b18682875b1b04412863b00b22a1c55081c30fa6153c29383ac8427011c4f3875f0ea2085c2ab854f0d82084c5698acb152e15f455a810f0bce1f4c673898701be37ac25142138d8211ec54e8a8d0426016223dc6c1104a01645438a9903861b32109c2f50d82070c4128ac314f62cec555820b0fa618b44c38d7308e6306c4358ec30ba1011e36083d1008e16dc116801b086611ec1738d5f0426251469b447b842e011c1d8847b05da10044c1830913ce01540a5829d0d6a179c1ba8c75048a377c496447b842e153c1d8863d008e0b3c17a8e470f22241c490891311e2279c14e801d08f6179c15b86db0ef61de406b8c7502a20dda23dc54f07623a3c14e42138f92103440c852d06b2153c153847b0f2206ec10982ec8d9b192c41285e70fa23e345c481ec8d831c241b982f110f231444f142ff8c960bfa35cc8250f9a19be412866e84a32a34616825114cd1ad61ed86968d371a6c548446783a2102c21e421788ce1da44f5821719211ace209843a8cb32b0c5568a690bce0cd226ec0010b610a9615289f9036101766c686750cf220bc02e84dc88571abc21584d30cb11aae2008f708d370d94535468f94c60d94544468d8a92179c454468b87c21b5a05cd01301711a162a38a888d07153c7a3412182421c7a057cba1015e2f5c3834681840a0ca2163c5d7058e0cb233ecc950b6119be2f3863d0a92261c4c2898f124e2e844798b9b1282005c2b785c105162f9c22288068bf31a743e889851736261c6688dd11ce6143425040178bf2005a057c549174202ba1e9c4910a2e12dc13687771206338a057c8f30ae202bc30441159a662b12015cb9b051623845d08547069e1b6c729890b1c92128436b82fd05f60ddc1e9882f022a19f2014cc5f190a085a013c02b004e00a47a589cc8cc7246c315466185f216cc57486c88cbf1ce44f586c502de16ca327c20b0a921a7c3e98f47130e0bdc17c8c1717421d6c36486270b6518b63e98429130e179460d8f4d1001189e2a485f31ab9189657b89ce8c431dc4108461d955e1a7c556461b82ce19342ee460f866a29c2288c64f0a2217020f7c1ad03dd141e14e85470a0d02ee28b84a1017624044ca45f58a8e20341a781ee8bb3133428245d588e21c3a2e8c5d70659173e31c8d7e861b0c3400a45cb8c9a00522d4c5491d9d141e394824480f7023403d413185ee04c2265c205028112ae24785ba88f30d3c36b439d8d6a132c3974357899a01dc1a6c47902ce1e1a179c4cf04350b667598ad285a7133403b420f8f7205b410781bd847606f204ec1d70b460272159c20b164d091e64f82471b8d0ac65b082e684ab1a7c1738313021e0d1a0efc1ad15c102863d9839d0b85007614e85490e1a006c1c38899113a35444b0892d07f61c7c1a685f305c9004e00e870d0036156c1228013192227aa009c01307a21d7440081df116602842db83c105da0954116401d8ab6004c02783d10a861dcc401870d00361a941c385e50c1e1884595889511f6189c14e828f05de1da42898549116608b41ab868b003a1e3c15982d905a60ac40ff8b4f128a2e6c5a98b3d1136292c76c871d1c861574179844b113e3dc4176401d845a0a742a487730e1a006c35283870a0e14ac255846b192e2f945f78441003a25145cd8b53167a421476c8e43113e260c1764357853a1524386801b070e10ec1fb84010c960bb44088d5105fa0bec4d4862305ba0d5a2adc877193d149e81e89850ef20b1436b8b9b11c20d3a27dc4d3098d139635786b71aa9137e30681551fca0bbc3aa8157087d096e384825a860b0c147eb808a897b1efc35b86b515c512ee3ee866b0689120e266873488f305842348b3702d111a626a86b50e5d10b63a3820d0d8d10ae14090bb082617542a5442589a6104a129c4d30cb2291c12944179f92058a208c639098d0ff63978e85099a01d21c1c80b129619d21bdc5f10525098e026870919be0ab4131432191a626e213ec96f182e2f444858b350fde208c6fe855100c20c8447e84750d9509ee60b8bd10cbd074e5a281d307b210e213cc2f11e2e38441bd425382aa0234111c4d30437184c26341cb809a11fc073825283870c4c1b180b8832f) (ReplayFast.packedGroup 6 0xdcc651819108ce02a45bc405580020154116869d053a16dc72d80df06b21d7c2f8801b00ce01f417683c70fe63b5c4ce406785ea019a06fc055053a16dc11682e702a60c5c2a380010d3a16dc72d889b128a10b40008e5b053a1a7444d8913015a25144858953114e16dc06f85710bca0d7c34e8c9f048a0d841e887091776098417887390ee21b1c6eb8d5281bf1a741c380df01ba035c19283e30d92212c45c88cf0b6601241b4908504620b7c125431780020c6418b82f905ee1ecc173869d053a396c1c38bab08e211cc0988903065616cc3a383b5128a25345a98b3d11c22eb42b88fab0bca327c16a82450a0e25f41b083db097e0f443bf8b3f04c21e1c167432b80020e1c34e87b3062e0c645d584710262240c23982f505da0b9c72d86050ae2244c48c8b5311de2c5c5a787270e722eec20083d106c209144be90c1193e371c260863905de17040aa426385e20e24131415380aa0a742db822d00021a7472d854707d60cc444d8945122623041958153076a1d1c1bd4153879e18140a9437b8d3a226c48988c1065625141da837b0fce1a02195c0d717ae1fa4195437b8d3a226c4a283b50b661f9484a433180021a7472d838705ea0bdc17c82ed08020dec23881310662016c3a383cd041a0ed464e894f133a211483f87f2866311cc238841d0bae0fcc1e78605123a245c422899d06621b0c3f943f3883a175c63f43eb8002151c173869d1cb60e1c46682b71242254c4d4834f075a11941ed8ed7113626744a28b350fbe37241d143db8a8e1a741c382f705f2145c00385990b7611c41bb820b16922fb21d6c77f12210dee2a3837b048a327c71085e51e4a0f421bdc54701ba2fb45d489190e722c5c5dd86c904160f421b1ca4b1a063f0c1608516856f305c5d08bd11ba2242c59a87df0cc1015602a8aad1bce2a2415982b7156a0004559875f026e2ab447a809b14ed0d361a68c4686bb145c2dd431f90d62c6c4108bd1166a0a5400288f30c962e744e583a30da21674257844b1a590ade0008ab3104227543e6898717a20a5459a82b70f660a9c109c5510aa6084a15bc0011566275403d42b395120adc34742a7879e21fc423421380c20e8c47e84af08ea132a03dc8210f9a2634590898517362c6c72f898717a22cd44708c1b1ce621ac1a782f90a2e1b442cc85bb06ee082c1b181ea80ab000403d835903ea1d7c2a48e7700aa2b442f88137042e22744ce87f3078e084a10bc1f505ea084e03e8a9e80ab01ec3af8055026e07d41ac85490be20cd410982b70fa6261c5d086270945084e3af81f506b229ac04d80b90c9e297202ac00100f6084c3af8ad70a8639dc1ac854903ea19c43e98055130a36ec3c88ba50c7e2a92109c1f50136070a0c6c161161e0d3203dc213042e2b4c0008ad1104227842a387cd1c96261c5d08bd1183601ec35386a9031a29a415b81ab110601842eb88fd08ee15ca0c6c8210f9a261c60d8bd11c96151c1b290990356220c26e407b8002151c56888210f9a26144708b9b069e26345908987000a23344f0807b031a1dfc2fa86f0831b151c73982f905ee1f344c3811706ee3fb203dc0010a8e2b444108e7305f20bdc3e6898511c22e6c1a78987000a2a7c4c68b211742392c466836501ba0cd484c81ab1f5617942d8844108863254687823f0dea18e46858de5045e20d403d828f0486063210bc213042e0adc15982a713e22ca43e98987182e2e840028dd1154e327c20085e51c421b841338a848567085c10982b3056f0d7c0e18971193e008c5dd42b380021a748078adf042e084c3e98987131a261460b8dd112162c84470897d0566195477781d7193e0dd408185b90bca03440b842b38566090c25584a68567000434e89ed150643443314217842619c410b42a790422d544c38c1711960a9a10bc001042e2b7c4f88a7116521a741b280dd066a2b9c3e982a70c0a0be44c387e91a4a306c2b18330842f085c4108e4b0f9a261c4c68985182e2f445908b9b11c2232c59a8547119a0d3c36842a78f9a261c6e8869d02831f344c38bd1166a305c7258dc9074613e473982f90b660c7c0a04217800227b4537900f06ca037434e87d315ce339c4c3898d130a263c17b82f917422c844708c1318ba25f439484710c5604c426b88911096012c7a7812884272a3c1098a96821f043c3e6421380022a5441089cd0d0a1f344668987131a26145d08bd116422e6c4709091069e1b443a38b6d06a107ce2f2837a83b3151c7fb8a37212906e63c886d283671e4446089c282af1f444c288e117360d3c09f410f84be261a02ac00115a227b454190d10fa6193c47a8f47130e1cf439f82f7182e2e8460d86e10d9206e42b681831629011e0008ab3026e2ab430e884114ee3b8c4408a9880530f64359402780022b7c5698a8505662b62000c029116600a465089e700521f54000401382ae10ea000c001004e004c173402784ba00a2009c2cf002600a2000c2170002156c014400180521b0405c800114fa29fc53b869f0a922b9c713850a80031b0405c80291c4e00045668aaf15222a84535820b05ea1f4c5928cb280031b0405c80470052389c36080b9004e2a3c5568a9f05ea03742a483350fa617cc2f789871742306c74e85731d860cb400085cc804f1b0405c869f0fa6261c4c28c171742306c732802700aa))) (q (q (ReplayFast.packedGroup 6 0x167c08b4011801604dc73b8671008e15946c887cf130e26344c28c1717a22c845cd88e111962d3c42c87ef052e1e340088a970d262b62008ce5f04a21892005c001001e2b7c00581250002011c02287d3131a261459088e11dda30e46f88805045e101c2ac859b0206004411183a4824b18cc000800f008a080208bc5431776088439c8124808b123c34e80470b3e150c5dd82210e7211ac5ca86c48017000454a800f0016011a00cc00113da118c24f896b02620112005c00104861a743e7898517362b7c4c68b21075a002c3e78985173600642ac8026808b3ecc3a640278b3e098480e87868033093c4e7400b80022b7c3e7898517362634590898713da425c56b82011aca20340d684f11202397c24f88a512ba273c0058116801f011c00c8027008a09645fb8821150a082c60b8c1b11e6001469b8267171a2a9c3f287e70e8a08cc1948b150f660bdc17c800f0d7e07ac138c639218229c212cc045004e006402382710f9e261c60b8a85000a2a9c465898511c226345908be90e1a15941198c1704161a741a58bd11f322cd42a78b9d12160e8c12c88c30c921e02138c019008a009c138804684271a74109807a819b1e1c3d187a50a760332138c7cf130e305c465898511c22e6c4c68b21000a1a7472f827114ea094411942718f9e26344c28b9b0d3a2c8472f8987182e082c5c6846b119626144708b9b131a2c841288559080e098e2cf858284a31a742a7890b05f20c7a022c0270032011c3ce8045152e20845aa898d164226145cd8b1b131a2c844c28b9b1cbe2384543823313960fdc12386d707c2297a119c4070ab2186c70581010c26123400a41498d16272a022c019152e1e74013870d008e29cc5aa89851042261c60b8149171a11ac53988e1173627342cf804514be013c19d848f1be215a42ac82318c72382a0a4cb55130a20844c68b211736397c4c38c1704ce23841018b2116360a545e88821139a0524485804514be1ca405986d10d860f2c3f74045a182011412341498a9e15442a9855909ae382c08f8c6481671ecc17e834f0a2e118c2508df11212135c2618454804f006433880470aca02cc0a48821004d052609b8e770f9e21044c389c90d2629fa059c137152e2a445398e6b10422d5466b8d650292261c4c282330462305c5e8895d17363e844c987ef167e20341c98270803300040238a9521a22b7c0598bf70002098c5528a8313da305c60d8d37171a13b400c84010fa62614470825084c700043868a8304c62fda13cd0c1193e091c7b483a50eaa42ba131c00113da305c60d8d37171a3b0c6c084ed078a19da059c00121a22a5402380b300022b5c56f909715062fdc00089ed0aca305c60d8d370e7a006431982599a1e0de2059c00115ae2a0c4f68bf705ea1a7460b8c1b1c8e34dc5c68e651b020cb4223873d078a02cc20e866d096d0946000846b13da15942cf824706f2013c2208443067637c424b8e25080e156427d40fd800226143c880fc849b0c6c348890a836f263c4a089851736261c5e88dd90bd61ce41c1414182c60052071c1830d8e216414b84e2819b0ba400a40858866019c44d40559156261a023c001008e396c14e8055076217ec2db8387010a200c1ac875f09e6152400d82cf08660bb41e387f3132e23544778457019a0b942c985c30a2a40d40a882c507fd0216000804700aa108c173829d0b6e08b4000869d1cb60ec42fd838708ae151c2df88cd1956203c14582b50dad011e0008055008e02145558a891566209c0e1888101c62a62042c04700aa021454781c306ca1c241788a6904c60504569853504f105060008ac30b4a2b42042c00100aa011c1af808503860d9438482f102820d643af84f3081a1f242a48e7713e6117c1e0822b0cfe29bc1288a6b02f7209c1414141800201542118047010a05040bd8acb04961a745948e7282f70154042817b0bf606dc3e68e4b130e26344c2892709462c845cd874719a21b42125c5fb06320c54612825882f7277434e8b3b00f50506000842315be1a743e68987131a2614822900f16422e6c4708cd3207a391c1d68478810b00040fa8a95151a108c2fd87cd130e05ec2104049807e1f32023c001010a2acc02a8aab104e2ab454480470ebe2ad40008ab31512209c3e8898717a237f441189d5166a0f8c45c841d109a001454c898f128226145cd898d16422fa44408a770f862694126804919a21b443238664810b000402a8085028227845688179206e2b0c5078f77153e261c4c78bd119d225043f887830fda0f041e6870d0ebe1ce437584e915a61c641a6414180aa02140a083590ebe152473b8ae706b21d7c27983168283000421187d1130e2e845e88c1b04962cd415b90c5058e1f444c38dd102810ade3e889870f621ecc15b424b8002108c3e8898f128226145cd898d1642261c60d8c1713da2b7c564869d1ba20eb412585f912163ecc3238d0d124e13e449985fd07450c5e00082f5185a146c5528fe3026e0c744cc42c78f5e1a8c35080ad058d092e00084230fa2261c5d08bf30f661ec44c78941130a0adc56f9045159240f4669802a810b00040fa8a95151a108c0428f7702f7000454a85fb03ea2a5c4c78941130a2e6c6c6898717a21fc44c68b21151e1d1c49389cd075a1b442328f1902f5054e1318bba81bf10045dd826105e2) (ReplayFast.packedGroup 6 0x2c15885b705da0f1c17a822d029a368401383d0829b002c116869d056216dc176800512a625f445382f5070e011c2b28745004e0f4410589c30696231c4608b1711aa226c5c68551033e429c15885b705da0f1c08f84a1029a10520cfc9c31182235410587450e8e0014453821709ce0e8c45c90350d220b7c7b040278072009c023411185e20dcc1d28dc704b60d4c21b846701a704441154087880234ea009cf6905de0f5c00940858b3e382c2a18101203a327c71281d50f0e013c29c909e8073002c2db8039010e1d7c0338433059e006c20683b105620d642f5854f113222f4042896111e2265c63a87f302960f041e3832907762c4c13287710e3d021e00580390ebe10cc1d8875f00360ac42db83590bd6019c2a78cec80c72cd44118dfd07c500e60058457062e0b9c1d8822d008e16dc15883870aca00e41c7806300f60b3c2308f2f130226a42038bd1033d01ee1c78087132e2e6c4078b0507ee05b403d85eb01a5021e0438dd90bca04f2031c38f05620e1c00d8063132e2e6c4078b0507ee05b4030807b0c02034e2a788b080c70ac400d83871bfa085c3a28747071e159404185eb00c61fc2041c40704a9018639d838f160a05b4030807a807316dc15882ed00721cec06940818102071c11b867a80c3085c31e85eb0e8a1d1c668828b046e0184250893b15f5014649f89ab19a20a2c0414001800201420cbc001032d0d5e0008634869b000432e418980020622155c001055505c600081708257000409543478002345a19dc0010f8d0cc60008426865b0004807432b800231b2171c00105c505e600081788653000428d4325800241120c2c00103090c7e0009096863700042c743178002108a169c0010bd90b1e0008c5c858b000481542c180020fc215dc0011d110ade00089ec856b000456b42b18002396a153c00115290a0e0008a6e85030004559427f80022b2212cc00115bd093e0008636849b00041fa420d80022b420d3c001150506960008aa4833f26044ba869d104636746fe85e5089a0f8c45a81730c72191432384c7094212d47288b3f058209fc4af41739a6636244d482bb2205034e34e82f5000a0f1c6d0895313522d8c72f8d03075a37dc102883480c318f45cd880f11de1d143a385eb00c2085c48484a1034a093c458406388b2222c20e863d0d3a018c49e89531352397c1d68083901e08dc0cf84a080c723e434e8c1700c624bc48584751c7a1622031c8f31836305c0d3831d063628fc7a5403980021a742db8e5b070e0bb417a8005078e254c4d48e5f075a37dc24f8083094221b445a803901a61fbc0318b63133a265c7b3889d11aa32dc0b980f881a70f1c17a8747042e37f430089971b56287c46a8173163900e60008e5b0b6e0bb41e383870072085c3f7806316c62674069820d129211ba10bc74709c100e61e382f50c0203646d5400b801600e43af8e77042e0d1c1ac4213880e156426340398002002c5698ad116aa00e44c341eb97763f6401340398002002c5688a8f000a00e42a78ad30c9620845aa8d65130a1df43bf8b9b11c211e44e540398072002c5478047000215645688ad310422d544c38005153e04f44bf81b78462359209ec407031a01ec2128076807300040058ac315a22b4c4108a8f13c2011c81c87d30a12261c4c28d0b0ee62f44479800517362a7c4078b0507ee05b403d854f007101ee110818d1f92152c1dc8281062201d426a861900ed006631e81b680172fdc000801900f6002c279851b06b21a740fa82f51c6101ee0238565001600641ac81f50ebe1f3c4c38c17119601ec34e81ea80f72f4409b8dd90d262b1200cc0010016108c02380190d3a1f3c4c38c1717a2232c08b8213000a01ec5658aa71bfa09441d1813d15fa1b1c3f78205049904f62268973083a1f3c4c288e1131a2c844c3869d0e1a04f42a2854f04ab06341108ee4827b242c5b9813d026109463a285ff1b2101ee3e78987182e232c03d8046849f15542f584c10b89088630a875306ad06b62f588b080f7159434e81ad00f61ecc15342138002006400584230f9e261c60b88cb131e25044c28b9b131a2c84605809b152d08060c68c4682b718e4258409b8d3a397c14a8a8d182e2f4408b815b1b1e071402fc0611a1a427200cc00100162a540008adf08461f3c4c68b21130a2e6c1d688e1130e2b247978c3315ae017c2a2854f0aa2154c00c8aa5031a26145cd89570bca0b4c772401980021f3c4c68b21130a2e6c1d6869d1cbe261c60d8c1713da37dc08f84d7040a0d4436484ed0031017e34e890b10d60be40008adf13da108c02f834f0a2d002e00581f50402026c3af813717ee305c0028d3709e629d2100c00b03ea1a743e9875f06b207ae2a780fc835b1f3c4c3829517a22cd4109400f892204c2005c00b001e0bc41b984670f0e09820a9c7a910a615041438fc918e1045e3a387ef052e1b1a04bcb55130a2e6c4c68b21130e208402283cb1a5501165e8882113b61a7472f82950da2139c04b40118a8609842bf82208017002c008882115b22a5c09b8e77001e011c0228bf7008e156409b8c171f4211ac08b4125875602747e441178002011c2cf854304c22eec0a982210b1a14ac7448d77092d011615888e1167a2d4c121854f0aba226c12a82f70802388453883e10fa616ec4c3848f182e)) (q (ReplayFast.packedGroup 6 0xfdc171416d8dfa150c357874f00aa1b7c0e8864d08161bcc0aa869482bf261c4c68985000a2c845cd8a7503ee2a820a6c019027b0afc00540cd952e032615c8aa680530bc40728fc9046a2d140ea8293005101e614983a5087901563a780cc807317c42a487d100aa32ea00cc3170016006403c8059007216dc173829d07620ac42fd816d07620ac42fd82ed070e1aec09e89ab135226bc48b8bd119d225047b587f107820f34064413d85da0ec415885fb019f33440af85490c7a22c4407828b12762be436b403980f2006418b800b0d7600e455a8259159627c41958a97150a0b4c7bb8e4b130e26344c78d91108e2e845f48b2112820a6c1e08d1101922b640f1897919f21dd41f184f909de22e43a44039862e01e402c80190016033c01c8a8d04fe277454e87cf130e26344c28b21173605340af85f10a920cd412f4039862e006403c8059019e002c3e8898d130a2c845cd8173030a334401c813d0fa105ce18b801900f20164067803f0fa1035e4c28b9b131a2c8406e88d903ee2972067c00b05022aac54c8a770f9e26344c28b21173607dc55789851736033c0af407980320c5c03c82e7053a0ec415885fb0b6e002c06b838f028205b6167801b08c21a947b58b67133e265c4b08b9b0e3e334469982bd0c8e1b5a0a0c74f0d5e0bc41d882b10bf60e1c37f86bb08ae151c09289ab135e0e8448b89b512820bdc17c8fb9002e19f2092c38f024a0e0c0d6893a81af0ec415885fb0b6e002c37f82ed081e0bd41e380050b2226744cf8dab135207fc4b080d71bee334463e82cf08c21a944e98fc31de60a6203cc019062e002c35d8079156a096456589f106562a5c5078f77154e261c4c78ba117a233a44a0833b0fe20a6c1e08d1101922b64594897881931c3437584e909da19d42b786390a8a152406441318502001454c407980320c5c0058079071e22043e88987131a26145d08bd116422e6c4708bf302822a3413f8b3b0fbe06ac669815d02be225c562885512f217d420e8c4d0261057e357874f024905765d085f11996097a092c4010249050600c807911020c5c3e889851736002c09e803f020104f6200898517361c34357874f0cde0496069818d0ee23b941f2880b099a02340ad40d3831a0f94398872f07fa11a414384d307b20502064c18d096213542698311019101e600c831701a61f4408a8079151200fc1534079862e1f444c288e117360bd403c83250502394c40586e71ee9045654c803f0349034e546827f00f22a72029c4e71f85006600c8317001616dc012805905da0ec417382b1014e006c2308981022900961d882e7070e0ac418b8053071e115c06982cf0036118479786a513522f4442a8025115a05ca012cdfd11c60092029c3b105620bb400289a91e5e0b3c357874f0335006600c831700161f440298259159627c416980a715b21a940f181150243261c5e8819d1bb1045637e80df0f6e0492029c3170fa226145cd801900b2002c08a812104fe04043a78053080e04f4110842b0c3201d2090c00b062e006402c87d1022a26145cd898d1642122437e86430242053656281f714f5049637e8489080e1f5c5df87bf0d6205640b4899b044a0f5c1de41218dfa12241848401019e056406f81f1107504564c28b9b21c2202c0539060807300e415a4111931a26145908b9b03ed033e4c28b9b019d014e31e874f0d5e2f1c4058b0507ee1dc47428053044a06bc621831107b20ee2080c317064a34cc15a40cf978e18f42f581ec8033002c00c8a97054e2a3428480a71cd5006600583170032096419287d1130a2e6c69982b5014f1abc3a78d78804b21541d1401985e2002c37f831706e601e405384010612034c067848911da239c3e88159131e087c6098275004a00645658ad9054203ae06f87b70d6230a40b48cb881bf314c09a8b4502c23b92067c30908020dcc37f81d3077e08740b6904b01d6353c06786dd02be122c20c40d38dfe1abc3a78643077e0874245841902be3b9200cc98517360c24407828b022a255c00c85e5053e106a053c6ff062e1f3c4c3898d130a00145908b9b153a2a9c668803915421abc3a78c5280733f0c69981ef1a05002e005825d007102765bc811080d70c242cf8bbb05e20dcc20080df00d60b8a013c61b031a088c18640138802075c04e83751661002e00582e7014e16dc11682b10026006c1678461004e0f441059083128a253c5cd8b53167a23844228cf90aba2d5c325854f1022077c36b402780160b9c00980a70072011c178802705da10041848373086e3f242cf870900d6037a013c00b0a9e192c23082cf003608b434e85b7070e0bd40cf89070242179447882e48027002c116869d05ce029c15880390b6e011c01383d10a9e06cc1768401061202141518012810b167c2a18101203a327c70581d5009e16d42948b0f142e0212013c039008e009c7b487551775029e0058039029a0b3c00d80470ab216dc11682b108c2034c1e8820b1a6e25144a78b53167a21145258e4316ae123c13282ed0202382c05384851f92021a069c14d001600e40238559033e0bb402381250ab2101c30d82f108020dcc21b81c702ba034c12d41c78612186c11e823b002a32e41798168833f0bc400582cf007216dc1588047000a254c681822f0b3e1c240548110829b011c01c85590466) (ReplayFast.packedGroup 6 0x190a066c317019a1f32073c63b0bd60e0a06bc4830fba01d426a904b01cd03364c38005022a2a72030c00303860d9418b804701ea299c5388283138a29a432087cd0d3a40f44c38985181609ec1fb834d1736363c030813681930114058c3cb0bee1fc2057c23b1a69017600289a9127a21c4686805c80532f4478c81ce803317ac555400380061d7c03e81f506b200641588067059e006c176854f0d4a0f1c44d89970fe617ac12e83b08033000c0fa875f06b2006415a854f0d4a03f43e940198006097400181f50ebe01f41ac87d3130e306c0028481153a2a8431d82a0801704c45444003815e000c014801900160534004c2b1053a17c4173864b0b6e1bf4004824501ba332c05889130e9e01544778bbb03a218240a580cc80131bf42a185b7193e43040eb80d7001210140dd80cd0a2603243d140cd880a1bf43a783e507161b94243847f082d00268608c9f0b5a1bf42a1854f05ce192c02a85b5059e006c23082850a5212a42358009135220441fb80c986ea0642004c2b1053a17c45d08bd1001215d418e87f281630ac47d58913167a15241c382cf00361184352876d11361c741e683cf05ee0df2057c0030052006400580af152e0324058854f04b2150c37e82bf156a17c421483350fa611ac538898504ee430447085ce8193153c12c82bf156a17c43078259057e2ad42f886fd0a86430406b85b50a5209dc2358428815f000c0148019001602bc06482a6815f0064001838f0052002c2a186fd057e033415b82810c9604f43a78055177608440cc81a70ee21f4c4c3898d130a2e845908e631db2343c24780af04ee17942358c9f058d04f6005864b057e0a042a482b7063e0ad409e81a721da1f4c0b5898d130a124c2488b21173623843158239102104f60728bbb05e23f240cd8b44819b00640058003005203260648019080a002c05881d110421bf41c780cd0fa2261c5e88fad1d7a0f0439c843b04220bbc289889302c6089423f86e4819b0afc088864b0e9e359c10840c98dfa015441082bf01921f444c3898517a22e6c75e87390c42273a064c38f11020442001c003019200a400c81d105da0ac42db83c705ea002c15f829d0be216bc1228c9f218200040df81c106ea16e421c81950499000e06680290032000c4e682a7150e04f454480398a9217c441081ab0fa23e3446689870b562f3a001c0c9003200a40058039057e000c140854903a2192c09f85e519ce0cd40b8413f85ea057c1e183c5059a0a0415b8c9f027e0a0c386874f01ba2eec0d38ce70fa617bc4c389850746306c47988e111fe15ec29b86490981057e0e8828102be179478385af02e3034414185ad218206fc1ba814282bf1bf41408c9f027e0a0c357874f08b6348a01cc1a5104204f401c40c981920bb40058019005216dc15883c705ea0b9c37e82bf053a17c402a82cf0036118400e86a50b7903260b885e50052006400585430dfa0afc06482a700aa069417a82590c960a0409f82b50b5a1a940ec40c98052006400582bf0a9e05c42f286bb01922a5c5438a891042192c0d58f8d190228241fc83fb119a124416540c98192006400581710bca057a0cdc1d51a7d057e37e805516aa20844c3815f17a2366c5dd403993a200e454c41718032002c15f86fd0052015464f813f152e0a9c57b845c827f04fc12c8aa714e21c4455a413f8a9e04fc17a8003056e0a0c140831f056a192c06e86a51fee0fbc44e8d5109260f141e1892d0bc6139a09fc1a520c2117206bc0e51f920eaa066c0cd04b1034e30187410fe500a60a680d705ce16dc09f80190016034c2308029053a034c167801b0d76150c37e8173048a013c0b8895302c243ec2564161890e11fc7e48ee5010e058485a816882e3151c3528ba112ba25e45f68ccb0e3a0bdc17c84eb088a16c206bc13f029a006400580d7152e1aec0698ad900521a945428b290fa6261c4c68985131e2e844bc8b2111c2304c17b82f919f22dcc5948259156a19c40b98a7110a203745f68603041216c432b8c9481af04fc00c800b01ae0a9c41087d1131a26145908b9b054e0e3c0698a91005207dc53940d7829a04fc1c7800b0032034c01481110d7605cc06b8283065a069c18f82b501ba1a940b887d3130e26345d08c1b12162c84163857b05f2343c27585b081af002c00c813f01a600a40b9804f029a1bf42a1838f02221aec4108bb71742306c4ae87d1131a26144c780d716422e6c4708c13033615ec0fb8a6b0a8e06ac68f8bed0bca11ac03684ad020a123c2d88a091a1e18e4310881f1689066e41087d1130a2e6c08888e90a1e3d4c53f86550ca62d042b986a50dae2d1c15e872282e743040eb8c9f0c2619340aa82e1002904461408a77155e04445aa40d38d5e1d3c0c682530826034c1f28787011a186c306842b02a900a607286ff00523f243088b45075d04fe09f8a97154e0b9c15c8258827f053400c800b027e16dc14e817305d9061637f82f108ce01520b9c2b1078e0bd40b682cf0036151c3528ed707de267406e87f3136e091209fc14d0032002c09f82a7065a06940b682b50d4a247a09fc00b0dfa150c4108bb717422f440b989cd15122a1c34287d1212226145cd88e1069e259409f828f07da0554548805503a2193434a4173800a20843e88985173605b4830815f168203941788bbb06e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c03e81f506b2004c0e182b100ce0ec4167801b05da17ac35283c70fe6003c4ce401380060d7c206875f00fa0bc44f9843d058a063c1718419001238bc16d400f8a9e2272005c003000a1d7c03e81f506b20d7c206800b05620ec400d82ed045a17ac1e387f3133a252469b83d105e227cc21e82c5031e0b8c00490f880170014001840d0ebe01f40fa835f06ca070c17889f307820b14171800914ce0a0c535817b14d100261788d5f0a6a10bc334400580060d7c00580170b6e0014122836107a20bc400480e50dfe2eec5a282e303aa0e94019843e8013002c00b800505ce08b434e80470b6e000c122836107a20bc41c382b106be07ac1308bbb0b3e1c2403582cf072e0bd41e38009015217942ac81910a9e192c1fb84d08013000c1af82f108ce0272002c00306be002c00780051062005c2db82b1057e327c14e85e50a8e002417683c700260b3c00d86a50371004e37e85ad193e0afc0eb805502da04340008143026a046a004c00b000a0afc00b800902e50016005801705ce16dc158804700260bb400289a9048e430413c83f70c72118440840178016000c1af8017152e0a9c410804d01720bc4028818501ca1a6c024800306be02e417880e5004a0a9c4d482bf17760acc39c8b4505c6065c0ea81f307490146001800b009a02e400b8a97054e208402387cd130a2e6c02886390c9615647054051854e208469981eb152101360898017152e0a9c41089cd0016013415f8a890f9a043c4c28b9b013e005c54b82a71042002c405816d1cd501360058017152e011c02686390c961564672404d802e2a3c023800b152e0a9c4108c9f04f2179457b8eae802f002c00183650386003c538800306ca070c007828305e20d7c4108017030a039434d8025069a26a4024cfc307ee0b8c5dd40258802107a00bc00306ca070c00782831042011c53485650d3a33141b289c505060d7c0e182f108ce19c41a6869304f6100453587390f0e054a007c2f11c420eac0eb83a5006614ec37f80470b46148434c80230f51002e001831700160ac42db82e70762115c00b824506c20f440078025053a03742fd8d1f187a244c1768b9b0282147a007c5b70006011c116869d0aca0e1c158804905da003c167801b1e5e26a45e8827d062a0aaa024c69d05ea00141e382cd127a26a44078c67023e18a447b899d03f22524462889d0aa6135c10286cb065e036410b4017802e002c22b83b105ce16dc158831700060d7c024805905da10040e98193053a17ec02682cf08c209ac18a8d44809b17ec37e80fd019e04c44d440498226115c1d882e705620c5c24d80bd053a08bc2fd8d89059e050417683c700ba1dfc19840178016115c116869d008e0ec417385b7070e0ac418b800301ea0164176800f02560b3c13d8450801f1a74041807b0bd6153c0d687450e8e265c6fe80630fe2014418a889c8017000c1af800b002e0c5c54b800f151e02e417880af0dfe297c5468307054e273402484890c861a6c57b830f135626bc4da8941009a0c2420080610e1603aa030c00308021bfc5468103023a353c33c818901bd013600180b90dfe1224321869b061e26a44ae89ab12aa0e5c026854f00c2186430a8b45045201d2030c6a511da000c1af82f1015e1bfc790895b116e0224030848f093a31bc37c40898d6219ac2ee80c10a4a0e946a74061891235e439c8b450e3a402c077404d861e26bc4a089a912ba26ac4da86a5119a3a1c2cb85950e5202dc17d811d18460f4a024ca8d054e01243474017862e2a5c0078a8f151a000c1af86fd002e126c24485a70b4220c45df8d9f01120c9a00bc2a700922a22007c2a7139a1f344c3898d130a263c6058b211736250404d400b80060c5c1b280610016299c538864100060d7c0e182f1015e0d944e282830dfe005c34d830f135626a446289b517a20d346fe885511c6116420e886f001e153c02685470d1d01363d983090aca12240ac81ff01f2037c19786b1078205a4623400f9d0e003c2ca40178c82000c1b289c50506070c37f86bb05e21abc3a78d790d1e151c12585fb07420a2c092805d072d002e00181c300c2126c18b80cd001609645658ab5068e2ca456c824b0d4a227444d899d12261fc419185708017000c03080cd038602f4117849b0d760c5c005832504fe0a04080831f056a0cb44d589af0d4a3a1c48b895512821be417b831905f2005c24885b10ae5002e00181c30a5e02f411d80610ace0334146804d09361bfc178831706be002c18484011102074c0698131127a26a40738897139d034e1db8cb91f92059c097816880170c5c0018365001626a406b89dd153a2b1459d8aab119a0f1c3528fc30f22265c3ef885501a6139a06bc0d712ca19041878cbf00b9035e1878aa08017002c0028a9d21c22a84832824b1d0d03360e180bd04761bfc178867f009a159c1b2849b062e1abc3a780cd04b22b2c55a834701ae03f4098863b124224f47778e531a3a040c2478531039612b206bc9f104b208ec1d4810f01ad03363a786af03861bfc178867f009a02f42b3849b0d760c5c06682b7064a09fc140832d027a0e3c07e85e7019e26ac1d087b112d104f6140870d04760ea435c80d6819b070c24d81c30dfe0c5c066838f110203f4098892113522f9c4e789cb0efe08e436b413197422fcc0ae40fd82c2) (ReplayFast.packedGroup 6 0x101c7198b450fea122c30a8248809701cc3578759099a3d7a01fc79f0361003e012804c801b000c007820d0d3a09640d282b706d600fc140832d0fa6261c4c68985182e2e84479895d12162c845cd88e119c20bf44be804b062e2494029800d096e135c484811f00b6192c2d488110efe1dcc24f84c102a2172202dc0030d3a25f415b84d7023e003448484b7065a017426f805a80bb0c7c15a861704da338a02dc69d12fa0adc64f82830e52127c3bf9085047e20440d383d30c722eec15a881f161d014e2488d0f100a394a025c69d164225f417e834f1aae25941b185d5016500fe001800f041a1a7412c81a5007e0c5c25282830fa626344c28b2111c225f401b854f1be239d42cf8ce10922015c1bf9085034d00de001830106d638cc20385590b3e00dc01c858700e641da01fc003001e083434e8259034a1f3c4c3898d130a305c4798b211736397c014803f0a9e192c4e589cf0b3e242c18f837f01421794042403f801e08343e78985130e305c479825917361a744c68b211cbe00a42ac87cf130e305c035831f036d00a600181a504b22e6c002896511c20c041b58e33041a1a7415b827f064a0404187880b161e1dc4014854f1be239cc6708491017500a6001836b060200a47f2808f093212f4389400f8006003c4108ad30d3a2a9c413831706d6249401f8b29156a1f4c4c38985182e2e845e88d25121633846e484710096179468f805300b61d1c1e487f280b7242c17e8ba113e20dbc13885c680a7000c2f2815509be0a3c09b86ad0fe5012e3e989850d3a33844f8847101fe2234424898712160bf426b88e1131a2c845b98c171b92263c6098bd11742327c538805300fe015402d82670e8e0f240e6804b0fe615b40944055874618141b7405388e2015c2508eef00da068406d804b04ce16ca01fc003001e0c5c492836b06022084569869d154e27c42528a710fa6261c4c2898f182e2f444708c13007e153c04d86491216338409b8ad91c3a0bf45a781ff19e212641a083c10c3e03443f9806d0bee223c3bb80570462325201fc00f10422b4c18b87d3130e305c203855900d6387423582628073000c2cf81dc801f000c1b5800f15a62a7c4f08053155a1f4401f80390a8e261c4c28ac317a22e6c788896502ae0a3c1e483ed02aa1fbc56689250e72016417480551d3601d41d28613103d01560aa84cd1fea0b543c34053801e01540018ad300ba167c325836b060238cc6b280530ee2342c58789251d3e025a02ec0250c96278456185eb0fa2302c236405580060dac1808e33001e2a7c569840700aa15643e88987130a2f445cd896516160014231893500be0172030c59f06fd017e1fb807b00c1017600186710aca0dac0418e9b1b221fbc26d83cb0c0d015601289e1153e2b4c56190390a121f443b8877d0efe342c4c28c0b161e2e6c6c7846d000a17942ff8de5051e01d42668147098d003e012805f0d3a1f3c4c3898d130a305c5d08bd1164223844658117001e01545948ab519c2226c6e48f1105fa0e8c2d98b7301c223fc0328db500ba130c248845480ab000c00787cf130e305c465869d06d60c046938ad900aa022404dc00306d60c047198925161e026c233858481370bc417780979ed20212044c00306021f3c4c3836b1a4e2b6460b806b8006101c2ac8223074a0dac1808e33161e00a474d405580060c043e7898706d6349c56c8e33182e2b2c5878251024200a47f2808f093201d470f84bd13820a92014c003080e1854266866b03fa0d02007c7cf130e305c465805f00d6000c3e7898717422f4460b869d022e2634590898517362c6c014800f052a025c02a813706d6016449282f105d20bbc26f80891e2200140e24089812e1f3c4c38295130a2e6c60b869d17a2045c4c68b210052015439d87391cbe2c6c47088d714ee001436884a102de0f2c4578075108e13340bb85051fea11ac3b88ed9016609ca007caab1676003a035c7cf130e305c4658097052a26145cd869d17a2045c4c68b210052015409b8739131e304c203806b0ab201ec041c003026e101c2ac822306d6016474d82e9099a0054326821280d7000c04b84070d3a397c58d836b000a1b4424f83cb109a211c2f2818102fa01ec001863114ce048c0948103020a012c1a98e7d048601aa03dc3f7074a203c31c84fa80d708bc0188dbd03b6145a02fc00306d60c044e88aa70d3a2d544c3898d130a263c6058c1717422f4414a8d2716422e6c4708941022e2a8458d897d00be01ac832800f153101ae001892506d60c047198b0f094a29840a484070ab2088c1d28e9b099a1414335846b12da0d0202fc9d1153a43846198d8f00be1b5a033c0c502a9018e0128fad02fe3eaa030cfc3159901762a485f11f56338406a836e80b3000c492836b08ce0e9a02ac7cf130e305c34e8bd1022e26146c887ef1f420f2c3c6847107460aa4032405386fe000a028c3f706a901362f580ca809301240018c1711962f44180831706d6011c09b8e770f0600cc3f78ad315862b341e583c91cbe17fc029404780060c04023404980060c045538a7503ee2a84023cb851446022c579403380062f4460b83171a4e2b645628117005100961898002802f0f5c701401387ee2d9a007d09102ad002e6ec87ed0be22aaa002c6551d45000e001825d0009000e0058003000a)) (q (ReplayFast.packedGroup 6 0x2b4c538869d0a9e018455a81fb04c22eec3b8878715b20aec033853d09b60154490895307c21bbc378822f04b607fc77b86c705fa0bec4a28517167a09b438f406781a23c1462a8fab0eda02ac48983cb111d018603080028067000c410803b05e201643e68987130a2f445cd87ef07821af41fb89ca802720840194011800600341af800500e201fc5dd80670006001400982f1001a0d7c23382610f0e2b643b88bbb00760164569807f156a2ca4038809b14e21a7455389f100be24941808079008a136c28084f700e601544a980110d0e131a02acba112ba3494485871f08e20bf417d8269095e0152039c00d06be01ca03fc00d06be02e2039c00315a60b643e6846b130e02dc6938ad88027000c006835f00760bc402c882100e609845dd877100fe1794009819080ff000c1308771177601c404d804509ee01fc35e821b074901fe038809b07821fbc4cb8b9b0822202a022c05f008901ce001882100760bc402c83010ce2159404787cd09b6261c60b8bd111961fb43f7878d07920a5c1a88a9e80e3000c17881d712e201e43068fe480bb2a141b38a708097232c6f380e2808b153400140338f9a20844c3898d130a305c5e88b211736232c3f68ebd0bee2a640228aac800b0014019803f062e1f344c3898d130a263c6058c1716422e6c4a088cb009618ec2f58fff001e19d456984e90d3a0482025cbd1062e2b0c54e80b1014900ce0018005062e00ec01989f115962b4c34e863b0a9e1f340c381208067000c002803b04860c5c0198ac3153a277434e87cd0a9e192c739898d130a40f44668ce105fa2c841fd83f906b900ce3e689871816305c465800e800b00340028033150a0d9c5388053062e2b2c5538a850f9a261c5e88f19130a2e6c4c68b211742305c006836714e22b4c05e869d04ce2ca455a9043013a39ca024c003011a0c043a786af009634c41f48bd5067e01fc0764033800a01740028317001a1f344c3898d130a305c5e88b211736232c03880a9006602ec057836703c229f2019c003001a001403880a9062e1f344c38c17119626145cd898d16422f44180835f080e012471987b700e6185403d8e77012202bc019836714f901ee0018b0f099a1f743358cfe80e7000c3db83011c66101c7f2849900ea174c4e082ef055a08640d8808b13f2133c3c185e50cd501c600283170f9a261c60b88cb130a23845cd898d16422f4405e807116762aac5618a9d069e3c444ed81c480e3001418b87cd130e26345908985173602f460b88cb181600341af8115013e01ec03880730ea6133404a87b717b2120c3c383a9021a04e204ac0030ea601cc1808db90f0e0e747fa8095018101ee00183011fca01ec26a84d3018215840788dd28183000c1d282af06e22414825407b80063f9403d87b90ba60304335407b80060c046dc878700f61ef4468407b80063f94060866b00f6131c1a28343106e21a205ec00317a20c5c00684070092387c5f887b707823f944e087ef0e72120c095400580060c5c006835f007602f45618acb153a27743e68987131a26145e88b211736276c00281c51e2202e455540bd800600ec18b800d06be02f45698aa70d3a1f344c38985182e2e845e88f19022e02cc05c8a7116520d1c55a904319c215dc68f40bd800600ec1788317001a0d7c05980b901761f3404f80bd00e201cc3a984cd018e1edc1cf8f5e818f000c180857901961e147fa40bd8006026c1808fe5017a135426980c7074a174c21a860b02ca315423e40cb837a0c2c063c003060215e40de855f06e1027e4c28b9b130e2f4418b8cd1013d02f60018fe5130e2e845f589851736302c060866b0ba602f2060c0250bca093c0c5815b08d902f6001807b00ee113c5e240bb822a26fa05cc0030602023c30a820f05e212142c580bb0672096c11d80b9011502ee001820f0602023c30a84850b160c1405cc4c90cd502de58785d88167010c00140af9bee2f4478c89c514d2334414840a994f60d9c53340a5808a2b2a04fc137062e3c643c187ef065617ec65f85ff079237dc4ea83a309ce027a042c5f70109027e2f4880c803317c400c409d99c20bf42d9409b8006023410a80c68123000c5508d27153d002e5e9800a80d71124620800301ee0d24579400d8122003201fc06b007d020e001836b08920cdc1208869010633da048c0031882357c0818c490121025e0878a6281130ca44e8810f153102161e587f28107000c180836b0f9210342248bf1045e0cdc837877111d60792017c1170ccd00260018c41081a09741b583010bb631e4004808f041e04cc017407f8006135425d400d801a01b401ec003124a0dac01d86fd00a6013c03f807107d200f474d847f074a1254256407f800600ec029804f0dfa24945a287f5042206d424382e9095a190c161406d80d6000c01d803e80d7000c180836b1c661fd42458b4500a635e429f814480b7016c02fc00306d601c40ea86111d360a4c1d2405b800600ec029804f00b61bf44928b450fea06d4108860d090e0ba405285050a461e3a02ec04d007d012e001804b0fe900fe37e805305ae013c175800300a6013c37e836b1fca1fd424c803d0d6211fc259851d007e1b7202dc00306d61bf4639808d0d5e07a432181351a6201d423f8fe501da174a029c00306d61bf418080e905910136001836b0602) (ReplayFast.packedGroup 6 0x64002807d007e15940028017001a0d6c04b403f800a02dc029801900a20afc01f4019816e001402980050132005c0068095007210046238869089e0d4a009c013003200840c68093002503061018589113501460068005071e01440888ab4817b085c25040b7800a02dc05dc017010e270404a40b7800a02be00b80ae8163005c100409988060a1c04c40af88022fe2001c4e5000502ae26f80028153258c0014025804a11b2052c1b10005028e4928002813f081c001409d894a000a04cc8390005025e6948002812b33c400140919c3e000a047c08f000502360628002811718c400140898ba6000a03fcd27000501e65c7800280e71264001406f9fca000a035d059000501a6495800280cb0f7c001405d9c66000a029cbbd00050106620800280730dac001403181e6000a017caf1000500ae1808002804f0d1400140218606000a00cc3dd0005005e1ea8002802b0db4001401382aa004c04680268027000c0c6828905a21adc7738753090500360298003000a2e3c1c78175001a0964103832d064a0c5c18d903d130a2e6c47080fa801b000c0128005016605d40098b8f07aa044c1c78207062e1f344c38c0b182e2f444658015188e063409587831cee003404c40138026000c0028b8f050205d412c838f040e0cb41928317119a3d8c6b2903d03521dfc36b4015862e043c01c8ab48027000c00280b302ea0e045c783d5060610041ef8207062e004c00b8893161e089c272833f0ac200c40964013804a1f3c4c38c1711962f44002838f026e1e0c73b8999001b40dc42c8183005d002e2f88549010a1fcc1e083c9001a0bf417d800b0b663adc496400d80063bdc44d81ff122633bc1a2400b87920bf417d839905ba30fa002c00504ba004c0028015001a002c1af800308920cdc00c892b048100660018449081a0c0471987f5168a122c02080208027001412e800d002a002c002801301520d642f588270ebe20f43c1400b80a6000c0898015000a0d6400582b7034a083462080a3006a040c13f82810a9e179c385863b12422e842b7847100561d7c73b400b8006005400280a3000a01740898015001a1d7c6af812b0c7220dc001800506b2153c224830100320054006835f10d202240058499067a209c085817909b60f0403f8aaa80bb0054002803580d6000a005c00b0f99005600180050bb60014001830104ae1f246dc80350029014653b836714c5012e00183010fea01bc6e9403b8006075c74d8075076603cc2dc403984be003c5554013834e0d9c14140118f0e196a002c003000a0034008828306ce069c01d820d0d3a0bc412c81a5056e0d7c00984671776098439c87710f0e0ad415d806105020cb4025816b0c961244062807509b601444908953135200e473a405192ba25e4721865105fa0bec13486230e09012e34e80430ca6195401489531876354c117825b03fe3bdc5a782fd05f6251459e83d28053305c58c802880871a746b08493092200a449089531352165c01ccd531b9a2042014cc1712ba242c362871d05fa0bec190401380060014006801105060d9c0d3803b041a1a7412c82b7062e09fc3e68987130a263c5cd894119a200a400982808053000c002831704fe0964006801105060d9c0d3803b0f9a26145cd8cd1130e23cc60b802880230014006835f034a000c0898259056e010c02981a7041a1a7400884a503ae430464f805505020cb431c85e5027600ac49089530c9202d473a908502060ddc2dc81a301a2393a015c025174223cc4858d1f0c120bf417d84d88023083434e8259056e0c5c13f801105020c6c4c38985131e2e6c4a08cd100270c940158c328023000c18b8043060209642d38e1f17e20c942ef83e71a26014481e4005801a0044009805d1042013c025800506be00f400f87cd130e26344c28c1717a22c845cd88cb012e0d9c53e80c914e9007e00189250b3e007c7b4861f07ce3a6c24c8d29074a08642c084fd0115007e0018e0b0072007c71285391fca41dc69440138006012c00284a50a9e075c008800d06be32340298c9f0c72179400989f1154e2a145698ab50d3a04ec039807909b601fc1e583c90b8e0e8c4908065016a2514034407f8d3a1fcc3b6899d132e25244da88ef19c2099c7d080b50d7d01e600181d71fca0d5c07985b9068a040c0ff8e411ad21b1a039c003001a0d7c01684a5193e00042f281d7191a18e42d6805318c2249439c812b0e8e1d1403885c7204e13d44908e53091e09dc3cb8ff4805b327c0eb8c8d18c2119c1998015004610ba009c003094a327c02981d7191a18e400688210026000c25280010bca0d7c0eb8c6106021ce4095807109ea01cc21c840b0f0e00b43994073878235143b88ff480e3000c252800106023f9474d835709ca0e9407989f913820d12025c00d00220d7c002805500ba00f401b8067009629f41b38a6880cf000c02a805f06020ba4177803302aa01d436a82d5086200542628bcd0971012e0018025104200dc3e68987182e232c4c28b9b17a22e841808671001a0d7c02c84670fda1fbc2f281830782012c21b82a90c060fdc20483a5101a00cc0938e770122143c08b890b19c20d9c17e80e080ab000c49281d718c200cc34a860d02aa3f9417781188067184c2e54011800600ec1788005001a0d7c02c8467002202cc01989f1154e))) (q (q (ReplayFast.packedGroup 5 0x1a7417382cf00360074230859305fa0bec4a2899704ce36d404285b2800700e401580030f0e1e143ca8db9021a102c01d87b706a613d41d48734800700e4015802f161e06440118031074a000c01385250e6d00be01c81d718c201c427a8ff4802b001400c800d004a007c14e85490be20bb4014822d0d3a0b9c00a82f10c96016423382610ee21e1c09d82cf003a164c17e82fb1226265c25b80ad0fe602141e4841c803f00a4017809d009e00e400f402f80c200a60068019000a009411682e707620c5c014838f0042005c01f829d0d1a244c4cb8f6b10461d1c0314029800a0094176802f000a003417383b1062e0a742a4863d045a061c014400f922e003a017c025005e001400683d105da0b9c1d8863d0bd60c5c116869d0066091404883c10a9e2e4c4ce8997113a2e6c47780a1186500ce002800d003208b4176863d0bd61a7401b8981101635143a38745135626a41e5895511e610748428ed90dde16242888032806f001400682ed0c7a17ac3be877f0066001400680190efe1df4116863d0bd61a746ec8fff133a265c4d4894911de37dc4078b4f0142030424f4033800a003400c822d0e8e1d1401989a9135e2f444a08f19010202f2019c00d00321d143a38df7101e20bc31484e71342072476a402f804a0014176802b011e136c014c005001a006417383b10c7a17ac18b822d0d3a153c00788cd136a22746f780b505f6124425784d7121a047c2998c3318563472012c025005e00a4009c013002e008401c8c4700aa1a5c061808880530064002800d05da00bc14e8025045a1a74173803900220b3c00d846100660f442a380430caa194c0148953135242146818d0f0c2e0e144808452806700e402a809b177600dc02284f7006615ac2278076806700e402a809b0066131a01bcbbb007201540468154802300e4051805f01560b540338010805f00dc012c019000a003411682e707620c5c0128047053a17ec2df801700a206346e5802e80a300140068021059e006c23087831f86267c1fb8961076e09947214047804a00fe03c80170802311c4d180ba804b003400c800505da0c5c1d8822d0d3a0b9c01f829d0bf6011c1e880bf08ae151c2df8025113a23346fb828b122e26d417e82fb03ce1a240844047800a00fc1768005003200341d8829d0bf60c5c116869d05ce02cc12284570a8e16fc012889d101e3bf41c88d3c807f001418b82e7007e00141168407005600e402e83b100a2014c1678047161e1edc035806f00e601d44e082ef13f20292035c4070c2a01ea029c00d00fe1142028c40700d6022c30a806e807f00e405c4019800a0e1a006c2b1000b) (ReplayFast.packedGroup 4 0x1bf4321846b001e3b12003c00d000a0044001800105ce001c00d8981057e0ec2008c00505ce1184003c0a70001000e0028003000e0b9c008801d059e006c00a80130581005600286a5002e005400983b0803b02c40034011800a001c00082e70ee21184357874f00ca0ff2003c00505ce001c00e82c0800f00140018011059e0b9c230801b05da001c1d8801d80b60002008c00505ce000c00e801105810076002801d0ee2000c00086af05ce00440068005053a151c1d885fb13161bf41ca401d800600043a786af0e5e133401c8049009601a200ac005001a008414e85fb1ed62d9c4cf83f712c2358c1db4007800a006400686a5053a17ec7b58b67133e265c4b08b9b0e3e3344137839b023e14346764003809a00060148001015e007c00b80390802027c0438c47086e10e44e080c3015100060028029004a0b9c176801f002a0f44325801d0002003400282e70c9608b414e85490be21a74122813b000e358424980230006226417f8b211db2015a011c3f921b24212003c005001a0064173864b045a17c409d85490d3a1df43bf80031dae226c17f9095125a251408384730c12099c0a74003801a001432585f105fa0bec02b80071cea054449088f30c11000601c85430fc200b48608001000500760028019001a08b414e85490be2)) (q (ReplayFast.packedGroup 2 0x8b4000875f059e1a94001829d00fa0014006801908ae006c167835905da00e4020800b02060e32001c0050006115c000875f059e0d6402080350106040c4ac88bf1c81000e0048001801a0014001800105ce001c00d8461130200f41d840078002000c003803d000a0b9c18b8005001a00641d8829d0be2) (ReplayFast.packedGroup 0 0x104ba01b4000825d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447683 : (runProg 6 (evenMask 217) (s2447683,get4 s2447683 0) p2447683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h51 h52 h58 h59 h61 h91 h96 h100 h107 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2447683 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3210 u122 122) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z847,Z3945,Z847,Z847⟩,(R u96 (R u91 Z1561 91) 96),Z2345⟩,⟨⟨(R u7 Z296 7),Z3437,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z4045,Z1039,Z1039⟩,Z1724,Z2462⟩,⟨⟨Z473,Z3663,Z473,Z473⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1950 70),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z651 6),Z3841,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1413 96),Z2161,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3265,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3973,Z886,Z886⟩,(R u96 Z1614 96),Z2367⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3491,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4085,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1837 100),(R u57 Z2496 57)⟩,⟨⟨(R Z549 u44 44),Z3718,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1280,(R u71 Z1994 71),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z695 7),Z3878,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u61 61),Z2261,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3335,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z947 u115 115),Z3997,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1640,(R u43 Z2388 43)⟩,⟨⟨(R u65 Z396 65),Z3563,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z4139,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1875 u5 5),Z2551⟩,⟨⟨Z575,Z3762,Z575,Z575⟩,(R Z1319 u122 122),(R u120 Z2051 120),Z2761⟩,⟨⟨(R u71 Z732 71),Z3901,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,(R Z2297 u61 61),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3386,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4018,Z1002,Z1002⟩,(R u65 Z1681 65),Z2418⟩,⟨⟨Z442,Z3599,Z442,Z442⟩,(R u96 Z1191 96),(R u6 Z1914 6),(R Z2591 u122 122)⟩,⟨⟨Z616,Z3806,Z616,Z616⟩,Z1389,(R u121 Z2109 121),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z802 1),Z3925,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,(R Z2327 u125 125),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3231,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z3951,Z858,Z858⟩,(R u96 (R u91 Z1565 91) 96),Z2352⟩,⟨⟨(R u71 Z303 71),Z3445,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z4052,Z1048,Z1048⟩,(R u100 Z1733 100),Z2470⟩,⟨⟨(R Z495 u27 27),Z3670,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u121 (R u91 Z1255 91) 121),(R u7 Z1962 7),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u70 Z667 70),Z3860,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1418 96),(R Z2167 u122 122),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3286 u32 32) u56 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z895,Z3977,Z895,Z895⟩,(R u96 Z1619 96),Z2372⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3510,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z4114,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1846 100),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z553 u44 44),Z3733,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1291 u58 58),(R u71 Z2002 71),Z2738⟩,⟨⟨(R u7 Z703 7),Z3882,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),Z2265,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3351,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z973 u52 52),Z4001,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1650 1),(R u43 Z2393 43)⟩,⟨⟨(R u65 Z405 65),Z3569,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z4145,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z579,Z3778,Z579,Z579⟩,(R u91 Z1356 91),(R u57 Z2070 57),(R Z2775 u56 56)⟩,⟨⟨Z752,Z3905,Z752,Z752⟩,Z1490,(R Z2302 u61 61),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3412,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,Z4025,Z1013,Z1013⟩,Z1687,(R Z2430 u107 107)⟩,⟨⟨Z450,Z3610,Z450,Z450⟩,(R u120 (R u96 Z1198 96) 120),(R u6 Z1921 6),(R u51 Z2607 51)⟩,⟨⟨Z625,Z3816,Z625,Z625⟩,(R (R Z1400 u27 27) u32 32),Z2124,(R u120 Z2794 120)⟩,⟨⟨(R u1 Z811 1),Z3933,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1519 96),Z2331,Z3174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3237 u59 59) u61 61),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z870,Z3961,Z870,Z870⟩,(R u96 Z1570 96),Z2358⟩,⟨⟨(R u71 Z311 71),Z3471,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),Z4058,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u51 (R u43 Z1760 43) 51),Z2483⟩,⟨⟨(R Z522 u107 107),Z3696,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u121 Z1261 121),(R u7 Z1971 7),Z2704⟩,⟨⟨(R u70 Z674 70),Z3864,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1429,(R u43 Z2183 43),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3320,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 Z902 51),Z3981,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u96 Z1627 96),Z2378⟩,⟨⟨(R u1 Z376 1),Z3521,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,(R u100 Z1850 100),(R u121 Z2522 121)⟩,⟨⟨Z558,Z3742,Z558,Z558⟩,(R Z1295 u58 58),Z2011,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3886,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R u100 Z2269 100),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u52 52),Z4009,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1658 1),Z2398⟩,⟨⟨Z421,Z3583,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4151,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1890,Z2570⟩,⟨⟨Z596,Z3784,Z596,Z596⟩,(R u91 Z1368 91),(R u57 (R u43 Z2078 43) 57),(R u120 Z2781 120)⟩,⟨⟨(R u96 Z775 96),Z3911,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1502 u32 32),Z2307,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3422,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4031,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,Z2435⟩,⟨⟨Z457,Z3627,Z457,Z457⟩,(R u120 (R u96 Z1207 96) 120),Z1926,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z635 6),Z3823,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1405 91),(R (R Z2140 u44 44) u58 58),Z2806⟩,⟨⟨(R u65 Z828 65),Z3937,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,Z2335,(R (R Z3181 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3259 u125 125) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z3965,Z876,Z876⟩,Z1575,Z2362⟩,⟨⟨Z315,Z3479,Z315,Z315⟩,⟨(R u6 Z1076 6),Z4079,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1828 100),(R Z2487 u128 128)⟩,⟨⟨Z530,Z3712,Z530,Z530⟩,Z1272,(R u7 Z1977 7),Z2712⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,Z1434,(R (R (R u43 Z2194 43) u44 44) u59 59),(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3327,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3987,Z925,Z925⟩,(R (R u96 Z1636 96) u128 128),Z2382⟩,⟨⟨(R u1 Z383 1),Z3546,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1120 7),Z4133,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1860,(R Z2537 u115 115)⟩,⟨⟨Z566,Z3757,Z566,Z566⟩,Z1312,(R u120 (R u100 Z2043 100) 120),Z2753⟩,⟨⟨(R u71 Z726 71),Z3897,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),Z2281,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3380,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z998,Z4013,Z998,Z998⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨Z433,Z3593,Z433,Z433⟩,⟨(R u71 Z1156 71),Z4161,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1901 u69 69),Z2583⟩,⟨⟨(R Z604 u5 5),Z3791,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u91 Z1372 91),(R u121 Z2096 121),Z2785⟩,⟨⟨Z787,Z3921,Z787,Z787⟩,(R u96 Z1510 96),Z2317,Z3098⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3428,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4039,Z1032,Z1032⟩,(R Z1717 u36 36),(R Z2458 u44 44)⟩,⟨⟨Z466,Z3635,Z466,Z466⟩,(R u57 Z1226 57),(R u70 Z1944 70),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3835,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1409 91),Z2148,Z2820⟩,⟨⟨(R u65 Z835 65),Z3941,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1549,Z2340,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3211,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z849,Z3946,Z849,Z849⟩,(R u96 Z1562 96),Z2346⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3439,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z4046,Z1041,Z1041⟩,Z1727,Z2463⟩,⟨⟨Z474,Z3665,Z474,Z474⟩,(R u121 Z1249 121),(R u70 Z1951 70),(R u100 Z2689 100)⟩,⟨⟨(R u6 Z653 6),Z3854,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1414 96),(R Z2164 u122 122),(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z35,Z3267,Z35,Z35⟩,⟨Z889,Z3974,Z889,Z889⟩,(R u96 Z1615 96),Z2368⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3498,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4087,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1838 100),(R u57 Z2497 57)⟩,⟨⟨(R Z550 u44 44),Z3719,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1281,(R u71 Z1997 71),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z697 7),Z3879,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u61 61),Z2262,(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3337,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3998,Z951,Z951⟩,(R u1 Z1644 1),(R u43 Z2389 43)⟩,⟨⟨(R u65 Z399 65),Z3564,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z4140,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1876 u5 5),Z2560⟩,⟨⟨Z576,Z3763,Z576,Z576⟩,(R Z1320 u122 122),(R u120 (R u100 Z2054 100) 120),Z2762⟩,⟨⟨Z735,Z3902,Z735,Z735⟩,Z1486,(R Z2299 u61 61),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3388,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4021,Z1003,Z1003⟩,(R u65 Z1682 65),Z2422⟩,⟨⟨Z443,Z3602,Z443,Z443⟩,(R u120 Z1193 120),(R u6 Z1915 6),(R Z2592 u122 122)⟩,⟨⟨Z618,Z3810,Z618,Z618⟩,Z1390,(R Z2112 u107 107),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z804 1),Z3926,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,(R Z2328 u125 125),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3232 u59 59) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3952,Z860,Z860⟩,(R u96 (R u91 Z1566 91) 96),Z2353⟩,⟨⟨(R u71 Z308 71),Z3446,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4054,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1736,Z2474⟩,⟨⟨(R u91 Z503 91),Z3675,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 (R u91 Z1257 91) 121),(R u7 Z1965 7),(R u100 Z2693 100)⟩,⟨⟨(R u70 Z668 70),Z3861,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1419 96),(R Z2168 u122 122),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3317,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z3978,Z896,Z896⟩,(R u96 Z1621 96),Z2374⟩,⟨⟨Z368,Z3512,Z368,Z368⟩,⟨(R u70 Z1100 70),Z4115,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1847 100),(R u57 Z2505 57)⟩,⟨⟨Z554,Z3735,Z554,Z554⟩,(R Z1292 u58 58),(R u71 Z2003 71),Z2742⟩,⟨⟨(R u7 Z704 7),Z3883,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1455,(R u100 Z2266 100),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3352,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z974 u52 52),Z4002,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1653 1),(R u43 Z2394 43)⟩,⟨⟨(R u65 Z409 65),Z3570,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1144 71),Z4146,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,(R Z2566 u58 58)⟩,⟨⟨Z580,Z3780,Z580,Z580⟩,(R u91 Z1360 91),(R u57 Z2072 57),(R Z2776 u56 56)⟩,⟨⟨(R Z760 u32 32),Z3906,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1491,Z2303,Z3052⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3413,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1017,Z4027,Z1017,Z1017⟩,Z1693,(R Z2431 u107 107)⟩,⟨⟨Z451,Z3611,Z451,Z451⟩,(R u96 Z1200 96),(R u6 Z1923 6),(R u51 Z2610 51)⟩,⟨⟨(R Z627 u69 69),Z3817,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 (R u91 Z1402 91) 96),Z2126,Z2796⟩,⟨⟨Z814,Z3934,Z814,Z814⟩,(R u96 Z1520 96),Z2332,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3254,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3962,Z872,Z872⟩,(R u91 Z1571 91),Z2359⟩,⟨⟨(R u71 Z312 71),Z3472,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z4060,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u51 (R u43 Z1763 43) 51),(R Z2484 u128 128)⟩,⟨⟨Z527,Z3707,Z527,Z527⟩,Z1269,(R u7 Z1973 7),Z2706⟩,⟨⟨(R u70 Z676 70),Z3866,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1430,(R u43 Z2188 43),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3321,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u51 Z905 51),Z3982,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u96 Z1630 96),Z2379⟩,⟨⟨(R u1 Z377 1),Z3522,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1110,Z4121,Z1110,Z1110⟩,(R u100 Z1851 100),(R u121 Z2523 121)⟩,⟨⟨Z560,Z3746,Z560,Z560⟩,Z1296,(R (R Z2034 u36 36) u56 56),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3888,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1465,(R Z2272 u107 107),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z4010,Z978,Z978⟩,(R u1 Z1659 1),(R u43 Z2399 43)⟩,⟨⟨Z424,Z3585,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4152,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,Z2571⟩,⟨⟨Z599,Z3786,Z599,Z599⟩,(R u91 Z1369 91),(R u57 (R u43 Z2080 43) 57),(R u120 Z2782 120)⟩,⟨⟨(R u96 Z777 96),Z3912,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1505 u32 32),Z2309,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3424,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4032,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1710,Z2439⟩,⟨⟨Z459,Z3629,Z459,Z459⟩,Z1216,(R u70 Z1938 70),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u6 Z638 6),Z3824,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 (R u91 Z1406 91) 96),(R (R Z2141 u44 44) u58 58),(R u51 Z2817 51)⟩,⟨⟨(R u65 Z830 65),Z3938,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2336,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3260 u125 125) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3966,Z880,Z880⟩,Z1576,Z2363⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3483,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z4081,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1833 100),Z2488⟩,⟨⟨Z532,Z3713,Z532,Z532⟩,Z1274,(R u7 Z1978 7),Z2713⟩,⟨⟨(R u7 Z688 7),Z3875,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1439,(R (R (R u43 Z2195 43) u44 44) u59 59),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3328,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z926 91),Z3988,(R u91 Z926 91),(R u91 Z926 91)⟩,(R (R u96 Z1637 96) u128 128),(R u43 Z2383 43)⟩,⟨⟨(R u1 Z385 1),Z3550,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1122 7),Z4135,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1866,Z2541⟩,⟨⟨Z569,Z3758,Z569,Z569⟩,Z1316,(R u120 Z2045 120),Z2758⟩,⟨⟨(R u71 Z727 71),Z3898,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),Z2283,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3382,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z4014,Z999,Z999⟩,(R u65 Z1675 65),Z2411⟩,⟨⟨Z434,Z3595,Z434,Z434⟩,⟨Z1158,Z4165,Z1158,Z1158⟩,Z1905,Z2586⟩,⟨⟨Z609,Z3801,Z609,Z609⟩,(R u91 Z1373 91),(R u121 Z2098 121),Z2786⟩,⟨⟨Z792,Z3922,Z792,Z792⟩,(R u96 Z1511 96),(R Z2323 u125 125),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3432,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4040,Z1034,Z1034⟩,(R u100 Z1720 100),Z2459⟩,⟨⟨Z468,Z3637,Z468,Z468⟩,(R u57 Z1234 57),(R u70 Z1946 70),(R u120 Z2684 120)⟩,⟨⟨(R u6 Z647 6),Z3837,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1410 91),Z2152,Z2821⟩,⟨⟨(R u65 Z837 65),Z3942,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1550,Z2341,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3219,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,Z3947,Z854,Z854⟩,(R u96 Z1563 96),Z2348⟩,⟨⟨(R u71 Z301 71),Z3441,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z4047,Z1043,Z1043⟩,(R u100 Z1730 100),Z2465⟩,⟨⟨(R u43 Z478 43),Z3666,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u121 Z1251 121),Z1952,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u70 Z661 70),Z3858,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,Z2165,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3270,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3975,Z892,Z892⟩,(R u96 Z1616 96),Z2369⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3501,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4088,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1839 100),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z551 u44 44),Z3721,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1283,(R u71 Z1999 71),Z2732⟩,⟨⟨(R u7 Z700 7),Z3880,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1452 u61 61),(R u100 Z2263 100),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3339,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,Z3999,Z954,Z954⟩,(R u1 Z1647 1),Z2390⟩,⟨⟨(R u65 Z402 65),Z3566,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1130 7),Z4142,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1880,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z577,Z3775,Z577,Z577⟩,(R Z1321 u122 122),Z2064,Z2770⟩,⟨⟨Z739,Z3903,Z739,Z739⟩,Z1487,(R Z2300 u61 61),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3390,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z4023,Z1004,Z1004⟩,(R u65 Z1684 65),Z2424⟩,⟨⟨Z446,Z3606,Z446,Z446⟩,(R u96 Z1194 96),(R u6 Z1918 6),(R Z2593 u122 122)⟩,⟨⟨Z619,Z3811,Z619,Z619⟩,Z1391,Z2117,(R u120 Z2792 120)⟩,⟨⟨(R u1 Z806 1),Z3929,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,Z2329,Z3172⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3233 u59 59) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3957,Z863,Z863⟩,(R u96 (R u91 Z1567 91) 96),Z2356⟩,⟨⟨(R u71 Z309 71),Z3469,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z4055,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1744,Z2476⟩,⟨⟨(R u91 Z506 91),Z3689,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1967 7),Z2700⟩,⟨⟨(R u70 Z670 70),Z3862,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1420 96),(R Z2169 u122 122),Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3318,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z897,Z3979,Z897,Z897⟩,(R u96 Z1624 96),Z2376⟩,⟨⟨(R u1 Z370 1),Z3517,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z4116,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1848 100),(R u57 Z2506 57)⟩,⟨⟨Z556,Z3737,Z556,Z556⟩,(R Z1293 u58 58),(R u71 Z2004 71),Z2745⟩,⟨⟨(R u7 Z706 7),Z3884,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,(R u100 Z2267 100),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3353,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z975 u52 52),Z4005,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1655 1),(R u43 Z2395 43)⟩,⟨⟨(R u65 Z412 65),Z3581,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1146 71),Z4148,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z583,Z3782,Z583,Z583⟩,(R u91 Z1365 91),(R u57 Z2074 57),(R Z2777 u56 56)⟩,⟨⟨(R Z763 u32 32),Z3907,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1499,Z2304,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3415,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1019,Z4029,Z1019,Z1019⟩,Z1698,(R Z2433 u107 107)⟩,⟨⟨Z453,Z3613,Z453,Z453⟩,(R u120 Z1202 120),(R u6 Z1924 6),(R u51 Z2613 51)⟩,⟨⟨(R Z628 u69 69),Z3818,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1403 91),Z2135,Z2797⟩,⟨⟨(R u65 Z821 65),Z3935,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1522 96),Z2333,(R (R Z3179 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3257,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z3963,Z873,Z873⟩,(R u91 Z1572 91),Z2360⟩,⟨⟨(R u71 Z313 71),Z3473,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z4061,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1773 100),(R Z2485 u128 128)⟩,⟨⟨Z528,Z3708,Z528,Z528⟩,Z1270,(R u7 Z1974 7),Z2707⟩,⟨⟨(R u70 Z677 70),Z3868,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1431,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u120 Z2889 120)⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨(R u51 Z911 51),Z3983,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u96 Z1634 96),Z2380⟩,⟨⟨(R u1 Z379 1),Z3524,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4122,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,(R u121 Z2531 121)⟩,⟨⟨Z563,Z3749,Z563,Z563⟩,Z1306,(R u100 Z2038 100),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3895,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,Z2276,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z984,Z4011,Z984,Z984⟩,Z1661,(R u43 Z2401 43)⟩,⟨⟨Z425,Z3589,Z425,Z425⟩,⟨(R u71 Z1153 71),Z4159,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,Z2573⟩,⟨⟨(R Z601 u5 5),Z3787,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1370 91),(R u57 Z2081 57),(R u120 Z2783 120)⟩,⟨⟨(R u96 Z781 96),Z3917,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1508 96),Z2311,(R (R (R Z3078 u44 44) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3425,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1028 u5 5),Z4034,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1715 u36 36),(R Z2456 u44 44)⟩,⟨⟨Z460,Z3632,Z460,Z460⟩,(R u57 Z1223 57),(R u70 Z1940 70),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z641 6),Z3830,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 (R u91 Z1407 91) 96),(R Z2142 u58 58),(R u51 Z2818 51)⟩,⟨⟨(R u65 Z832 65),Z3939,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1532,Z2337,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3261 u125 125) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z3969,Z882,Z882⟩,(R u91 Z1578 91),Z2365⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3486,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z4082,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1834 100),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z533,Z3715,Z533,Z533⟩,Z1275,(R u71 Z1991 71),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z691 7),Z3876,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1440,(R (R u43 Z2196 43) u59 59),(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3331,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z929 91),Z3993,(R u91 Z929 91),(R u91 Z929 91)⟩,(R (R u96 Z1638 96) u128 128),Z2385⟩,⟨⟨(R u1 Z386 1),Z3555,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1124 7),Z4137,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1869,Z2547⟩,⟨⟨Z572,Z3759,Z572,Z572⟩,(R Z1317 u122 122),(R u100 Z2048 100),Z2759⟩,⟨⟨(R u71 Z729 71),Z3899,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),Z2287,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3384,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z4015,Z1000,Z1000⟩,(R u65 Z1676 65),Z2412⟩,⟨⟨Z437,Z3596,Z437,Z437⟩,⟨Z1163,Z4166,Z1163,Z1163⟩,(R u6 Z1909 6),(R Z2588 u122 122)⟩,⟨⟨Z610,Z3803,Z610,Z610⟩,(R u91 Z1374 91),(R u121 Z2100 121),Z2787⟩,⟨⟨(R u1 Z798 1),Z3923,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,(R Z2325 u125 125),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3433,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1035,Z4041,Z1035,Z1035⟩,(R u100 Z1721 100),(R Z2460 u44 44)⟩,⟨⟨Z469,Z3641,Z469,Z469⟩,(R u57 Z1235 57),(R u70 Z1947 70),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u6 Z648 6),Z3839,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1411 91),Z2154,(R u51 Z2823 51)⟩,⟨⟨Z840,Z3943,Z840,Z840⟩,(R (R Z1555 u27 27) u32 32),Z2342,(R (R Z3208 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3221,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3948,Z856,Z856⟩,(R u96 Z1564 96),Z2351⟩,⟨⟨(R u71 Z302 71),Z3443,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z4049,Z1045,Z1045⟩,(R u100 Z1731 100),Z2468⟩,⟨⟨(R u43 Z481 43),Z3668,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u121 Z1252 121),Z1958,(R u120 Z2691 120)⟩,⟨⟨(R u70 Z664 70),Z3859,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,(R Z2166 u122 122),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3276,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3976,Z894,Z894⟩,(R u96 Z1618 96),Z2371⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3509,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4089,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1842 100),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z552 u44 44),Z3722,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1286,(R u71 Z2000 71),Z2733⟩,⟨⟨(R u7 Z701 7),Z3881,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),(R u100 Z2264 100),(R u120 Z2908 120)⟩⟩,⟨⟨⟨Z141,Z3341,Z141,Z141⟩,⟨Z972,Z4000,Z972,Z972⟩,(R u1 Z1649 1),Z2392⟩,⟨⟨(R u65 Z403 65),Z3568,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1139 71),Z4144,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1881,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z578,Z3776,Z578,Z578⟩,(R u91 Z1349 91),(R u57 (R u43 Z2067 43) 57),Z2771⟩,⟨⟨Z746,Z3904,Z746,Z746⟩,Z1488,(R Z2301 u61 61),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3410,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1006,Z4024,Z1006,Z1006⟩,(R u65 Z1685 65),(R Z2429 u107 107)⟩,⟨⟨Z448,Z3609,Z448,Z448⟩,(R u120 Z1196 120),(R u6 Z1920 6),(R u51 Z2606 51)⟩,⟨⟨Z622,Z3813,Z622,Z622⟩,Z1395,Z2122,(R u120 Z2793 120)⟩,⟨⟨(R u1 Z808 1),Z3930,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1518 96),Z2330,Z3173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3234 u59 59) u61 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3958,Z868,Z868⟩,(R u96 Z1569 96),Z2357⟩,⟨⟨(R u71 Z310 71),Z3470,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4056,Z1057,Z1057⟩,Z1746,(R Z2482 u128 128)⟩,⟨⟨(R u91 Z512 91),Z3690,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 Z1260 121),(R u7 Z1968 7),Z2703⟩,⟨⟨(R u70 Z673 70),Z3863,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,(R u43 Z2181 43),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3319,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3980,Z898,Z898⟩,(R u96 Z1625 96),Z2377⟩,⟨⟨(R u1 Z373 1),Z3519,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),Z4118,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1849 100),(R u121 Z2519 121)⟩,⟨⟨Z557,Z3739,Z557,Z557⟩,(R Z1294 u58 58),Z2005,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3885,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,Z2268,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z188,Z3372,Z188,Z188⟩,⟨(R Z976 u52 52),Z4006,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1656 1),Z2396⟩,⟨⟨Z417,Z3582,Z417,Z417⟩,⟨(R u71 Z1148 71),Z4150,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,Z2568⟩,⟨⟨Z590,Z3783,Z590,Z590⟩,(R u91 Z1367 91),(R u57 (R u43 Z2076 43) 57),(R u120 Z2780 120)⟩,⟨⟨(R u96 Z771 96),Z3908,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1500,Z2306,(R (R (R Z3074 u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3417,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4030,Z1022,Z1022⟩,Z1699,(R Z2434 u107 107)⟩,⟨⟨Z454,Z3620,Z454,Z454⟩,(R u120 (R u96 Z1204 96) 120),(R u6 Z1925 6),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z633,Z3820,Z633,Z633⟩,(R u91 Z1404 91),(R (R Z2138 u44 44) u58 58),Z2804⟩,⟨⟨(R u65 Z824 65),Z3936,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1523 96),Z2334,(R (R Z3180 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3258 u125 125) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z3964,Z875,Z875⟩,(R u91 Z1573 91),Z2361⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3477,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z4062,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1798 u107 107) u115 115),(R Z2486 u128 128)⟩,⟨⟨Z529,Z3710,Z529,Z529⟩,Z1271,(R u7 Z1976 7),Z2710⟩,⟨⟨(R u70 Z679 70),Z3873,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1433,(R (R (R u43 Z2193 43) u44 44) u59 59),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3325,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z919 u27 27),Z3984,(R Z919 u27 27),(R Z919 u27 27)⟩,(R (R u96 Z1635 96) u128 128),Z2381⟩,⟨⟨(R u1 Z382 1),Z3545,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1118 7),Z4132,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1858,(R u121 Z2532 121)⟩,⟨⟨Z565,Z3756,Z565,Z565⟩,Z1307,(R u100 Z2042 100),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3896,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1476 u125 125),Z2280,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3378,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z986,Z4012,Z986,Z986⟩,(R u65 Z1670 65),Z2406⟩,⟨⟨Z431,Z3591,Z431,Z431⟩,⟨(R u71 Z1155 71),Z4160,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),Z2579⟩,⟨⟨(R Z602 u5 5),Z3789,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1371 91),(R u57 Z2083 57),Z2784⟩,⟨⟨(R u96 Z784 96),Z3918,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1509 96),Z2315,Z3087⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3427,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1031,Z4037,Z1031,Z1031⟩,(R Z1716 u36 36),(R Z2457 u44 44)⟩,⟨⟨Z463,Z3633,Z463,Z463⟩,(R u57 Z1225 57),(R u70 Z1941 70),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3833,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 (R u91 Z1408 91) 96),(R (R Z2143 u44 44) u58 58),(R u51 Z2819 51)⟩,⟨⟨(R u65 Z834 65),Z3940,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1534,Z2339,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3263 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3970,Z884,Z884⟩,(R u91 Z1579 91),Z2366⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3488,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z4083,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1836 100),(R u57 Z2493 57)⟩,⟨⟨Z538,Z3716,Z538,Z538⟩,Z1277,(R u71 Z1993 71),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z694 7),Z3877,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1445,(R u100 Z2260 100),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3333,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z935 91),Z3994,(R u91 Z935 91),(R u91 Z935 91)⟩,(R (R u96 Z1639 96) u128 128),(R u43 Z2387 43)⟩,⟨⟨Z391,Z3560,Z391,Z391⟩,⟨(R u7 Z1126 7),Z4138,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1874 u5 5),Z2548⟩,⟨⟨Z574,Z3760,Z574,Z574⟩,(R Z1318 u122 122),(R u120 (R u100 Z2049 100) 120),Z2760⟩,⟨⟨(R u71 Z730 71),Z3900,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1480 u125 125),Z2289,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3385,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4016,Z1001,Z1001⟩,(R u65 Z1679 65),Z2416⟩,⟨⟨Z440,Z3598,Z440,Z440⟩,⟨(R (R Z1187 u32 32) u56 56),Z4167,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u6 Z1912 6),(R Z2589 u122 122)⟩,⟨⟨Z612,Z3805,Z612,Z612⟩,Z1375,(R u121 Z2107 121),Z2788⟩,⟨⟨(R u1 Z800 1),Z3924,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1513,(R Z2326 u125 125),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3434,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4043,Z1037,Z1037⟩,(R u100 Z1722 100),(R Z2461 u44 44)⟩,⟨⟨Z472,Z3661,Z472,Z472⟩,(R Z1237 u27 27),(R u70 Z1949 70),(R u120 Z2686 120)⟩,⟨⟨(R u6 Z650 6),Z3840,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1412 96),Z2156,(R u51 Z2824 51)⟩,⟨⟨Z845,Z3944,Z845,Z845⟩,(R (R Z1559 u27 27) u32 32),Z2343,(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447683 ok2447683)
