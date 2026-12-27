import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2304538 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 203416228479026) (lf 286739) (lf 286739)) (node (lf 10920724719606218145828) (lf 3441021) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9445602264933595545760) (lf 53332555817045)) (node (node (lf 17044108140563) (lf 3178761) (lf 17044108140563) (lf 17044108140563)) (node (lf 91277957943850287122169894) (lf 117661166649416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127008023109831) (lf 53332555735073)) (node (node (lf 1286173) (lf 3375413) (lf 1286173) (lf 1286173)) (lf 11437233557518980268054) (lf 1695823) (lf 128108608659657)) (node (node (lf 1008911880453079196) (lf 3490135) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 8389107771) (lf 12544200349672429731908) (lf 132507057823917))) (node (node (node (lf 368669) (lf 2072763) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 131951596797976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 105180088500219139439820828)) (node (node (lf 118208171548823) (lf 3391763) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416605737) (lf 136353669906516) (lf 35737416605737) (lf 35737416605737)) (lf 12101460473106039095304) (lf 1153045214564941984)) (node (node (lf 12684861589) (lf 3277117) (lf 12684861589) (lf 12684861589)) (lf 35737953558569) (lf 14966972619) (lf 132506789159081)) (node (node (lf 2751766563) (lf 3309923) (lf 2751766563) (lf 2751766563)) (lf 864795044787617948) (lf 12617996333166656897094) (lf 62129856897071))) (node (node (node (lf 1204243) (lf 141304224653533) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 102266795671606) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907571876035) (lf 139103322218653)) (node (node (lf 84628054252200188107210760) (lf 3244315) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1080969475564880044) (lf 1785946) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 58829979639883) (lf 59930162520101)) (node (node (lf 12819112095) (lf 3227973) (lf 12819112095) (lf 12819112095)) (lf 106115288719529) (lf 12396716473473078771788) (lf 13355938164705535475754)) (node (node (lf 1368103) (lf 3457387) (lf 1368103) (lf 1368103)) (lf 11732412989545260630046) (lf 66526963769431) (lf 1076488969238724782))) (node (node (node (lf 1946329107) (lf 1157561459784024256) (lf 1946329107) (lf 1946329107)) (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 52232909938719)) (node (node (lf 32437673631771) (lf 3309863) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094058517) (lf 136354877866086) (lf 4094058517) (lf 4094058517)) (lf 5436448837) (lf 61029808136231)) (node (node (lf 53330676293661) (lf 3490125) (lf 53330676293661) (lf 53330676293661)) (lf 34638710399019) (lf 5704933395) (lf 62129722662989)) (node (node (lf 127005875314855) (lf 3473779) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238511067168) (lf 52233044189267) (lf 132507057856721)))) (node (node (node (node (lf 1597587) (lf 206716306915384) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218129416) (lf 3383707) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1597507) (lf 51133398294605)) (node (node (lf 47832447000599) (lf 3195149) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 128656283091016) (lf 16040468655) (lf 16040468655)) (lf 1035945575865442498) (lf 12986944728738332016672)) (node (node (lf 4093911069) (lf 3506485) (lf 4093911069) (lf 4093911069)) (lf 101717107859607) (lf 7449747535) (lf 132506789404841)) (node (node (lf 2885984291) (lf 3440987) (lf 2885984291) (lf 2885984291)) (lf 4362575901) (lf 12544200349672429617172) (lf 139104127590573))) (node (node (node (lf 1417373) (lf 138554170359994) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 100066832859176) (lf 58827831861283) (lf 58827831861283)) (lf 55530236715075) (lf 123709890977997)) (node (node (lf 118209782145171) (lf 3277077) (lf 118209782145171) (lf 118209782145171)) (node (lf 11215908654132681343016) (lf 123159664394326) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 110514274869385) (lf 6913040483)) (node (node (lf 1302559) (lf 3309887) (lf 1302559) (lf 1302559)) (lf 66524279136297) (lf 16040845519) (lf 8855486620552901755048)) (node (node (lf 3020234789) (lf 3457381) (lf 3020234789) (lf 3020234789)) (lf 1135012671898615964) (lf 12617996332616565440534) (lf 13503516619794991923246))) (node (node (node (lf 5570207763) (lf 141304224751809) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 123157516910646) (lf 3020251173) (lf 3020251173)) (lf 117111747322053) (lf 8265136760400524181660)) (node (node (lf 101715094462613) (lf 3211553) (lf 101715094462613) (lf 101715094462613)) (node (lf 483379) (lf 131956428636256) (lf 483379) (lf 483379)) (lf 12175328519692063703115) (lf 1603340847750594596)) (node (node (lf 14966579355) (lf 3227975) (lf 14966579355) (lf 14966579355)) (lf 136901614297257) (lf 132506252353743) (lf 1071986469458493610)) (node (node (lf 56628003282983) (lf 3309935) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372719) (lf 66526426882073) (lf 1657386792662171696))) (node (node (node (lf 5704458261) (lf 3219847) (lf 5704458261) (lf 5704458261)) (node (lf 15906349229) (lf 138550948364346) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 50031738740763) (lf 3457321) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825508373) (lf 136355146301546) (lf 3825508373) (lf 3825508373)) (lf 7315497029) (lf 1612349146650951718)) (node (node (lf 10625756967207516225564) (lf 3342673) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 11584834534455804051482) (lf 6107586627) (lf 68726792429645)) (node (node (lf 127005875364007) (lf 3375481) (lf 127005875364007) (lf 127005875364007)) (lf 106115691389105) (lf 50033349713947) (lf 141303419314385)))) (node (node (node (node (lf 40134926082057) (lf 17181909224) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 105563317338136) (lf 128105521160359) (lf 128105521160359)) (lf 6644342851) (lf 68725718605853)) (node (node (lf 47832447049751) (lf 3326221) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226791) (lf 1638472) (lf 12819226791) (lf 12819226791)) (lf 40136939708425) (lf 123710025212065)) (node (node (lf 6241624093) (lf 3424567) (lf 6241624093) (lf 6241624093)) (lf 101167352037526) (lf 7449731143) (lf 136905372803301)) (node (node (lf 3422871587) (lf 3318163) (lf 3422871587) (lf 3422871587)) (lf 8389107757) (lf 14765695124) (lf 9298240007368015970476))) (node (node (node (lf 385055) (lf 208915598770236) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 116559507521576) (lf 96218878664867) (lf 96218878664867)) (lf 46734412161093) (lf 139103053766869)) (node (node (lf 963870386419851410) (lf 3277079) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106114751783081) (lf 131955757547606) (lf 106114751783081) (lf 106114751783081)) (lf 1044949476249747652) (lf 7181492323)) (node (node (lf 2080595991) (lf 3440961) (lf 2080595991) (lf 2080595991)) (lf 8120705081) (lf 53331750412361) (lf 1925227)) (node (node (lf 10773348923201055662114) (lf 3408231) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356244511) (lf 14430027926) (lf 132507192058063))) (node (node (node (lf 5570256915) (lf 141303956250849) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 138550679928886) (lf 7315267629) (lf 7315267629)) (lf 954875284611965122) (lf 9298167940976408625308)) (node (node (lf 6789122479188201341064) (lf 3457315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405347) (lf 126459138850916) (lf 3691405347) (lf 3691405347)) (lf 1053955576194228418) (lf 130307766132933)) (node (node (lf 8191210140627843104918) (lf 3424585) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184537) (lf 132506252353737) (lf 62129722712141)) (node (node (lf 10846928735012546469922) (lf 3441009) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 864796144299327662) (lf 66526426865737) (lf 1657386792527724592))) (node (node (node (lf 117108257235091) (lf 3326211) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 117660629778496) (lf 3288719399) (lf 3288719399)) (lf 118210990497987) (lf 1008928926708908190)) (node (node (lf 87421711769747) (lf 3244331) (lf 87421711769747) (lf 87421711769747)) (node (lf 1387139474911428628) (lf 138554572243056) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 13758980293) (lf 131407143297191)) (node (node (lf 123705863954585) (lf 3424597) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 48933972369477) (lf 139104396091627)) (node (node (lf 1035927981531652258) (lf 3473785) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 141300197744801) (lf 12765561280206010400794) (lf 9445818464107210014896)))) (node (node (node (node (lf 110512261243017) (lf 140754200363192) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 123155503644696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644392003) (lf 68725987057741)) (node (node (lf 87421443301523) (lf 3260687) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (lf 12101460473106039095364) (lf 141302345474257)) (node (node (lf 14832345243) (lf 3359035) (lf 14832345243) (lf 14832345243)) (lf 4362543159) (lf 14027448519) (lf 136904835899561)) (node (node (lf 11476967587) (lf 3473761) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 1761367) (lf 62129856929895))) (node (node (node (lf 1433759) (lf 17249050861) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 131952670539816) (lf 102816082649251) (lf 102816082649251)) (lf 11953868503918762827842) (lf 123709890928845)) (node (node (lf 48929945346069) (lf 3473689) (lf 48929945346069) (lf 48929945346069)) (node (lf 132504104607917) (lf 123159932829786) (lf 132504104607917) (lf 132504104607917)) (lf 1044949476249747592) (lf 7181459491)) (node (node (lf 6375596055) (lf 3547567) (lf 6375596055) (lf 6375596055)) (lf 35737953443865) (lf 62127843418185) (lf 61030076801099)) (node (node (lf 125905692598437) (lf 3539303) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 48934106603593) (lf 1080995317913796814))) (node (node (node (lf 10403111059) (lf 1157563659344281824) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 116560715481146) (lf 11879686315) (lf 11879686315)) (lf 1026937276964864197) (lf 53332690034719)) (node (node (lf 828750302635278472) (lf 3227941) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094107699) (lf 138553766936676) (lf 4094107699) (lf 4094107699)) (lf 5436448843) (lf 127558718357668)) (node (node (lf 53328528793625) (lf 3162443) (lf 53328528793625) (lf 53328528793625)) (lf 1116998273120780440) (lf 1080987069898653896) (lf 59930565189677)) (node (node (lf 100616656707747) (lf 3539313) (lf 100616656707747) (lf 100616656707747)) (lf 1581121) (lf 53332287234073) (lf 141303419363561))) (node (node (node (lf 954848893111279762) (lf 3482023) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449468971) (lf 136352327729216) (lf 7449468971) (lf 7449468971)) (lf 127008023060679) (lf 53332690051161)) (node (node (lf 102815008776339) (lf 3178801) (lf 102815008776339) (lf 102815008776339)) (node (lf 30239992635415) (lf 2064508) (lf 30239992635415) (lf 30239992635415)) (lf 15906513101) (lf 127558852591782)) (node (node (lf 123708011454621) (lf 3359063) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026781) (lf 46734814781461) (lf 130307900350669)) (node (node (lf 26940786663433) (lf 3219847) (lf 26940786663433) (lf 26940786663433)) (lf 106115288670369) (lf 14967070923) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 548883) (lf 2039929) (lf 548883) (lf 548883)) (node (lf 10920688686960707141640) (lf 3473789) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9445602264933595480224) (lf 53332555817037)) (node (node (lf 47830433718291) (lf 3211529) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 123158724870216) (lf 11879702699) (lf 11879702699)) (lf 963883583378350274) (lf 12986944728738600517712)) (node (node (lf 1946378261) (lf 3391797) (lf 1946378261) (lf 1946378261)) (lf 11437260579116744491030) (lf 5436465227) (lf 128108608659625)) (node (node (lf 1008911880453062808) (lf 3539287) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 68723570860077) (lf 12544200349672429731860) (lf 139104396091597))) (node (node (node (lf 630813) (lf 1925339) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 136349643374616) (lf 1400875) (lf 1400875)) (lf 111063963566275) (lf 105181121531399715726917660)) (node (node (lf 118209782161559) (lf 3490067) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695672361) (lf 138552693194836) (lf 62125695672361) (lf 62125695672361)) (lf 12101460473106039078920) (lf 9445746397716005126304)) (node (node (lf 14832345237) (lf 3162431) (lf 14832345237) (lf 14832345237)) (lf 35737953558553) (lf 16040714443) (lf 136904835670185)) (node (node (lf 55528088969251) (lf 3375461) (lf 55528088969251) (lf 55528088969251)) (lf 1135012671898730668) (lf 12617996333166656897046) (lf 61030076833871))) (node (node (node (lf 1543675923) (lf 1153060608667254972) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 105565330604086) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747289283) (lf 139103053717709)) (node (node (lf 84628054252200188107194376) (lf 3277083) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1080969475564880040) (lf 125359358771296) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 58829979607107) (lf 55531981545509)) (node (node (lf 14966595743) (lf 3342661) (lf 14966595743) (lf 14966595743)) (lf 106115288719513) (lf 114912858317001) (lf 13355938164705535279146)) (node (node (lf 25841275035683) (lf 3342701) (lf 25841275035683) (lf 25841275035683)) (lf 106115691405495) (lf 53332287348761) (lf 1974385))) (node (node (node (lf 5704425491) (lf 3162371) (lf 5704425491) (lf 5704425491)) (node (lf 15906250925) (lf 128655343566906) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 123710025195735)) (node (node (lf 50029859676187) (lf 3375401) (lf 50029859676187) (lf 50029859676187)) (node (lf 3422855189) (lf 138553901154406) (lf 3422855189) (lf 3422855189)) (lf 6241787981) (lf 1612349146651181126)) (node (node (lf 53330676293657) (lf 3408207) (lf 53330676293657) (lf 53330676293657)) (lf 34638710399003) (lf 6107619411) (lf 62129722662957)) (node (node (lf 100617059360931) (lf 3506547) (lf 100617059360931) (lf 100617059360931)) (lf 11806208974138999439392) (lf 51133398278219) (lf 141303419347153)))) (node (node (node (node (lf 1597603) (lf 206716306915384) (lf 1597603) (lf 1597603)) (node (lf 101716168335525) (lf 92369177608216) (lf 101716168335525) (lf 101716168335525)) (lf 4765294659) (lf 68725718605909)) (node (node (lf 30238650327059) (lf 3244301) (lf 30238650327059) (lf 30238650327059)) (node (lf 11745452199) (lf 131954818023496) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 12986944727638820388896)) (node (node (lf 6241394717) (lf 3522869) (lf 6241394717) (lf 6241394717)) (lf 105015642742935) (lf 5302214727) (lf 136904835915977)) (node (node (lf 3422855203) (lf 3490139) (lf 3422855203) (lf 3422855203)) (lf 8389140541) (lf 121510330671253) (lf 9298240007368016167116))) (node (node (node (lf 1679517) (lf 2072701) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 102265856147496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412128323) (lf 139103322218715)) (node (node (lf 118209782210711) (lf 3162391) (lf 118209782210711) (lf 118209782210711)) (node (lf 11216124826914795126824) (lf 125358687682646) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 128106595147913) (lf 7181475939)) (node (node (lf 2214846487) (lf 3350935) (lf 2214846487) (lf 2214846487)) (lf 66524279136281) (lf 8781650092566125297862) (lf 9150634525732254580904)) (node (node (lf 55528357437477) (lf 3506533) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 122609976533143) (lf 132507192090855))) (node (node (node (lf 1812127763) (lf 141304224686305) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 126456051843126) (lf 7315234859) (lf 7315234859)) (lf 125907840344261) (lf 9298167940976811344028)) (node (node (lf 101715631349911) (lf 3244321) (lf 101715631349911) (lf 101715631349911)) (node (lf 417827) (lf 136354475212896) (lf 417827) (lf 417827)) (lf 120410416455883) (lf 1603336999258325028)) (node (node (lf 12819095703) (lf 3342663) (lf 12819095703) (lf 12819095703)) (lf 136901614297241) (lf 123709085556937) (lf 1941613)) (node (node (lf 56628540153895) (lf 3342703) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372703) (lf 53332287332425) (lf 13577312605488510795824))) (node (node (node (lf 5704491029) (lf 3227907) (lf 5704491029) (lf 5704491029)) (node (lf 8707709976289488486564) (lf 1523770) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027664488512367419458) (lf 123710025162911)) (node (node (lf 50031738707987) (lf 3506473) (lf 50031738707987) (lf 50031738707987)) (node (lf 4093943829) (lf 138554169589866) (lf 4093943829) (lf 4093943829)) (lf 7315628109) (lf 131407277777095)) (node (node (lf 106113677910173) (lf 3342675) (lf 106113677910173) (lf 106113677910173)) (lf 11584834534455803985946) (lf 6107586579) (lf 68726792429613)) (node (node (lf 819750800968704162) (lf 3408249) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691389089) (lf 12765570287955625001034) (lf 141303419314353)))) (node (node (node (node (lf 145138219417609) (lf 140754200363192) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318121808009) (lf 109961363914776) (lf 97318121808009) (lf 97318121808009)) (lf 5033746499) (lf 53332555767885)) (node (node (lf 10256632915856673923090) (lf 3162383) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 16040452263) (lf 117661971955796) (lf 16040452263) (lf 16040452263)) (lf 48933703852103) (lf 141302345490641)) (node (node (lf 85837127663781805736280084) (lf 3473719) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855785096552431766) (lf 7449862223) (lf 132506789388489)) (node (node (lf 6644129827) (lf 3375457) (lf 6644129827) (lf 6644129827)) (lf 8389107741) (lf 14295793812) (lf 9298226494919463764140))) (node (node (node (lf 647199) (lf 208915598639164) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 117659019165736) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 121510733455517)) (node (node (lf 1253401) (lf 3375385) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 136353804124246) (lf 132503030849705) (lf 132503030849705)) (lf 936859236700815496) (lf 6913024067)) (node (node (lf 4228112411) (lf 3473729) (lf 4228112411) (lf 4228112411)) (lf 3825541145) (lf 62127843434569) (lf 61030211084363)) (node (node (lf 95119098552483) (lf 3424615) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 122060220711062) (lf 132507192058031))) (node (node (node (lf 82814444134824463330082835) (lf 141303956250817) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009381) (lf 1490998) (lf 4094009381) (lf 4094009381)) (lf 1026932878649893058) (lf 1826911)) (node (node (lf 720660063086346376) (lf 3522851) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691405331) (lf 128658162139236) (lf 3691405331) (lf 3691405331)) (lf 1053962173398221003) (lf 128108474179749)) (node (node (lf 1318945) (lf 3457353) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 1008921229322191048) (lf 62129722712109)) (node (node (lf 10847144907794660253730) (lf 3457393) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 864796144299327646) (lf 48933972287513) (lf 141303419363565))) (node (node (node (lf 117108525670547) (lf 3350935) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 119859653066816) (lf 4228259887) (lf 4228259887)) (lf 127007083520195) (lf 1008928926440472734)) (node (node (lf 102815008792731) (lf 3309867) (lf 102815008792731) (lf 102815008792731)) (node (lf 1387141673934684180) (lf 1966192) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 14832738507) (lf 130857454854342)) (node (node (lf 123708011454623) (lf 3473749) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 48933972369429) (lf 132507057873101)) (node (node (lf 1384489) (lf 3506553) (lf 1384489) (lf 1384489)) (lf 106115557171377) (lf 12765570287405265141786) (lf 8892402629997261095088)))) (node (node (node (node (lf 11275534473) (lf 140754200363192) (lf 11275534473) (lf 11275534473)) (node (lf 8560081976655523119240) (lf 125354526933016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97322144410151951708749891) (lf 68725987057693)) (node (node (lf 100615582834835) (lf 3293455) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416622121) (lf 126458065109076) (lf 35737416622121) (lf 35737416622121)) (lf 99135164195684672269221896) (lf 123709890896033)) (node (node (lf 10805813397) (lf 3391803) (lf 10805813397) (lf 10805813397)) (lf 3825655849) (lf 14966989007) (lf 128108474212521)) (node (node (lf 11476983971) (lf 3490145) (lf 11476983971) (lf 11476983971)) (lf 139101174472891) (lf 48934106587207) (lf 62129856929871))) (node (node (node (lf 1695903) (lf 17249050845) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 136350717116456) (lf 129204361715875) (lf 129204361715875)) (lf 11953940561512800755778) (lf 139103322218709)) (node (node (lf 18143619751945) (lf 3490073) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607913) (lf 126458467762266) (lf 132504104607913) (lf 132504104607913)) (lf 1044949476249731208) (lf 106993846205060452603936802)) (node (node (lf 6375858207) (lf 3359043) (lf 6375858207) (lf 6375858207)) (lf 66524816023593) (lf 62128917192781) (lf 61030076801067)) (node (node (lf 94569275629730) (lf 3359083) (lf 94569275629730) (lf 94569275629730)) (lf 11732417495893935570974) (lf 66526426882133) (lf 1080995317913796782))) (node (node (node (lf 84672462880915) (lf 1157563659344281792) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 117660227125306) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 53332690001999)) (node (node (lf 828750302635262088) (lf 3309861) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3825623077) (lf 1867876) (lf 3825623077) (lf 3825623077)) (lf 5167996997) (lf 129757741613220)) (node (node (lf 53330676293663) (lf 3260747) (lf 53330676293663) (lf 53330676293663)) (lf 1116994424628641944) (lf 5839167571) (lf 68726792478797)) (node (node (lf 127004935774371) (lf 3359091) (lf 127004935774371) (lf 127004935774371)) (lf 35738356162593) (lf 66526963769369) (lf 141303419363537))) (node (node (node (lf 116558702747794) (lf 3514795) (lf 116558702747794) (lf 116558702747794)) (node (lf 4228243495) (lf 138551351017536) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 53332690018385)) (node (node (lf 120407194820755) (lf 3211569) (lf 120407194820755) (lf 120407194820755)) (lf 34638307581975) (lf 14832738501) (lf 130857387475110)) (node (node (lf 123708011454617) (lf 3408215) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311931) (lf 51133264076869) (lf 130307900350637)) (node (node (lf 26940786647049) (lf 3375485) (lf 26940786647049) (lf 26940786647049)) (lf 141300197695649) (lf 14967070875) (lf 811091))))) (node (node (node (node (node (lf 141841429446674) (lf 25233924184) (lf 141841429446674) (lf 141841429446674)) (node (lf 10920724715757726105608) (lf 3506557) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9445602264933327044768) (lf 68725987057755)) (node (node (lf 30238650343447) (lf 3227913) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 125357748158536) (lf 11879702695) (lf 11879702695)) (lf 1035941177416278210) (lf 12986944728738600517664)) (node (node (lf 6241361947) (lf 3424565) (lf 6241361947) (lf 6241361947)) (lf 105015777091751) (lf 5436465223) (lf 136905372803303)) (node (node (lf 1335331) (lf 3359067) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 12544182333624451366932) (lf 139104396091565))) (node (node (node (lf 630829) (lf 1925307) (lf 630829) (lf 630829)) (node (lf 58827831877675) (lf 138548666662936) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 105181121517887267174711324)) (node (node (lf 100615985488019) (lf 3178773) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446957) (lf 1736788) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614661) (lf 1153045214564843680)) (node (node (lf 14832607389) (lf 3211583) (lf 14832607389) (lf 14832607389)) (lf 66524816023607) (lf 14966972615) (lf 9150666052579048063176)) (node (node (lf 3020202019) (lf 3391845) (lf 3020202019) (lf 3020202019)) (lf 1135012671898730652) (lf 12617969311018801217558) (lf 61030076833839))) (node (node (node (lf 1812111379) (lf 141304224751857) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (lf 125907840311491) (lf 139103053717661)) (node (node (lf 88520954929301) (lf 3490077) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080969475564863656) (lf 126458870415456) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 12175256455500821782594) (lf 59930162274341)) (node (node (lf 10671579287) (lf 3162439) (lf 10671579287) (lf 10671579287)) (lf 136902151184567) (lf 123709085573321) (lf 13355929156955920744490)) (node (node (lf 56627600613411) (lf 3162479) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 66526426882121) (lf 62129856946257))) (node (node (node (lf 1946361877) (lf 3187075) (lf 1946361877) (lf 1946361877)) (node (lf 12684992677) (lf 131953878499386) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 123710025195727)) (node (node (lf 50031738724379) (lf 3408169) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094107685) (lf 1884262) (lf 4094107685) (lf 4094107685)) (lf 7315529805) (lf 1612349146651181094)) (node (node (lf 10625612834976808796184) (lf 3178833) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 33539064487963) (lf 5839151171) (lf 68727060930637)) (node (node (lf 127005338427555) (lf 3539315) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421873) (lf 51133398278171) (lf 141303419347121)))) (node (node (node (node (lf 13020446866) (lf 206716306915384) (lf 13020446866) (lf 13020446866)) (node (lf 101716705222823) (lf 100065759117336) (lf 101716705222823) (lf 101716705222823)) (lf 5033730115) (lf 51133398294557)) (node (node (lf 47830836371475) (lf 3260685) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226795) (lf 136352864600136) (lf 12819226795) (lf 12819226795)) (lf 44535120453701) (lf 123710025212113)) (node (node (lf 4093878293) (lf 3359031) (lf 4093878293) (lf 4093878293)) (lf 104465954168998) (lf 6375989323) (lf 136904835915945)) (node (node (lf 6644080675) (lf 3277149) (lf 6644080675) (lf 6644080675)) (lf 68723839311917) (lf 14765695172) (lf 9298240007368016167084))) (node (node (node (lf 1679533) (lf 68726792364093) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 105564391079976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505150531) (lf 123709890977949)) (node (node (lf 819742003801809042) (lf 3211543) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11216124835161333678124) (lf 126458199326806) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 128107132035269) (lf 6778806339)) (node (node (lf 4228128799) (lf 3375425) (lf 4228128799) (lf 4228128799)) (lf 4362543145) (lf 1712209) (lf 9150666052579047833768)) (node (node (lf 6778331173) (lf 3539301) (lf 6778331173) (lf 6778331173)) (lf 35738356244535) (lf 14899929286) (lf 132507192090831))) (node (node (node (lf 3422740499) (lf 141304224686273) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 128655075131446) (lf 3288703013) (lf 3288703013)) (lf 125908377215173) (lf 9298167940976811278492)) (node (node (lf 101715631349909) (lf 3277089) (lf 101715631349909) (lf 101715631349909)) (node (lf 417811) (lf 138553498501216) (lf 417811) (lf 417811)) (lf 129207314800843) (lf 13134568224772871192612)) (node (node (lf 14966579351) (lf 3375433) (lf 14966579351) (lf 14966579351)) (lf 106115288604825) (lf 132505178579145) (lf 62129722712165)) (node (node (lf 56628540137507) (lf 3375473) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309487) (lf 66526963769429) (lf 13577312605488510795824))) (node (node (node (lf 10182981046451145187346) (lf 3260675) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (lf 12027736546106405347394) (lf 122610245099727)) (node (node (lf 10404224882845128286226) (lf 3522857) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1387141674337452068) (lf 1917034) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 100344827939109294114947140) (lf 131407277777063)) (node (node (lf 123705863954589) (lf 3375445) (lf 123705863954589) (lf 123705863954589)) (lf 11584825526706189451290) (lf 102157552558725185994768402) (lf 110016382146554406048989228)) (node (node (lf 1035923583082487970) (lf 3424633) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 141300197744825) (lf 12765570287955625000986) (lf 132506789224625)))) (node (node (node (node (lf 145140366901257) (lf 17181909176) (lf 145140366901257) (lf 145140366901257)) (node (lf 128105521225897) (lf 116558433779736) (lf 128105521225897) (lf 128105521225897)) (lf 5570617411) (lf 68725987057749)) (node (node (lf 10256777031044749778962) (lf 3211535) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16040583343) (lf 119860995244116) (lf 16040583343) (lf 16040583343)) (lf 44535120453641) (lf 123710025113761)) (node (node (lf 10805813403) (lf 3506487) (lf 10805813403) (lf 10805813403)) (lf 104465886920854) (lf 100949364644900102929465414) (lf 132506789388457)) (node (node (lf 87650737709102135901454371) (lf 3408225) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95509714830349899919622172) (lf 120960574849172) (lf 9298240007367613317292))) (node (node (node (lf 647215) (lf 1711436585126035516) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 126455112319016) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 139103053766861)) (node (node (lf 18143619768341) (lf 3408153) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607919) (lf 138552827412566) (lf 132504104607919) (lf 132504104607919)) (lf 8560226109437932765320) (lf 6913024035)) (node (node (lf 6375596059) (lf 3506497) (lf 6375596059) (lf 6375596059)) (lf 8120639529) (lf 62128917192783) (lf 59930565173323)) (node (node (lf 125905424130211) (lf 3457383) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211743) (lf 122060220711062) (lf 131407411994831))) (node (node (node (lf 10134659219) (lf 141303956119745) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 105565599039546) (lf 7315234853) (lf 7315234853)) (lf 1026937276696404162) (lf 53332690034775)) (node (node (lf 828750302635278484) (lf 3178789) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959840803) (lf 131956697071716) (lf 3959840803) (lf 3959840803)) (lf 1053962173263995074) (lf 129757943210180)) (node (node (lf 53328528793629) (lf 3490121) (lf 53328528793629) (lf 53328528793629)) (lf 864792845495894168) (lf 1080978823360118984) (lf 68726792478821)) (node (node (lf 10847144912193109418018) (lf 3482023) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 864796144299262110) (lf 66526426865689) (lf 132507192107217))) (node (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 126456722931776) (lf 7449485359) (lf 7449485359)) (lf 118211393167559) (lf 1004422578034032798)) (node (node (lf 120407194837147) (lf 3440943) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387141674337337364) (lf 138555109113976) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 14027432133) (lf 130857454854310)) (node (node (lf 106113677893785) (lf 3490133) (lf 106113677893785) (lf 106113677893785)) (lf 4362575931) (lf 51132995625029) (lf 132507057873069)) (node (node (lf 26940786663461) (lf 3539321) (lf 26940786663461) (lf 26940786663461)) (lf 106115557171361) (lf 14967087323) (lf 9445818464107209818288)))) (node (node (node (node (lf 13423018121) (lf 2072811) (lf 13423018121) (lf 13423018121)) (node (lf 8560118005452542083208) (lf 126454038577176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 68725718556749)) (node (node (lf 118207768879251) (lf 3326223) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695688745) (lf 128657088397396) (lf 62125695688745) (lf 62125695688745)) (lf 12101424440460528091144) (lf 1153045214564942032)) (node (node (lf 12684894365) (lf 3440955) (lf 12684894365) (lf 12684894365)) (lf 3825655833) (lf 16040730831) (lf 136905372803273)) (node (node (lf 93469629776035) (lf 3514795) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 47834326425623) (lf 62129856929839))) (node (node (node (lf 1695919) (lf 16980484285) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 138549740404776) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953940565911115702338) (lf 123709890928797)) (node (node (lf 84628054252200188107210772) (lf 3522841) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 864788446912544936) (lf 136354072559706) (lf 864788446912544936) (lf 864788446912544936)) (lf 58829979623499) (lf 1876069)) (node (node (lf 10805829787) (lf 3490115) (lf 10805829787) (lf 10805829787)) (lf 66524816023577) (lf 62128917192777) (lf 58830516477995)) (node (node (lf 125355869642914) (lf 3391851) (lf 125355869642914) (lf 125355869642914)) (lf 11732417495893935505438) (lf 48934106603545) (lf 1080995317913600174))) (node (node (node (lf 1220629) (lf 1157563659344150720) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 123157785346106) (lf 15906218155) (lf 15906218155)) (lf 47833655337027) (lf 53332690001951)) (node (node (lf 1269787) (lf 3211559) (lf 1269787) (lf 1269787)) (node (lf 3825623061) (lf 128658296356966) (lf 3825623061) (lf 3825623061)) (lf 6241755211) (lf 1062977070777794724)) (node (node (lf 35736342732825) (lf 3342667) (lf 35736342732825) (lf 35736342732825)) (lf 1116998273120665752) (lf 6107603027) (lf 68726792478765)) (node (node (lf 100617059377319) (lf 3391859) (lf 100617059377319) (lf 100617059377319)) (lf 11806208975238779568176) (lf 66526426767385) (lf 141303419363505))) (node (node (node (lf 116558702772373) (lf 3547567) (lf 116558702772373) (lf 116558702772373)) (node (lf 7449468967) (lf 1572928) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 53332689952801)) (node (node (lf 837756402579759250) (lf 3244337) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579666835947558) (lf 15906480325) (lf 132506789404901)) (node (node (lf 864779649745649816) (lf 3424599) (lf 864779649745649816) (lf 864779649745649816)) (lf 4094124077) (lf 48933972254741) (lf 139104396091621)) (node (node (lf 31338833158153) (lf 3391869) (lf 31338833158153) (lf 31338833158153)) (lf 7121298999747529801888) (lf 999920078253801626) (lf 811059))))) (node (node (node (node (node (lf 1335443) (lf 25233924152) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145800) (lf 3539325) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9445602263833815416992) (lf 53332555816989)) (node (node (lf 47830836387863) (lf 3178765) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 126457259802696) (lf 12819243183) (lf 12819243183)) (lf 1035945575462789314) (lf 12986944728738600452128)) (node (node (lf 2214830101) (lf 3473717) (lf 2214830101) (lf 2214830101)) (lf 105015777091735) (lf 6376005711) (lf 132506789404873)) (node (node (lf 2617548835) (lf 3391835) (lf 2617548835) (lf 2617548835)) (lf 4362575917) (lf 12544200348022960848916) (lf 139104127590605))) (node (node (node (lf 147339658756124) (lf 1794235) (lf 147339658756124) (lf 147339658756124)) (node (lf 58827831894059) (lf 1245208) (lf 58827831894059) (lf 58827831894059)) (lf 46734143692867) (lf 123709890978005)) (node (node (lf 118208171532435) (lf 3227925) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446953) (lf 119861129461846) (lf 62126769446953) (lf 62126769446953)) (lf 128106595147973) (lf 1153045214430625952)) (node (node (lf 8117414157133615939732) (lf 3277119) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772715033) (lf 16040714439) (lf 9150666052579048063144)) (node (node (lf 6778298403) (lf 3424613) (lf 6778298403) (lf 6778298403)) (lf 1135011022429847708) (lf 12617996333166656798742) (lf 13503521126143666798638))) (node (node (node (lf 3422724115) (lf 141304224751841) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 116560447045686) (lf 3288703019) (lf 3288703019)) (lf 125908377182403) (lf 9298167940976811344076)) (node (node (lf 84122774184073) (lf 3178785) (lf 84122774184073) (lf 84122774184073)) (node (lf 450611) (lf 128657893703776) (lf 450611) (lf 450611)) (lf 12175328513094859710530) (lf 1603340847750594628)) (node (node (lf 12819095707) (lf 3211591) (lf 12819095707) (lf 12819095707)) (lf 101717107875993) (lf 132505178595529) (lf 13355938164155175485482)) (node (node (lf 30239724216359) (lf 3285391) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405471) (lf 48934106505241) (lf 1657386792662171728))) (node (node (node (lf 46731190542357) (lf 3195139) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 136351925076026) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 123710025195679)) (node (node (lf 50029859659795) (lf 3424553) (lf 50029859659795) (lf 50029859659795)) (node (lf 4094107669) (lf 131957099724906) (lf 4094107669) (lf 4094107669)) (lf 6241755205) (lf 1612345298024710182)) (node (node (lf 10625756950164884652056) (lf 3211601) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 11584834534455804051498) (lf 5839151123) (lf 68727060930605)) (node (node (lf 127005875298467) (lf 3252619) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421857) (lf 52232909905947) (lf 132507057660081)))) (node (node (node (node (lf 1122313) (lf 141303956185273) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 102264782405656) (lf 101716168335497) (lf 101716168335497)) (lf 5570601027) (lf 68725718605901)) (node (node (lf 47832446984211) (lf 3293453) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452267) (lf 138551887888456) (lf 16040452267) (lf 16040452267)) (lf 48933166964805) (lf 141302345490653)) (node (node (lf 6241361941) (lf 3408183) (lf 6241361941) (lf 6241361941)) (lf 104465954168982) (lf 6375989319) (lf 128108608430249)) (node (node (lf 2886000675) (lf 3342685) (lf 2886000675) (lf 2886000675)) (lf 68723839311901) (lf 120960574849172) (lf 8855504637150434525356))) (node (node (node (lf 13691617436) (lf 208915598770268) (lf 13691617436) (lf 13691617436)) (node (lf 10994736881380184383522) (lf 109962437656616) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 963857191877664914) (lf 3227927) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 106114751783085) (lf 128657222615126) (lf 106114751783085) (lf 106114751783085)) (lf 128106595131529) (lf 6778806307)) (node (node (lf 6375612447) (lf 3408193) (lf 6375612447) (lf 6375612447)) (lf 4362543129) (lf 53331750412365) (lf 9150666052578913616040)) (node (node (lf 6778363941) (lf 3359079) (lf 6778363941) (lf 6778363941)) (lf 35738356244527) (lf 14899929238) (lf 132507192090799))) (node (node (node (lf 5570224147) (lf 141304224555201) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 136351656640566) (lf 4094042157) (lf 4094042157)) (lf 125908377247941) (lf 9298154428528259072156)) (node (node (lf 101715094446217) (lf 3293473) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959873587) (lf 1835104) (lf 3959873587) (lf 3959873587)) (lf 981897982156300482) (lf 1603340847750348836)) (node (node (lf 14966841503) (lf 3408201) (lf 14966841503) (lf 14966841503)) (lf 136902151184553) (lf 132506252353741) (lf 68727060930667)) (node (node (lf 56628540203047) (lf 3408241) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 53332287332377) (lf 1657386792661942320))) (node (node (node (lf 86321931657363) (lf 3293443) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 116561118134336) (lf 3288719403) (lf 3288719403)) (lf 12027736550504854511682) (lf 122610245099679)) (node (node (lf 10404368998033204142098) (lf 3162411) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1387141674337452052) (lf 136355548954736) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 14027432139) (lf 128108608413863)) (node (node (lf 106113677910169) (lf 3391829) (lf 106113677910169) (lf 106113677910169)) (lf 11584834533905444192282) (lf 1744981) (lf 132507057873125)) (node (node (lf 1035927981531660455) (lf 3449251) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115691323553) (lf 12765570287955624935450) (lf 9445818464107210014928)))) (node (node (node (node (lf 145140367032329) (lf 16712007864) (lf 145140367032329) (lf 145140367032329)) (node (lf 6789194545579406164104) (lf 117657945423896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 53332555767837)) (node (node (lf 10256777044239291965458) (lf 3244303) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8781505959783715651750) (lf 123159530176596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120437257) (lf 141302345490593)) (node (node (lf 10537361557) (lf 3522871) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 14027448523) (lf 136904835899593)) (node (node (lf 11208532131) (lf 3440993) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 120960574849172) (lf 1957999))) (node (node (node (lf 148439304618014) (lf 1711436585126035516) (lf 148439304618014) (lf 148439304618014)) (node (lf 129204227498147) (lf 128654135607336) (lf 129204227498147) (lf 129204227498147)) (lf 55531042086981) (lf 139103053766813)) (node (node (lf 13745439023113) (lf 3424537) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751766697) (lf 1753174) (lf 106114751766697) (lf 106114751766697)) (lf 1044945627757707400) (lf 7181459523)) (node (node (lf 4228112407) (lf 3522881) (lf 4228112407) (lf 4228112407)) (lf 8120639513) (lf 53331750395977) (lf 59930565173291)) (node (node (lf 125905692565667) (lf 3506535) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148527) (lf 53332287348821) (lf 131407411994799))) (node (node (node (lf 10403094675) (lf 141303419248833) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 109963645616186) (lf 7315365933) (lf 7315365933)) (lf 1026937276964839618) (lf 53332690034767)) (node (node (lf 828746454143238280) (lf 3195173) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959840787) (lf 136354743648356) (lf 3959840787) (lf 3959840787)) (lf 1679437) (lf 129757943210148)) (node (node (lf 35736342749209) (lf 3539273) (lf 35736342749209) (lf 35736342749209)) (lf 1116998273120780456) (lf 1080987069898670284) (lf 59930565189709)) (node (node (lf 96218610196643) (lf 3506545) (lf 96218610196643) (lf 96218610196643)) (lf 860289795624386718) (lf 66526963769417) (lf 132507192107185))) (node (node (node (lf 85772108734610) (lf 3449251) (lf 85772108734610) (lf 85772108734610)) (node (lf 4228243499) (lf 128655746220096) (lf 4228243499) (lf 4228243499)) (lf 127007486189767) (lf 1843297)) (node (node (lf 102814874558611) (lf 3457327) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 2031736) (lf 1499191) (lf 1499191)) (lf 14832771277) (lf 1071984270166769830)) (node (node (lf 123705863938201) (lf 3539285) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026797) (lf 51132995624981) (lf 139104127639781)) (node (node (lf 22542605918217) (lf 3187075) (lf 22542605918217) (lf 22542605918217)) (lf 106115557105825) (lf 14832853195) (lf 9445818464106941382832)))) (node (node (node (node (lf 13423149193) (lf 2072795) (lf 13423149193) (lf 13423149193)) (node (lf 8560118009301034123400) (lf 128653061865496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 68725718556701)) (node (node (lf 100615985504407) (lf 3358995) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446959) (lf 131955623329876) (lf 62126769446959) (lf 62126769446959)) (lf 12101460469257547055112) (lf 1013431976714698912)) (node (node (lf 14832378013) (lf 3522875) (lf 14832378013) (lf 14832378013)) (lf 8120639543) (lf 13893198023) (lf 136905372803241)) (node (node (lf 1351717) (lf 3539297) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 52232641372183) (lf 62129856897103))) (node (node (node (lf 13825851550) (lf 16980353213) (lf 13825851550) (lf 13825851550)) (node (lf 1053937981860438178) (lf 1376296) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111478853827) (lf 139103322218701)) (node (node (lf 84628054252196339615170568) (lf 3162395) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1080961229026328744) (lf 138553095848026) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 50033081278531) (lf 59930162520133)) (node (node (lf 10805829783) (lf 3178821) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 12396644407632502292552) (lf 13355938164705535475786)) (node (node (lf 125355869667493) (lf 3441003) (lf 125355869667493) (lf 125355869667493)) (lf 11732417495893667069982) (lf 53332287348809) (lf 1080995317645164718))) (node (node (node (lf 1677893651) (lf 1157563658807279808) (lf 1677893651) (lf 1677893651)) (node (lf 11879686309) (lf 125356808634426) (lf 11879686309) (lf 11879686309)) (lf 56629748359235) (lf 52232909938767)) (node (node (lf 17044376608787) (lf 3227943) (lf 17044376608787) (lf 17044376608787)) (node (lf 4094058533) (lf 131956831289446) (lf 4094058533) (lf 4094058533)) (lf 7315497035) (lf 1892455)) (node (node (lf 53328528777241) (lf 3440973) (lf 53328528777241) (lf 53328528777241)) (lf 1531963) (lf 5704933443) (lf 68727060930661)) (node (node (lf 127005338443943) (lf 3424627) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568160) (lf 1794139) (lf 132507191877809))) (node (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 116561655005256) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 53332555800657)) (node (node (lf 981871590655615122) (lf 3309873) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579666835947542) (lf 15906611405) (lf 136904835916005)) (node (node (lf 1008894837821505688) (lf 3473751) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 4094124061) (lf 51132995510293) (lf 132507057823949)) (node (node (lf 89462576903014139050622984) (lf 3416479) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602264933595545776) (lf 1810525) (lf 679987))))))
set_option maxRecDepth 524288 in
private def p2304538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc42518ce180ba337a43dc87b13352f5e2ed8bd699bf10942c94cdd835a2d4a66dc1ad0d9533663a586c696c72d8c01b49ed93da201266bc4790e1612e266ac5cd1009334e03482f099a3072c3724ccf8b96333629e86829747072c40086e517462772488c9ef1221332e4f789b290ff06b41768b8316a915f640089db10fe24044d182f10afa1b2a664c0a306860362663c5d500d23186630880a998b028c06c487b993621ec4eb4cc3930224564ce8914998325ec4ff89dc97af0cf40b188090d0a27b65eb89ec997f06b417a4cbd854e081a65dc33f101532e660789e8996f02242d14979811221fc4bc85a2996b0a9c3e44cb3886a1602658c37305d932be2ad8580995b17fc3414cab984e2d52654c55b0b05329e61386c8994b2d043644b0b90022c2c4054ca383ce1bea650c1e70df124de5cd82f490fb21f449b4c9f859e0bfa586cb0d134d327629e87c6993714f43e84c9988ca1b9a64bc2fd03ea0f7264ac4330d8d324e2b2886499230224647c3ad05fd32362ff8c8b884a1652644c1cb0dcd321e2af8561164132163558757086e1b1a486c90d141222ca641c755106132063558c7f8e9a1b1a63ec00511ba219e4fc886698f7058444ac895006d31e6129824d07c531de16382fe98eb01941774bb580d22ed2639c9af10fe27a44024c7186ea0f7a637c33105920dd41764887910e009a636c38b0662317e62f8832961f2c3c4f64c6b8ab631a6034858298cf10d43634c65866e2022592cb8d0d8d21964328b2498c711942d04c6193e62e442c14c5f940221dc4f6880898bb20bc611cc2313f9316e1c5883298b301a41774c578d8e2c3c4d34c55886a314e36389a90b01314611282290bda17ac07280eb189f130c25e8b20989b2e0c364495993ee25621d2c41f09e2115a1d1c3a500520e8a5f4c54f17d1312e1a08c4983c2087a5cac39f1729311e27c84f50da931163d981e50de9310e1a0830c988305e432086a0983b120460e479389fe00bc320879281eb03d42fe4c3f89f6114261ec0ab007d30ee37986f90f6607aa61cc4fb08ad30de3d987f6986b0ccc619c011018530c61638a52985f04fc0a584028c6b18dc31a4c2d88ee1bca601c6690d392d1e3d98b469217242c601880698570aec1ff4c2986622022613cb41100930963fc82890fdd308e43a89eb100930865de880492a727544a94c1f8cd211d42d94c1d8f621bca60dc74b0da9306634b80d8982f2e144f54c1583821bd2609cb850b1125f64f7897c9823072c1024c0f941225e2606c2a70411302e5ab89a29813054c06c49279132271c4934c078d62301623286e2915722ac4fb88c6980721f44fa489d85620ff2439c03710e62272600c38106d12ffe29e868897fb2f24251496f92de27fc4ca4bfb97ae25425fcc7ff0b092fde20e848497eb0b1c1784bf38efe00ba5f8c20511db21f447648e793de239a5f7cbe710652fb622686d497d71e0c3fc4be98efe1fe25e3c783178d2f9e586890497cb2c344b84be38d521b9a5f0c3c3061d2f7e0f086f497bb26944724bdb88f21bca5ecc291007d2f5e43b899697ab25d4419887b14092f4e388881097a31c144084bcf925e2f364ff89029797198c2d74bc9929e26964ff89a4978f1e140174bc593e622ee4ce88ba97871c744084bc1889216325dfc90d141224b25dec87713d922fe4fb88be97771d7c5a94bb9857610125dbc9f1136a1b925dac55b0b0923a61bd883290f321e44744bb39002240450489da97631e240174baf8e1a2eb61a78812975720cc5d4c9eb174f27fc4fe4ba590aa20425d1c87513612e8633785b4973f2e6c1764b9d90fa242a5cccb9912dd2e6e4818b9990ea2e5e4f58808972b0e740174b9393d627fc48182f0972321ec4ba4b8f909220525c6c585135326a44ea897297170bc45c4c975170f26744844b8593fe25ba5c1cb33120d2e063718b7f96ae27a25becb4110152dee4f689ef13a12de6302883296ef118c3714b7592a627544f848df93ce237a5b9c84916e30d14409491990fe24625b7c4790b612db65b488ea96d71bfc4084b6990f625525b3c4690b42144c3714b6588f21be25b1c8971293279c4a44b618d6220025afc5630cbe11a42d04b3f967e240a5aec85110212d6e23c870b0df12d66164838105d92d5e50489ae96ab10d43654b538d521b225a8c55d100109be137822a969f1b6436b84fd0f0200ba5a6c6d90dae13f42284b4b8a4e2d125a4c6ab0e9a1d025a3c7b1007d26ee50489ba968b0a5401f4b43840226bc50488e29683269459fc9ff13d52cf6048808f16712cee48989b593aa26d259cc1cd039e2c4e5898004966f067c36d4b3580ba0bc2599c87913512cc604482fe965f072c17e4b2d90ea240c177486990d2018c433800496571b6c36a871903752c7e00281af163d18d631a802e912b2254594c027111321a44444b278f321b92592c86300092c8e031806b1643001458fc02710c627dc4434b1d85fa27a458dca0912192c663af8b17871620c258ac4790b592c4e01b886713f22252588c895006d2c3e4178b0d90ee2802585c9db141227a2584c34701b12c1e05185b0960b078437c4b03864a2022580c33114852bfe57f8aa90bae2a0257fc5c10b8a2a0a57ecaab0b822b0a57dcafb15fa2a4c2e08a9695fb17342dd8aa895f72a8455985b71595) (ReplayFast.packedGroup 6 0x27de29e8011094127be56d8a3f15ca33cc52949e7829a02ba4efc9df13ce175c2ee8a1893cf2a0c2ed8a1293bf2b2c51185d91519276e4ef89da93cb1d3c3af8ad293bf277c55485c91431278e2c981230b192786054830e93bf17042ed8a1693b72b2c55985c3144527561c0875f13422f9c41849c7805603f22cec59d060126160cc8984934306b45ac499d8e16205a4c8c2c9065a06b4176498b875a0c841ee498782c60ce41f1498584b606ea4c0c2cf075a0c840e582fd12d72efc1ee41ab83562d4a4b1c68712c3274c3e8492b8506376a013c92b004d00164958004806f264401b486f932221ba467c991119d22364e3888c90e3271c438486d938e21b24adc9c712b521ae4f3886a91b3279c46c48af93ce22ba453c9e7114d22164f3888491af27e446b492393ee248a477c9f711dd234e4f788d292bf27fc6a8405393fe014a49ec9ff130d246e4ff891a91a3282446848a194122282448ca09112124e65048984913724e444d491f9272247a45ec939117913b64ce84ec8837267420d4113933a044a44cc99d113124ee4ce898a91ef26744c0428193aa0a020cac9d5032920064f2880091eb278c40048d393be2002468c9db100123164f088008d77268435d456d92d615b228ac9630a2913b64b084ec9147257c276441b927a106a450c93b08350a0647b8280913f23d4140419591a2065244dc8d30329044e462811280a7228402948999146014a448c89f00a500de44d8036911b226401b40279122009a445c88b004d21c64468026800b21c4002486f90de0012436c86d000921ae43580049bd713fc0174b518d562d426b8c5c51ae1269e3af89a698171aa46054de9866e331a6f3c799180d379638c8bac9bc70d4c6c84d5b8686356a620c84f188130a62e08c289b2f1c5c40b426f84b6365a123c24704dd350e2788d429bc335645604ddf8e32205a6eec6a90d661ad4431c0050362218c4fb88d49bb709641604dd982c60cbc1ef4dd7805a0ea25b0c17b0d4d27764ff89dd16c137560ba84069ba714a428d87f69ba31fc428e87f89b9f0c7459849c193aa27024fec9fd1011373600c80da9b97070422d86f89b9306e41104dc7837200ba482c9ef120926f64ff89bc93fb27f44f54dc58ac62a4a6e1c54f0d4537063b98775005d224e449803684bb097411f4dbf8942128c205843c9b7b186c6ddc393106536e613f827d05f936de032839305dd36d608782ee911f009c4c8888e9b67158c2d04db18ff61b1a6d7c1230d3d03e607c800c9b5b1d3c4184a958c0a2a524e9c9d313aa26626d5c143080936a61638089063a0c0466185a69b4f2e9c4bd4da580fe0c026d1c1790805249e493803690cf219c0024da180fe116c2d948898552009c44488fa9b3f009c21c888b1283279c4a04d9d84e609c417e4d9b80ba0bba6c4c19f1b11366602b811700f5365e0cc81bc9b2b00640684d938a121f426c8c01901b1363e302882e93fb27fc4fe88309b1b073435a86e49b171e7c3d08037124e0ef240cc723103136260e082169b0f04f408a817e9b0b054c3444d819b021b8a6c1c719102533b63af8d7c935f33b44d74d818ff616926bfc8570aa21fda6bec7c9106235ee5d389ce9af3112c36a4bf3806e224c440478d8f022fca3c5c78b005a1e326bbc2a9006e224c47c494593ee25126bac1e1061926ce4f789b30dc935ce0f3831487a700ac014878e87a30f4c01c83d09ae311944028cb90b4d35be50089970c3620cc08486849adb02242e385a49ad7120c28c85270fe535a61e78b4a9acf2cfc1764d658c8a190c01746418c7e19040174d638cb61a246b0c5050b410e86015802d0741357e29e87990e9e1f1a6aec5b7195d356e1e5809f061d35664138a6a9aaf13e42a94c558d5231526aac3211aa70b3c1d682fc98a715742e58c529aa327744004d4f836a1b5a6a6cbc9093d32ce2e5855d1965352e38886dc9a930b241638a4096a310d45a886c7166627826a2c1ad1a8a33726a3c6a90d562b725eecbdd0409224e4fb88929a8b2e0c1764d43883e1342605c6e318161b1a660c801198216824e2c9f71389350601b80931132271c4584d3f85920bb24d4c58113521b2a69ec755105d34ee15387d09a731d7c21a8d37905e2f942c0497193de25c24d3c82f161a1b224aac9ef134d22de4f788b6922b24544aa4d3590a62f4266dc6a919b534ce2508a0112a327bc4a849179272245a698c7990dc534be004847f015a16d2696c6a90ebe319a695c4350b1134a61a683fc9a3327fc68c4d2788ca34962d086e31a4726d44bf4ccd8b7e3332690c1db0de9347e0e58011040934761d5830c9a371bfc37a4d1993fa20ba68bc0590b5d345622d85a09a2727544e94d118b7e343e2328d0d8a7a12625c3c805182e16024bac975170e0bba685c74d1a0d342638987f89a0f1aac3644d058e061b5217dc2fb0dd1340e17f8b3d05f9225e44b80369a0311942d24b8197022012611cc2319f933fe37e86d4933726744cd4cfd8e9e20ba67dc74b0dad33e61c0883299ef303c4c94cf5900e1d7c5874cf38d523222678c833035a33be5038b9d05d933b650489cc99d72c3c4034ce987161a144198ce7974e2652672c817068a217a671c34b01b127b63cc86b10dc5240e2eb89ed0a7a175c3414877858e0bb243ac995132e21d443b890312a2)) (q (ReplayFast.packedGroup 6 0x15bc73786e30dca116c23181c9038a072c435886514a6225c4e68b07144d2736452801102b2273461a8685018214dc0328e229cdf175c3be83350f2e1aec2ff8d650d060ae429687f4939b1a244e681591ccf224c49f4e5d903a28fc19a8acf1cce397440389f112a627ac5e68acf147e399c54885d71cb62bcc48185ff1cda116c37c86f305261ef429485ac9cdb2b3c548853d093239ae212858c9cb71df472d86d714fa39a60cf8c6e9ccf0b2419a86fd0e02201c5798a9113d6240c5e685ff0d753996226858d1aca1e2436a4e638c06398629b86829cbf054c2014e5d962a2dbc5ed8529029a19c272dc77d183a1b5472b844f0ff22e5415c8d651085396636c86d504ce06ea72bcc470aa5395615383dc9ca7028c1874e5186fa393e0d482ec9c9b0824103818703a9273634186031b7d25164a2893e83f302e457c88110e2e1bfc388881503f2194c2d6845b159e28fc5798ae51522207429e8aed0d621e6437189b716ae2da44e689f90f9e0d441538a7c83f32b3c0fc88110e2e1bfc3888815147e2bcc5728a910bb2289c1a583511c2f294c70b8a7c9c3715ac2b480e9162521d60e281f510d634fc1bf888a83f30b2440a831710221c5c37f8711159e28fc5798ae5152214f470d85ff0d0620744cb899915da332c68986b10f321b943e781f503f221d270dc8110dfe2b943888af30b1a386c22786d1120e210c689881d172a2bb453e87991c7f0a9c3e74e1b902a0c5c40886bb8b22163402e86d105de0dcc42140b981721aec57c86bd1c1238fc57d8af7159e28fc55b8aa51c362b02725c335101139264b785809c7f38245678ab7154a16dc2ad8e3e9c8f16141788e45884a067c36c4e419c822a5c2dc8a829c8316dc2df8a7e8d7702e435d8af91c122b3c55b8ac11c8216fc721ce3b152139062b18e3f859238fc40842a182c60dd449889971bb2261c3428689075e0ec415086070c0614c444a4e3f8dfe1c5c5728a9108ca33043588e1c9c7b1c4436b4e3b8e2e204271cc2a7065a0f7271bc6ff0e2e2a1a71ac351103538c629384829c5f1bfc37946bb81722be435e8e0905922bdc5678a3f156e2b0419a85c10ac620244f589f113d227cc5e6893d12be344c607899b0b42168c20b8e2f06ea31bc177819f0342010c4378e311c5a2bb435d877708ca1b6c719c44d152138c636b86d90e961df42268af315220a9c64d4e2f8ac60b2451f8335159e170440489eb12be27a460785a1082e116c2d189f3133627c4689893d179a29f470e881d0d621ae45728e2d1c5e14065798ae508b615bc37986f905261ef428085231c6238cc020808f001a079c5294e33800a21944a588a508da333430386031c47388c0d488869c5f1df436b86f30df2065c7174e2d8d622b9420b85630dfa1c045798a9108c2333429e86070c061a240958e2d0f8e1f3c3a9829d112938b635c87390f3a38b2718c447084538be3be87b10dae1b540dd844d089e0ae42a987f89c5b17cc44b80eb10d502e605c8ada91570a743e740b986be22ac05c8af9156e387c56082c90ac623444f48af7147e070e19a8806817338240e18ab6816b02d405c86848387070c5604c5180da21b445441c38386158c56785bf0b8628fc1648a91127629f44c8890111a21aa47108ae49277262451341c3959e2be42b182c91c3e234447a88c51982268c4c9890111ee24ec2d18a3f035a387471685ff1aca17ac34285ed18a209142608413097a04ac07280eb1652222c4358b1103860652716c99114fa06b44c48a27066634fc1b988430e961b22715c34b102938a603f830e9c4f03ac5904e25914e222a711c2c90c0e180c443837d05e634fc021833300d9388638588109c3f1aac70ec81d15d9386e19a82c90ab6180440489eb13d227cc5c2895f181e266c2d0895b0d05385e1ba8e11854e26024adc4170a0a160c2c08063091a13844ad498986a22052455ca6b154a22ac56d495b887624fc4a288650d6a11b2455cac1147e22ac55b85b7159d22ae7048ab7159e1574164860112b625ec4ca85a10b461a0c34285050256384418d832d066622ac2f6898912e2385c46948ab8256039407581651156024a708c505035a157470d86ad0d5e385c4b6897712722e742f685eb1a7e039407584d91c21385e35786ad0d521604654843500c6385a70dc1ad0aba0b2446988f5100226245c88b9d0bda17ac65489911a7e039426c806906fa059470cc8711199256e300855d05922e145e6893d12be160465489910bda17ac35486ad0d5e1aac21a843700d601a403180e90a16168460789930d061a142818165098e256c466450b8a16385e2368005129538561648b85179a257c1788d3f0d5a1abc035806306fa219444386131c2710dc2c04e1186fa2c82707c5630b45383619883351459382e19a831f145126461ba89909c132b3c55b86551581381e16782fc9c0b164c20e85b09c07146c29284b89c030eb41bd83dc9bff14ec29a88949bfb2ea46414dfb8112169a6fccdf914520cfc5064df986560ca45054df7867e00441044df5959e18145604df3828605fa6f8c28f052606726f7c1e50df537b638386f299e733cc6edcaed0eaa2b6a6a8c7990e7d33ce57689ff15b52b9e6a387550d8d28265768adb14fa0dec64149ff8d561b1a4f2c9e515ce1d5456a49f9944e2b3c51f8a910bb2) (q (ReplayFast.packedGroup 6 0x2e45678a3f119f3b5c457c335065a0ccc57b893b14f9024e2db8093027604b434240938b6e32a40358d5d08223b2c2ad82c9119e09dc1b680ef118222fc457886b118e024c35781650b4a256c34548cf877e24a4467803702ca358a76bc61519f228045de890505920e0474b82ef13422bdc0348adb1dab385c5134ed388622a4239dc2c9140227ec48288d312320da41b381930e7608b401081a901de3b4603182f29d9b0b2450089fb120a246476683689d9f01ac1794ecd85923a1c177806301dd3b2e2b080630b053b264da88c48a2314442d04ec591263b145884ec78e0e2f6a762c8870856219a761c6af0d5a219a760c55f0ac2219a751c90911762e444838953166601a42e78011086a3a8c340cc350d02128a75fc4250db13af60cd823c9d7719b475cc3c9007d3a3e1ba8e8e9d6f1c4437f8af31c222b9275ac55b156d3ace53e83ad14a53ac64ba8ca89d5f23444d186c89d5b2304461886b10e2184c2154eab81462dba754cea50b6a3a9e336803e9d4b120401f4ea3886a1604750c7fb16a93a7e13a827d04013a76208895e9c2b2f344d285cd059206b42bc8e149d3715840318c608857157c2158580992f27a44fa8b1b10fa325a74cc4250db53a5e2e688089d2b10d43674e938f921f1c14e8dfe9d23157c35b88d29d1f01a46ec8e8d979e0bba745c55b0b453a261ba815b07bd3a1e164837f1d0b01ac1774e838286100a740c2ef02060da273fc76f1cf139f63bd86da9cf700442514e798dfa1b5a73bc7610a761f1a485c1ad121634fa73ac1ad0d9d39ce1778e5d80ba164205cc0b91b43207c57c4625804e263c31240b981722b3a26cc6b30d6a2c4a0fcc7ab0de502e616481f9017228fc57c8aa51582157430084d915ee0cd42e6880913d627c44f98b85179a24f44af8d13133631a42c185811cde01ac03184111b42195c32c8e5d15b639cc637881d15da1ae44368865119a221c0b284e10d1539ce212819f03421b6c432886b0e961ddc3be8887112e2bb457984e10f3a1f1a72ec1ad1c29368620885eb0d06136c281888712b2219435c84c689b32a94300855d147e397456d8e17144e173c199806918d213644b989770ca6254c45e8da09ce310742da4da1944e28fc40887170e222a44579801113f2368405f4e179022205437f871106960d445728e1715e51366300855d0592173c5c58c69034206a44b68b85127223444ca85ed0bd61a0c07280eb083213645904e5d859206b472e8a271022205418b834b06a2294c53e83ad13220dd44808bcd11a224bc35483dd15ca0a9c3828af29cdf0cd4728c2c91ca115e617887fb0af21b2a736c1a10352321a732cb8305e139761998b8b80d22e2c6344e5b884a1bfc36c4d318abe15844324d1f8a7a17643414c698b9e31a20fcc1f9159d32b62b5886a92972f34178805d127a164443a85ff0ff617b235dc1f51c0d123e0d6887483f307e405c8af91582123c3298e1d05922b6c51f81ad0d561aec57b85af102220542d6807f062e116c43a88b5121e253c4d8894b0e3a1c2c5798d3115c9252e40a8317147e2a444a58a5313de0bfc5e883ad15e629f44c489f892970c5c1a2834b14fa289c2ec801102c6030235dcadb0d560b2451f81ad066a201c43a89ea891f2be451f8adb0d762bdc2478e1c8e67261c4c58a270696294a247c815062e204416481ad0d5621d44d889cf091e2a4438e870b15e62b943a68799196a1b9453e81cb068a294a247c1ad0592204440a83170d5621d44e78995091e2b943828af30e9a14f436487d1135a0a9c5ce8a7d05e2262402e8a270b221764656448f835a0b2440a83170d5621d4472848f135a2e744c88a7d068a26245298d1f144d123e0d682c90d5621d44d889950d921b2c21285930b1a01742ff82f1120224e4468848d0dc61b9c3d28733038a17bc3d18e1a891b123c246868290eb26945e686cb19c20bc235dc2c915b628fc0d68335100e27ac4d28bcd05e2387402e86ab19be1b2a0fcc1f9159d0a8605185ae83f30a8432981f901722bdc51f8af91582207419a86570cb22bb435d8b1515ca201c4f5819513e11aee1648a3f066a2a442eb880913d627c44f98bcd1a26254c4cd819515ca388c21e8af30dfa396a21eca3f1522175c35e856f0b3214f435d879d112621cc463893f129611bc43a8499054e10f43a88c9a9c471adc4e6c56912bd21d6548853d147e1af42b7859908de128424c8e6d002210f42ff802302ca1a2a35dc2c9066a1f3c3e382a3053a1d44449893f110e36fc1bf81fb05d906564da82c90d62257c2b585690d761b943d2889710d608a40d081948d7707240e28b12854307e405c8af7159e28fc57c8ac1103a0cd41648aed1cba2b94358880713d6257c2b5856905421aec7328a908d770cd440389f3133627ac5e685d710ea1aec5794875866a201c4f889b51a2627ac5e686b1120614f43cc86030f9e1b9415188748d770b243be86d7033e31bc1768a7d06e6210c2ff8d650d060ae429687f885432bdc51f8335100e27ac5e682c9054211342c986bb00ba35941788789166d0a8657b8a3f066a2b9440389f3133627ac5e68bbd0e5a2a4415089cd14f90a862eb82c9066a15bc1ba8c6f05420bbc0d08865114a1aec03685ff02c21a124e6c5d7066a201c4f9899b117627c44da895313d62f3435882c90d7a) (ReplayFast.packedGroup 6 0x3c1c2ef86571c4638240ca8ee1087918960ca843d162a2b920eaca3f066a201c4f58bcd159e0b240ea890b05de2b6c02e862512063c02448c273040d189651f8335100e27ac5e682c903aa0bb40d0890b15b60bbc73789e9181e27c44a98d13127a246c2b78acf1b6a224431286031116223c45388f300da15ac02288d106da17cc13b873d045918962b78f150c4a138c7a587c691232f3451f83351b6a0b24177805d05da067c7378af9159e02cc2ed805f0e8e180c76f85691c46234457686b3082e1ddc36b8ae50e0227e23a3c5ff0ade189427384e30b2a39ec71941d5947e0cd440389eb15f22b3c16480b506c607544818a9109ba2b6c41d8ee089bb2f340d682f100ba0d844a58ac086c318c42c842eb8c623b820eacf09147e0cd440389eb179a39bc4f888791a2627a42b78af9159e3d3470e836106c60dfc4de82c909ba180c3a38e231116178c44288df11a21ae4358873510d63a4c3e38031077204dc29e81d511220054175820489bb3c5431284dd0e853d36784837f147e0cd440389eb179a39bc4f48c0f1e9709fc51383ab15f22b3c40e8aed0f363c1c3018b2916220ee409b8a530686394c55b85c11c1d3c261bf8a3f066a201c4f58bcd1cde27cc4cd89f110f2344c56785db1e121a14481868302b22a446ff827f04f609cc74982010e96067c0d68adb089a1b6a784cacf0bb60d841b1837f147e0cd440389eb179a39bc4f988bb13d227c46898af9059217fc78386031e5e3c247a4cadb035a39741784f098c06222c4a48c0f103a2bb47118f090e8e178c46886b90e6a21ac749805f026e22423a3c9bd127a17cc3fd87469e131e5c13f87990f362b9458881371e120044548846d1daa169c55b4f0795f23b9640f8ac09da33c1c0b3419383263b92767c1ad1da23b0a68ac55b1a291cee5d3890e84f30b244fd891906ce09e41b48a01120a00dc4468b1111e6230c39d85611d8203bc0d08ece9e8f1b5c36d871708a12f9e5f38cf89e8b0ccc62c4f4397ce0bba7a0c44d0b253cfe2b285a09e7b0a8c3b387c889a316bc2c8805509a13cee20c84c69e7333e467386829e6f303c4a64e81865e3a0279ac55b0b413cce3858bda99c7028c6714f31882e11b2604c07f18113cbe1998c751ca22ca271cc3751c713cb60ac88949dd70b241be8eea89a316442c68ed700ee10742fe802b1046147c2684f2b8ede1b52794c8a700d93c9e30a8e971e4b2ea467c4f238b1216143098e6c9e4314f473d4f1f91de08b278ec6fd0efa1b5a78dc3431e33028c72983f101b13c463038f109c331a14341812b02ca14ec70c4f1786ea376278ac4eb0c493c4e29c87510f8d3c4607285ec9e170594783c88d11993bce0f486fa9db3078c1864ed7822e015c03b4db5859236d276ac70117b536d61bf8db49d1f116c2504c7585920dfc63a4e8185923a3a721c33510122cfc7434e17866a3b5a5e9c3831062092c1b34b1d8a62118425048cf8ed606aa457c1cb163a201a20ac4ef0aa502e61bd816307bd02d605c8415147e22bc51f83811bea33e416488cf140e21f4502899b14022ef44a88911120a2b3c17789a115b6201c57b8e171daa3a0452980b505fd233e51f88af147e233c6fa8cf9140e21f4502899b140225444828acf05920e0472889a115b63bf457b8e171e0e289c7798e8114a60edc1dc8bd30bb2390a5e9c6831bfe2f4a740cee714fa261c1538bd397a62bca70bca3f0ca6382470b88110b5a1c5c388845b1e212a562e08ab6919f233c567493b8c2a2a52340c44d0db1105651f88af12762a9451f8acf0bbe0b2405c8381082a3a0477e8af71db2241c4808909173a2ccc4a98b1b123222ec503836906ce33e4418824b0c3221c44618f0305fe294c71586809e0704c402580ee9db32a9477e8af71d020b241c082ef13422b6c7818a0113f6281c4888951123221f41b48f131e16376476c8a7d02620bfc7738a529e270114513806d1c56229452988bf05fe04c40774f0387020b24177805d19f23bee2ff8590882b24ec51f8acf0bbe0b2405c83811dfa2bdc77d8a0113f624144a8891905de268456d8f07144e3c2c77982c9120a0bbc513805f147e34fc0d08e5112a23c0c4478edf06da23cc13b822d0d6e234c20a88110e2e1c44788c9f915e53c2e02e8f0b15493c3e1808a529e17164c212844d15221764008853709453bee5528a3f1dfa2bdc1c08cf91df6241c4848b3312a622ec7854f0d90462bb2785caa51e0e1a063408a269e1304dc09680c0893714c4230849a99b704ec32d8b108d0317fc2c8858d19b601742128a910bb200443404f079c56294c1d6898914f9336e2c684251dc2388456d8cdb15c93c1635486ca9df717fc77d4f0382663b6277ecaa505920e044858adb1dfa28044828bbd05de202402e85d71e0338cc2c94efd8702242c56d8aa519f217fc77e8b9d13ea202477fc5d71dc22a4277ec381154a3bee1648e729df31884438898c9def254c24c4e8185920e047404ef58bb63192740cdbd140227ec48289191d013bce6de8be71b6d3896712806c9de328144cd86849cc318647304eef8086159c2d14eed8e222dc2775c1a905e53ba629886889dcf0d1440a4ee58e6e08b2771c44d0db93b86226858c9dbf34fc7288edd83422c8276dc4470b193b661648e5105de21c402288c301dd3b5e5cd8e6e9277)))) (q (q (ReplayFast.packedGroup 6 0x2bcc153832d06ea169c26f8bcd125e262c4c383e30e66294c51381531b2e007c54880d90b7e028c55b44df8b4e28fc4248a7d108a2bcc153832d06ea0b241778d3f00ba06841b08ac10b2217fc4b1892f125a24d448d893d1336137c0b080e500c23c4434383690ad214d41d783b11625137e19683751a7e068416482ef0ade218426f4963947e261c1f18733144e054c06d8d97003d137e19683751a7e068416482ef054e24e446885ed0bd603ac20c8edf10da14ec26f88a912c625860b1806c90c301742b7856b0ad2164c436844d11522a442ec806c8b4f28fc4248a7d108a2bcc153832d06ea21844808bcd181e24bc4c5898707c61ccc5298a2702a6365c40b801f15221bfc06c8ae500fe028c55b84650b4d21862b78a3f109229f44228af3054e0cb41ba82c905de01742c885ff0c622b04430816103aa0f8c4a5c87d133d21861968e51054e0dd4430894b132624b4341868507ba14d429d815b075e22524a5c2c9127217ac46885ed083203ac76f853b09be25843414861865a0dd469f81a105920bbc153856b0ad23b7c436853b11521a0c036899f10fa261a04bca3f159e2bdc19a8097154a070c4f588611c2a2b6a494c683025e1a2a430c097159e28fc57b81c313d227ac5e68b85154a218405a4747834239b4698853b118e1d1a430caf9147e17347218e17066a0b2441c881d15da21840318417116223442c086b90d6e1ac4212886b15ca1b5444587011da522c62ae8ee490c30bc40cf8e991e451d1e345812f02c9105e2bb84170d722342312c3d9144e3864342868302a614ec43888cd02ca04b417f8a530686028c06a805d05e239b42c14501882e1a0c29d88871a62219426ec6b711a1105e3098577111623440cac6b710d5025e51f8af7066a2be416480b5032a213453e8375100e27ac4f989f5179a22ec43e8c6f012e194c20b8a2705d60a8452983ad192d105e53e8375147e2bdc19a8c6f159e02cc2ed81631bb2261c1ae83ab075a07ec5298e2901810bae40f8e08812f2b3c51f8af7066a2be405a8195109a29f440389eb179a15bc04b8a2705d613745608417156d137651f8af7066a29f41ba890b15b60b24177805d100e16442c989f30bfe11344cd801f1522175c342815301b6034c0518356882f0dd419a82c90b8230a42b189eb13d223445e6893d181e31bc1778f110b420684777841718a10bae19a837512162b6c56782c905d60d84548805d0bae0bbc59f8e4a887b117479f41d582c2043c3424097866a0dd44858adb0592176c77a8bd702c6385c4f589f113d227cc4fa8bcd12a6303c45d899b10fa31bc1778c750d120f7c4c3805d00be138c1d683af076207ec3a38edf1e5e03042b488ad1622358c04b419595f228fc57b8335159e0b2405a886115e60f6440389eb13e227cc68988791336065432981d515b606b4485843d06fe17fc3188e0915823a4c32b86591522175c29e868b1c663c2c14e8e9f0f9d075657b8af3159e194c40e8aed103e382456086570cb218920cac1d515ee28fc19a880713d62f3405a886115f215bc16481950a022b6c0d6890b05e20dfc40f8ac109ba21d407586ad0d5e3142280ca3f066a2bcc40389eb159e02d428085ff1082240c548844d179a0b242c9805d166e0bc2280cacf147e207c19a880713d62f344f9899b13e2254c689893d13d23bfc5608a2716362bcc51f8acf059202d42808ab70b221634770805d084a007c54882f11e3614f42518a5303ee0bf2280cc0f0592158c46885a30b42207420b8aed0d721ac471685008b3f01742ca4195947e2bdc19a8af3100e27ac5e68e6f13e6266c4f8887915f22b3c16485db18ea065456d81ad05e210f42ff86850d06056405d8dff053a082221ec335100e27ac5e682c9035a0bc402e89a50b2a109440e8c8115d906565678a3f15e62bdc19a880713e2254c2ed8f090166006c4f58bcd1cde27cc4cd8af91e0e06540ac868504ff17fc2c641958ade27c44a989f3133627ac5e68c750d7a09fc5488f09059210f42ff8d650d0614b429a853b004e25742cf8ab7129612cc5768479032a2b922cfc9f313361a0c29689e9181e27c468989eb127a158c2d088d10b4617ac22d8417096a38b4263443d93e2254c1dfcf090b1909fe29e8e630022222c4a08dbe83ab2bdc51f833515e6201c4f48b1b13e2254c68989eb179a02d443083d915f22b3c16481d5027610f448582ed05de2b6c0cf805d1e2a10942268a910bae14f425184991e1207ec0fb850f0f9e09fc01b888d125222c41df83010b3e3c8602180949e2b165442086da9e1310942268f21152110f657b80b510c22bcc0ea813b0ca628fc19a880713d62f3473789f3133627a458d83d915f22b3c164837f087a38cc513881f1c122b04150865714a60edc6ff8f0b0d16175c5488b1515ca072c1808f0180fe16ba719c65315ee28fc19a8af3100e27c44a9887913d62f3456782c90bb638cc56d81ad103e382456086571d262a4429e8df71cf60a742198f2f16213a4e58a88751cfb1aa45724e33959e2bdc3298af3103e382456086570c4a38724a5c44d1cfa164c0cf8b348c4b28fc19a880713e6266c4f889531a2627ac5e68acf0592388c312443d947e0cd440389eb179a0b242ff8f490bfe04ec51f8335100e27ac5e689f3133627c44a98d1315f22b3c164881d15da) (ReplayFast.packedGroup 6 0x280450189fb140a25c44be8d131232266c3458153025e33147048ab70bbe156c32d8ca911a601ac0498f0b04f222aa0eacacf065a29f44298af30666289c18d8a53062e365c54881d50b7e3c6455b41d58636294c18b8333144e205c37f8ae51b2e2a44567853d065a29f41c082c903aa33e479c8a010ca625441508361156e017423282f303fa12820eac56f159e14f435e8381059237d430c861b1df6017477582f3111607f44a08dbf16d2208c4eb8d5f15d9059651f809715ee059456d89d513422bcc5ce8853140e33e450488231be9059651f809715ee0e0456781d5120e24044848b9d12a6246445d899b140e33e46de88310bfe37d430a874b154a3b8454881650b2217642c68a27088e113c0388075001a00bc0db86d70e222bcc3a78f0c82cb17fc5678615154a3b84548874b070220ac51f82c903ee289c77d858d00e201d42128447089e003401781b70dae1c4437f885f15e62b941ec853d02ca1264329845b08ca16b455b41f7947e17fc5678615154a3b845488efb077e01745798c3510a6058c53e4165959e185455286190bfe29f44298af30ece1d3c438888f119a23cc1df8a271df616347708071088e2a44006853d030a1a240b28031025a08b41b341d5947e025c57b8381159e0b245ac82ef00ba075455286151e8a33e45138a01140e244443e81f70b962a446cb83510696137c53e41f78c2a33e4502899b140224441648381147e3d145138e8716b2067c0fb865303f624d453e874710a62bca0fdc97105920bbc0318e870b02234c21284110db23b7c38b8ed283ef28fc5ac81a10c2a33e450089711d0e39441c082c905de018c7568a0710fa28144cd897d12223d1402e8f39082e07dc0ad896313f624e4500897105360f6c7628ecd0a0615742f541f794fa214c57986251c323a2c55b41d587020b24177805d16b2067c51f809715ee2b3c1758a9103aa194c0fd867b0cf217642df859319f2289c55b842514020a842d7891112a216b4529807f08b60c040fb849c83f7075451f809715ee2d640cf82eb003e20ac2d38a7d10be1c445ac819f07020b24177805d05d62a4451f8acf1df6164c67c84251402281c4a8887d12c60a6c0fd849f0946143c33e853707be0eb41d88a5316223cbc40b834b144d169e04b8af716b2067c1c082c905de01741758a91159e214c579853d06c32b3c77d859319f22804502895113363c243458a2702a60d4406d41d5947e025c57b8b59033e0e0416482ef00ba0bac548801f10562b3c1b08a7d10be1c440ea85d91df6289c67c88171402281c1a5891110fa137e5298963075a1aea0eaca3f012e2bdc5ac819f07020b2417782eb152239440ea44179de233e20eac05d070228fc5678efb19f23ce45028a070a6e14c44cd887d03aa1a144b18b2902b60a6c5884361812e2bdc5ac819f07020b24177805d05d62a44567885315e614f41b085d91df6289c67c835101b628140a9899b0d0d0d8604b8af716b2067c1c082c905de01741758a91159e14f477d8f3885d71c5c3404097959e0cd47938efc801f28fc56780b515f2025c424884514fa2bcc1ba832d054e137c1758adb035a26444838bcd1a2621e449782090402262c4c383e30e660f74007827b14a6289c0a981610cfa33143e88ab70ec21d8c5948cda85d72b3c26f8a3f109229f44228af3054e0cb41ba8361179a24bc4c5898707c61ccc5298a2702a6365c00f8cc505d50d8656784df147e212453e884515e60a9c196837505920bbc69f805d082e19ec4b18931122225441b08aa50b6e3d142e58ab7144e2a4438b8d970696294c1d689811c0e2b940e08b6486c3194c51f83610b263824212844d0b5a16bc548845b00fe12744fc81f705423c3a20bca3f109229f419683751a7e06840cf82c905de01747288acf09be194c4228af30b4e2a947438f4500c6289c4308931125e24b44b8891112a2246c49a894b082e2bb43bb86d7101e3adc38b8a53003e028c06b441792e20b2417780631d0e34fc0cf8e511d22105c4688edf0b021ac421284311c6e1b624a5cacf1d5a382455b85df0cba196c077894b15da1ddc36b86db0e2e1bfc2128a911a1e2b924a5c41706d20ebc76249358ab62adc15085af14a601fc6474861947e0a9c4b145a78ca628fc1538acf0b2218c470485ad12c6164c22d8931084a11344a88d0d1521137e51f884914fa211457982a7065a0dd426f8adb035a26444838bcd10f224bc100898b0e660f740e08d1d14a51406442888a89bf28fc4248a7d108a2bcc153832d06ea137c5528501120e24045e68d13181e24bc4c5898707c61ccc5298a2702a6365c00f8a910b9614f43e78797198a2adc2ad85a108b611947178ae48a03137c5528a3f109229f44228af3054e0cb41ba82c91e8a0bbc513805d0a0216dc2e58963156e2a444988d9712220d2c52983ad05fa26040e08b5b15c9140651f884914fa0cb41ba8d3f033e0b24177805d09be2a947a28a27108a2bcc153850115da1ddc36b880f0e2e258c00f8a91126a036c29e899b1b09140651f832d1d0e0dd416482ef1a7e169c0d0819f00c6017472882a71296218428088d1132e1ac44b88ae51cb616024a5ca3f065a0dd416482ef00c601747438e51082e218649689628b4f017451f82a7065a0dd42bb8e6d0a761a0c4a5896289bf28fc4248a7d108a)) (q (ReplayFast.packedGroup 6 0x1612813c0691719409638f881a97cf2f9c5ac50238faa1a8a810c70917bd2e3621a8b8d12c50e1e1c381af05e9249e23285630caa16821e0c9270781404e0089012a03f0dd41648d44a03b02ac18a501b8726019417a47eb88020ff43f5885892c706b44b187fd16a9406621486ad0d95405e29684b4a02b15243f740bd82c602f2809c45f093d404630a8c6b0ffe31a2807c5630caa168a806c615195d402e4248812a0131acc803c6b510d5401614382c0a0070d0c0518be0a003028c5e54fff852207b27fec2a7071635f27fdcba7125d3fe60b9869e9fef23740e84ff584f63fd20c8c191030e0bb27fac27107b93fce46f88fc8a0b14142a04ff18bfe1a727f7c60b10653fb62ae860b0b053fae4288bd09fd30a9c7f3c53d0f9d393e1c38e4e9fcb31f40e94fe3870e0bb412683dc8a0314040094fe191b206c27efc92f1fbb2e9c62d4fdb8bfe1a827ecc2c706320ed404882fe9dbb06a476e4e8587123a12638c319075a31c2774c70d102d31ae1c580690c2a0bbc4828a0118b5196e32d8ee892eb01a42de897518d53f5e40a88110e320d52695c5d31a553a8e0348ea29fab06b44d3490d817e24341804fd390a61c7440d4963835a258a7e8cf4310613f3e0f586fa9f9b17fc4194fcb8ed239d4273882e9f93011407641fd872207f27e3c809124332e42d24395872a21c44904c2b909a30aa7e2c91713ea202a7e1c5bb10113f0630e882e9f7f0c7c7934fbd881a13127ddc91706013ed62ae8fb49f7302442d14fb796360c027dac0691dfd3ece2eb8c229f63201c7d7c8d113d12ede0e58329176e201a5d1c7990d622e8a744c3b11d113eb619b8e329f5715742c14fa98b7632a27d3c3e102120f727d2c4970b113e8e7d183df0216041c6544fa3822204346544fa18aba37a27cfc29f1b721f22666c65519993e761c089fc9f3707741e483129f3306bc1c382ec9f2f18c42ca46bf974e1afc4174f958afe0bc27c9c7ab1d8d1afe5c2895f0d7e16027c8c2f10d8a16227c7c15f0d153e3619a81ad0d561b244d189ad166623445ce89f105e215cc4054f8b835a3e2665288069f0f1ab435788649d4706b475182f092c710d45aa82f10ff6258a7c2c35310293e0e35686af16413e06232801100d216f42ad8907120224244a98c0f172222ec2508c630b0630d429686530bfe054c34f498b854e262a7bfc8f511ee35b27bec55b18c633dc667496f92de1a127bdc435035a26a27bcc723102d3dde76581af034e3dd60358f73886e10bc5904f7191a227ea0c0c143030137ae1338dea9edf06bc6834f6d8ef61de40174f6b83961acc180808f10d5348e2d28d230dcd3da6233846916253d9e48b88009ecb15747b1c60118d13d86037800c882f156c2de84169ebf28044184f5d8ab616f40348f5b92ea1612244c41d09113d662b188d29eaf0aac1f14f558b7a31aa596cb2d121d3d4e0d68a3e9ea30b1c3548cdd1a8a072c4d1838b16ae2c6c37283011e9f0bf409b8d8a9c230dec7084f4d8f8e2dec4034f4b87160cb40d68f2c9e9332d479ec9a5139d2186355886113013cb64aa89050d923c8e3fe82ec9e37050c0be4f1989b610e278ac8610d8d3c3e35782cb11a52c7e0d38b1e9e17070468e4f0987221dac4184f078d5e0b2c4af4eff8702182c5c4c2ef1712160a77ec2ff04f60c02778c56508ba1692777c05f059a0bba776c8531dd93bae38d8019096d2c9e3588b269da705ec06d490b866a242a767c7ab0de93b365008cf8980715246014eb98b6214945fb4eb78bba171c5594ead8a4e2fda74ccb831e093a4e3f086a69d23113c67f4e8b8a9e1a9a72dc17b0686036a728c55d0bd9392e02a80769c8727ac4034e3785721fd2719c5d500d23194716cb3f05dd38662dd8e8a9c2f0624124822c831b06340d84e158b8a20126dfc5bb0ab6168c65c880899f7067c67d4d8590aa26226b1c8551dcd21a674886b910d134363af87c69a1727ec49c85ea992f247c5034c59972223d2628c29f07b930a60bd86a0982b0cbc62c4bd78b22164c31c8bb1894e2d9620e845296b7189c2c849f98d421a9c28d855493271ae44354981835a342a4b1cb890b09252e4648168926b215471d492d8cd622ae334803e90c32ccc46247479a261f1a399c1ad04091aee3c38bb08d0f05ec1a184008d0304ac0b4467b8c76164233cc17b199118961ce86408b4f1574164806301d6226229bc8810029140e104820504e20ab226fc53f004e25a224ec5f30bd603ac07286091641105e034858487b71c1440b43bf84060e0c44386190eca20ba1c1c61b070a20ca1b0c53d0bb2347c73086890c363cb213cc2a30fa1081e4cb8d6f1cc2221a101c38303fb1d9c41841fb8d06339c41741f784ea09f410341d584aa20c20e2c33902c60f820b2c3cb1d7102d635a81c50dc9025e20f84f108a5024e3808bec801f02d41648a3f001e0e0404b8af702ca0cb41998a7d10a62bcc0498adb035a1d7c4188a011406255447389051a26337473a86c905e62b9421286ad0d5e01742c98aa5086a10dc767806b00c62a44441886b0e1600544458f3d05461e5c60a8202812728fc04b8af702ca0cb453e885315e60c6c1998317159e365c00f8a9101262a940ea8817120e2e7437f8d13140e2b9467c8d5f1e1a37d2049cacf0a7a294c5138381059218542e58cf91e72) (q (ReplayFast.packedGroup 6 0xd2440b4f1b8d4e3c6c34e516183b20032724c601086a392487a515f93022e0c4d0515d8c7a37020e2c2a70389456e4c886a9176538c637a8e310df13c7e1d68f1e847708ec01f4fb18d623ec28a3c6b1228d45660f381d90e591fa63f486a0a2af0e641cb802ea2ab12f444a47ad8f5a1ebc01f515380e216427d7c55b1f5e3f0a59cc55f0ac22ce28a8c1af16a6095c176514f8e0e1ec423b86f6998b0d1c66246478d1e191a8a6c6330c5e00ba8a5c331100d45262dd88049a031714680514785920cc47d85145861a032c18a50778d5641da8a1c265037945061a38e52a27f0cbc777513d8a4a14a4651513b9aca1e4289cc5d1100944de5ab8b1b19121ff41804f1f864a3c7a89ac6a10d4a13dc2aa4f1f9e3e201a7fdcffb20fd408e3e99022a1b70c4437c90db0de944ce6bd87c6a26301540564bdd97ba3c12897c29303d544b631c863d005d44ae2df8c629bd7113477086d50db2278c6f55025869e214c81244218a3e108426751298e1a1bd2893c0a9062944960da8df0a1d3051487451238d421f8c34f5121823605f288fc6fd0de9447638086f4a23711d42d650d78e42435a88cc5710d95445e42b9066a22b14d43e34fc982f61a9278fc9f510fa27a458d89eb12362e9c1bd82cf11d241fc1018e0706d20d9c27581050e9e221c7fa818f1e3d04d62f885eb026a3f22889c7210ff144463558b0aa21f0ae4203510d8fe21fbc15c854f0c822e5442140a7814e0032885c74b0a5a1fba884c3531b99105628b8414a20f05cc35046958d2a05e46e087f4a20b0774621510383b60872880c435181543fe0f486f4a1fb14945ec50fb8cca00fa87cc1e9068a0c3287bc43508ca302a87ac5b70caa1a0a647c319191d43ce2ad90f19ee220ba877ca5f035a28aa876ca650ebe297a875c069217143a602c80fc81730c8c1d680b8a1cf06b443b4ab98d521b1a49dc93b152e182c55c50e5813a01ec06d50e38a2e13bc2ab50e1814216ba86fcec913d925be2e7816312de31a286ec1dd061902f6034832f01792cb65968b30a1b7052c5a550d98032088286bc019043d4356149803ea0fb02ac2d74f6f927620ba4adc7fb12b53d463af8f509d470ccc7514eff8aba3bfa573c73115cd1eee3ac8f6e8f73045c017464b8f7200f43dd46478c8e00ac325449d8aba1272719c5d51c653bfe1648efea0c71e6483e4cab8ba232aa7dac2c91f693e2e19a8f8aa03f1aac8314e91865a407a635c32f18d5196e2df865a9c9f0cb47274b1d8efe3a42285c5bf1639126e2df849a8827104c285505d8d564172827c7b3209d3e6e1a08f9a9e33103478c41938496064a75ec28b1d79424e28f9092847b066411e50d3896e146425d4c2d985a00fa868c07100b5317e2e6861518bd433e0dd86daa19b22f44bb50cb8696365a864c44d0b29431e30a8d5c98f70e2c43bc31910ed056e0ad8c7aa18b2dec40650c38eb62252860c0110672082285fc00700ed42f63cc87c6a177175c40250b987023f4285bc069063a0bba85ac38b19dd42ce1c08830849f094c12782008b3b167465b4fbb9f7626e2858c6ff102d42be4298e34a0db1aa483650ad863606b473a8b831a7d3d7e2e0900e9e970e2c7a58f5e9b632e144d28db0a157076418650a9800e01ea64fc3ad193d429e1ef83e304e60aaa6d8cdb10b0142961638300a14710d4850c61518ad0e361c688309397272c3d4509f98fa074283dc6ab20f5373e1638dcea13b262403b509b801201da84cc6a90dc940461979010a12f185462d49b3839626ca84ac221043e065c0de509388421212848c38b058e0bba6c0c4651b01423e09b85a2a11b156c5c3508b8c3e20ca844c61d08621602843c34b102d40f614f903ca10b1bfc409508380d20bd2289c3411ae914462898510981b004419c8c0c98bb1d7c62e5081905e306e2128c1aa0ff0dec41845078a0e144c3e34b058e062c1283ec6b11a4d231e4638166a0f71d346534e33866e38cc0348bf884230c54108830ea0f320145a086ca98e717146398de6a0ef1d543644c578ebe315a69bc74f1a6d41d67fd83dea0e7185467e50719abe18544e78ba719f941be29e84350f8e3cf4363506d8c2a10d462b506b86363512834c0db01b2015405844898972122425d506785761fc2626c1ad189a2642832c71f0692204a831c74d0e7d16763ff859c9fff0c447ff830e80f3048c61f800900f1272e43989caa0c320bc4198765070a221a82fc29507ae00ec3de4d278b8e349a82ec74d18cd416e27f8125005d32b62b48cac822b17f4413813d022a03f282cc00d20af01542c850558e0e11e437985ad0f6624b2829c55d0ba22c2a828c5510d39413e384904d83be1bd264ac7691929412e42682bb0ff141262a888570d4d411e37a86f308e6079c0065045804e270c3b65043900e2d046405041858e0c6417e503f824201da81ec2a511293cfe2058f3ea077220c00b4f5186363d427bbcf77195140e65d3895f105e36f420786190c2a367a27ec4fd08a51d1e3a389f0a06f3ebc402503589e2133a819c1230c92162c259423d84b608f2818c11b0805359e08f817e963f0c7c1638d67100d132621b842f163d106e5b384670992106a817c5a50a1e168a0d5cb53035640ba74fc1c91d3e1b92817c1a3164140b61a083c31ae940ae0d382cb05e140a64058c17982e) (ReplayFast.packedGroup 6 0x208c265523ba4760f2491f524995b62bb45798a53063e410a906caf7159e4834923c5db144d491656d86cb248a2822265c1171a86132c0cf881f1ab22b6c5768af920ee1d545998a03216549161e49244a48327949208ad897fb2b6c5768a9115f22b3c51f8a2715e641dc29e80110bb22ff2922c81f1ab22bdc5298af907022c7a906cadb15da1aac906524384720672920caeb0e9a2bc290acadb15da2bdc3559214a47f28fc57c8ae515da2bcc5298cf30396268c5ab8b26a47b208c6a148af947e2bdc19a8a3f15ca2bdc4578a52a47728fc57c8adb15ca29ac5768a7d15e60a9c3cc837b19d948c642b87f4a42b41e48efd1df1549282640f8b33140635645048af8a32f2ccc4f8880715ed132e2659063829e051c2fe44cb807e2f64146819c822f109441384cb20c612bc253844d0892208c01d803d07ae0f5401e803b000e164407e8117242a19b43329197180148562c885ad232e48cc90a8726a32f001c0ec83410622465c0d9916b015d485689e885720a144f640f9202822f328c89e85230bf903f608b80fca0c700ec413803d07ae0f5426590630da642b491886651046485491cc7191801485690a92378e2a485a918c823007600f41eb90ad07aa001c9189215246b1c64919cd63180148563969159242a0d04188801d018e1642918c03d00760f5438a92170a92215c351811507de148c3fa522f801e29a2268c4d10b59485639691590682465e0ce9197042d42b601e803b000e208c0f3819d227a090401480fd0bfa147c2918ca2a0c700ec413803d07ae0f540058007084a114c01584f109ea03f42fe8823103e19b43328529227a480c90483e910a6205264ccab715ca32645484c01801e29aa290c2c9180113361c090ac8997209c01e803b0016109490a86d320c6132c28f84cd0a2e14847a384510e361c4c1ea85ad103e48b6564922b8d3a0fc434f5229982e2012912c0d701b2046c03d52238d621b9290eca9d0d622a6a90ccaf515e22bac51e8a5115c62ede3cc86b1176d418e90a86d3104e00f401d800b07ae0f5490e92190e223d1c1a2802d2446194c3368665104609040ce830b00561c5c38c801f0e22001c579807b01ae003c52b8a5b14c2298c9139063141d48664139215007600f41eb86d3084a4864912866d0cca208c90d871b103e2b26564800f244f296c2ad8a58a437002c22891592435489690e92238076002c00388230bfa192c07e802b08a2129c256852aa443002c00385fd01fa00ac228921f894e16b290ec6d3007a002c411870103ce114490dc19d005a090290cc827242a002c389871508a200ec003802b01fa17f43329217801e356290ac827007a00ec0058007084a115c1d2802b01fa0f5c1ea921523fb208c40f8ee70bfa215433691fc95872b0c54c5215904e00ec1d280070016115c01580fd084a208c40f85fd242719b43329202a4232a4451f8aed15f22b6c55b8ae514a6289c2328ae70396022419391371345483e56986cb15ce06b451b43e987da0fa43fa520ba4162be2906caf720f22b6a905caf7147e2b6c6ed8f8aa4132be45798acf15222bb45728cf31e7a357a7a8caf31a8f28fc56d8ae51ea2294a569cd4715a61ac45685207959e2a942db8ab6a3fb2be48fe91f9a40e2ada8fbd1f715dd2b2657c8afb23f22b248fb880513d62e14903cacf218e2a928fbcae9154247dc5654ac9953e2bbc5648615170d48163558f8aa4072be49018a95959e2a5457b4aff95fe2bda901d20319e52b0e30a8ac2a4072ccc4f89201900a2bda8ffc6ab20f147f64b98b3319e547ee5558ab119022aba8fccaa915262ac455791f78c2a34da8fac6151f6547ce27a8450a3e3448434f51ef8cde00fa058c14500b202c28f6c74d0d563c528f5c4650ab612645b488f4a3d300ac01683a6a3cf036c6ef801ea3cb06b419682049f93215c7e451e3a1322dfc40351e18e262fb28efc5cd0b762b3c3318ab6a3bb0edc1dc8b108273056434281390181476e0e491d98f4a1b928ebc82315813a2e42b8e8aa3ab13d427d86a6a1bf1ac486f51d3856247461e48404a39f0aec384821e8b3b25ec487859c954f32bc2c0855d154d47362a886a4a397158c32a85c10b414726212827ea343076c8d051c78de61bec38181eaa38b1c0c0da8b4c8a0305840b18500a18b175c8628c9a9c4f1c0c37a40e581ca389a8e1c33b1ca947060968ed0a37f1c046f551bd93021d347a451bb870242cc64b8368a37322fc07651b7814646d61a18312a3670e046d651b18b26278c03b51af833e2f9a8d6c09f062546ae0348a551dfe29ea8d4c47f0019469e2ea85d1142546961c583dea3470d1c00f80d2a3431c0c37c519f8d4e19a42aa519d83c20d0438490db0a25014e0758052a3370a1c3fa5199815216d28cbc2b704811ed63db87b5007d465646c888aa3270a9c6be5191823a05f2282c49f0a0a128a8c7c21f043a097c160518d805e113c2c6518b8056046c8c4c5550d3d2f1619f8011101a2f1405f5187917a281a8c2c6f503d230b28c1c25f057d460628c8482a2ff0af46b5517da25a16428bdcba911d145e61a6817b01a945de18f880aa2eb0a1415f517386862f828b8c709209524862dd855b124245228b7c1e1062145b630585f0a2d701d4017516987ba2f3c1764bc390a62f0a8b3c34b0692006a8b2c72322c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5437e88aea3eb2be45768aa515ee2a4457991f5159d345e61383d7007a350c1488295075617f406e8d17249648ac93a871b25032fdc2d65275a43e1cb2925c715115f29ac52982cf115d345e94086fb1a2e46a2916c3f107d248d41f883c9184e48b475d924b15ee49d4936d26d15f149d687d8afaa4db48f4402524b87d20fc49168715184e0f2487d9216a45b0fc41e48c2707d20eac93a9281250648b42fe80dd245748ac38d8af724962bdc91e926d20da29fc2e28a92a45710943968ac9095a48aa916c4251a86145c938871b24594a0e38a921710ae3a9c34e52818dfa1c04900d189240149e62e285bb14fd46268c48aa4a4eb309c1f8811724f149c6278841f08a149b691e880514ce2ba457782c90e9e46ea934c41d0b590fbe1f48c2707e2045c1e48715007e485c2a488570d460fbc0bc83eb24623ffc29190e90bf9480657c9201247b27ac5d38a6b241b2bb48d98af2a40b316465743f1903e309c1ea8117050e0a341f486d307e2111c227800d0b22111603983a304d600ba1f8c4450ca60fa41f887110dfe1c6438b906322a72a948a99189952216e455b515395da2a445798ab715ca11942ad86b10f323492831c66318010fc661383d505220a5401e906324ea1bec1f85063888a045c1e883e920c6129c22090d1a4e616c2831c663184e0f5401e828705220f44369906321a2028c18850d1803a085c60050638cc60f441839063068e3002831c35d0e062fdc2d8505fa3be2012222cc2707aa00f46a185fd00ae1644222505795da1d3c5794c278076350c831444587a20fa4369811707aa00f414a82911a8617f4222800900b20c442d792750df60fc47a39239101e13d434e45fb85920dd41b4444587aa00f46a18291052a003408a841d0882111437d85ad07e21c448c4923887e32a945358aed14fa2adc5728af705920cc43588fae87d3209c40f85fb247a045c92c83e907e20f5c82f803d052249c4613866324ea415c42a86fb102a0d3c07e84ad0e51415e212925e984f48f41f883d7007a19cc613859125020f5c01e86730522417c21292090b22015c38686fb0b5646a48688bfd95b628fc0d68bfc984f48f41f883d7007a19cc91e83f107ae0a1c1488425184e12bc21f800d20ae1c9c9348217033e454c9065057a0ae2dba613cacf15222bdc64085d7184d0fc691e83c9240a43ec1f84bc98e1a48221f8d205247a3aec33985250a52109490183450b223b9c1f88bc9241210fc9364bc98e161c3437d801f0616036455b8acf1522289c5798a3f24a614f42df8bc91cf54816902923d24de350c28b922aa40b0f2491e8425240a49dc901834524de164420f809724db003439180551ffd481691e920524c21c2c04b926ea4c310949015205879248f493b43e9a4b248f421283e910ae48141eb803d052a0a4414392710fea198c256926d24c21c7c4c49210a4c348142128af70fb2491618f8a52a40b0fa492c923d079243ec2fd925907d2215c91e9051012e17f402b8b5a9d4f152401f43e9a4b217ec91e81171d4e0f5c01e8295050e49c493083e90fea214c91e83d7007a19cc9028591248a4a06253843f24ff16c493dc055001949165698287052200f42128bf70e5616c489880c7042e067c92252058e124812753d259247a045c21283c924f63a9c93e9202a4f749ec93ec8531dcd49ee91e8425240649e61e492778b5e16b401f80a908f6003293ac4a724d549ce054800ca4db1c1c936523d807648f2938c5fb007a00e46a1926f8bfa015c2c8526d8df649ae20e8482a4d30c5c3ec526795ee20144f589a524a548160078a6314be29a45338a2b0eaa4812932ca6314be299c8218a64a4c312b427a8552a3fb0e8c13545fb904e17ea7e7c70d1f9d2aa62e58aa8a32f072c5934b019602293c18c8a7896030c7c580513d95da2bcc9298ab715ca2a444d18b571bcd41b68a485d115011f668cb92528e4b498455245fb903e1c94928924d074a10948fe81470bf6271c257803f0a561f6438e870b0c951f662fd85ad028e0f541eb87d90c961bb489e831100b20454836513d81fa480a3ecc5ad007e14ac3ec869d227947f639283a5084a17f40a783d707aa49948fe803ea1472b6c5528aed15222be45798acf0d56428a932c14f084a484c01f5263909a1fd2930cab715ee32045a0914899032b6c5768c8115e5497e9248af681fb0fb492f405780ae03f291dc70b0e4648ea90ac55b174547de57d8aa115ea2acc2ad91f6a0db016405780fd01b51c961488295249a207c37d8725242a49641e4906ca4bf0fac353506d884a48fc391834f20da215440a525d940225549294c7f95b22bac63f8af0a4b72c3483f52158e4a207c9268291052a1bec14392510e3a1fd4428906d95b62a945488af915ca376c8368ace8e4b493414882950df60a1c928842524ba1c9439384af14120f2457b9215033e085c1f683eb0d4e496a90ad21515ee2b4c2d68adb20f248ac57d525d852a0a1c9288af724b20f24918925b903e35645528af914a63efc5675259884a282640f8a0924a5495e55191491569495654485d11539494e6798af8938f115422c8009138d494625684f508b1493e08a869ea49b129c20e845489970e2c4fe4117822e48f401f828d17b2132c369819ca4972a3c5758ae3156a31cc578523d829e051c91e85fc8997) (ReplayFast.packedGroup 6 0x6cc0ce4291862e1012118ccf914c9075e9208290837f482c07e8425037e4a1c1d2842503ae08c4253870f0b220fec295924115b629ac5798aed15ca2adc9338a53059e1e648f6859b181514ae33185ac87f712b410883fb00aa216c00686a7250a07648a2866313cd08c622984f5012e109493686632521075e1d284252512129c2248591240616b42d8866f0cda49fc01f81d7251e44c403a802f036608c40ce43fb8422310c02a9160874b115422b802b249a10941fd929f0e1e192c92683a524a21094942869f0a5617f442d8173007e43a47cd925e87f7499493b429195f647dc148880513d6269463f86c7158506fe90580fd037e1cbc25684a70e4e1094600926316b60fec37d852324da198c92f8315061a015406489e687f71c9c397842507f6199c332803f03d2497a1fdc4ad24da4a1434f8d4310b605e41fd803d02f601dc0038055061e07aa291c5231a851bb6651800c837f115c01684251c1606fc39287270dda1cbc212921f0cde19b401f8df1001a449c92f526595ee477c9334e0b88ae00ac61c84251c16499494fc6630e4949961d2872f095a109494285fd0d3e216c87483fb061e497a705c7270e5e129c37d84251c16480c2d880a924bd382e00681e715ee003c7059264a1f7199c87d529d8cde487a905c82324154a6e3339284a53305cc824529787020db2945c02f24b301cc00641e3861a00340f1803ea417207c90592592516198c94ac42525214a4e50b85c514254a465488af7156e171493347b38f660ad4918528f98862822946c1e906294a2e944920b8e0e1c84569920a95972b2c51185cf15414a262129282a50f17fc1f4cadb15da0fa457c5259884a496427d9263176249de2d69202a4b3496493b8857250a025c229845509ea49b2942c4ad0d3949de2129275012e114c2fe802b21d249da941ca9115ee2b3c2eb9266a4ef10942d79202a4eb487c901526d8bfa1a7c09e926ea4c7189c61c40fd904e03f2930c6650a554976388871d08a5492e5768a91159e2bcc57b8fb315f1489e82f8aa4a3fb052c01f51b3970a47e2846c7991ff903f641180fca0bf0fc455b4c9799f22be2146c381192e33e207ec0fd0bea0a326bdca3f1e8a289a4b7cacf154a29f44b78a269a6f18b401743efa0be2bda1eacaa30ab62ad2146c3ef01fa17fc212828d083a1104223881f07aa16b457c8aa523122bb455b8af30ab634da639c83315f10f5614680fd103e0fbc2238441083a109438883d495932a845598a8d0b722b221eac5ff07a92b265508a6715d22acc570855b195e1ac41648c5887ab16b457b8ac907aa33e463943d594b2295c1ea85b914b531ce5518a8f156a16e48464ac994022ef48c48804851b0fbc07e828d0c4e2b2491c86310c4e11346af8d7b07da2bf424285ad18e52bf601d8afc9af70fb46bd82a118e535ee1f689df24d9357e313870318012b2607e828d07de189c38a8c0087db2ba457a8acb151a2b8457791b31af6357a146c3ef0da603f427d8c3f1e8e129c25687010e361c4c40f828c87ab29649138b86851b0a341ea43eb87d60fb435243d5875622ba146c5ad0c9613ec2128ac90c5a00bc14683c907960f522fbcaa50baa16ec50b43d58bee14ac01f428d90b61a940a083d5051a0a1c8fe523b973232ba916c2cf17450fbe41183eea457052c0a3919a992f325c1b3519b80b600321f7c0fd0bea0fba257c29523350fbe91580fd095e18c431385ff084a0fbc38f800f14c6297c53483e98eaa0fa2915c0fd09f62ec425785ad0c62189c93052138e46300257ec03d07ad0a469209213052227ac4028afd0d8e2ccc501882f159a170455a4291a4820a42909cad715ea315c57744af903e12ba75dc8491dcd37e6424898893cb0ae493147d99532423456b44af81fa13ec22c84af24a217fc212922b029e1f6401f8ebb24251f663ec871d24751f6657c8287052a00f40a787d90ce61a3c3fa87248fb30a1c14a85ff0cc61944091811f07d22bdc3ec89e5062e1c843fa80db10ba0f246fc522b884a03f427d924d08b217fc75d85ad0bfe309c6ed83e8a4030b3c7d74ebb8e3a0fbe1f78af8984f2a8c55a8af507e3156c2dd8b8687df49041f4d25d105d0a464d28ba7105e31fa07ec823104e03f208bc80513d62e148fc8af881fb207c1f88c2707d2045c1488447089a113c1f787110dfe48d41eb803d001a350c2aa848524de3aec339885501fa205275dc59100aa16c21f7c3e905220fc408b83ef1d7648048cc51b394ce2ba457a91b315dd466657b9245100d3aee2268c27233248ac75d9214a4571c0c75d91baa3330f242268c27233249dc90acaf718e72bb45488af315ca31cc55b5199879211342238c270e0600348cc91bb95ee29ac57c8a91147e415c55b83350b8a3e728cccea523310fbe1f483ab0e2a1bf445783e90e2a0fc461383c907de29ac01f8665001d0fbe1f486fd07dd0a461f4922d05221c4437f871923763004331920ca0e32bb457c8aa515222bcc5729071159d46ee61383d7007a350c1d585fd01ba46ea906ca6b15da2a945798a3f15ca2adc52982c9242946ee5358af920ae0b248dd520193d62e9c68bca6b241a2be2148d22d184e0f5c1488295007a0fc41f481170756345c915924b24ea198c457871b240149d6457871b23e9492e38087030df610748318482a457)) (q (ReplayFast.packedGroup 6 0x2b945798aa5159e1aa48504231904648fa0cdc81f022e21640cd86272471066e42c844f022e1c5c38c86ff0e22066c91a8231090e325c600851f8cc649b2118c59100ba1c5c38c86ff2472361411845178bfa1a7428b8d42846335240f1cab715ca28fc5488a53144e072c008831b0112171c486419b822e1c6437f87111552045c388871910b21b4c2278823074603f42c8819b03c608c46004487a12617e42d64231979602ac28f41e38e221bfc32587172472121c0f1419b80ea01c41a58bb7005e003476c819b0461078e2c8844f0e2e1c4476b8ca3192e17f4930866722421a9c407830f00aa078a651cd430bf200ec28b91f0992f155401d851b24dd2aa657c88af94d62b945798a3f14fa38445294859822e1c5c38c86d301fa3d1c61f9271005600b427a882323d221645548c01115e1bfc38b8b018e32051257fcf8107023d12554c7190e220d14186917507fe215491c48598e2e1c6437f88591d6a051242cc7191d6a1c4437f87172472216418790e90bfa194c8a94859901e0d2c78d472d8ebe1332253c1ad1d322642118c2c304d508563af8e90837f26944e787c882ff39045408aa91525045e40f81bf02fe045c3808d5f187d05fe08b81bf02fe1c4c38a8c3f0c4e30020bfcaf7022e17fc0df80fd084a129c61f872d0c66162c8a6862710b208c457f82b702fe0dcc57c883314022ef4402880713be0c5c8cc91b713c2497a0bfc21507fe0d340bf8df3007630bc24285b295ff3aa4402880713be0c5c58080a30542060406a423195fe20144f589f1174e254c65188330462343c64b8a5a894f17fc21284a7089a1c6c91390630b593aa64f58ba714aa2be2108d17b04210fc652c83f114b50846403833b042129c653783f114e135560e58d5494ab20cc1c08c5b14a9343e1c0916099472b8c55a8af1159a343c5474ac7870238b2222c09f007d084651991491461045e40f81bf1046045c10887130dfa1c5456384451d522bdc5768ae5147e2a445298ab70d620ca42e28465194511160df82110e2a1c4c222927108a200ac75ac8af1801328e570880a828b29ac5768ae5147e294c0f782cf03961ac40a288c4958f06fc10886fd0e2a1c4c08b882301fa2b1c6518ea98a3e3002651d06308a200ac93892210bfa43a42da8315090a00f40f64ac7837e08442228715158d2ede18680c906292b1e5358af715f228fc1c082c9066a39746054a3ba5263adc2e48a808ddb2bac5578ac7201a2a72222c1bf04221c4c37e8715104629ac57b8aed15ca28fc8c481ef05920cd41f6c9dd172d084608b8823037e084422286ed1476147c6008703176e0fb263fc52509092ede5358af91522415c56792450702175c4fe4b75900a2dd473d451f8cc649bc6a1851f0b5928ee376844523ea11440159271115f198c2fe90e90b5d216e3a787c88ddb111442d91bb088b1c0438d8af315ee2bb45728a3f176e294a108c117104606fc07e84450dda22bc3968211014602a40069159061a0c5c51d4c5fa2421a8251dca6b15ee2be45489057144e17747ce48af8da603f445780a9001a42b46a1803f1be231fc2d5926f244122be9468ea88ddb1c6c831921e888b208c0df84450dda216e381921480b3016400646ed904646ec222c823037e113457c923d154a2bdc8a48ab6822f208c0df803b1a8604f408b87130dfa1c542428ba10dda216c4578aff15ca28fc52981cb088922be3338857220d216e0df81170e2a1bf4411803b1a8604f4389848517421bb445787eb9d6629aa376c0390dfa1c5401d8d43027a03f418a81ed000e070438986ed15fe1112376c667022a1fa4333924e888b2bdc5768ae5100a1ac44f88145936a326208bc8230076350c09e81bf01fa045c22681450e0612145d09214827b053409e4145904603f40df8117028a300401d844d089e15549264145837e03f44118117089a1cb401d844f00721ef436982c31e3e00ec0a284830dde40720a2c03919461bb412180fb014a111402d41178076350c08b87030e3641c401d84850cce17f40a285b5242904f60a285fc822f00ec6a1811708a213d409e924d23e907be75a8aa4827b216c8fa86670fd617f208bd21b0076350c01c86d3084a12b4380844b03de486408b924d10b2317c09e866f15f647dc40291b313d504f62fe80f501f604f4017800d080609640ce4117a432109442d8a3b25364a7408b521b80721b4c942871b243600340528210a50b00e43699285250e114490d802b001a356c07d80a500fa016a943c4ad249a3002942c03b1a8600e436992852436003407d85fd0cce47d2942c85b084a129c94d92850cde16b2942c11723ed1fae09e86a2842b1fac10a8402a4ef01d48be4f1f9e3e2bda08bcafb022d499e1988a7ca4bf45640064f1f95f229ac5798a7d1e3e294a62fc373089a1c6c552800f15ee2be45158a5d066a317a926c6671ff1482e1b39203826603ba8b0ca5714ba343c53042518f9e09443e345f78bee2acc55085bd144545161b6836904ee08b2818c4eb1dbd38b61c58a5495c327c44da8c8894f312b434f4a67824240c2527c069245128ee5338a3b15c22bbc53c8e11149d06fe40f81be9c17244448e49e793ce291a6f7d229021e2e1a63fc03f1bde0032605ce2d100d279e1d68a6e837f208c0df472f863e0cdc50643fb956a2a8c5da8a24874b) (q (ReplayFast.packedGroup 6 0x187c30e888695930dec8c94a8381360032538c6b30dc521ce5e68ba721662d643a58b3685f7171423282fb1b011c9643989690e4928261c082c906cd224635a8f6a8fd307244484725893e128427085408ddb1b4405745f9878a00fa256cba7162d124e30a8ace890f26c44e789eb0dc61f1c403880509260cd454884598e3628fa1f8c45b13d90fae3148d3687530f0c8da42ad878a1fa2121c6270b19084644988f90559066e84985cd150504f60bd8724822f09941d440fd8a920faa02bc42500ae17fc27d80af01fa1bfc22c863115a903f640f80af027a015c2ff8823104e045c24386fd0e021c0c93491ba815f207c02b80af104612b2057c81f04221c6402b84fb0dda2824413819b0882107400580090da604f407e85ad1046090c32880af1ac62c02121c62d247102be0178651074605141218315061a203c1a580af007604fc89a42438bf207b2108c81f104e066c220841d027a208c83188230dda209c0cd84410da604f402b80fd0e2a10942ff92690422007c005800909f63004316802f04860dcc1f8807b14022ef45648805100e17dc18b8ed284870ae442b840304d61a6c121828f1c6d0fc64198c268423309c57b83f1042229c259dc69b08052c363548c0495c344dc4fd46ed80ae18c42ff84250dda2b5641183e88ddb111c37644598dfe1c2c22c4a098e221c7422c49c795ca28fc5768a7d14a629ac8cb8b3b1aa9216651c8af115aa299451081ad06662f9a37dc28f05161bea2fcc28b1e3d12b62ff8487884a0fa2221cb0d20ed05f65d58804827b17d402b411595c2201202bc0fd084a1bb4004800b083e107402b8823103e05f442c813d090e209c08a869f0b5a12b427a855524a200f437f871903da051418a830d0696282209ec859083e002c4138009022a10742128447087e110c4e38bc90e5249bc01d8039027a1ef47e7830f068a17e24e3cc970d3d216620f800b104e17f420e87110e3a1c7c3828859138e00e409e81ed17420c540a248598e22107c2fe84250bf2214c4c483ef9dae16420bec82707de1bb4411805701fa10940be8859090f42b4851870b090d21660be91070ca610943318bfd19461c8c42c4ca3884a427439485f921f2192a5fec17d0882198c329906c82fb441c01c803d083a00242128447087e05f433985910b622ff4386916110be39046515161902a3e141a480ac994700e41a791050562328c0564bfd8b62192c0518bfc82fb441c01e843f088615542238039084a05f442a85f882fb05f43535107a1f6441c91c8c010e46428a8acc66d23dd441e87d8425088e10fc5e48c00a1d314a43de50ad88821bfc83850a182f6289a84ec70d22a541b637f915294f327fc73a8a368fd30ad420143ef80ae0fbc4138bb687df1bb441180fd00ae209c382866310a2199c38f871d0e22002421283ef02fa17e4773814482fb00242c8881502364274066817c87df214438883ef24a21a9a1f7c8510e2210942c886a70fda17e4533909c83af16e42de8a1280af1bb421283ef1046207c3f4805714f2110421f921f03ad29e640f8057104610949418057103e208c22391f480af002420f811514f2107c2fe881f1046209c20e842520da015c09e8ba12521015e02b8b5b138d41b64118827083a418c2d6881f20d9418e2d692148fd30fbc40f8823084a1fa4831871324e9418e40f8823084a48dc941501d85760d041fe47e98dda002420f83ef022a1c963f4869e87df207c41386ed084a208c1f790630e4a4a2421f882324c91c968318823084a198c80e843f0e49407680e90639046110422391f50882208c331906320db1c0c8dd5063904648521f7c8270dda418c212882307de41b2831d0630dda209c41183ef25113ad64028eb5212729fc2eb8a96a0c71bb4413882307de1094831906d887e4992831c6ed104e0fbc80ec66310464a521f7c441088e1bf438a8c010ca6198c80e89e907dd40766078a91156e2b940f7918918c5357e5358af91abe0dec53e500d856a00fa4bcca5312f2289a7a3c9eb134a3202557caaf15113c7e142826a9d6f41b44024eb5900a3354541c5d115052abe54e8add155e4954754c55b18c53a6628d85290fe91efe14487be9c830dcc6afcadb15da357c57c42318462079401f4ba395e628fc52982c717451f660d68a3c83af075c3ec4e11832a225a6f9c8570d392bee1c58dac8ddb209c08b41d795f647dc0eb88050d5627ac5c286ec9abf2b9c5868c828fb32bec56c8aab15861f62687caf915ca2bcc51f8a7d08ab2bb482b8799232508c6921803e822f207c0cd811701fa109411884550e161c14386845309f616442fc864b068a0c3c18681e724f5282609e80ae88ab115408b8a09176f1c7c6004a0988aa066c2128a09176d328e06283fc976f208c9044a0988aa484c08b4455822e066c21284550e0a1c3442cc8590bf1147e0f4830c88ab045c1188b5b0336498c21284550e3a1c7c92e8851012e00ac27a86a70a3e208c40a80cd1e36358c90844558462066c931842508aa025c22984f50a3e208c89e4455822e066c212872308aa21666b1864b95b629ac57c8af3147e1cb45294455822e1c8c0cd8adb14d62be45728af3042b28fc10a8a7c8463066c08b84550e46300408b819b08aa1c2c391871d084a192c6b182308c97066c21285f990462822243cadb15f2) (ReplayFast.packedGroup 6 0x2bfa3f0c2cf1efd1d5647b88f48a2f0ccc43f44cd832e00320a2cae515f2051409e88530e221c7c51f8a6b15b6376c7488a7c828b05145db813c828b0514313869d0b1a1f8402b4145827a1c440a2871d15222b6c55284351abd051609e871f0e221c7428b814514c228d45688add15362a1c5718755086a3b9c2668a4a828b04f47738145027a1c4428b871f0e3a2adc2d6845b15f22b6c8d991bb152210d490751bb93462d5c4f751b394b22a745238a9914621d548354e29801202b20a2c13d028a145e3138d850b22163476b8516828b166409e871f0e221c740a291b323750516569814514c22b4456e8a9b150e2b8c21a87550ab60b2478a4145828a2a441a2846515a62a942ad85b91c52348c8e6c1c1061946ee55b8165028b16640a251b3827a358c57e51a784be0994201517b8b762a7a5ccc5bb17323ea28bbc089064e0c028b0c2c921bd1c9e0358726a1e718548794ced853e1e846764ca389ce328a895c8c902cd35463588d50a20f05040a580d8a20b0adc1fe506b859e0e0483550a1866a268281ccaa30b762ad2555caab15090be637382f911a12aae5688a991d522aaa792c1790d453c0e1a684049adf02740064c9986e60e6c1778c77859229aa09ec81f02792b9e4da8d130f42426413887c8931f1d84443902b05e234c4362858492531e843e2892916211c9e03184c88c4704ac0b344878d522d4c26486c6870b176c2ea8a9684c309941308216827b121c09e85df15ee2b6c5798af90ebe0e145678623144e0cdc2ed8f9d1bc117e61e385f88c47121c09e8af7070a1c9c8b08623100a466454a82a1014619b43378f9b007d13165d3883105be40e2256c4ad13d50e1657c813d15e6121c56d8ae515ee1c9c0f985df0c4620144039199066e0c7c5139001156e13144d8875f0d520e1450089551776069c16d88d30b36159c2b28be30dc6219c3d08ff6898b2bcc56d8af90ebe177c262490b8b762ada311c13d15e6121c56d8af90ebe177c4f584c5974e0e168598de08627009c4c7862285230c7c63b413d903e04f2103c99103572084535413d827a194c2438adb15ca1aa457b85df15f206ac3908a9105222b3c2eb880513d627c44f48bbd174e2f3448d89b5181e45841898a6b1ade0e041648f091906257c10388bf11de0e1455b8c991ae210f42b38f0310ca063c94b43858bbe19b4337803f04da0e1418b9245066e0f247298a26870b0b241c08b5905de069c70b8049228a480c504431395ee2b6c57286a915f22a4456785d7100a27ac5d389e9181e27c44da8bbd0ca60e1455b8c99225635c421e8567038201fc784820710ca0734529834107860c4a1c2c35f15222b6c57c86a915ee2b3c2eb880513d6269464a89bd174e2ef432985df0cda19bc01f826d104a376c57692831e12329c2148207034e23bc4ac84c4852306ac3908a9115f204f4329848715b62bdc57286630cca199c55b803f0b8a0a44552882714d6458442b838510160c5c9228f252142474a20dc3c922090e163138ae50d522b9a148c5c51d5232e475b41ab95f204f42438af70e5628fc4138a6b1216003c56d8ae50d52198c332866710ae154455b803f056a441c14881ab0c4e1a9c0bd8a270b92202c4f589a5015e090a0d5cab715ca177c55291df03de06ac4054291867e0ca45138a5302f60f2414841ab8d5227ac4f889e913e626945d3895f136a303c467843715720b5c20d842f106a0e140d5490b904e29ac57c8487147e2b6c57b8a7d06f6242a883c2b50e96376c3d79230966f26d44f7458f98b617fc2c7413d903e121c57b8af9104e29ac09e8acf166e1c8454885d7100a27ac5d3917b21652cde09e921695cf27ac4d280af0b1904f6573882714d62be48d3848715b62bdc42b8627166e2a44792813d144d3c9616483810c4e2b9435483370bba202c4f589a5179a02bc75ac59f05dd2b9e4138a6b15f22bdc5528ae7159e18547928cd498272e9c67c4ae79826209c57c91a715ee04f453582c907022a947d68a2688371aa44af82d505ae269421b861f110e25648d9886515ce106a609caa5104e29ac57c848715b62b943548af70bfe0e041649107147e1c8454885d1086a304c51391bb22ee3c9475a5177a002208c5299253168245da8ddcaa5156e07bc90251b5866e289a8d9c42f0aea257c16b82d510c9469e40f9160a3270b344355161a2c2280457c8a7d090e209c535907f22f7208c6ed44c584561d043a287a30989458657b8bbd24ce201a5c1c6cb170621da741c14f1d05446616488d08d2b0ad43d78694a20f06b419a82ed0af2241c48089eb1666234488c880aa1f31e14856c39d10850f168ab83c5080515e64d28bcd0af2257a609cc6500d2304c4f5509d85c648a2849c341211742ac4f0800c94b70b2452d506d88ca1282831cc950ff642227e7c2e30b093dae2c4858100d6321a78fcf09110d39060b9869b0f5a48c26c0c34d02f6101a69bc071001933663d782b5078a1a542014ca389d61b1a64bc393211502be2128cd9015d10de21b87690d8d309e0b0868a97fb215c0bd91cc9793212c4214ba1928610e259bc62720a12c060d69076890f208c413881f15ca2bdc2438715147e207c57c8af70bbe378437683351602201a53fd1a7142a177453f4b0190e627aa243caed0d622bcc3cc8af920ae345c5d3848695ab)))) (q (q (ReplayFast.packedGroup 6 0x1fe290cc2b703724362908c8871116219446c806305de0bcc19681b0a41f0ec42fd4beb8a9a2faa906c06b0c2e160a8fbc06b0b052d4e3b181af16a5479e0638af69eef16ec7bb506184064182724c5b71c9125d6163897495c3001c5704bc58bba2f128b6c55d22d9263e3b1898e871b1dac1c64e498ab639220a2c31902890a36164828c9efb172c7be51db8b7648ea8c5c1232315474e6cb91e6a26f072c89b46958d2e1a52813c5d3204d47162e8880aa377002c8e251a38d62476a89dc5dd18c944368d180d4817b173c05e50f58c0243d285cc85722193aa616490b8991f0b1c64745b98b723aa24f2c78513c944ce1649296a2130d048e9510189fe44ea493c5bf124d43e60f48ea4a06b0f648fa4fbd909a43e251dc8031475136e26d8fbc80f3162c03c441f883e40d282dc26920b53dc616486151ee233e286cc34d21b143ce03586171f5143ae3bb86d6a0df1e7c588506d8f4a073c9115017808a45127f8c45b202d3ac60dc86d694cb299456d4ca98e9a41ba063c81f018d324e3fc8dd10aa532461779119120116f621a8a56818f16f40638c91102e0c5c408885119520a844118af914d60b246494ca99922031c4088851102e2e94411831719520d4c5544ca995f23524649caa514d6289c82b90ea992346ec8f7913298372a9453e8af914d6440456748af8ace324a2decaf9156e29ac45780c7192216f45b888551dda0b243f08aa4965b33e45f28f548fc32b9465490f28b7b22bc6488c1b15f22adc3f08a6b018e2a946a483812426215452991f7144e10942de8069063a1b547588f6d0bfe05e435047e18fc2031c42a8bad24191f864118ab7018e484c42a87e092eb01a418e8b2c8fc335245358aa514a61f8451383810aa20c747f8897498372be45358ab715ca324460d920f1a9222bc0638ca9801e07cc56781ef154a481c579861519f228044b8895111a647e47aa8ca91d961acc35a8425144e017443286d511023db4009817522122a4429e906ca41f352455b8ae5154a43ce567905715da1ac487951f7954a294c9078a26983729ac64888af001e214c6f248af915e2be23f0cae515da1ac43f048af94d629f41c080c7192222bc55b908705922a9460d8a26915f47dc6488a6b14fa22bc55b52058dae067c43b48af818e35245528381183622bc89e8a26a3ef47dc8994f5d84be1fe260dc069065e3d7460d90b8a3bf0d4c409513394d6031c007913d154a44cc56750419bfe1a2a648cc9115f123162dc855b0d522312648d041018e2e945358adb15ca32442d7807f240a031c9088af30ebe294c53e907f059e477c5004c9195b629ac6488ae4a427215471a520f859e0e0418e8f5c992341046488855018e2dc49074c9195b629ac9098ae486470b3c1918c90a4274814063920f2423205c1a48214a41f2adc3548aa5240a156c6a4920991a62804859875f15e5481682091f790a2031c40850278666409a764c51714652ed603483810592156c468896d13f624045da90b30d8a0bca3f0c1ef15222adc5138a5308ca1f82462cec9118947d618c831d142141ae5308a9b158a29d48358a1ca3e31974588510b859e3d9c6aa5041a21646ec5728af923de2b3c10a834906a6352482051ef869e3002885cacf15f246ec8858aa50c2a2954500897114fa300480891eb86a6289a8efc911191d4106552904114f946ee0638816a217031c586c853102123162ad86a9118a2ccc21a8b0d23d61b1c3cb910aa3672be430a8aa4a27b0d4c40b513395f229f4880ca2720d70b24635504198d6289a7c0c333144d3a8e5528e8194fa1fac7408a269a1f1aa421a896a981313fc27b87f8818f207c0634ae181523ffa532ca91147e3a8c513496b98b21602063c0c715c921fe18d8333141905164b59040818f04f406387190dda05141218c00828b2be443f813d018e1c640a28a650b5a208c22d85af00fe28fc5298d170636072c5704a65827a031c38c8717028a44cc4118d6314d60e04687487f827a031c376887f048648e243fcaf9027a031c38c8717003e0514600887f14ca30245544a659a9229ac5528a65156d302642a817b06a244d401d906890ff051409e80c70e2e1c6460086ed18122154715882310fe3a445528ab70ab631dc5328a5714c636263588bb698131c646008aa515e62adc63b8a6b0ab61c6438b801f070229945488a3f231229f41a58465065a0a9c439892f12f60f8c60485a494cb0e046bd8a91147e3e04513487f94ca2ac454f8a39151621fc5104bb79d923012063c13d176e0514880813d176e41ac2d6845b0b5e051439488230f162b4c9208057048616342c985ff229a017402a91b105420d4c7c280c71a92217c15b8af914d620bc1c08a01120a332c1798d890dcd41ae09e8bb7028a41ac880c7231802090c02b88230f1541ae57c814514d6208c9208adb216628046658af31d222adc5868a90976f04f48358723028a2edc2d6882308b6490456d8af31d222a948808a90976f04f48358723028a208c5db5133904641c2568cad115b541ae0a2906b15f229ac5798adb147e294c18d89d4a0d7051410a9233027908565798af914d6085456d4bb7976e2b6a7bfc75f20d53a463cc8aec9abf10d45484bb7954a2a4421a913c95a31d7c5528a9115a229f257fd133105d2b4692d8d2c828b208c0a2487f8592) (q (ReplayFast.packedGroup 6 0x4ac622d86f696ff086c11081c1062e1b945bf880aa55f100c06683fea55b359c20152ab868e006415952a9865e3aa2953c70115c136461a68d9097272e4c40352a589ce138434152a395d61aac56c442388e6108a950c2830479480e901836ca17b14f485e4dc9856e372294fc1b70dad4a7615b83fd041609aa94dc6d100ad1d1e3a68747100934a60b78d28a52f077c713529588e612c2949c1df0ded4a460b083dea51f07848c7528994f628f456c8a69054e06b41ba82c922d14a1e1968a0aa50b0e2c4d94dfb92aa2eea6f1c03f21aa378a2ceca01174e25f42ce8dfaa507352485a49af935e3fa293ac2cf1f7549be7dd84650ff635b24fbc5c313ed49b679e87c69f7711940e5832701123eec644504d8f6e4132934c483240949965a68e59037600b4228526383c20d24930d0db1ae9497e423881099531aac6544c45988a00fa92dc1ef244d494e29285290de50a3e14482850de90a2e145828f0de9494634788109b9f2adc5298dcf144d3dc67b88ad8a49f10d40d68a2ea49b29f45798cb5147d3d565528f55156d48be83b922ea4871bc43f94dd78056375a91fc351133948f6503887d1cab29f472a8a3ea47748145ec8b4b0de948e614a87bca4671c2c851522f9d2a2a22913caa5152228fc513902715b548968de8adaa4431be437982930f79482638681df0df129965328aa4a40b1be486a86f2a3df1bd429386f8a3cf40d491351dfa2ae10020bfc17f007d085642891de82ff0d247a140c7842a05fc3318827018d438e3588740a18f2be40a2cae515e629f45298a3f07160a9c0e58144a16f002c72c42af855e0f125d1cba315d93b6616390b695c31b6413386d493670b1c18c8da68cdf0d4c6ef421582fe209c063866f0cda085441192051786479c569881f154a00fc56792410f1647bc7bc881700ae26cc8638ae10792006c76c800d08e212cc8718422a3cf0854902882723cd481610a9205204a485a902c823103e41c28f3d1ef1b2d43763af8adaa12f33e4535506b80d20bca4d9caf315f218544178ae5147e294c5008e9113653a8e27f87909b570c746694d8381460d2c6d58e5285670acc0ee821e98372b8c56c86a916a908564138215103e306c600871f22792b460138943087520663c686d48aaf12e425b84f50aad085640c8215104e207c5544819842a209c40c87af095515ce2b982ee93b323540d84819904e207c60d885f244229ac5728af315a22be2255cacf1d4629aa10ac82702fe207c42f881913b248bc255906b1c760852255c0a30696425c2d884ab1035276640c801f02fe425c41189d89033207c42f8d831032208c85150c781460d2c40b9097095616c24eccae5154a29f45678af3147e289c5488e910022058c2e780691fd2276445e832d0185425e051834b1fa72b84912407d824601f26c1c3491b053dc65758a7b15e246f451e4819869220627a4c7231def3bdc5524f43879a437277bcad315ca2b6c5678af3152248cc57646dd83721b7231bc6370c6a1aec7584ec98e4620426f1c289043d29965328ace9b572f641884da79e8620ca62ccc5918d135161a88d96984f376c57c4bb3954a2ecc5674c258efe35e25dacae514fa2be45798aed14a628fc82b8e91232e26bc65a4bb38c2a2be25d6c6db00ae1b5a596c3b3053e0f82561d09715f12aae54890cb14a529c62338a7093ef11944fb4a67811e4292519c7111e55285e16388d292f3057c34248c5984e2ca23f0cf4919b91ebe391913c82ff200c413817e8ce718545c28ba72102431a332c97912d916e64e38af28a2f25fc2128ef683af215c15a876f0f5e1fc20bfcaf703ae05fa244c34f10310fe656d877715d9075e57286b11e1905fe5728a6b103e479c0bf8af90cce199432987e1154a075c1fc84890b722adc8c485168b731c5c56d448990aa484c5d684888a2f0b242ad867289130e0416481ef176635ea1fcc2c903de48220ebc7e1154a0b2428b83f9156e156c47a88f70b72075c388871d1509075e244855b03ae19ce6608465152112262a890250036122228bc855242605ec1a892370e3e007c83480db01b2026c01f807b056a0f2453343f987020b241fc871f0e3a19cc50b8a330a2e2a02339c2c90ab6075c6608bb508ca284a1fcc38105920fe401f8a170ce62a048128ec88ce719cc8128fd30e962aac51943f990aa0b242ad88c511a227ec67c90b30bfe1d2c54888550aa241241fc8fd28fc32a943f08ab695570c5c6a24a1b94fa305451347e18ab60b2457c838111ea234447b89fb120216e4859803f0e962a443398af314fa1d7c60a8adb144e432c38b920514a519ce428871d0aa230920bfd1e71ee22b9440f8a6b156e48e43548673001e2a943fe86531436378c3f0817e9437003c50d87e18e321f8457c467395561c743394aab903e194c0bf87110ce719cc007417f82fe2b645618aab0702369c419467390a60d3c15d8dd30ce6053c6d54a1b95b22b0c5968a1aa47329ac55b881f154a194c56786a915f21fec2db861514aa3ce4500897112fa256c2d04d578fee355c3f8523786a23f4a7aacf55144d48d65138cb714a5378e00c87231c0619cc0a681431bc548ce3cc8ca8a44f0cbc506522186a6360a7b8cf711b41487e42291df8e3e477a243cecb090d486e27c85569ee329ac5528ab70ab63dc456743f987f2) (ReplayFast.packedGroup 6 0x28fc5a9c71f102d037e53e80df15e6044e429898881bf2be4696821515b625543af80df0b1a109473a8ab9147e3ba457240df95f22b6c3af8a7d058e34b410a8ccb120a25542ff80df17f22b943548cdd16a62ae484c8c95147e10947c28855159e14f42c9805d05de0e4c44487d11a32273a06fc5ff15f22b6c3af8d2d1996255418d8a3f1dd22b943548bbb16a62ae484c8c95034e0ba417284291f0a29f442a8837159e280c502853d1a261f1c3e8879f0552222447c88651126037c0aa81129d433d645604d2d95b624141a98351069628fc53e8a53035a264443b8a6b071630864108af897f3085456d895507b63ba45798a3f13022bb48738955035a24143af8e750d9210943fe82f100ba164a10acaa5042a2bdc2e88c20842b122c6af8aa515b625c45fc8d2d042a2b3c75081ad147e1c7c90f4ea192e22b6c552848b1abe2fe410a8acf1d4225545aa521fa43e15748208ac0a43f16142c080690c2a289c90f8af89d431fec355858115da185487342159a5a122c6af8aa515b6255410a92f714fa2b948128705147e484c0d68ea1244d34b65fc848b1abe2a9456d897112aa2bcc6968af920c61d7c36386cf0ff61abc35681af1646161297ac75f21cf207457c4d2d92aa2a9456d905d1c392fe64aa90e717f234b457c4bf9954a174c51385cb159e2b6c482884717f2262497a8a7ca1cf2a942e98a270b962b3c2458d5f15b6085497b8a7d15ca1c149094d2d954a174c513848b1abe2b6c5798d2d0ebe2b9473a92d9147d2fe64238e2b13123e145298a7d21ce28fa10ad2f50916357c5528adb07b224144aa8bf9042a28fc19681ad1e462d525fcc90512e2289c50d80690ba62fe297bcaa512e2255436f86a9018e2d5456081ad0aba28fc10a8a2700d2174c2c252f587160dd40d58af8a5e7249c5604f4f95ca294c0e5831b058e20bc57f8a0112223d3c97649b38cde28fc415867714fa217c3888deb102e007c1a589b30bfe16442c6807100ea113c223800d0f1a4bc694f802e9367294c196838b1366316c02e8a010b2224144888877033e1b5c5a787d3023e034c03f92ed0dea4bbe0e090a4a5db294c57281cb21494bae4a68c0f124d4ba600592e7832e38c278bc81d15da1fec4d286cb0d8e1d34579884510221c7c7a94e5594fa0dd478b8e5525cb1ebc5134f2d835a1d7c796529d8e161c5c5728adb035a2eea75fc90512e20cbc5528ed9182a01a452987ff05920bd4535819f104e2b047b28acf22ca28fc0d68adb0e2e497c57c860b1d7e161a931c45f08c62c4a55fc1ad13022eec70e8af892f3181c4bc493b92762afc56686011545490e18f82c720a5473e4328389110d1db67c386b70ed9441e78382cb0eda35e635c895e899b1c3440944b58e1a498a158c21f043a0adc0de425b97be2c141e58b4a813300bc35d8d7880df00641a682b10576473c86c803f02de01bc133825b04ca441c94e406f80320aec1a691cf21b2076c921816f005e06f403784cd08e6110425a80991e06101c0a5812101a102663f18ff080df0d340378098a48700ac016854d037a112c3c69243096907c61a6801903e2087a971c1751b9932e665c880492432a9457b8921156d0ac60ef82b1043d357630086551ab9365601e80390562087c5ec83fc813302640b78d94a5c335d40f090daa5bf0cdc166805f05e134f64d29077034e1eec5d386ab1a7a320c65182df0726257c4458cad1df13fc638086d49abb16ec4f589e913e62e14607899b1aba472c34184251fe14b7628e85290d494b6e22689e296870c840e58b4319a13df633b8ab71c123df25c6c55d158114064b98b8512a6265425185010d1526a60d689a9171a018c0358f82a5b30d4c774497592ea16ba820c4ab1dd2031a4bac0a1007d12ae1a4834f2082209c3f58a7d14a62a941a98a2714d60dd44ba84ab156d4106552834914a60b1c1a98a27069e29f418b8ac10aba4b64567925f15f20e2c60a89012082234296ccaa50aba31ac40844ab94a60b1c53e8a27154a209c5358375182a240458d8c8f00fe2f2c25550418692294c1a9834f062e20443fd82c7154a289c0348a7d18d62b3c4238af90716182c6d34c6b858e29f45138aa50cee058c63586011eca173c57c896f171625dc5c288450cb22e7443e899515e63a145968c7920811bb6552858d102e42c43764ff3830e09c412681d31fe60aa296bc4c90b093f7e1c582a71fbe0f7226dcc0f0df2116c6b6412d825a04ac17f422b89b608ac3a24c7d83a6023c63e4d5f954a357c56d52d585a62192969c9eb1f854b4631683eb259f06e45a752cd8eb61d7444552cb853a224a6b0c5071ac21f1a7e0c7651f8143060cf90c09da30a9c0e38ed107c14b263938c0a9e0705bc78152c7940220ba962c8f70b4926be4d78cd0a0c31e043f94ad58dfa1bca54bc385142a173450c49e793ce2a5a101c20315aa418284cc7a121312a5e54b8a6f1e2e28520f8d0d9032e07c2961c391106d4b0635590369327222c35b8992a5770c7c95d52b79116221c43592b7011e3bf295fc25b047d4af615287530f914aee1638faea133073c84c52b983c2389a95bc89310ca023c81752b5886a48a26e3cdc7169d3ee632e8fb886ef0ddc59452b38dfe48121d3c70d209904761ff840522ae09a408e83a69cbf0dcc72f4f3d9e7a326a949c70f2525))) (q (ReplayFast.packedGroup 6 0x42ca277cacf15ee202485d933f15290cae1958e0b159e4cbc52987090f562bdc83387f114fa0a64192881d15f2209453e8a5314d60dec700892f174e208c5bc8ac08657207457c8e0b10ba13bc3a58acf15ee0cac54890bb13d62e9c3b9cd8f23ad0cae38487ab0de6116c76781c11c164cbc5298af726520caa277c709057613bc705932f14a61eac57b87f3265a0704379845b0a32154c195c06f1d8e289c4ed8ab70656022498c8fc713d21ffc7db44ef8f5600b43b987f309de3af2705c7090f562bdc99a93371c161dcc2a787f29c172bdc7059334a67f3b1c5484e0ba65e294c42b8a7d10962be419287091d9e0704705874b267634b439d907e9c17212c42b88231d9e07043d586f315f229f45298421104a1d2453587eb04460b3c1bd8d2d1c160d9a99bc857266d3af64128ebd0e914cde3d587090dea0a649978a5314fa0c9499b533d8c162a9299dc82514d54cd63d58709266a1bd299cc7730a9e1fba99ad32f14a62bdc99a82bb14fa0c9414c933783822efe53e8a53103a209457c8a6b1c022efc6965335a65e1c243d58af70fe21fdc3a587711b8215242a88af91522413c01f816d265a07044128a6b266a28045de9198a66b20c483f837314fa294c15d8d810806491451383ab0bba3f147035333a2ae0f1c2014ebd9d7a3b3a998c17b1b21263e088898ea65f0784996c7091d9d3b362b7882b159e46cc8fc89711d9938d63828e348ccb07bc55b86651ea94cae3058ac0a65311dc6f6409d983a16b42d7809d014231148d4531180324c42993c00923614c960cb81eaa64715748784e25834e000481582ed021a38925a5d2b9224a07845828b4b02960c4239ac7350bd52ee61a68bb8a6431704342531f8e362fb257fc53d0c0a2bfa5dbc563176d4c7643c8953197a372c24f531b90aa206a98cc5c910114c5e7018556a62b1d7c6c74f6982c61764345453780221c9217dc9e91636072c19489f1136a1b943fe830105fa04dc35986e9016a303c43c82fb0112023c7b488650a6e1fa2160c26305814c4e12c821a971718042ae8b8a982f44ec0348c16a623154439084b89aff0aec3908d7e91330b242b180eb0106017c77788991211456e164915aa61f35b416387549987072c18d82c7011249bc66190a4a61b158c430530b80ea05dc06953098c763b82983c5650d6e257a982c815102e1c7c42f53038b2613ec2c8530188f216ca137c26f1256085a97fc4790de61be458a829312594bf6050809d188a003297dc5ab029a481297cd253240a05342d842798ea609e27fdcffb1c014bae717912fa25e1be28b6cb6f1d8e02845a34305860a246c5e683ab18de0dd4164819f06ce0bbc111912780ba06749155125960a11fc0f0870323de4ae4893800d1ae6449461e503f8c7619ec81f8842a20f0d246ef4dfd94fa201c1c58dfc975713043d1873e891321542444b419756201a4e1c80b168241da3b6cba7170a15747f7882f0b02095c08684e9110e009c4a189c322da4bac17091070eda257a975c003008e1afc21d516d970a15742c08427220f2e142c084e91d96441c4324fe7800601148b68e510a1b143426349f7a5d627da370c2a70a7a00440b1868b132e266447389511a2632f425086e11fcd4bde94d8242a567089c1b3437786f20dda945c82514b1453e8a7803ea5032094576526d9bea2be2866c6052123209c5604c3b8016107461d500f954a3cde3008ac09d673cdc24f4e8d9fda1614716ca8f086a2b62592c435164934b67598e06986f0a3c61b4c7195aa1ec49594bf98cd616ba41dd0cd018514c675c8bf7007644c2231c2c71d190e360e584630f3e1ba203bcea91c5a3f4202ac0550b22164c27d84530012107470280ad029a16b202ac38d0ca616b42d78055236201dc20e802b08a50e362468af917f2241450089091336123440b8317069e20ec53e8acf15b62a445138a53071617640b18dd91cc21a2434283b5076614c430d8893071a221a5fcc48d102e0c5c1a7805d0db920ee02e8931120a1b7653e8a5321222be2246d00f10761b74246913d201e205c1a48847109234b42c684251042207453e8acf15b6289c5298aed14d6058c6388bf912613d662d885ad029a3d6284cc02b005a01dc00381bc8dbb123480786dd089e111c84c8591243e06e40da928aa43f20e436b50999aca210475846dd891a403c2c68d6510821b72746c3751d1a31c272ac82115e629f45678a5314d61fac6478bbf1ca912368078d2d0e321c8c3868847091a35942c68425103a2bcc5678adb15222b94576853d1d221d349368ab8891b211c84c85ad0ca620745798acf15b62a4457286a90a7a2bb4748874d0f8e27444eb89551996266c4ff86e3084a09fc2465099805a2ec441d858ca01f3b2440888151f0a1c6438683491f07334c7c18eb99d7216ba7c1cf59007605349404f59a26202b42c880090c86114a696c71f1a3321144084cd38b2646c402a80090b5e31fc2d84c118112170c8074bf995e61d3435589550d8d2afe513831d058e0bdc48288e712aa28fc1aa835b035a334c17682f1154a017402f810d17f22bcc55f884915f21d7c66f8e74957f26040d68abf1c3a2b9457c8e2107221d7c5488e750d9210cc7c14bf99786214c5488bd10022304457240df85ee2ef48cc82c715b62be44828d2d01be0c641c582ed035a) (q (ReplayFast.packedGroup 6 0x3d640a691310b253e0e42289891a321c743828f811f0542de4228989103e346438e87051f023e0c520cab70ac62b024c8cf8115b634643828ae51322346438f8705104235524c8cd190e3e1c745488991122626d443c890f134a1aa45168a43039632240d6831b216e08124c8c90f179a346438f871d1522443c514899110422902887cd190e3e28fc48989b510f2243c4d286a9039632240d691e5216f1244782506595b629ac53e8a3f22b62b92823ccad11153f1e01d80390f813e5e1648a2a814b02940064b8d971a2a927c0c7111a313d3e14982850fe138f63858479162a14a451d4e33a3aa2ec2700c17b10ae101a612c713184909665d3893d106617b41b980dd06e1026e1fe8e01005209641b888271ab645cc04d80fe9c0345d4186439d8c820e7488743e590860f9474c4dfd856a47426efc8d1134625b45aa82e985d216126a1c289007d0e1e8158387239e0bd25e4c63b179134a689786f290f721ec7b449d3999a274c7f44cd7909e210a2abd3170b59147638b8cd708f23b5428e8556933f38248a942bd84be0af248ec4a523e523d699288b28bd3070445945e79092379228ac76f1c790c162008407050e0afa120c58d1a8617f202dc709265e0784694831706920d1c1a08a2700b60c5403f8af70df21bd422d8b4701562adc2e482411f8e158c6f04241956e29f456d8aed0d560b241ba82410562158c77242b1a58a23d2120caf7133e2be202dc2b11a520d0453e834915ee0d1c18b8adb265e2bb435581e10e120eac18386f90dea47bc827923b0f2e35a40a38a6b05920dd4182891d0a2a31bc1778a1b033e0174552922b00b6067412081b3003a12a48d8451588b62bb43558907120224144e0891914020da41b38c83045208941138af91dca386c2b485e70bd2145407284e50e7d24761ba82c90756234c468891d12020d9c63782ef0446067c8934305862e0c12694c1e10e1249824cfcc2713f90ac638481e10df211fc55b847315221bd45a3841d00164cbc56d82b114fa34a457b85c5133d34a63849162933f267c57b4ce7868e46b2158c1e10e120aec1a082b10796380400e91431a51267e55b8aed0d560f641988dfd10162be44f589e9179a208453582c922320dd40f7856305de2b0402e8f9692ff1c7c8b14935833e2d646ac43f9866e0c741978af714a629f4429906480e72be45678ac124da363c6738ccc80e337ac5488a6b05921af4398881100e628fc038874b07f21dbc7b6877b15f22bcc4f1838121661094500890512a21bb42c8912d159e217c29e89b3144e176473d46ed80ba01d47c082ee80e3439c36b819f00e628fc5358935144e26cc53e832d17ce17fc2c8807500e21bb249aca6b07021b5c0cf8073147e20446f58a9105920ccc176890710f2003c05cc85110aa2bcc6068a7c80e729ac2b7910714a602e436a86d7089e111c0cf81b9036a00bc00680730b2217fc3228af917ce267c49a40b994d61af4398874b07f21dec57c90b31402281c43e80b8926b0c7451340b9920a2be43378ddf144e29ac1c082c9062e0d241a782ef14a629f402e80b90b2244b4567490d8a7a3d3a20fc7ef0fe2152420f92a10e9122ce8f786f91c6249ac85b4665870e0bc481582f5059a0e247b944db908e38aa0f1c81f158215744248665159e207449a882115da2a445358de503c61c4437f8af315ca11948b041e3947e16642b791891522204c5b89213062e294c6188a27002201a404481e3017e243445981c109b5199640f8ac10caa16642b78849103a2bb43328a911bca28fc5b58ae50d62249c232897f22a626d47768c8914a5199640f8ac10caa16dc30085990ade212438b8d4516e219923dec0071942411c29387bc931f175463289eb179a2e1403483370ec64d3c9148e330ffe263a9a7c069066e40ac36292df05ea04447b94d0b9a1620ba9a6c70f22c54d2e35486af03a510b6433842d1651381e1678f671c0d4d1650089111b9d420e1c59082a5e30d045f04e518902494c2d6499f954a267c4d9c351102d267e408863d13662b3a376c58d1db6113c7b692f10019173e2ff86ed1be90d8e7f48a7c838b29f415381630b9e19dc5608e090d0a26544cf893d10fa39444c3836303893df60638f379e6e3df272ac723102e4d14552916514a61c8c408884914fa0c64422848d156e497c1a98a27011239529a2c7230ade4d129a4c8271c114d1e391934589563de29a1ca7d15822bcc513855d065e3d946358b8514a626541a48f691ef22a42280c7610a01121e4d28b85090d316635882c718b14d065678a7d15e63da629e8f68a67f18cc0635313a31a164476d92589b570b1c6d54d5595ca29f45298a3f1aaa29aa8c8c6051a16363a792c8571e49463e41184210e91273635989cc9bc70f9c8c843a5a31e00e46f141b383664c4c1d2533788e610fc2584297807e079411d87b7052d3fe63358ff89be307946f886f4956711fc546c5ad0cd228ee2d892fb0b59288e51d8ab31446171c546518da25a463299ac03f159719ac2d7813f0d3d162e2c5869e944328842ea8a9e952f2a5c565532d8e023ede929920494ff29fc5118aa10ba62a32767c6f523de1ef275ecd5f1e8d382e3558ada9c031c2415d821893b713fc2c644ef905e2be2195caf70f564cbc705832b0e961dc457c882514d6491427789eb174e) (ReplayFast.packedGroup 6 0x3e0e7c1900b8e2e37aa7c1cf811eda1de43b78fd318021dbc3bc8f6d1f023f4c1ec88230eee1d2c7c14fd390aa18f44fcc17913f13e0e57c835f121b2bcc51f8a9124da24345674f818eee1dbc7b1d0c71e7b20943f544d995e63cf457c8ae5158228fc5298a7d171a2a9430582c7250a0ed47fe83b321e2018c3cf84d89e7b2be45608a3f14a629f4552860b06323f7a796ca0700ba21f48e9815307c53c5e31e93129a7734ec53e4287880e0a1c2004e938c2a31a2740caf914d62a945138a3f066601a47544e3d88824a526c4c17b0d3d359e3ff85cd0b0534e68d091c699130bc42c28f3f1db90a1e143918285f70ca44f889e905f626d458d8c0f226e322404887fb0ffa22442888db9112d34be084811126413466051834b003e3f4a67bc0750c661642678c5631b11314e0518eb8891f0b1c354831b091d1cce0e5831b0e65278619089e0974300145d04bef8126113442086bb00ea165a506c2c7035a3aba4f0c38b058e33c24a1c70b19ed1f765f782ec8def002c23f92ea8de342d462d45f586960a8458385f50b3b27842ce45f5960e1204150814f1b0516768d485ab1ae5148e0a7923a89a3180421a8c528953208c03b420d891a0832123c93f128623bc4498865004e091c32c856b1e2112963918af3253a28fa241c07708871c7c5ae407780aa33bc40f878b00ee1c8c02b881f04862b3c9208da10b1a17fc4178a031a262bb45798ae5217a2a4203bc81f19de490440b8317069e0d2452982c708862d6c02e8af9104e01da221c81f04190f4642f8810841f189c331913d09a108364088817069e217a0c1caed15b62be42218c8281f72d1c37b40f5a3ea28341978a4280ab03ec677870d10223ba41a4834f062e4b6440f820d15f2217c3d880f500aa060c37c8d671c61060e0e081830ca6083c120ca7d184e2c5a107ca27156e294c56785c30b39060e0c185ff104e120a0c1c5911dae090207ac0fb0e1a204440f8ee9069e083442f87db01ea083c37884b881eb1c3467780fb1022207c774834f041a217c3ed93370fba2d1c1a492d915f20c5c37c84a5104e03d40c184a907a2086c2ff819f14aa4a0c53e40f5800e46c42918449095206cc8a680f5005d12963868cef01f6204440f8ee9069e217c3ee834925b22be42fa83d089071fac9a28a5487a316342548827043635240cf8a7d184e31aa106c0fb19de1c344088ee906920d3c40f92d916b6090c31388511dae148c2fe88270cc61fac9a28d1681f733bc7748349069e207c386881125b2120c68c8d2f007e33dc37a86f303b60834239800d01f60f44313866704810f46408881f15f2217c0c184a50fe61d2c41383d1216629aa1e8c7eb2689060e00680fb0b1a164c4f1927b0306209c2fa83d102a134be23b86f7041e12e42a2854710bd120e67780551a32120a02acee906924b6438680550cc6189c268448399de1c344088ee906920d3c40f92d91a5e2be442f83170dea1bcc1068d390076120c6b3d26b264d34e601f847d1ad6209c3a584fd1a92164c02e80769a5f2d6c12186271dae025c87d85fc9a33077c8944cf79c7a2f6a677c0c70e1a410265bc855175d31ae58b838b23ce33ba62cc40707fe05046b34be595da29ac0f78a53059e2f3e5798adb1abe47b2430caed15e62b6c4308a3e97170a3c10d4b7188fe1bca344c68919ee32da59bc2a70e9a3cf44c04adf95e62be45488adb0b9634e2562c32d16320e2c7968a009587289c5d78a3f244e0ccc37f8b71169a067c2f34abb944e29f45618be518d1179e5678aa51582289c2f38a5294eb00ec0b9866b226929ce9448af094db01a462d8a0112e2160c2e98a909323279c57c8aa51322289c9958a55140225c4482838b00d230542c182c90ba6295a4f3c9e7250e28424f3c333065e28b24c8ca6f142229b42e98a6f142246ac53945e7858e2e2a266c9e715c90e968cf86a084171234054820b018e179c38c913d24be264440e8ac514ea287455d8adf15363a4c1d28601170a13344ca8ec91ed22a1a562c20b220e264424680c70e3244f44f3ca53154a2b045138b8d15da180462c49918e32497c56744cd8c0212340549342874b287455d8f631589082e41085e70e3244f492f848d01520e9437c8e2f24122c1471e881d14fa43a44f38b4d0416207c4c884cc93cf34bc01d9220874b1c6492f8acf0152123438c925f227a11e423f8b4d033e2cdc2408d1b003a0e9418b834914d63a045378a5906ea279c5e78d3e966f11e4246871908fe2d3489e925f03c2082c266900b103e29f44c8ca53206a2e345608c6b159d21162609154815326444228ee710423e0468c871f0e0a02a4832499193222cdc4228988966f34643828ae514a6346438e8a91104234643828f81103a1c7c59b8ad3147e2adc5359275144d2cde68c87051f023c5c410871d0e3e3e0c59b4f17954a02a468c871d0e3e3e042b792271bf215bc0548d190e3a1c7c7c08845132238ac91340a9903e02a45c64e939576157454d40a9815242dc4228ee68153211485b8e2b1a321c74382910f19a63ae405480ab1e2e18ec33d903f22423a4a78bc8451f02346438e90b7221e38ac3828cd3102a3ae403f8425062e1c7c5488adb14fa28fc5138f17159e17640b18011116a0302887c81f148142de85b8990966f3d6422d8d55166e244a7acc5ad0b62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b44128182828b0c5c5798a6b0fd62be4563923d21ba42ca065caf30cde05145d2925f1022421c1c68a8d156612048f38297019617fc347912d0b5e02846b781b7046229f451f87eb1fbe2be2065c81715662a342408591019601d469b866b231a00fc0db8df0852f051440b866f210e0e345598a8d0902479c2aa881124be2e9400f9265169a26140db8197058a346c3238acb24760a5c41480cb0d2e16ac06990a91b3204841b840cb8b5e032c34f4647969a06dc3238c3f0b5e438436a91f3052e3a8a2aac6631796032c064869f16b60fac61f8ae0871b497c5d28554828b19bc00f8145108e2154407838d0146231e37f8554871b30642d741458dfe19bc00f8815131238ac0a28bcb0b5e16c43348bf7090a002c1c688c702ee0334348859312621b6c5958265108615562aa8aa892631d2c35d84d8918f38ac37f80d30d4e048c004863b15521bfc2aac82517690e362aa84f9005a2caa0a2c98915e619bc37f8e2b00fe20544e38821062e19dc0598a5315f229f45728a91147e4bb41c58145054e243c4898911076a0ecc5e689b512621b741c683e31126041c46349c7955220744e351fd8c22222a846c74f211941be3d0906ea3eb00bc896869d09ea16328f9c29523f947b63af907ea3cf311c2aa51e58e1a2f7a39cc6050ac6464439c90f0a39349f452951b9934a2e9c36391c9105d0d2e1a5927d102e1c7c53e8ddb15b63d2c51f511b8ac6198404385a28edb182c3b6507d8cd2446a83ac66b20f909f6373827d0dc534be83a883299930d2c66945ed80ae090a06bcd3701ad0d9600c92ab199205bc1508e03007d013632a860513d627a44f98ba7181e266c4198257127a17042b185a31a5e4c844af85ed0256013444383652371444e42b82bb0aa2444a6ddc6111b75474e71b912c985344b461451d18ac6171458547df82e6215c3ef854f2665151e2a3803e8f831fc46e887c0a39f18e42c851c7857244b280ac857168e40545a3803f056a1fc28e0c47f090202ac62292729af30b446bc4b03868e2c0a7dbc5b10b5a02847db455389ee154a8d8c47f09024bf2581c0a322dd0ca61678329222124a62dd8b02918b12042d6415b8d061a14272815a8f8b1e7c3e288c5125125860248960a35b436c18651ab886a17443fd907918ce06b40d781a71a62220444384eb09ca16242518069002546a6381813ca34320145d48c96a33f1aa44d28ba712be2eec16f8830a30705ec42b8bb89f530e2c7f74f958d863e527bacfa90b023b2c7ba4ce58e1633947105175833e1f728b9c3452635155e710847910aa155c00d9163869e3ba228ecd970a3a0d3c00d516190a62daa8aad2a72259454e7b4852b1331450e3ee9137833e0baa5f7cbef1c412fee73d8bfb1a3d44be87c83149c8b171c2954c0d89ea4192295c339002221e498e8e4518190b0e23c852a850b1c5c5f64237846e09ac0ce8285058544a63888b5ca24f49cc75c5019a4362fb262fc6a9134a325480c8c5e8e4b171c2328563129e25ec2d28b5f010e1c9262fc9a5179a233c80d8eef1641146e2aa803b0a36317a7f3c1a70af23c1a6d8c17b068610125a2c5cb086a1d8c1528db1139e326a3c9c55d0bda17ac7f380ed0066131a3c2c2bb0aa21c846bf87f90ee21df43c28bc70f263c940bc85291d062d14201510f908606e432040678c3e019c63050fb866243a64038ba9163143260a1803e8a271c0c12d85128edb2e143b68feca16f0b3403182f08af31fec3ff8578885b3b0c36486c7034e10b2708c0750d761b542278447216e00ba3a2c7430e8a1e743cd8e108847110421150c7859e21ac433889723ba4aca85ec67b0c7601d476d86bb231a42de94f8d36a16b0d0497050838b223b6c69b50658aaa146433485ac855f18e4896868f0d220aba41dc83b0b053b461908ed09a3317d468c4b7f8d522dfa448c7fd11211a262e18688982f175460b4fdf865a3f7a231c31908c534b617b8d2ca07f174481f4bab865e420a07bc6b1175503c62eb8bfe801b03dc006407b81e20032020c04100190026004807a81ff002407f4007800e03fa056c00701591b8619c86e0949f1754527503f8aba18242188b86874b18f42c8811b0749402e03a863d21912c2600c8b089fa719840488e188de32b045298aa514fa182c16383190de13e0e14187190eee34ee255881694db26cc42f477785061c6474045098e3237aa141c2830eee208c7b681010ede1d2c7c08f83171a2a945608af90c162a445728af3105e28045028971133614245678f37199e3d9432982a1144d142657c882f140e21f45018d1315e62b9451f86771ac629f469d838b1ffa0cb41538fdf0a121e8453691c107c53e0e7b68e810da2278a7c0c82315821ddc3a58717121a3a064128070921b432c5138af9154a182c15f8a7d105e0e2c39dcebf14010afe1a28d9685071ddc411874b05060afc57c900b0e750afe1418f810eee208c7b687790ede1d2c15f8fd315f21cee5728ac1147e294c552860b058e0c6c417873b165d1ee603485d31fd90afe3bb876f1f020f64411874b001e243457c42839d021dbc7c1801f07563e043bd8f6d0ef205d41a88283057e10040908ed318010afe42a8c0085070d448ab83fd057e0a0c1b887b923a540d64128c009f073e0438b88251d02484c6004e819f061ddc3a588251d01) (ReplayFast.packedGroup 6 0x44b401680ad0b25162e184927b2262065c09f858b0db11cb6335892d21f2077c1aa452b80ae1e543cb8bdb00ae1e540f28af30366289c2558a3f154a2be482b8a7d1522174c396852b140620bc83f860b1bc11cb602b81e50956060a0f2c79700ae1e540d98bdb24be207c576831715e629f45138acf03ca2b6c3a686ab1522176459b8a3f041a2a945c6858780d22c920f2c20b1daa38bc51f86f51522116c0e085d9002214f42508b6d197906ce576879500ae1e5c5b88af30bea3ccc1a981b3103e497c4088acf14fa2a4451f8b3715b638bc37a848103ca00e4992921e83cb19c401f85af03ca35ba0d9c3530f2e1e5479981830366217c5b543619a6e034a02bc05715e62bb43c3870d0dfe28fc56d874d0d560d842c38d6314fa20846268a6a8b0f0d845768af30f0e1bfc56d870b15221c3451f8057159e3aec2aacb3714f90d8657987870dfe1c2c3868057103e0d842aa8b8d0b0e0334913458790422f922aac05714a62bb457987870dfe2b6c355874d0e161c3451f881f12610d865298aed15e61e1c37f8adb0d561d343858a910e1a28fc02b881f15822b3c2688aa512562a4429e8a3f13022cdc4d58a7d16d237e45138f590022176474740578f2a1bfc1b080570aa90d86576836115f111be008853d0c0a33f45008a0512a2266c2508e7b199a347c205885908dd0d863ca86ff15b61aac455924106c21c3400f8af300ae28fc3968ac115222b6c35588c713562e444e38aa5171a357c30585810b0e174c02e8a2706a23b4a4e3ca53126301e4495ca411419231e4c08af291571e5437f870d0305216632c8b628f7f1764370479595e61e1e7488ae486c32bcc576870b0f322b9202bc36115da2bcc7488ae50dfe2b6c355870b0e1a28fc57c90a300ae1cb66fa8fd486c32bcc7488ae50dfe1c346b1818280af1cb440f878b00ae163213cc6190c3614f44d589a51336273c13c8b2923e20d822aac72d15e63a44572870b103e1e2c02b858d00ee28fc40f88271abe1554535472d95b601dc2ff8af315da1aac51f881f1faa2be237bc6ff0ded1bee37f86d48ddf4d0454846eb86562b920eac39103aa3c8a34bc5c51972318a130c165007e44140ee82608c971c3c62441bd814641d41508f9b1155025e5d38fcc805b20ac01680971db64162016c5af0b621494016844d088e113c75c801d0dfe2dac291864b0b224964017885f17f200fc94681bc8c971bfc928885e805b16bc2c689e309aa4944326802d09fe2caa26ac6ff0e2e334a04bc0970b26278c84d927a812f111c93980970e3220ac4634097888e49cc7eb844f09aa20ac42f8447089a17fc896863d24a2025c2d646478f8e1f441268275111111760368001202d104622e84111de202dc24f45278cbe198444b44b7889a1c5c25d84b70a3240621d3c0bf018201940ac8844858b195c301852f0d050a3623c828c852f00b43c390ce851b2c5438092f884df2dbc050932d0b5906ce7f580ca81eb06dc1d188291eda08da056c01d015a00ec5fb86ff21620d540ed81b2812f116c00e80a724e603d40de8af914fa2bcc5728c5b012e28045768ccb13d906f637f90b11d4a0a3c1aa81df0372086a04bcf6d104a29ac1d187eb051a2f9c111819f0e9209ac29387b50f7d01e60668079012e1a3c31c863d0b5e16b47258b650b25025e03c884710aa033400e858d0b22017476b8097083a114c015802d2132375c85f927b1d722fe475281bd0e1a12d41d381df01ea490410d900512560dc41628a6a837b01e442388550305025e06685910b1a025c03c884710aa16b42d885ab0cd219ac0158029024200fc898879508a6002c0de826f102e0d240c1426f80ba007440782971e86077410b8a2714d609bc144874924822be49548a7c852f3b5c02e89e70e523bcc37d87970f6e48e41b88f7124823aa45354079819a01e42d685b10cd6191c14b9131239d191e03c85ad0cd619a401f8811102a03346b183490e5211542ff863d0c7616ac2c984251de61edc1f445aba13642fc93f4455819a16342c891210d4e47548324079902a0c5c40880cd17ae017403c8d63069241d4394912109021bbc89a803f0b560c541d583cd14d61154719858c88ab17fc31d8a7315b621643af8ea880f3205418b8811019a017422a8425083a01e45d8853109fa00ac8ea84f50e1a3c6c1fa88430c96209457c8adb147e30c467981ad1cc9155657c8adb14a61cb4579445580ba205418b8811019a334c121858d13c61c3424086eb08fe18e4896863b217e0d54267927b14ea16bc01f82af14d620a411a87490e960b167548af8852f16b42d8866b046344c471484530b2505fe53e8a3f08aa2b920a2caf915b62b946af8ac10d52182c62b40cd95e6032c0a28847102a03344238f851b0a29f456d8a91147e06b4552817f1d2a26b45ce820682ff1d3470e40cd908e19ec31d80cd0d4e30342c64145828a032c6c28af304621c34162817f14a60b1c57c8a7d15b62a44572838b06321d7c14b8b16871b337c55c417fa0ea0a84334817e858b2be406581451b0a08c43868ac7058a294c83a82a10cd2360a162ca6b15e60b2453e8adb15222b948f683190ebe0a5e3548a011fa2255410a805d19be1b1a118c0cb03072be45798a7d15b62b1451f4145a4be2be40658ba524be205c843913d028a2b6c53e8a3f0716)) (q (ReplayFast.packedGroup 6 0x38ec26a807f1d71063e40f8ac1159e2a945768af300ae0794386870b0dfe28fc5488adb0a7a1d3410588491312289c2ec801104f226fc4e88b49203e1f2c26184c1053a0a8c1998981035a26ac4d688bb16d223b41d384a1040a01fc22d818f051216c455b4289810e020c5894279947e2bcc4aa898084172b3c57981e50e162a4437f8adb0e1a28fc2aa8aec83cb207c5678aed15e6015c0f2820b148208344088a3f05a209e2105ca7d159e2bcc1058e55041a4b64548801d156e3824513853d02c61a24529834923ca3124144928e84172b3c5798a3f04160b468438a2714fa0a1c54891bf24490a1e53e8363077e275a105caf31022082c13cc817147e29f41aa91bd12862b6c00f86f71ca209e46b780c90b22210494f8d6484f316bc33881431c22034a105ca53147e29f45608acf1c1246f456d820b133a2fbc1aa420b858e2adc53e8a3f06420a9c54888b306c616fc4e981c113a2181c30188e7122225f41008fd9087a06840d492b6815b2bb4056828705a202f41e841c594a62bb45798305147d02f62b78b8d09a22b941058e55017a2b6c28b8aed15e61d345728a3f00ae1f8453e40bd8416395451f84d10ade2b3c8078b8d15e602f455b81e304f2432c51381c5035502f672a8ae5159e15bc28b8a7d04f2432c513896f18d2194c4bb88bd1e0202f213cc8210b71082e57684d115ca1ac42b78b8d159e2bcc02b8a911dee3cdc1058a3f0a2e29f413c89af14a5145e5b98ba289a315bc567900f171a2bb4579805709a22b6c28b8a910b96161c1058557147e289c8a98a7d10922dcc37b8ac28b0f2b3c2e5856f201e2b0455b8ccd132e26644b88d13154e109437d874b1939155e54885cb25b237e451f8a7d16d63fa44e889711072160421286fa89a32b3c6548a911caa28fc4c091bd135629f45c88df918d2289a1e8cacf15e641cc57c42d1815a2b3c5768af320e63682143c0ad0ade054c143881f2466031a143caed015a054c56d8af30e9a2b3c2b780571ede2be41688286860b48b40d542d18ade054c3868f48850f15bc567900f171a2b0456d86ab15e61d342688a910e162b9451f8adb159e33744d589a51722273c6348a271bf249320a9cacf0ade2bcc37f87190e2e2b9483880c7147e2a445c6900f133e14f42e58ba304f221244c48345144e00441998c6900d225cc4bb883b12a62e740a984a319320a1c18284250f121b6a13ccacf201e2a4451f8af314fa34643df8a26815b15bc5798057015a368457c8ac1171a211c13c8a7d24be0b4441086ff0e321c5c2dc8a9109b628fc51380110672174c1538a6b18ee0dd40348d7b120e24246898b9111761f3c2c180c30a5a17fc0a986a685a315bc5768af315b61d3435582d115220e1c51384db14a60b1c5e743878ba6161a168c05715e609e4576874d14fa1c2c3918ae5147e2e8c66e832d035a136c4d189ad144e26ec5ce8069203e42dc26184bd070d09e65d2884705a2358c40a8a53069e09e2168c6ff0e322b946b18ba283671ac46688d6314a502b65768af30e9e20ac417860b07a22b0202bc79503661e5c02b8af3015a2bb43ce879b05a2155c2c58a7d156e1d3c57d838b058e0c645008fd1122201747ec8b110b422d6c75086b70d721bd443381c114cd16860f78aa510d2234a2c5c58b0365155e0d9805714a645cc1688aed015a1e54579805714fa294c4158afb07162804501855709164d340c18aab237e3afc513455794fa2adc5489087096a289c0c18e45147d0b460d98af900ae497a0d9c0ad156e06cc3ca855710560b4442f8e2085a31e540d982d1069e2672168c55720ae2b3c3ca81b30aae0b444158ce485a3485c2ab81b30f2a2b045298aed1c42158c415848b0dbe217c168923f0b86289a2abcaf90366145e72a82d390423002168c6551b1e1ce48c88a0105a60b444be84130b410efe19c801102c6176429e88bb16d2266c0618e7b1ed2017464641b395e62a441df8a3f159e02b455b85bf0a7a06cc53e8aed0f2a015c3cb881110be2cdc40f8adb1482382471788b308b61cb428b85a0877f2a4456780ad156e16fc579853d036629f43ca879725b2289c0b191e514a614ac40f83be8a572adc5208e090d1106ce3ca916303650efe57c905715e62bb43cd879d015a2adc56787950f2e01cc2ef80771c5e4ae4713845b14a607040448da9058e0c74180865d121e224c5d383be8367015c3ca89b3015a2bcc3cb81b31c5e1bd422d81c10a560c5c1a285568e5b1b640cb8e588aaf2a445678a27147e2adc529853d0bb2004404490a5122a1282295c0570f2a26cc85881b2877f0efc6f041b3944e2a440d98a3e88df2adc8bb8a5283672b6c02b846f16e606cc567446f815a2b3c0d9881f14a6290413cc2c710c106ce0568af315f206b45768ab70f3a1e6c355898104f2269a056c7950dbe2bcc02b80ad0a5606cc18b8351069e155c396881110922bb456d8a91159e2be45138a3f0f3a1e6c2ec89d508de3782396c0ad0b17015c5d2452b815a015c4d9879700ae1e5405681e51c5e116c5d28ed50dbe2bcc40b834f15da2a445678af9144e28fc3ce879b0bb214f4008846f09422b044a78ba707a3209c68b41e590922042056c0ad0367015c40b40ad83ca06cc3ca80570f2e2dc457c83d10a562f6c03c8e2f0dea39448f3872d0b5e0c242c58b5b0b22) (q (ReplayFast.packedGroup 6 0x606054881d005905fe0168153903a060a067d129246e29f438b8acf0152204418c838b019e28cc28a844d033e46cc3ee40cf87160c6456780a90e2e2bb405e91b310661f74500819f12e2234c35886d70db22b943e984251daa47e205ec0bd0bfe3b8205ec38b0632450a056c2c711a101de79a8057882617aa016caf315da02b45008955005a207c02b8a911caa28fc4c08adb0e2e01da02bc02d103e02b4500895515da2bcc05e8a3f13022b6c02b86ff00ed015e57680ad14022bcc05e8a3f091600b45018d131996241402b8ae51bce465c55b8a53019e29f41b18acf108e20840668a6b18ee41d45138375182a2a9431d8454819f02f451f8af3015a28046658aed15ca465c5298de712aa260456d802d16e637e46b1815303c902f605e802d015a28044aa8aed15e62b6c10a874d20ba0a1c06740bd805a207c38c8077817a497c016c0ad1406344c5008ccb12e22bb4579805715f21d3c0c0802d156e01dc552817f042a379c57286ff031e12ac858418f8dfe122c55b8a3f116608143969213084a105c513417f830202b4500895515da2bcc548817f0912215451f8e3b031d05fe5488077005a2adc0c0867715f202b4503887d140224444828aed15e629f41c58ebf144e05fc51f8183054e0cb455590cb07c61b741638fd9020e1684895417f80ee02b45008a7d15f20e2c065cebf25c901de0168ab703022be45768af30e9e02b4500890512aa01dc54880cb14fa0e2c0bf916514a60b1c43b83191fa2067c02e8b5b05d6382c750417f95f22bcc0658a7d147e060c846844d1dc2455457240cb8912215451f929d102101de0c0802d156e02b45008ccb15da2bcc6f38ae500ee21546c28d63102a2dac5d78a53157e2b6a03bc02d156e2bcc57680ad1402332c6f38ae515f21d3c5018d1312fa2444482805714fa081451f84b514a60b1c0658adb00ee1aac75040cb8716294c43b82c7147e2b9455b90b1062e19bc5138dcf0b8e3bbc044830107663bc40c38fe4805b06045768af315f21d3c0568a031a262804665890512aa015c065828900f2033400e81b302fe493437f820f005a076c0da8b8b1d9d05fe065818115da02b45008955120a0a240668a2700ae332c03c81b314fa0cbc57c838b15e61d3c50189c112222b9466990e31d7205fc111807f0e32083c883802d14a606d4977819c836721546f28b6b147e06cc572428995f20a242528ba485132bcc57c8289144e1d3c53e838b065e0afc8b28ec914a61b7443b805d033e16442c982eb0d1e109456d8b1505a32ae457242bf94fa2be45798a3f030642348df8ae4851336143d7894314fa28fc8468ae4819706045768af315f21d3c0568a0112aa0a2456080cb15220afc1688adb0cde24346a2828d17690b4657989810f5e28fa15fcaf315f21d3c4aa8a27057e2b6c4c08a3f091229f41c58ebe857f38ec6cb890d268e21541aa40cb85122b0455289710916085406587b9144d0a265528905018e209c1618a6b18ee2a441c0821501961bfc5d28a1a83032bb45798af90e9e02b45018d1300ae060413c8a90830302b44fd8aed051228fc39182bf041a45940c08a5315b601dc16386ab1482234215fc289268e28fa151ca1714a50a265768af3015a2804665897112aa260456d818117660a2442f8e3a85132bcc15f8d4514a63d548cb851d15c9060671d8181037d091e1238f1884f32bcc64e8ace840b2bcc65a8a7c817b02f406740ad84f20a243c58af915da2b6c3558af30e9a02b4552820515f629f46b1885514a620442f682a3144e0c7440a834f147e457c4e38e211ea10a8e144820515f22bcc5768afb1b0a29f2144caed15e609e456d874d015a2a941028287908e18ec40a8821062e31dc535867b0b1a017421289ff135a2e7417782f106ea06b453e834f147d09e60568aa5040a09e44238e3b0c76204414384db1d7619ec2c686d1089e210c090851b1e350a1e056820504f2211c4088719147e208463b8b6b15ca38ec5488aed15e6294c2dc9197136e361447b8a2724de079213cc0ad154a08145768af315f22bec53e8d6310aa294c71d881116d60b1c97b871915ca28fc5d1919703960c6c52089b90196334c48b820b9b4a3ae2102c0ad019e2bb45798af90e9e2b3c85981c59b1e37820dfce3b1b2e217c1a7801b096d063e4c08ada83031c5c53640cf959e2a945768057103e063c57286b1037e033c51f8e55091a2a4455b8a411c120712067caed15ca1ac440f8acf00ae033c55b8a411c12060454881c588ca16fc692418183e62bb402b81c509162bcc3588a7d054e082c56d8aab226e2d0a067cae50d622bcc6fc8a7d030208140678adb04171d343f040cf8e2e113440b80cf0b25081653e8af3096e48920c0ca7d15ca07cc5678a91003e26bc5298c530542338c4f18180837f2bb40c78ae50d62207c5678aa515e6015c513820b147e08140df8279152207941434279954a063c572805715e6207c57686b1144e082c51f8205037e006c0f284b7244a29f20dfc05715e6207c57686b1144e082c00d8a3f15822b3c4fb8a9115e628fc5768057096e2b6c3a681bf19b9082e72a848d15222adc5208e091a4d08160c78ae5103e2b045768af303e60a9c53e81e50ac6071675d81c483cb289c199884915ca2a9455b88111d76294c8cb89b11372123c48b8adb25da) (ReplayFast.packedGroup 6 0x2be456080cd15e603844f08a7c81c334d466940cd8a7a34cc98a40b988b62b3c5488a270bb2109427d849f0b22255c4a9805d0a6222f44cc80bf018601fc0b185af14fa194c69a8d1f15e502b622d8acf1522289c2ec85ff0b1a1644212853100ba127c4ab88bd0186058c53e8d35005a208c40e926c812f02b404b85ff16ca1632056c5ad0b6205341184097947e289c5298327152200440388acf0bb2116c04b8af30a7a12844a6895712a62d5c45e899913de11fc229859300ba02fc03f85af0ca6347a04bc45b147e2b6c529809706aa34d457289ef091e26c204bc3db102e2ec4669407181c22a4451f807115e6025c7f58ae501522be44288b5d0e222b6c0d680ad156e119405c8a271c56294c07a89ef14fa26c45e68c7a81732bcc7f58ae5156e11945ae871115b61aa40d680a915f219dc00885c703b60ccc6b18a7d071602e421282431582061417682cb18be26c4066418588ca241c5e689b5019b09f439240b99a9a3c12056ca3f00e22bcc04b8b5d0e222b6c0d680a915f23fac572885101c22a4440a8317015a289c6698011084a2f7478281cb135a2ccc5298b9d1406358c4d08a7d14d60e2c41282f51bb6017477d8834815b025c0388af31fd62b945ae871115b61aa451f81ad01c22a440548af910a226247158a7d14a60e2c2478b8311ca26c4399849113dd025e0388af310a22f440638b8d00e22bcc572885101c228fc8948adb1abe489c0d686a91e0a268c71580ad14a501c604b885514fa1f0c016819d15b6207457c80e1147e02e40058071019a1d2c14187790dfe11443968ffd0f2e346a066c7c3005a209403880b900161f0c016819d15b6038406686ff0df61b5c61f927108a226140cb8749188e22cc8f787b72669033663b87c3005a20745358071154a2be404b885514fa0e2c51f832d017206140708ae5018e2b045c6860b1fde26447ef8da717ce280406683af0762018c03581a912e225f455b918916be3b12038c7c3005a067456d881d15f2025c42a8a7d071628fc19680b9054e079414181a3033e065c4128c77155201c48b4880f1a39079656d86ff1d01068e3e1802d104a02e404b8855033a2b6c3e1802d0dae1bfc40e8aa9074631dc535880f15f229f41c58a3f065a03845488237231a44b42c880750dda289c4838bcd002221e44978cbd1e1638e205cca3f012e215453e82a70f8600b40ce8adb103a2be4070838b01721d2c1418f6d0ef61bfc78b92651cb235f420e87970de502e63e1802d033a2b6c40e8097147e215453e82a7065a02e40d1882515f2215453e838b18ee079436b8bad101e2b041028c5b1e5a369a102c5ff0c162a942238d370b2107960cf86d322d2421c3f541a38f86067456d802d103a2be404b885514fa0e2c51f832d054e396437d86db101e067c4128a6b18ee2aa4439916911ca0eac8e6820081731f0c016819d15b6207457c809710aa29f451f832d01c22a4451381a30db6067c05c88e510e64cea0d1ca270f8600b441287c3005a207457c809710aa29f451f832d01c22a4453581a3154a01a42e98eff23ad068e2128a3f01c22a44008809710aa1f0c016819d15b6207422380710dfe4bdc4078ae51552449c7ff8ab7148201fc23285c71d66169204bc7c3005a067456d881d15f203845488a3f03462dac5728283012e2adc23281e51ac638ac4088a7d13ce289c97b838b0022171c560882514d631dc44c8205084a127c4a78ba7179a273452a8b1718ea40c2102c6db0b1a067c2ff8be683cb03840ce8adb16d62b9404b8ab70f8600b451f8a5303960c6c0f280f594a603d454841db94a62adc2e381db0ff61ffc7dd40f59312330c5134097833a2b6c0d18b6b15ca1f0c016881d15f2038451f80cd102a0c5c07a8a53040a072c53a8cd3058e3ae4412807f226229ac18085910702025c48740f590224bdc40a8b6b103a358c664882520ea111c227912708aa0e9407a912c8347067456d8b6b018e2b0440a83170f8600b40708a91154a068c51385d3103a2be47da933a840b28fc5b58ae514a6072c40a83170f8600b40f2ca7d054e2efa0edcab714a6022423281cb1ada348c4c187fd122e11ba0d1c7c3005a067456d881d01c203347158b6b1312294c51f8a7d06421f0c5528af9018e2b043058ae503de2adc26c928518b61d943b3806b1402222c4888891054506763e1802d21ce1f0c41586bd030606745358a3f1ac6361443f89d4833b1f0c0d9415382e64cca070c677147e122c0ed8ae503ca2b6c0a9884710aa214457c8a7d15e600b43988825054e1d7c3548a6b06f641fc5648ced1402280c4fd879f12aa344c48c8bbb119e1b1c3e881a309c214fc4b2896711de224c594822d076203841b5415390221c7401681e502a6204438e802d103a358c5298af303ca2b6c0ed8ae5147e2be47bf819c83cb1c5c40881db108e21544288af914fa00b41418285018e2a94560860b1ec6432c513838b0e76316a0edc1e503b62daa0f2cfeb0e16497c5d2818283b7215453e8feb005a1c2c92f8af903b6432c7c08a271fe20a1436b8425154a067c5d589091722250c20b8ab683b71c2c92f8af910aa29f41c590b1062e28fc7f58af3054e294c0ed82c714d61fac7fd8cfb22d1076e7f581b3904a00b20cecaf9005a3d4414187171c762fb436b8855018e067c378418f95f2)))) (q (q (ReplayFast.packedGroup 6 0x2ac5138333012e2adc5488a53198602241638ae50bd20c0206fc94d16ae253c5ce80b9005a1c440548af9147e02ac5138333012e01c406f86fb116639e42238197033e26140dd8b5904be29ac6b58c7125d6209c6f083cf1c122904936825881bf21f445e802d01522be45768a3f152202ac513801100e22b3c04b8ab70b7e2b940ed8c072346003c77687a314fa03261c580cd1bb2021c04483c081572a4403880ab14a603840548af9180203d435e80df1402044c53e838b019103d603880ab14a603d451f831b012e03840548c0115f20b1c5488adb0e2242bc53e838b01722bb40a186d7104e067c93687dc8287294c163831b159e2adc2df874b0f1a2c5c0808cf7140228145608e0914822414488897d0546266c21e8e4f1fb21ae473192b681eb025c03880f514fa050c016881d159e2a44579818103de2a945d9885f16d62b7a07ac097152201c4567818f10a638d407a418f83de2a9455b8a91159e2bcc016853d031e2be45d98adf033a06060c08aa4833b1bfc3398995199e208c704418f83c6207c56d8e491581061657280c725e506067be8ae48287025c5488071159e02a457c8bb301ea1c141c5819d012e2a440388971042a47e4212872d116503d60548af90f862a9455b85bf15ca031c56089270eda25ea055c071210e02ac054871115f240d41a540ab80e202ac715802d103a217a055c0f51c55025e00f809701562c1c67182a1028614946c140ab831e025c51f8a53063602ac0c08a7d06a2044c8588af3005a2b6c4ea933a830301c460083d9015620ac529801f012e2a4403881810dfe2dac42f8e51104e28ec936809d23624a14338805d0286034a0c0c38b07b220ac5298adb0306037c50080c999064a02055c09701562a9451f8a53152201c4572800f01922b6c6a38af3035a1aa4247811311ca26c453e873313de0e2c2488b82819301c404b80ab154a300451f8ae503960c6c0c28a7d030217fc2e7858d0b22032475c4185822606ca0c0c2c7250a316c02e8a010b26244410540ab812e2a440388acf147e15bc2e5818115f22ecc05586bd030a29f468c8a530346209c5c681fb15ca0c849428c5b07160b1c3ee806b140206840d48971120a234c84486b3242107ee0c0856f030a29f451f809700e23464529832101562ecc57c86ff0dee2d340cf838b058e1f720d1c18514fa28fc04b80710ade34645298321030202ac5d98af914d623a450089111aaa1bfc37b91af169906765008832830b025c4c480f590a6038601680b980e240d2055ca3f15b615bc038818117662b3c54885cb01562b9406386a9171a3dea055ca3f0ade01c40c08bb31abe0fa456d8af9159e2a442e580970bea294c4118ac1171a32cc4b98971166628047e58f09063626a204bc181012e01c40558a53058e29945528a2700d228fc1938bb315f22b3c056882703662b042f38f65033e25c428a8a01105e1d2c73c84cc815b02e453540ab812e01c45d980ab154a28fc0568d5f1dda00b457c8a27066601a44128a6b18ee02e61c08da6815b025c0388bb315f202ac5528a3f1522289c0088acf0bb202b445a8345066601a405f858900fe25c45f08a01212d02b65c280690b1102ae04b8071144e28fc53e80ad00e228fc19c8acf02c62a9454880110bb202ac45a8069018502b65138a7d15222bcc016881d054e2b3c2ec8af917661b8443d8ae50ebe2b6c37f9152815702a457c8aa5170a404204bca3f1522289c0088071159e176404b80ad0b6216b403f80ab0ca602e453e81630672033445a88b9116e2e9c5e68953132e03840548af901ea39843428ae50bfe186c2c68591084a0174809838b05ea44fc76e40f581522be4638870503f20902070cacf17fe2bca05cc5ad0ca616c4055856f00e22b3c54885d91dce0d1493e8849102e2bcc0168af90a7a02e43da90b11de62b6c8ac875f24da07ea05cc071159e2a44579853d005a194c2ec87290b9e209479c8a6a815b025c2b78a3f1522289c0088071159e176422d80ad084a02e475c807f093e253c4ab8ba7117a033453e8ee7068a49f44248817005a2be439488250b9e425a066c1630672030205cc097015a109422d8a3f1522289c0388acf0bb2120405c80a91a6a1c1453e91c102c616bc3298af9159e148c18a81e922b249b467440b99522004456785d915e600b4411849f158220744a98af924da266406686ef15b60d1485840ad88b628fc5488a27002201c456785d90b1a278c66980ad15e600b44118ac1103a2be432680cd09fe1bec56d40ad8b2601742c685ff147e2a44513801100e22b3c2ec80a901c22be453e89e702c6030c8c38c5a812f289c5488a3f14a60c9c04b80b908b603d457281cb015a278c0c287111031061651f801100e22b3c2ec8af3005a14f414184a10db6255c0cf8bf0815b03d405c80ad0a62164207ac0970d7a03d40f2802c81eb42c469a8354815b025c22784470172116c51f8071015a17fc2128a91144e004456785d9005a209440e849f14d62be4609894e8173025c0388acf1522289c2ec8a3f0b5a16c4329814d226216442c985ff084a02e4579853d17f502e62d885ad029a44c42c9844f1c5202b692e8811102e214c1aa4097812e02b42d685b1029a44c498140ad812e28fc56d8a2714a60c9c548801100e22b3c2ec845b015a02e42c686430c5e) (q (ReplayFast.packedGroup 6 0x4c7c51f8113177a070a089c74b17da044c9368af9140206020c1cacf15ee033c5528bb3030e2be40c19056830f27ac66a4185974e325a0adcaf7159e2a4485d80cf15f2415c4f5815b105a060e5d38181904a425a0adcaf9019e415c5678af7152242ec4f58ba7104602f2067cacf02b6033c5528af915ee05fe5878cd4819f2b6c0678af915ee2b3c0bf8ac11b1e28045de90bb152216344f1864d13b62bdc40386d5066a11620bfcadb02b6033c0c0817f0c5e16320c0c0cf15f22bdc5798acf03022a442eb853d1f66240c402817d0daa27c44f9813d2352344c4cd86df147e09e4283868b053a04bc4e5418182262fb20bfc0cf1046492c3c8811315c105f64028b7b0fa1056e56d8bb3019e09fa086c6d515c21e42067caf715e62b3c21280cf24da2ecc94d844d1522175c29e880513e2344c4a982790932116c3cb88230de61e1a067caf915ee4b1c5678bbd019e113407ad0bb1521033e5de8acf19aa2a92049caf3019e03d45488093021a2be453e8af7100a27ac5d3907f038a2b3a086caf915ee2b3c2e68aa5021a2b6c0a1ca7d24ce43a2086c10d14f9024e07a8a91019e2be453e8af715e62b3c3af905715b6024c2e68aa5021b3b842ff926707162d02049caf90ebe1d9c3b28a9114fa2bdc04988230219044e380813c821b2ecc5528af914fa2b045c6880502fa2e1c4f5837b071e2e1449e888711163fb445f8941026a103421d409395f21d7c56d87670eca1d2c57b8acf089a024c98f8bed0db62b9451f813d033e201419d82a7158249b44f889f31682344c43c899b071e08043e281c91c7e14d46ff865902b503d60678a7d01ea2b6c086874b15ee2b3c2eb880513d62f345d38af906620e2c05e893515ee2b3c2eb880513d62e9c57c838b175a02f2086caf7159e175c067880513d62e9c57c8b1714f903d65678af70bae033c5798af901ea29f2084c42504fe317207ac75f095a2012070c46d128a10e206fc5350f361d1a067c82114d629f457b9267100e27ac5e68c6f033e20745768821159e300457b926718ee033c5528a6b14fa0dd457980df15b6410c6708c0a81bf2bb40f986bd103e2b0406f87030db21b5c212844d0e961aec54881010a7a43144038f4d053e0a944fa8bbd0f3621f47448845207a180c45140df95da0dd457287872296451c4f589f10ad615a45e68d13136a4af4911819110c5033e0f98a6b14fa0dd457b8af31d2e3eb44f589f1144e2f3468989b518de0bbc03180cf15b6037c57280e1103a2bb43c39147257a34c44ec40e1830e2c9c70e40df94d629f41ba89eb179a0bbc031819f13ea21f474489e9163627c4689856f0e06207436b8aed0e9603d406f86b9030e446469681ef1606294a06fcb1b01c2037a07ac9f510fa2ef414f8ff5075e1e74113889e81c3219c76084dc81bf1b7c0f988dd1622074c29a879b1a5a1f345298299068e078410c40cf94fa29ac57b8e9713d62f347438c6f134a1af4264881d19010336438888b118621ac2068134817b49b463940b98a3e111418740878212043406140778a96112c25d407181c2021c0388bc314f901c60548af900ee021c2458071071602e45d98c5b14023afc5138aab058e033c0f78b8d051a031a05cc0a915f202e452982c7017902e66cb844d1c761c5c8b384bb0fc60a1203bc071147e01dc53e80b9015240d457c8adb184e3d2a05cc17f00ef021c5e1802d21ce021c5e1802d15e601dc5728a3f15b606b40388acf23ae02ae055931480ef28fc56d81ad010e122c0388acf0dbe033453e832d01be02a457c838b01722a945d989e10fba316c6008a530ffe0b341658a0113f6209c55d897d12722b042fa8ab7240e382403b40b9819a29f406f80a915f20e2c51f832d15b606b405c8aed184e09043558a0112aa24143668ce105e9037e016881d03060336043870b1366021c5e18a27005a20745798a3f06662b6c57c89d5036629aa064c0c7201d02ae6fd8a00812f208c0164087947e2a440558a27002201c45678097156e16fc1998087154a07bc92d8069019229f40b1883b201e207c5d940c983de2a9455b8a91159e078c57c8e9312da303c0c29161031d021e51f80ab144e0ccc548801100e22b3c04b8ab70b7e02e40168aed01522be40438adb1bb606b458089a3135626b458d88bb11da2e7410482990192214c8e48089058e2cc406082ed0756397a043c0b9005a02a40558a27152201c404b8ab70e22021c06f874b161a032657c8a3f0666004456785bf14fa058c1c58b171402281450388b7133621f432d91a5130e09cc00780c8810f02e4016871101522be45768a3f0156289c1998a91002201c45678097156e16fc47288e311d621e45d38b1b1176266c49980f51dda29f40b1838b162e03346de865b234a261c3ad875d010e09cc44a40df817200b438880a915f22bb451f80ab144e0ccc548801100e22b3c04b8ab70b7e037c50389b912ae044c5728b1d0df622cc73c8425088e07040cb819f093606ec0ff824504be324c6b5885318e236f453e8129162e0a6c8614113805a1c445768011156e119460381db0942127c3cb8eed0a5a109453e87f31a960a6486040df817200b438880a915f228fc0558a2706662a440088071159e025c55b85bf117a245c43e80f51dda29f40b1838b01be46944c38273001e142c06440f5947e) (ReplayFast.packedGroup 6 0x3a72092c2b510ae05ec700840520b612ba089c11300e21c7c092904080ab208c02a41258c4e2b3c0548af9024a01c42ff902514fa04f418b8353144e058c1c588270fd634ba09ecb5300e10496038897f022702b42548070815b02b4089910700e1044e57b881f15f2209c5358381103e2be409285ff168102b6056813d0226368209ec13d02be01c2089c11302aa025c41581250bfe2bdc067880707d627ac0dc8ba702fe2eb20aacaf3024a17fc0388af7100e27ac5d38cfd1e19044e056811302aa2bda089c0710226031a0aac155030e06040ac8aa4830305540c38acf14a6177c0c04187824a17fc1f586270c52215c15c8781154a1fc43fc8dd10aa21a6c54885d1101227ac5d390970fbe0f1401f4155905602b409285ff14fa0e2c0aa8aa5018e2bdc0ce8acf0c5a294c5a7819f163d0556529863302262d3c038819f163e2bda056ca53024a17fc0568a7d02aa2bdc0c38acf01261bf440f8af9033a0b1c1c58aa50c6645d45a7419d95f229f474b8fdd13d5061e056815515ee29f409285ff07d618ac3138af9154a061c54882c3254e2adc0c7c42523b5061e2e88c6c83071744548415580e21c6404b90410227453431992ce815b294c16380ad103e1bf40c78af702aa189c9688aa5022628fa0aac0ad031e2bdc40f86fd02aa289c09285ff03060e145528069030d063e8128070830f2b3c57c8af71d2e27ac5c28ba7210216220c1c0ad0dfa05668a68633169e06e490b40ad82aa289c52982c702b202b4318914d019e06fc0388719069e00746e440ad94a60b1c0aa8a27024a17fc5528069103e2be441380ac82b318ac3138af902b22bdc65b807082b32a942ef8fad07023782089caf9024a17fc1f58857048a0ae43c087f10ff240543d587df0aa22bb45358a91070217448e289eb170a2e9c5e68ecb106a2d6474381130eb639b20aaca5302b201c40aa919913d62e9c0c1881f019d060e2ff85df0c562be467c8de082ab05640388155242e0fac313862d10ae05ec57082b90f022d3c8d387f9202a052c2a8801f187e0024069417f8e9620ba0acc70302fe18c48a686330c4e4b640ac417f82fe2bdc5528703024a18dc57c818324320fac56780cf1d2e01bc4f58c1d0ce62ada0c1c7030c6e2be40bf8af7154a17fc54885d103062bcc6118f0c830705fc381863715f22bdc55285df25a22b3c0c0cfbf1bc105fe381913c82bf1c6409e412582b60c5c0af8823024a2bdc016878d267e421481287d314fa479418c8a52824b057c0ad880323521d2c31b812507d645340bf412582b6200c8d48637024a2b820bfcaa515f217fc0bf8ace82bf056c2ff8bad037218d48a68af902be2bdc8d481250da9057e5528bad033e031c4138a6b18ee0e0484b8a01120a41ac96c8a2682b701c451f833515ed049694d8803062e0cdc19a9267248a289c51f8125154a4534319862702b306e45a780ce824b4a6c21288030bfe0494800905e824b15bc27d842515f2033c32882bb024a047c1fe8165078629ac76680a306ca19b47388c3e82ab1bf409e412f85c2359a089cb850b02257c274899282131c2409e40e18a6a195c34140c391e2222c072837f2289005e57b8af3100a27ac4d280cf01262b3c36486c7021204bc296853d0a6a06045488425033e2bdc40289f3117627ac5c28acf035a069c51f80c30ade10bc87987270b063b2c4338ab7171a220c00b80e1144e00640ac40e182be056a061ca3f15220404212880513e6266c45d89f1136a2b3c5528ee50bbe03842c685931aca190c02e82b70226289c725815f12f20cdc5b7865901862b9400b8ae717e5044e089801908b640ca070c5df004620144f9899b13d2303c4f88acf156e38248e58f3f2642038421c815515ce399a097caf715e604bc0c0c6071dc904be40289f11a261f1c0be8275004227cc4cd83d90d161a0c0aa8507030104265798af7100a27ac4d286c713e6266c4f88d1301260f645678109004a139c2708e77254a1a2c0be8507025e09d40c0c03711fe3e2c154410995ee2bcc40289eb134a1b1c364819f13e2344c067809307b22b3c0d681a7035e28fc3238887111614f4442801702122a942648d31059a257a0adc3370185056625984bb08f204f2084c53d1522222c4a08425100a27c44da856f0872102c2c9805d0212289c08982b71aca1632089c34d0032436410b870f03822f8c5724109900a27cc45d89e9181e27c419b853d152202fc061807f02b219f46ff8f3f15ce2adc5b78ae4819f024c5798af9019e1d7c08989eb174e04245d984ee82132be457980cf0ebe024c0898af702b62a4456785d713d626940848acf15f22bcc067875f0126044c4f58ba71b1e0604560410982121b1a0c0c6ab1e19056e245856f15e6024c067811313e2344c4f58bcd174e269457c875f15ee2b3c0c7818102b628fc73a8f8b066a1ab40ea8fcb1b3d060657c8af30ebe2e9c245856f134a2bdc0c181af030e06020c7c3930c3620da0c3c75f0ee5060e65386cf105e20c4356861b0c320e446cf4181934a2be4579875f0d7a2bb464090770d5613120adc1f315f21d7c5d38d8f158226941ec882315da20bc6de90770c3219fc323411395ee2b3c40288072176176c54a8a91144e466419a82a101462c1c51f8475003233147cd90c8819f2be457b8adb019e1d2c82b815b0306))) (q (ReplayFast.packedGroup 6 0x2b6c38a83810092067c5e682c905de017442b82bb037d01161c08049033e01540aa8af3179a0b2417780dd008a017442b82bb020a06bc0d381c50346289c0dfc17b069a460c0c0821917b2052c06a41a385920154024815515e604140d38bcd07020bbc06e8045035e07144d28ba7033e2bdc0ef8a9110ae0aec0f980b30bba00744058221043627a41a081c11636294c85282fd037e02141db8ab70346076c41a81730cd63f6a0efc05d0576444c3908d7f0e96436441a8a270bfe01a45528f4115b6165c94c8425168e0b4206ecbcd07020b24177805d020a0554579805515ee012448d8ba7134a0da489983ab0446062413b82492306289c7778069154a03740b981c503be444c6bf8f410e962d1c56d883515ca17fc6458ab883bf05e40b983ab2306289c15d819f152200742ee822104360d041fa8a53077206fc55b81db15b646343c6826a83b7070440589f113d226d458d90a500fe076c57281df1d4a16c20edd26317c507160f989a502121c54390870915822b6c0f18a9081bb2f341779183144e01a45528eef00ba215c15d81f3174e269420284030682294c06e8ac103b62a440e287150e122b6c0f1cae51bba273464a8b20838b067c0e281dba226416c82441c590ae0aec5138af7152200742ee85910bfe18f482d883520ce1e5c0e28b4f15b5071657b86bd16fe1bac6ed40dd90ae0aec57b81090c4e03740e29049037e2adc3319122837f289c04485c9033e007410d81c1037d071631388570576067c8899067003a086c86a86670d4106fe7e290a4820b0554579805515ee246c5e68ba707020b244198383020a36d45678369066e499c92283ab03fe289a0d9cba7070220cc024891b141214840c485e500a1068e3b481a2826701245d390b3070220cc2758255110e0b240ce895f001e34c40ed405180922e9c8598255070220cc275888f11e6222c46c88711186246c16481b11906451402880ef006204cc0e241a390e2222c0c388c310d6257c2b480ee832b0b240248ba7070220cc85984eb030e257c12a8677179a0bbc2bb8ef900922e9c8598255070220cc27581a323f9063630e8577032a222a0c0c17b1c0203762a48dd10fee374c82d902280932f34164838105e634fc0aa891b174e42cc41984eb021e060435e804901ba21c482288c31152078c19b895f0e6e0d9c1b68133008a06cc07740dd80aa2bdc5e682c907022e9c419891b17a6037483586150756063469f833518de28fc0df8a270756124c0ff8a7c837f0cd451f831f040503765e682c907020bcc48d8ba72166092c1b6804501ba2f4c09983ab0eba0604419810f0e96063402e8d3f1056078c19a8c6f063e0cdc51f806d114a22fc07785df16f206fc101ca491486460c39741bf837e2854537893b03ff0aec42b8db0837f1c541af86d70daa06d4223919b1506029450c8a1f14221eb442b841e80932f34164838105e62e9c419810f216634fc02a891b0aee01240df875d04962f4c1b681330bca03bc46088a700da0cdc5748823157906fe0248577021e17fc275805d10e222a403683370b222a820c0cbcd05920e041798ba71066043c69f8055030215dc02481ff037e01b20ffcba7070220cc85984eb115221c47848ada83032f34164838105e62e9c419810f216613ac69f805512be060419b805f15ae07ee7c38f1e83030b245d390b31bb61cc45e6838105e6060456d41b39fde01b20c0cba7070220cc08790b309d6246c1648f091e0e21c444788c3115223cc22e91450c1606020c6caf302ab015448d8bcd174e0e0416490b3106636b40fe84eb031a15bc0d9861102aa34fc1798871111e22a4479845d037f0cdc57b41558366246c5d383811b5a07f441990b309d6184444788f3037e179446d818d0bfe2f34164895f02aa07cc0ad8e72836706342b78ba7070220cc85984eb03fa2f340f181b303e60cd40078db503b719dc77c41b383c606cc5d390b30ebe0e0441981fd1b5a246c0ed41e380aa2bda0c6c05515ee06340f18aa483b7076c0829133037e06247f088f083b72e9c859875f070220cc27581fd1b5a246c1648871111e061c46188db11e6257c0d881bf00a2076a0f1c1b3174e42cc3af8381106613ac0fe8dad12362f341648c970406223c45f88ef11b606fc0c082ef066a06c400081db8312482a0c0cba7192e0e0441990b312360b242bb806312be03bc099818083672e9c1c08833216613ac0fe8dad12362f341648d3f05e60c5c19a8337021e28fc438888f1116230c45488f308ba15dc031895f03020eac9228d7520122b920c0ca090a4206040c9418d974e0e040c641a3974e0e044198611216613ac48d82c9034606ca0e2ce17141106fe1c082c906d244cc13b8e168367061c4af419d974e0e0485988330c2206749664195832a257a0cec4eb12360e04164819d0346257a0cec6b90eba06720d4c71520cd067648d8e230e6e06720d1c5e5195a0624899419d81ca0db20c3c255232a055202ac055030e2e9c1c0882b15b601c485980bd0ebe110c579418d9fde2a920bfc71f015f12ac40d4055830e02bc02a8070815f061c56d8113179a26941c082c915ca031c354858d015e05fa0c3cbcd174e061c40b8317216633ec5ac41878e3201c20c0c03101dd05fe40b8591062e366a0afc70920cd05662ff8e5c82ab1b040c6413d881e) (q (ReplayFast.packedGroup 6 0x42615d877d17d22e5488786d6820718e474540e382e21a9a065c2bb0195037688987850f062e52065c34d21ad032603f8290818f05ec1a0871b266200646e69219013e01dc01781210246365401f85451c06362205ec0a3228216c415080af8a4a0592056c71517d102ae03485d31869025e8d381ba80f31dbc79587ab10461d24278842103f101ce3e48d61259501c602283351c85019656785cd15490146017912d178100b6028802d00ca01c42448a7d1caa2be41c58aa519de2b047f780cb140101960388051005a122453e8e5515f20e2c0f9809722ca2bcc5298509058e0c6456d875f0f5e289c58b8fd11402017402f891116b601945728943156e373c0448ea107660c0476188dd269501960388051005a122453e8e5515f2025c579850915b61d7c58b8a0112aa459452982c706320e2c7e8805d071900b6016806500e21c6469d402d80ca01c4016870d095601c4016870d00ca0144055807300f22bca055c847102501ce0328a9115f22b6c0288071005a1c3410a8a01163229f442a80aa805b2b6c0328ae5018e1aa45c6807915e600b4039881500ca2a94548807106a6289c97a8386815702bc038407980a201c4428817e80e701940638aa500a2211c0a2406580a202ac42a8a7d108e2be404b802d15e602b40328b191d022b6a032c07100a202b440b834914a602ac42a8a7d108e2be404b802d00e628044828c7b033e1b5c02880ab108e2be403880ad102e0d4c51383170692294c1638a01120a36dc42a8a7d07163bbc63d8a031a2624444aa8065012e2bcc0f98adb00f21d7c0d7842d156e29047cf88dd01120a8c9a590a4815b0144055884715f2019404b8af3152201c438c870d15b601e4572875f156e290405640ab80ca014404b8a9100e2205440887190e1a2b6c03c8ae50d522adc52084650155025e028844300e101ce04b8a9100ca2bcc03986bd00a201e455b8a4100e62b9435484650e9602ac40a80ad8d521194028807103e6211c42a8af914fa467c58b838b136228046768be312aa3a8478786c7058e0b34214909e815701c41a98349144e4c3c529409780e61af40288079156e1d2c03892d90e1a12d4774904d174a497c513801d14a60c5c53e82c115f202241638b1718d628040cf891125de086a039cadb00e600b40f28f8280e744a4028406580a2019456d8823225200b2032c05100e21af4411848280a301c4567806515e602f402892d90e1a12d47748811144e0834529834f14fa217c0b18e55152214f440f852a80a302f4032802d15e62b3c0388ae501922adc0398adb0e321ddc28486d70daa2a440da81b9084a111c227802f1a2249644a98591133202b46b2805080e70194016881d00ca2bcc57286a901922adc05e856f159e01c457c875f012e2b049368a4100e638240558d0b21e2315c548840d1e32062c8b2893f25aa294a04bc065012d03265728065005a208c0328af3159e01c405e820d0e462a4429e871915b61aa42468af90ebe00b439881f3158249b498a80ab15fe315c8dc89fb0f421e7c2198429132a273c49c8c9b01920f647b491eb260903261268647055223e44ac8893098e038c32c85ee817b01945798acf00e207cc5528cef1582403c05e8b8d06a60324572866f15b6037472a8b8f1522357c53e85cb0a7a32cc62a8b450a0103760328af3019201c405e866f06a633bc5528f790289032603892d9017b289c567807101ba1c3406480bc81bb34ec03840bd80ca2bcc56780710e321c8c3868adb1522031c10a8ac1132e28043779315069e2e3c57c4065959e01c405490250e3e0194552904117662e340aa8aba80cb01c481280a902122b3c038902514fa289c0b180650226164402e80dd1ab101960388a2712fe294c16380a915f2409453e838b065e2b3c0b1818915da1f0c0f98ac124da04cc08180bd1a5e1f740328a05140e0ecc1da887d07c631e42c982ab108a109447c88fb11262ca4297875b09d90626038902514fa02a457c8acf104649b40aa8a2702c60cbc4bf838b1e7a34ba0aac0a900e24094084413380ba040a084c3532609040e054926d00e2409453e8af912fe4a1452940dd80e225fc2318a5280c3011499d4055808a29aa028cacf158249b466640498f1a1e0493b404587020b245d38bcd123601540aa8049033e2bdc5798045147e056c00790a103420bbc56d805d00a203740808db518ea3a1c08180610f1a20d45138aa506d244cc0bd8f4104ee2d6c548801f1cf22b040698e5b15ca01fc52989cd25da072c1dc886b1226498c47889b503261b9a082c5dd16e9037602a8af7008a003c33b8bcd07020b240ad82ef009228fc0d08e6f214205545d390b3106613ac4389045131a067431080630319014602a8af7008a003c33b8bcd07020b240ad82ef009228fc0d08e6f214205545d38a7d216620cc275810f10e241144c6819d0266188435b9210808b015457b81f3020a014402292670329014608281f30092246c5d3838105922b3c5bc90b3106609542758871030e230c4af81b300a200040c49202808b055457982bb020a015457b804912360b2442b8045062e0cdc9228a2703fe05941d5818114121484084818904922b0407581c4808b05545798049033e2f341c082c905de01740228adb01ba289c0348aa50b221c540d1c63d169d03760aa8af3008a) (ReplayFast.packedGroup 6 0xd72235c02d15d10d66016835886af00b41ab435b805a0d6a233c02d15dd118e016885c88bb00b457a4459805a1caa229c46708a629c222ac435170d114e13e87a68897201c02289ea840b171423282048893201c2194445859e3d9c64f41f583ea3fca221cc591085082e10586030bdd09de3a082770e7d10fe0cc92be83d70a1c459826f03d510f62b187550b4510ee5d38d8e822f261408b8370886700b457b42c5901242ec14c85db1522067451340e5901227d443e89f3133627ac48d87c3035e069c0d68a3f02c610cc3f58a6b065629f452983750bf62bb474480eb1c46431c16280e482c727a40b18e7d11a1058e4fa887d13d62f342ae8cad0ad215ac47e886d115229ac53e8375214e0bbc0b1816100d910ce35e805a88630cc47cc43198f3e4452023c047063110be3fd86c3245110b623a803e800b00142b644218dca1ba4359846a875b1aa44f589a516aa06b44f88953179a2e1421a83ad00260cdc5278c7523550eb635489eb134a2d540d381af18ce27c44a98b85086a175c251849f09ca117c7b58b230c2e46ac2c243898c321d6c67540218ba20cc440389f510fa27ac5e6802107123a1403589370ffe0b2c166922918c210d4213810b10ca0f8c46a82a70361064609b813b1c3103be1d68375058e27ac4f48bcd12362c6c7428c8f1aa60bbc0c8836900c604c4077895f1182157c435441f91ae06c220bc5dd18650c7638d831c88271fc434987f2881b0d0c05c440b90ae370c14140ad857602b21fec5510e261fba1f5c80d035a3292197c857065e2e5431f854f0f061a8c1fb87f4865f215c19783eb178e1f9c6d143eb8a9e215c85c82830fda2cea197c857065e210c7928bc6840b081440543e9801a0e421edc12d02d10f462a58b608537007c33c40d78536035c0ecc16f03b10f061728830877f24b415043b5857638021d3c3b516210e9638d8dea874721b446642ff81220bfc09d8dbe85e746fc380848b005a2bdc552872f07460e940f782f2874b294c16387011daa11e437c81c1052645642da807f0602207c4878d59008a2be2179ca53144e2adc0448069005a2bdc2ea82c70e5e1b7c1798b1b181e373c1a59235205e169409d8897129211b42059228874746fc5528a2700d200b457b85d514a60b1c397870115822e341d182f3181e0e9455b80890602372c2d243a58e0246fc552802d15ee1754163806907463b5423c86f903820a4c180807f198e1804567892d26010e8e58d82f2872308fc1b8438f968e447a11fc28b047d0e361e4840286170c2c86d41b5836a1c0c881438780560e921c2c5110f3a2c421c1c6ab23a104e609c82be86f727ac49e8ba70c0a363c39a804c86db1aa45f1827d03a10dae70885908007000c568436393ea21f44f48b1b076a04b41ef43558d022f120b3c16707c50d4e23c870719422acc8684351864a0b1c4f58bcd05de27d443e89e916363f8c1488dd91116010c794434f85724cca1a5c2c71df9009601282c51cee1d8429d860302fa1a0c34582750cb2058c6bb43498e2611342a8833b097606e400d43458d7601d42c9433ba25a3b8219cc4bd0c1217aa199c34d1ba90cbe4f28640865b2e143fd921d0b02160c09e843116461ae435a8adc864f0aec6c0432182f618ec0818fbd22d6164218fc3fd0fca100218ec1b91dc50c6e0348a1e8633010c17f40d982e2027c06c4309807e15243348fc8801300246b74305835a36aa181c5b71e6a256c87a42f98c02343a179c96d1202391a175cb9d166a19ea168cf870d950b0e2928311029e2f62160c19703d90afe449820c83130aec38481890de50a6e03a829a85572b6c576904315e50a963fe82cb059a2e843654297866a0a5a151c7210a9a12ea14dc34d25c50a6655b85c1159d0a5e0d68b92848f0e2c17a8f2300ba1b2c212858e843f1e646a890e31cee091c3e440d780320d1c06b803f03ba08740178449097613dc2c641d9813e2c2206bc019068e0a5c01790d3087e08740ec8a8301ad087610e825f043d0a5e224854309750a361a38dcc832b0ccc0ca4153a46215242a78153007d0a266ce888883a3225c46f81d0850f4b9c36b40798dfa01e2142c02b089e0a5c85f859485072e5466b427f9d8e2c545b787070f624bea13cc783108509de1138225108908e601f83cd1dae09dc92c812104720dc213bc5ab1c9644bc2424273829e43f2138c2711111064e38d86450d76064a137c03d007249a2135c07f060509662d7918b1c950936184919a849700a4830825f169d092622d85ac848730745a390ff007d09063898ee2824f01d409342378b5a120489a4231807a0d040b2889c845b044477c4223899629f210acaf715b6478c572420f8e5e2e7a106c75d0eb6221a105c5f30bde32b4303888a841335bc2d7420593d2303c4f889b505f21692101c389252107fe6ed882e83f31d24279918e802f2b9456d86a9002d04960bd8125209107966b780d483c7053c87041dfa2f62ac20edc55d0c02173463041258aa23f24092892c82d705ec824407b82d6496403d8126838b0d045a541bf857219020d9cb472309067638784791f6d06562e9806912c5064e77181b91ac9063693c8a810ba22a4a054c0a915ed062e39090668313355c28c87f682ff1b6420e8b4c82ab1874709414588f209ba099c7991e99044e3be8b951791))))) (q (q (q (ReplayFast.packedGroup 6 0x208456d8c77096e29ac53e837502ba11244f58bcd05de01742198c6f034e10c404987c3180207cc56785ef0b2213c40b1802d22da491a2f7cc77096e29ac53e837502ba11244f58bcd05de01742198c6f01262b3c237802d09e216422f6c15d104210cc53e84b718ee29ac56d8093159e2a4422485d713d62f34637802d1dc912a60ae809287bf0d1c254415d8866208433d805d14fa12dc0ae43458da20d120aecc7702b90f762c684252491057653583751815055e1ee83df02ae0572230c80d13d2303c5488ab708c2197c6d945eb94fa294c5138a6b06462ada2f4c655156d137627a84dc8bcf35d48b7870f060d177e2198a2715b62bb4613833716fa27fa2ecc17b020513de4aa8bbd11a61b2416d8806876713dc5ca43a7984e2c5c57c413b8276423a0aec15d2079011e023806c86a31964588433187660e9a101c33113ea21f410183508b9f287c18d8337205113de27b8ace815f0a8472980af160d13de321884f02f616d210cd2f90b59085e10b82190e420072255c60b2645051e0b782bb0ff2324c5dc84f7029e051c25545538ed606bc36441e58e2a07920c0c7090576460c88b8181168e47cc5fc43e7909a0f9c57e83d71086154c2574153a5ba054a240c16f0901171e00c90e51b210ade42782b70c4a2d842a58b94872b185c30983948b6b47542c64209925a2acc10441e58a86353c69b81e4856705ec15942b7909e360442182b70c8113e6496897483e307c40c5436b8a761c0c6b2836a878318ec2c6844f05050cce2e7800884cf0aec5e3884d0665088600c8721212a099c110431f934a2e9c1e086ce85d326945c282e91d2909a60bd878b109e09a43c784f90b8d0ace00c8dcd1b2206d493d84730565036e3c6817507320c7a004c0191b22120406d803f001204846ca448181423642134c2b704d23602135c48123de494c0e0826b0b69174e85d8b7b1939173e00c871b0a8a37347018dae86670e7c19945cba4ee46321cbc3970732463204cc39f01310026854800883e3032c39082bb052607c43d8806e8b8f213c32086a68b87213415d904b0f062f1c5ca83328b830cd451f45bf88da3b6c2a645b9960a1c0c93586d48b6f219429a44eb8bfe3eac275451f8a3e30f418745a3854209042c890751db616b489084850a921a7a11cc4ed0cd219ac12085911db6153411c8500857b2d1c81090ff007e152415e87f28b431bf45a3902115aa43fc616926b08fa45fa2cbc6fd1eba39e22c7c6990fe1090e37e82428b13215c3fc8dd10d36059420143c990ae24b41e482b50b1e0a0c421854f0b120c341fa8e8a8b1f1a4441f8402837f215c2a88713184a1fe40df82828b172d8424d45298a9214a43f740ad90ae02b22c4c2b505261fd22c3c35b0801156635b85588aef1544684456d8e2a215c15d817317d24cca2acc6b91645155e358910a8aab109467f42b18d621194158421b90ae0c9c38a82bb035200743e08293043515365838c7f0541146637e8c3b0da90fa60f08ece81cb03941f48242833339e437e929f0332311401780f306e1039669480e507d300e407c843f06e103965a380e51d4909be37e853b082e353c1f4403da37e2c7437e854304de1bf436a8e79237e00f493592e91a5100f601e87b1264a1bd2137d1571cf21bf41e1826f001610fc1b880f9001a2d1c934802f15aa14641254543888e1b5229dc7031d6114d63a98751110d14be82783cd03d20d74186452d909a057a114c6ab0452069c0e6889a81e3175c29e80f10bc21a2a1a4c6b11fea476219dc6b10f462dda120c24120161e348f0424186920cec3c082408877158c34b437b8ac627ac1bd875b087514ae1a68407024203521c7cbd9071d0b0e0518b0705860a82291c2c9192114860f391ac89cb1f2427287ce83a31b9c13e81d10002350228ec9fb2165146e2ad8c888607195418144118b8e104228bc2cb1c4914563fe8f9485f7119417d409b8786026a285c55d1d190c2e25b86dc860f0c1c18544dba52e136a284c6691189141e2ef86748a03177c41444ff8bbe19c227dc5df0c9d13ce2ef8648800f177c00340ff8bbe03fa269c5df09a5133e2ef84ce89e318c456044ed8cc62b02275c62b158113863138ac08607180418142878c161e4a005c00b050d0bee2e282fa81370d0c04d418190ae0602130c34104c100ae01589f889bb41942ac40678baa019a1f2c84d07c911ae557846a88ab174422a44178e2a371a19cc55d06710cfe19f841686cb1c841b244dba57234e21fcc3f902b50e76427839c80df1c3c037445da4ae1172206c1650819136638790b489ab177465d44d18e0238f206ec84f01b913363d8932884b71c0c12d44cb8c862f02233ca2108cd131681c845c8987491421944bda4aa11aa25bd267086512d620e891c828305046f142b388823baa06cc01901b20aca256cb4720410ace0f08019056512a600c870f095112ae2fe8ac085671c3c25482b3229d12a60f0864b043a40146ba4311854224b40ee8310894b478422689e30f19127e22e833114f50c460518347062103963f987ef056a118a016c02d01c908560168214812700b404940cf805a033a00bc02d002d0cae016832a893700b45114493805a29fa247c02d152d12360168920891300b48cc4483805a17da23fc02d242911be0168a9488db00b44ef435d805a) (ReplayFast.packedGroup 6 0x32143dd8e87190d0b561668f731f9e1b2a103cadb005a2a9453e80e30042016c7068a3f054e202c4f58bcd040d0a9e2dd85d1156e0d4c5484279835a1574355880b222227ac16582cd134a2e143dd86cb03223dca135c5510e260ff405187f91f8e307c6a141a58f76221a0c8c55d0c1a47da07dc74b178e1b2436381010991038e219881d01c6166401688210fd603ec7728a7d154a294c5768a6b15ca0c942ae82cf0aae1ac44ee88d1100228fc703844513d6240448f81cd01de1af41ba8c6f0bda305429183671e42089420f88ac81df00b45528021109647144058a910baa15443908a272622006423884bb08ae30e407740fb90421fac0718021109600b47728a7d154a294c5768a6b0aba0c9416780fb15b61df478e86fd19fe067c60e842520aa31bc1ba819104d503ee16783250d56257c2228e0713d601fc0e091c515221c1c23c93010cd603ea0c8c493151a13e425a8c3681df0e8413c40e3903a130c0718821005a2a9455b8a5315da2b9435880ee81c700840c88821005a3c740cf8a7d0986038c0d2426b9eb62404484891911a22e441b386b90d6e16041128609164506964048a6b13d62f3463740e38efa212c241818d0aa20ff42cb8b470c82038a0c8c02d14fa2a9456d8ab714a62bb43558325104203be9008a6a804310cc40e8021034a064414f80ef104200b45528e0d15e629f45768ae5147e29ac3ca8c772296451c1538375181627ac4f8855f0ac201ac5e68d1309ca3b7a077c0ef104206440d2802d103a499c1358a7d154a2bb45728a6b18ee0dd47d88fad0aba289c150c4ed054103be40e882103220694010802d053e35242618a7d154a294c5768ae514d61ac47d888070aba03ba14fc70125fd09ee8a083cd077d064625b8433103a2084535802d154a2adc7e189e9181e27c44da8d130b7607bc5798a7d05fe0bdc010848b0cee2bb413d879515ca1ac45938fb116ce29c495e82d505ae0644433829f054e3fda13dc821005a2a9455b82ff00421b7c5768a6b1f8627d443e89f110f227ac5e68af314fa0bdc2458c771f5e4c1c1ba86b9182a0bbc50d844900c60f7c4328867147e220446e82a7002a39320c8cfc313ea21f44f48c0f13e2344c4f58b850b7613943e781070a7e3e8c4b2819104f6224a17fc4c30866207453e8021091619dc01688210fd62bb45528af303de2adc5298a6b0b763f0c16789eb13e227a44fa8fb111a24c1c5c28d791a262c6c607887d1f46327c6a9832305fe023c1bb886b10ce219446588dd0a6a0cf465a81d286ef1e742888385112e219c4a4808f1e6216920d2c81d03490cf614f8b2d1f4e188a083c4e5020d06960168821086629f45768aa515e62b6c535874d0d5631dc25b837505564b247c441678d5a2c8a0abc6531a2904c64d28b8512be3f3c5aa4021903a0082085c55d182d041e26f87ce80432bb4410802d02622bcc2198a7d14d62a9454891390ba227c44fa8d13136a21f41f48167257a3c4c0d2810715ca1ac419d8b8108b6042c1d883af16220084594410b94fa10cc5838a27067a0dd40ab4107805a20840988af307d2059c0d282f7152210cc552913913e2344c7898a7d257a27d443e887913d62e142e88a6b0dbe09ac7068a3f054e38fc299849707620ebc44b8b1111be0ddc5948e4d07c6041c0858fa4834b2a442198aa5227227c46898f1314fa4af44fa887d13d22c6c4da89eb179a29ac3f58a53064a0b3c6a983e1147e0694572833b1b1a3ec46988b39110e0de41b143e1864a354c16782a71c7e262c0e383e10a660ddc0968b10834b0b3c2198e690349059e1f48a91086619dc410813115e600b4552913913ea21f44f48b1b13e221e45358a7d0f2e1e1c748879b0f3a11fc17b826b1c1a28fc15384970762059a24bc5eb086511fe2198a6b14fa1fac52983251aa607047138e39147d0fa65488433104204c4579802d154a44e44fa887d13d2303c58d89f110f2344c4f58bcd0ba229ac53e81ef08fe2adc36f83e9257a3c4c25482f709fa383451f82a71c7e14cc2f58191075e225c58888df1652393424b8dee8bd744e44fa887d1c7113f62198b050e0639a40bf44a9970a10cc5358a7d0fd6294c19282cf1af20bfc7d19307256d0fa636f8ab7005a07bc2198aa5227227d443e89e9181e2c6c4f8887913d617445358a7d0cee1e5c288879d07d20bdc95c8e0d147e0a9c254819102cf223444b88cd11be3934008802106ea059a254c2a7086644e44fa887d13d2303c2e891c307c23b9481f8377070a19840958dbe87d32adc5c2843314d629f43f585eb14a602cc19282cf1af23e8c6a982ff193e4c1c7688c7c84d71c0c95c9125052a0fa20d2c70304d605fc9104131805a10cc75e8aa522722a42025c04b02621d120b0cd5f055505765e3863b0cf6163408d84fd0d4e10743ea86f2805b10cc53e802d09521df48f08821005a12a43be87c30bde0574933856f1dca2b3c5488a6b180231dc572837503e61c546a790bb1816150c02089eb13e227d45e6891b139a26d443e8c6f0bda067c8758aed13ba0d2419d8897006e229c43588ff02c206947ab45f58596464a2f7c15d005a12a43be8b1d0dfa150c4108a6b001e14ec6a784171aca49642c845ed81d2483a224c3af18a110c6018879d04ed030e1648cad018505860b0896082c7181c7c7402d8bda)) (q (ReplayFast.packedGroup 6 0xac22783748117008420d892c810718ec010884f02f609a42da828280a72a7c23385d1033a2a2a018c021109e014c0d5881d10423b940188aa515da29ac57287950aba1ac40418c772232257c4f489b110160ebc2e08337156e289c60380c71521020e3588a53059e257c4f584c3101500c601081ab1dca213c41080530cee0f645528a6b0aba020c0188513053e0ebc51f801f1522471433c89eb13e6289c5e688bb00d237a40088c75015602fc304812b1e5e252a018c021109e06ac4108c7701063b940298aa50aba29ac40e8aed15e60f64529829f09862a44829880b0d6e1ae44f589f113d22e145e6891b127a26f46898953163606440188a3f1cde03ac04680e90772024c148860901162c82075ca9115e61304299849d0ca6143c2508011144e05ec11b408d80960ca40758227076e0dba018c9bd12362a4436f81f30e0646ec046886f10ca219c47088ff0a6a08748ee804b05fa00c40e9421d806a13043cd85330e861f2c11282a8811b2acc0204083804206ac7728053154a15744108a6b103a2bb45798ab7043a144c51f8c7702b6202c4f589e9170a2f3449e89bd260e257c60781911cde1ae40468083152209b4422838484db1c0413682270f7a0df472c84410081023633083391c1e1564046851a8107157440589eb12be1ae45e68e6f170a0644983893d01061cf41138385893a197c19440838aba202c4f5895f0d722f347378b85032227cc45d9307137a246c010884f0cee0f641be806301d63264041836f144e0eac343437d90ca313c29a87448653225c588886b16521824765421d956e2084535881d15da2bcc0298aa51dca294c261821d10150ace1a682b2843b0b3c2ae89eb13d227cc5c2891b127a26f49838d791636303c0c88fd3043a21944338535070a012c32f84c10e86089424e404b90ca14d4433886b059e431c44b91dd06fa0d2c113836f189e012a10ec08f0b4d06ae40e821d00a600844278329154a2b6c57686ab075e202c45881aa875f056c19b83a1144d0e8e0ad83371606289a1d0c17b22120efa194c053154a2bb4529832915ca130c40582c713d622c44ee433d82220c4a194cadb15e62bb43a68a5300a608745528ee51042157453582cf06522d4451f8a910e1e4bfa10ec81d043a014c0108ad3154a2bcc55b81ef15b62b943ca8aed0e9a43dc54881ab1016056c19b833d144d06ae4f4911903550cf613482b6843b014c19e8ab703de207410e438786ce1b2210ecaf315b6014c552802115da1aac3a6837910160c5c0ad8337104207845138a6b18ee446478a89a312da357c683821d0bfe3dda1bcc6ab13d627a44d29119130229ac8168a3e843b0084427870f07a2006415b821d0f1d0dde09889ea867b207419e43678e961b146588842867f15746e2433d8986014c5768a5303de2b6c131c6ab058e2c2a029c021109e18ec131930900a60e1c8c686bb2159014e01082632612014c772881d10420cf42898e1d18ee2adc572879519e22a4219ec02104c60d149848ee50c76208433b83d915e638745358c77156e2a445138a3f02b613548e889eb13d227cc35b86b9179a303c45d8c751cde446c041805d00be16544358425111614e4082408380220cfc05f816901060e8a131c05300422074427863b06ce19ec2c6842506ee0de4265907d172a0a0c3c7816504c60ffc18b833c86f316341c384dd0d3a1a9c334817b17ee16aa1bbd0750cf618ec010881d0a12059401f81e9236e0ddc2658b6f05060f4c7254377804214240b29075007e07a48db867b109e0e1c725831486cf3b9440e863b10420d9c5698af31c3a31dc55b8adb0ac61d347358f1486cf014c772802110422bcc1b384d9147e387463b8ab7261a2b6a1b3c63b00422074427867706ce056c19b8a27076609a442143679dca208470e8c77156e2b6c1c18a9080a718ec010884f00a616341b39309089e0e1c1bac6bb05050d9e31d858d103a1094261833d9e8e202a12cc509162a0962029cee5103a208419e8d49068a29ac57680530ac62ada029c4c3101227ac4f48b1b181e446471186b914a62adc6e78a27246a0edc044852710d6017c029434580420f041a290bc867b18ec40e83dc819b15745c285830b023b2c49e833d085603321a8cb29111e0cc458888db05fa071c0d8433d8aba2e1449e8ecb0b0621ac62788c102690c964338095812a0c8e32c812d0d0902564568b11012a0d2a16bc5e10bca178c651851704150a9e4e6900712bd09ae591842f05e1081e32b8350812717c439e836e805b357455b4021903a10cc010802d00ca3b9404982070efa00840168821154a2bb456788050c02157453589eb13d22e142c0842519fe2b943589118840f10cc010802d154a2b3c2e682d6834b269407787bb170a1aac7f38d3112be0b347b9858505c647fa077cc850349024e04980218866207401040e380d244fc96b89368043038c010884b005a2a94077877d040e16ec2e885d5054e2adc548826b144d081e0168aa51dca15744108aed096e31dc10382ff87da2b92103c02101de20845358a7d096e3c740cf8b9b18dd03be576802d154a29f456d86ab040e2b9416b85bb156e208453584b718ee0dd417f89eb01de28fc253857122b50bfe5e6857312bd0b5e56d8aed005a2a944108a6b0d5612dc63b880b13d626945e6895f1fce) (q (ReplayFast.packedGroup 6 0x202c4f589e9134a2f34243809315721eec177857522320e52054c02105761c844268beb172a062c3e088431f8e0a549564093859a03ea03dc07b0081022e00b80210082213406e80a9012618ec33d8fbd0b1a02dc0458c4123e902de2988f58815300840bd8267069a0e7404ace8b0505024e020802101ba01ee0548ee515222a946af810b144d012e0b983cb0809005e010804105762134384809300f609fc8278c1d031200fc3cb8129002e02740a78f02802f1c2401090b5098620846a48ee500960aec426846d08662b6c5768a2714d61aac40589eb179a26f463a82770e9645c46498c0909ea210c1b9801680f7010438480210576213403d847917d62e540438b470fee4a4c2a34087985e3a0c2d7407b954a024c219802100820aec384807b0096213404382670b8614b420a8b47028e2b6c5488aed14a61aac92140878336008415d870900f6012c772855d15b62a4452980872485024e02087090042213406e80930c7605748b8854f0505024e5528adb0082008406e8093092610cc15d870900f6130c33b804b10562a446af8aed14a6289c8e2806913d626945c28bcd190a1eec2c28d2b1db2157419e40938042099c1a68180811b17e420140878d562a2421a85ce80f70d04581801d1891012e010884d0f561dc40af4041801210ca016ca4d07da292a012c6a9058e27ac4f889f5134a2f3448d893d137a257c71189b50452454407b856b20da219c70d91dd040e082c1b4837f189d005e5e68eb48013005c00482d2802f3b940108009159e005c012804115221c6c1d28aa50aba180466a8de9144e0064015802c80832bcc0108009159e005c012851315ca175c85d89f113d227cc68989b5181e266c4938ab70082289c40e8b0707e22bb2020caf30a7a2b940f9802107b2058c40e8aed0f2a2c9c12887cf1e2609c2012cee5008202cc40e8aed14a6130c00b86bd00122bcc415804b004a3084600404b858e2b3c55280650aba076c300880900c627ac4f489f3170a388c6bc895f1636303c4cd88670606038404a4025903a2bb452982c70986005c0048acf15e60e9454890bb13d627c44f489f3136a2c6c4cd802515ca1e544ee906d13da3634078856b025a498a012c009159e2bcc40e8017074a2a4485d89e9181e2c6c52982c715da27ac71189bd127a246c2eb84c3104229ac0128ab70bd211842b18f5f011e3c446bc8fb900950096020881d002e00941b540419dca002451382d300122b3c77a89eb170a3d945528a53058e20745768e2313e6266c4f889b50bb6130c00b8af3074a2a4429e816300822b943ca89dd026636342b585b6808300245678af3103a005c77a89eb170a3d9455283a5152214f40f98a5313d2303c6088ab7058e2bb471189f313362c6c4f88953179a176c26186df0e06009468285430dae353c2128041033e128c5fa80bb016e03c41a583011af23f92012c0170e060e945488009159e2bcc010874b0f121aec88085d3073e1e5c26d929716e2348403d8ea4802f00245678af300422b6c0438025011a2a940328cd513d6269440e8aed19021d344c08d5f002e28fc01581ef06f10236012808715e62b6c0048acf00420f6440e8aed0d561d347c58a3f011a2a4485d85d70a7a174c83d801702fa1e740d381af16060de41548ab7115e23e2046c0d7017a1c3c14c8016804b00245678a271dea27ac5c28025154a2f3419b85db010e2bcc56d8021104229ac6008c7718ea0d04049808d0bce005a012c009159e289c77a89f3133627c468989eb134a0cdc2ed808715e62b6c010856f103a2bb4155874d13021eec83d8017034e0de43ff8024810f2bcc56d8009159e294c261848913d627c44f489f3134a2e146898b1b1336207457682ab0e9a260451f8087017e2a940328161034a005c879819d156d02fe56d8aed134a1d3468381a7130228fc21287bb0d5626f449e8bcd058e2b3c415856f017e11bc2eb85930b1a3084548805d09e229ac0ce82ef1c460dfc57284310632087a05fc56f0166109405f84f10b1902fe06f89a50e9a341c0d387bb0d5624f45e682c71c464b042b1856b05ae0c92043cadb103a2bb45798009091227ac4d2874d1a0e069c4c084c313e622ec5e68b8514a62b3c51385db017e2a9482e8ed9034a48340438ec1207502fe5138adb103a2bb45798009091227ac4d2874d1a0e069c26182ab0f7626044f9899b13e2344c52982c7159e15bc012cee50bb6388c01292c10ad632b4432888b127e058c29e8438812701a44c78f90811b2a944f8895313d62e144d28adb1abe2a448d58a4e8107059428f403180fe07041d4402b81462c1c2408f9b08590026010803115e6020c40e882100563b945768aa50aba17542dd85d1144e2adc548817b028a31dc57287950d62437c4ee845b13622c1c2d686e514a619a40e58a3f069a0022041caf30062008456d8083154a17542dd85d1144e2adc548808d200619e463b8019103a024c51f408d903a00c40418aa50baa289c2e88a91011a28fc52982c715b62bcc049caed0e9a3e32046c021056e2074134408395b62bcc70e8821010628fc63b815b130206b417589ac8107008470e863b103a2bcc0188083144e17242ee8ab70b222a442c684cb084a0a0c64083d31346392c2d58b5716de116c4f68ae480131c6c004402b8042213c31d93090b1a) (ReplayFast.packedGroup 6 0x6b44e140098132019c16582cd1ee5000e01080250012000c00b81130081005e012800900060d1431d80170509000e0208433000620840288d490986021c0048021004a1df40df802d03062a92016c01700120084012877d037e024c427882102f6189432082b908062bf41d58ee5103a020427c84af0d1a16bc03f880b13d22c6c1488a470aba00b2049c519187e33fa043c0250042000c0bd80090efa0252040cee5103a2bb419f82fe80fb1bf40f54003804200944278009104201446a484c30efa06fc772881d002e124c1ad80a910860a0c03e8093000629642ae808680070084012884f00121df4028801706b602a44218373037e124c4108d4909863b9440e8003146e28c4505855d00d20202054c0090efa0084012884f10421894320839d057205cc34d83ff095e0f5a001c021004a213c004882100a23524261877d037e3b9440e86bd0cee0f64421828300fa024c5768493154a15741f680031439024e012802100121df4141854f109e210c37e87b30ff224b41fb840a80a3005c004802500421df40df801f1dca213c410881d00a205ec1a186791ab637f41ce833f031a00fc20583e50a52194c18786fd00fe170440589e9181e11ac5358e0f05920fb4556405180120094010877d037e3b944278821002e1704249805114b228ac5078a570aba01a48e28de913d617fc3068609170a2f34421858506e6109c17a8eef1db90146004802500421df40df8493002e1704772884f104220740288a3714623e5c505855d00d202041b988430bfe37a2040c5231eb61ac4049405180120094010877d037e124c00b85c1103a02042ff86250c82091415c85890dfa202c4f58b8500a22a7418d84ea80a33b940288493002e170440589e913d62074164911907da0cb4543408180120094010877d037e124c00b85c11dca2074427884305060dcc03e83c908160fd40b9814104860c3419781c105260b043cb86db101610944f589f1179a26d404086e52446487445885ce81032a6c50e82c91e8901f62a78df31d1605cc1fb8e990a0d01462ae8aa4801310cc56d801700fa009400485c10c7620840288591015201742c68d49084a28fc0d682f1120e2ccc70f86ca80a3005c03e8a3f002e008401280090642170431d884f035a02dc3fd87ff00a202045e389eb02f22034824849a816f005c010802500120c842e088211c3a31dc5138ab70b924442054c0210c76213c0548bc7107a05e462086a7125a1f9c1c64051835a008431d8fbd109e210c1418373073e153c1768051179a162c5cb40a98c7600842c685911f7a0c84427884305060e7c265810323ea16ac1fa81410cd216745fb407d80822074219807d1dc902064d28bcd070e1b2a03ec01715b628fc0408aed058e005c2e0807d1549020600b85c1154a2bb413c85d5144e208404040998baa2c2a040c025004205ec42780810132291c1a18dfd073a05ac350892d0319026603e85d10b7635241648a5714b60d0c09240818d5600840bd884f101a27ac4d28bcd035a09e436586c9148e29641a182c9073a0d9a001c2c900d217542ae8de91016183430489eb13e62e145e68e231176161473782f11e5e3b7446485a7000602040b480aa8127155451a408794c60fb4530407d8aba06b4355857d04f101ee35880b5189e1cfa012c8211802005e0208017004a01ec0108041002e1df438a904b1a9e213440e82bb1ba206a4772808717d602ec5ca84d3108602a40c984f300fa2d1c2118119185e466a03dc0210082005c3be87152096213415d8dd1068205941ff8c471729005e00b8ab700f6010401080b701ba3b9440e84c308662b6c5298aed15220b1c1c1407b8082008405b80dd012620745698a911dca005c55b85630082024c572846508661714576807b05ee07cc63b89dd23a22edc04c82b113620cdc3d1866103a102de00b80b7156d02ee010884d04ce07c205bc01708660a6405b84c31dca20742b18adb14a6098c57640b7802e2adc00b804101263b9456785e908de20745698099808201ec2b1809315ca10cc01082bb109a31dc4af843d198227ac03f846510163e6c54883370e42289c13387c081274674010408b875a3b04441407b80420d041cd83c31855005e0108041109a0aec00b877d0e2a20748258025010e024c03d80a8810f0084426877d1ba2395a03dc041002e009438a877d0042412c42682bb1ba206a45a3853b1cae026404340258042213438a8108802f010401082bb109a005c045807b103a20847728ad3016e3874567843315b6289c5728c7714d6176c1fc880b13d626945e6895f139a1eec63a856b004a294c1a080bb08863164203874b178e046c64586c6817700841b98b9505da135c0d39046804b27ac4d287bb13ea00941148757164102de01082bb109a099c1a68093016e0b0c01080b703c63b94410884d15fa13fc1f385ad080e2fdc41f858c816f008442683ff080a2e5441f858d0b2213d406287f51d5a16c203dc08b002e0104010884d00f6099c40e8ad301262b3c2198adb15222a946af8ae5033602dc8018c771dca157417c40b795da10cc2618a5310160b1c4f589a5170a1eec5aa8c85034e3dac30b80ef1a62257a049c02b03e101ee0458017008200841ec882b091e01ec40e8ad301521d2c5e3810115da2b3c2198adb154a289c572833700d2)))) (q (q (ReplayFast.packedGroup 6 0x27ac4d28b0115da01c499d405390ae3364496404182f20102004c0090865008e2ae82a68033000c0674009800600240678aa515b6002400c808d02862bca00ccadb0032014c0318023098600ae2e08337037a289a00cc0530032008c56d40198986170419b8a2702f600ac0ec933100320a3455b807f00ba156c2dd848d2452116c21284b30a8a152c01f8261005e04841184023811a008c2ea85bb144e02ec55b405395b6014c004808b0986170481683a31d6e27ac04c804521da16f418f409980063adc4f5818d151e38b457883d505d24ad40988f070ec21d8c0b3408b80a602340c1802280a7021c0298ada810f130c26c85c080a70024043808b00b602343058cf500a6026451c408b8006021c2dd8009098a077c4038cf513d6182c2bd89a523ae47ea004c433154a2b6c00480a924ce130c05b85c10116009419b819b00c620148d089eb13e226945c2804512a602fc30a80bd0d7e46ac52b9003142502fe50c900314b9009601280bf0039022e00180a9001202dc2619267066e170451280bf00062b8c3548a8f066e28945668e2d033642ec4f589a500c6306c80181a705b629a40458dde817f078425683cb19cd008e40489eb170a2f345d38022816f2a9456d8009016e499c26185c1017e123c1b29206817f002405b92670986170426c8337011a2b3c5728a27017a1aa41b281ef206d02f630a82dd05b22f546b340b7954a02a656d800900ca021e40489eb170a2e9c5e6808d00473c2401180a9010d008e40489eb0ffa1ffc01140a98ff61abc356815504d501be037911280130024219406f85760d34110406b8726187c0358b88804726945c28ba71fce257c7848c9705a90086013888712d221942a0842908be1262004c0091549004e1c98b41021e302a004cadb0f8619dc010800900c6008c009806f100a201c24992670986170442b83a080df1aa403189eb13e2254c054818300dd02a65d38c97170a26947f38f070986170419b91ab0622284a009ca870ba210d4402801313d61fec35786ad134a2e145d392b520c63c245914023800619dc3e18a8f1c5a2b8c35480138ba2201465589eb13e206b40d381af134a2e1409889530ffe46ac6988023110225947b5850502223eb40094063831a02a403186a9100a46844f589f1134a2e144a9806f1e0e156c8d58a8080c72ab4543855b086a45248d08455256a27ac30e8063174e07ec09840a980060f545478e2d15c61aa409889eb08b9002601080090152023405b80bb95ca1aa440389eb134a2e9c0228fe7086e3c2464b8a6b110e34c44af82c7059a294c7b9827b1ea61b2a054c009016e0084054808c816f499c2e08bfd2622032c139918281532b9455b86a90b76021e40589eb1fce01ba004c02100062be451383370baa0022040c55120a21a9c34a892c801320144f58ba71e122e148d08fe700de1fec3fe86a902aa1afc0048a1c80df20144f58ba71e1226948d08437110e34c481b82cd1ee6427483c406790ae0aec1a0804b042e1eb40ee8ea7246101460438804804310cc552800300420144033806f0ba202a48b68081151e2a1404c8a2e8153242c0374099835a070c4f589a5174e2f347f38f09192e3f2c85b88871ee60b42040c7ab0e124134690820880df023402880670f8602548eb40518006008402885d1121645b45478a85097a376c3558f8b145e1c245818fb7148a46c416384ab00dd014603387c3011a376c02888091f3a27ac52f876d21210146010806700a202343e180810e123edc8d8806f012b2024043c76d13d502060408086811b000c57c406f89da16ba033c06724cd014656d8051004201bc0438ddb13fa0dcc1c58a7d069a0ed2043cddb101627ac4d2922f249e29e2037cddb00420204988847700de088a040cddb101227f44f5838b134a2e9c0ff85ff02d629dc5808a2c80a3000c0108ab515d64a8c1ea800300a2127c033c4c3005a1702028c00315b219dc03380511c5a2a3c1bb91c480a3000c95d8a51068e0142033c00315b228f43ec880b04f20fac88889eb0eae1d6416589a5170a2f347ba86cb062615fc0888cbe80a3136406c402188662a9401080671f26124c02884c30102289c03484c3101227ac5c28fed23ad02060018f93144a2a3c03491c513d62e1428591d680cf2b6c028802100ce415424940678006130c5768a2714a61aac16380990aba13b458a8d5f0bbd016e2768b1480a3000c010867706a6124c0288a99142a2a8c63289eb1a7a01149458a9c80a30d4c028932f0b82202c4f588250006016c52f804515b1016e4d2805b008a43bc5158a0f14ae15e4813405b800628945478195147901461d18050801300244434021804210ca020c399011900865528adb004201042618483144e0cac51f8a53101a2cfc1824041954a130c56d8aed03de289c52986ab0081002640489eb179a2e14034902b1a62161428a800880830b1c04c4021804210cc552805b265e120c933880913d62f345d38b850082325c53e8adb03de289c1c580e28083000c0208ad880b7499c241805180b6005a020c003090628943ec8a7b07f601a43324021804210ca016c85705760d0402584ac80430084997925b265e006c3d588570e0e15446f6933908e6115c25d40218042007492d802585761c246254021890613642e0801780062be456d8a3f15da) (q (ReplayFast.packedGroup 6 0x2345678ab71802013c57686b1071242444f58ba7009a363a027c9e9181e1dbc8f08a91124e4242002c59907b2005c007856f01de1f0c572808d159e28fc60084a5100e2a444f589f113d227cc2eb8ba7179a21e44da8b1b1176266c6de882515da1ac419d91a301ee4bb452980cf058e04540d0811113ba117c027800481ef2b3c0469003144e00446f086050272363a00bc017053220244f58ba701ee02345678a7d008a316c051d0cd14d5005e04680ef01ee005c085856f0d7a1f0c0518ae5159e2a445298a7d0bae42ec163838b163e004c63689f113fa095430c89b51652080c822833b0661028e07780f7002e042c38a80a302122b3c5358a7d219a31b2084c46d160e153420e810882171c542268ee125b61e3418e8ee3005e0a8c1098c0881ef023407b80fb021604344128299101227a458d89f1136a2b945678aed15222adc52986b108ca0814163906d06761b9c2b38565039a340c59e886719b635c2086c10b01de03dc07d8825021a113c087846d101227ac4f889e913e62e9c4da8b1b13362b945678aed1522294c6de82c720da0cec84881119b1e181419182be821f0d3420b807502ea16440f285ff0e9633aa086c0ef0e2a0422085c0ef0e2a37aa07dc44b14d503de07780f701f6209414c880926922b3c5768ab706f64242084c9e31031036e1e183410e2a036c6a78543150634dc8cd86d5001a113c20b40fb87860d0438a900321163d0c85588250a8609743c68399203a361c1b840f794d6028e1648381008a27ac404829901ee11b42df80a30a9a17fc702805d1b4d03de7a08ee100ba17fc6d340f180aa27aa077c015086503ae3ed869e816344b40bd85d922ae00bc98580b1024d03961e1817b0bb20d0c8ef40b7816e0f0c072847b212503a61f7837081cb4bc420d8c3c8007000c11c40e380060392070c0030a01037e00184fa818b000c08b40c38006043205fc0031765022e00184ee8103000c185406f800646ca025c0030239008600191e8802f000c231401595b6000c00a880713d62e9c0108af8802b000c00a80630012023405f86a9100e27ac4d28ba701c201145678a6b1b7a012c4438017156e209461386c91062069c045406792be2d9c22985f4802f012c40389eb174e36f40228a6b0d52269407089e9163627c44da8879002e019c0378a3f0102294c1e1882518862bb40e087a523c502066dc81cf042901be35481ad1d3d019e00186a9100e27ac4af89a5174e03846de804b004e257444788f31116250402289f1136a26f42b7933b184e2bb467986c91b1e103c21c81a7067608aa00bc2c7002e294c2ed8053a006289a025c7690c3233aa00bc2c714a60f0c44585f50812424c4128016802b19dc03180090ade023400a8ae515e61aa440389eb174e3c244d2875f19ea467c5dd88311946069c088904704590056001808d002a201c4f58ba7004329f4022933b074d005606291d7017e1aa40628731002a0aec42b808d0012008448789eb101601bc55b8081152244ec51381bd064e05ec2ec91830196294c6a48373075629ac14882fd00fe07348bc852b00ba00bc1778245120e2404599891911a232542b480c280431aa44d28bcd008a29ac0658a2700962adc0408053152244ec64a85dd13e227a44a980670aa60082033ca271b6e406c163819f00ce294a010c6a90f8619dc44580df1e0e257c16685f5004210a422f84bf1141012e2e4804b1015037e3ff80de809727a460789f1136a1aa415d885703e6158c2e488d11e0e2d9c88d82c714a60db41a0846500962a443d68d7e81c31dac41882530d91014e6e0863d02f20e64029912281bf32b40d388748197215c06540dd979a27746db9046816f106c05b406f8b921714513806f1521032e19385d922ad03160468677001215bc40389eb1a7a2bb205fc06315c9020642b808122ba444a00ac0cb011a018c004880713d626945d38bcd147e06b400a824714f9005640389eb134a2b9451f81ad17762bcc66e874b1e0a2e9c7e5804514d63c244f48c0f13e226d443c87310ade0f6442b90911b7600545948ab711f60314281845915220364248907513dd00564d281ad1e0a2eec3548e9f174e3f2c78485631b76257c4438b29111602fc2fa89c5110623ec21487a70a0600542e48b5e81b3215c3d687ef0fe2152480640cb811a018c33b80090ade032a067cae51d3e294c97682c703962cbc668813705da080412787a30421032e6ed8ad3100e3e2c4f58d3d146d0316040912d0c721dd415c80c51c824ccc3d640c58aa2474c04040bf8d52301453882a480c7000c36f800900c62be456d90fb0ebe33d44038a7d13d627c44f489a5174e01146898b1b03fa20c45358393017e138c2738fcb194634343e886cf147e1ff413a81f5205a0aa452988f905fa42944918137077902fe0018af9100e27ac0228a6b174e07f44f48b1b13e2344c4d2856f0f86033c33b8d3d19ea17fc87d8a7d0ebe1b7c05f8a3f205a294c16380c505121f22062c88f139236e44448d930f5102fe73a8f8b084a1ff42cf829681771d943078cea816f24b42d6406380062be403180a9900e02664f580451bc1022e16f88af12bd018e56d800300c62be4579832b1bb6022c0018af9159e0b145d48d8e8117000c1958aed15f200242b78677100e34f44f5406395b6000c57c8a3f100e) (ReplayFast.packedGroup 6 0x19ac01c86fd22da05c405082090b6646ec0bf801f032e034c88f90a9024603ac350404b81de1bf460e8b47007e48146228ed516e2413c147804b0efe114472c404b8dfa1fcc25a8cfe803b1bf460e8b1d237e2acc02580390cd641d427c85af003a0d640a5813f014e06d403a8077087e06dc896917d005e038409080e880ef1bf473c81a32245012e37e8ab3183a2d1c01f923b188a413c03a80e1009601dc3c6878124b245f203bc6fd05160a3c82786f51e9e39e43f981bb04ca1a64074404b8dfa307401f828f168e0124209809c806f10cc0778005004a000c01b804b00f201dc046407980f21dfc33580d100721bf460e8ab31f92082406f84510faa059436c86f51a424c9203cc66b01a205cc01c88570dfa307410480df0d4246ec0b28092809700dc42b86fd183a00fc9028c45186e413c25a8e58806f215c37e8c1d163a00dc5a3803f048648ec37a82b5209e3d3c024835b009500de42b86fd02e619ac35085af225a068c0a591a68007000c219401b8482032c07b801f0161000e01280ef0036000c03c80370119019e99e8c6c806f1af43e18ae514fa2adc548838b0ac611942e28e15168227f44f589f113d227d43078611174e2f344da8c0f10fa2d7c63186610102225c588803711262ca44e4820d03aa019a040c38b069209f40ea904480f3000c00d8025000a03bc120808d14fa2adc55285bb0099000e00d8025000a03bc001866b011a29f41c58807168227ac2ff860b179a2a942d18078809b182c63640038036009400280ef011a29f41c5804d100e2d044f585ff0c162f34552800300f3164402e8080809b023453e838b004a00140778241154a182c5a0401b81460094002867701de1f0c42b8ae500362adc2b18079025215b451f80ad1522007c23285c5101627c44f482fb10f2254c4da8c0f14a62d7c680807f019e289c072804c815b158c04685510e260904552860b0b76476c6f4880b084a289c4f484b117fa303c0ab4079956e158c0468ae500f22a442e2880b13d627c44f48b8510f2254c4da8c0f16be3404631807f0cc202b4552860b17323d5402e817b00de035451f834305f6294a056cae5156e2a4423286770f8603dc0568a27147e033e29b8011039207dc3744079956e158c0468241154a182c03c80c99bd2289a03cc08d04822a9430587130aa22adc5fe85070a4a063c258401b811a028c012800500360f1c07180df00ef2a94513860b1f41006e0778005004a028c00d8a91011a215c03b8aa50c1615748e285d11bd227ac5138b85179a400c0bd806f061206448448ecb0b02294c51f82ad084e0b1c1b98edd05d901de5728a9110ae01dc03c83970c7a44b4067878d05722bb406486b1144e036489d86910d3627c471b89b50f2e092437140b182e6215c07285d9069e02c2056c857015a209415d9157020618f40bc83c501f9040e056878d005e06e410d40fd85761c540568857007e105c2a48dd31e4903de42b80e5019605ec2ec801f22ae02c415687810572054c01f40df8cd605cc42b80a11f921a840a8854f0232037a071c66b02e6215c08186a1238e4cca06cc40708060f0c1ad40c990ae05ec70082ad080600fc49680fc80f30e5c42b8c031db6164401f85f9090a0ad495780410b5501de42b871501960aec0648c031db6164402084850b55006e068871310ae01e406c807700360494071915707e6302203bc07904821c4c2a88857097201dc23a80df007e0ad402040e390ae2ff40bd82ad1259036603c824110ae02b415d8d7f01be05e496e804081a305cc42b85510cd61a92051c0a30865033e31e878d225a215c3d68e370a921a3401f823503f216b2064d12d057218f43c685430ff2374434684850b59028e07d808c800716342278edb0b22168c334800317ee133c3b787ad0e9208ec93f4099811a29ac5528ab7008a4b4a04aca6b144e3ed455240798aa2215c824869d02f224b43c682b50aed01be42b80ad22ae0c9a032c6fd00f21dbc0eb823d1cf101361e1885702f60d0c1d48dfd01a210040f681212151009621980a90119005e02490830e2a353a007c76f01b100162198acf001e0014026808c800b005c007800501de46fc0468a7d152218142eb8c6c802f003c0028065004a0234037801680cb03bc00291bf011a2a442eb804f81322022007cacf011a1f0c007804f00ca20244f5808b8eda2a92027d09101150096903819b22da123a007c025001e03bc00286fd163a46fc027880913d62e9c03a808b22ae42446c7874b007a150c73c8c1d0bf2395c0cc80e281170094600407580f2261473f404fa37e007c58e86fd053211b45358c1d22ae08642fc91b1212216bc27f814902de0dc4069898500ea2d3a012c0ef000a1f0c012804f101227ac5d38aa500de33e453580952121013e903819b028a123a012c0ef000a1bf458e91bf082e0094027880913d627a45d38b1b0656294c0228a6b22ae37846c7874b0a86353c92c826f001a0eac064919a809f0a642368219069a05d403a91b101a901360378065002f31b453e40058866001407786bd15ca2a940468acf00de01947938e971d3629ac4f58b85174e0614045883304ae04bc00b8aed259a008c6f040178f861cc482284e90b02157484840058866005c0078005011a2b3c53e838b01462d02002c01701de001414c880915ca))) (q (ReplayFast.packedGroup 6 0x6c4005800f05e22a940218d01005a0e94522402f874a2a42016c0471dfa0ef2006c019001a03ea00bc3d90cee0d7c40389eb174e36ec05d81fd13d2303c4f889b51a2624f417b8ab70ac62ca4443888b124a23bc4ac8017147e003453880b50bea21ac7d8822f00460eec016865f16220a740e48280805b158c21d802d16be11a42e486e90b5200c4513402d96220a7408340238ac600cc33080e7098e17ca00bc80713d62e9c6dd81fd0176005444788db1116158c4f48c0f13e226d45e686bd03e6003453885f5054e00040d8800f05e2289c02180c71a022a42006c8251d21002e447888b11b617d47d786b5164606c4178400995ca001407d80a9004616641af801907b2201c05d89eb13e227a45d38d1310f226d458d81fd1b76002451f92ed14a6072c59482c705fa24944a38137077a362c01a8d9d0fd21ba400584208013201c4f58ba71b7607f44f48b1b13e226d45e680bb002a1af40f98a5311160b1c4e6800d144e00b400b8aa515221744004402d872e00b2006c2c716520034007402d8ade07cc35e80b3004a0eac529888f10e20b1c46d88a905fa011c0e681b117e900960bd834d220a172a011c02315c9006e2ae801a804703ec80180050032201c4f589f1174e26d40fe80b7015236ec05d8a3f144e20944de80030f2a415c57680b500f60b3406e401d83fa3f0464b8b28802f0d340bd80168033000c57940178e360ccc2e3400f911e222c46d81b125be21aa006c1cd1b1a0c04042906e801712543e740098c163a6c01140058032000e00184b70866000c00284c3233a1702002c433000a000c19b85c124ce289c42b82bb0006130c8c1832702f605942a492dd0d4e416c91840058866000c19b8a270006130c00292670b8200240058299001a02345728acf154a02fc0f78aed017a1ac446988d1140225b441982e70b0500362e0800b05321f0c552808d00a2475a005c0db094a02340058ace8013000c2e08337000a499c2618009001e0034513400f853220144f589e9181e02345728acf15222adc02289271bc1003639080d6800b0014219400b94d601144f580f4800b00148da8002800b000c93384c3062e02ba001c025003a002c0068003011a10cc53e8ab7154a294c7d48ba91251000e012801d00160cfc0468433154a182c064808d004a0074005833f001a294c1638aa508662adc2dd806b0c16003c1af80ef00061bf436f800500de01d4576802d0ca62ff454891c520a627ac35c80170eba0332016c08d058e10cc2dd806b0c1600b44bd89eb1c1e36cc8e2808f08b62a442a884b1084a32bc4b5896d0d7224e402b402d8c160b1c49e895f0e6a005e3058ba71af24b0c066400d80160074012800d002e120c046843300ce29f200dc60b198d005e007800d0006002c00e80ef004a001400b808d086629f455291890099005e37e80170aa2133426881b3013e0f3c6b98315017203e41268f61018a2d3a00bcbdf160a0d1c6b48d74801f0074005809908650036005801d01de000c0028017001a215c00783cb02e600ec01686fd1166079c04b8e79169e05fc02087d70de5005e07780050006007442b800f02e600b40068075079600ec37e8c252666455c15c802f01e60e440f381990fae4472006c00501de000c006801d0016120c01280950119003e37e8b47230a43fc56a803f08fa14948c0869d0d4a1fbc08f878c801b215c0bd83431bfa003401d840c801b1bf45a3803f0dea2b542a481e708fa1fbc541878d1ec20352005c01d01de000c0128005237e003c005801700ea0d5c00680370202006a01bc49b011a10cc53e8ab71522294c51f8a2715da2024636838b01120b1c5e289eb0c1e388c107805f1db9006e8df86fd0f1a150c03e400da37e007c00640178016003c0778003237e2c7400e8025000a1af420b81010c7a005c24d808d086629f455b8a53144e0cac4048c6d0716158c04482c715da27ac4f4860f13fa35e41b1820f1636303c3ae902f06a100360068171006d003658e86fd168e41a40bb878d169e00bc94f825f0496163c841400b801e03bc00e80030dfa0014005801b001a0f3c01e835d0a420c3c72c8447014900f601d91bf163a1bf420b8bdf03c216e431e816d062a0534811400d801e03bc0018005003a002c00d852f0dfa46fc412849b163a2d1c01f86f525722b542a481e708fa092c72c823f005e168400692590e96466c183837106e602344fe8432803703bc001802500364cbc070401b80ea0382005c6fd237e01242a18e7900162a0c15e8d3702e24432007c00301de2c7400e8025000a215c0078173003600f4025856d078e455c2c3404b81de00140128003003a006c8df8433003a126c40489eb00aa023201ec1730076215c8df8b1d0dfa00b4459807501c2079c999803d1cb21f5c93586f28037006c03280e0806f00e48df86fd003e23d437e8b4f00ee0534985400f800a215c0778003163a007437e8025001e00dc025807922ae00f43c6863d02f20ab406c803f0fce494c792407981de000c00280250dfa003c070404b81de000c00e8005004a2d1c42b8b1d0dfa0aec20b815f0fee18f40bc85490a0e448a01bcb470dfa1bcc01b85250a0d00de0bd88571f9230a403b8549071e469a00ec43301de00140018025006e007402580790cd62c5424987c3101227ac045808c80f3) (q (ReplayFast.packedGroup 5 0x26000800700c600140bd82b3001e07cc00186df15e62a445298ab7058e38542e2801313d627c44f48ba7127a01146898b1b181e07f453590910ac602ec23091d100122ca40138887128e257445f800b162236e477e8d9d011e1f2442d80ed105a3cec2f8400f8e06000c81681e12572096c5828ce71c6247bc20e87b5007e030c0108230800f001c18b84c3000200142848082800f00540038019001e000403180050cee0f6451382f31522294c00d85dd058e2a9440380bb002627ac4f489f3174e011458d88bb03fa29ac59488c907b6005c51f80110039005e0028003001e00640038015144e006c552800100c60bcc548880713d6011453583970a121774381882523ce2bb400b85ff1845007661a80c100ba01fc2c885af055e24b200bc005000214242fc8ff901d20a2c01f401580020014003801700b6124c027400d8eca14e467584e70209001e000800500c605140548019001e2a4452982c7100e02ec00989eb174e24f402281fd14d6009c438895d1186001c552855d0c1617445c38cfd18c204f409a850d050d001e28480070bf20032003c17b237e14242e58397003e17e427c8029046600e41b8800701fe01641b0400f80020014031800f002a0074513801b15490076000800500c6003c00c81c5237e142483a8165100e00fc4f581e9174e01145138a9114d628fc412831515da01fc67e815917890056000800500c6003c00c81c50cee0f6402d880713d627cc5d388bb002a005c2498a910046468400e88c9147e01a41aa80aa804700040318005001e2a9400bc4ed0006138412c8590802b289c007c1c51d560a6a006c397004900060468ae50032000426180050b820cdc006800f00a6289c55b8563002e2b6c00a80c713d22a446078d0100fe4bc200bc6a90ebe13dc500883105b20b94757400f80020cdc2e084c3000a00ac007805513d600565138ab7018e3854548400f800a006400084c30056003455b856314d631dc56d86a90ebe234428e400da122000419b83350b82006426182f7000a29ac63b8a27008a26c44f5880505422adc8a48e15154a00bc56d86a90ebe42cc5008a0312aa234c5738bbb0b3615942b381a7213e2f8a000c00115c9002e2b180330cc2024470785a90b8a3cc2004cb1f030e20c2000c00901f60d7c00a86bd003200141ec880713d627c44f48ba7179a24f44da8b1b181e07f405480bb1b76005c443888b001a256455b856314e217d41538fb112be008c01880011122294a000c001111617d443888a9111e236c5948925145206c4005800f011e00b45fa40318002222c2fa88711152223c46d8b29124a0d7c35e83d903e6) (ReplayFast.packedGroup 4 0x10cc0018001011a29f48a589eb174e2c5c0309056800310cc0468001000e00142618ab7010e1704548902d01e23852002c0090016289c51f807114d60014552801b212100160018af3000e2adc0058a27263227ac5d381fd13e622ec4f48c0f13e2254c43c8009147e01c453585c90002018c002867707b246fc548800d212211846dd911b165223245888169053a30d46fb805f05c63b7420891d08017003c004800700062bcc55b8a3f0ac6201c03889eb01762e145d3893d03fa36ec013887112ba230c0058aa50b76182c7f68fef19fa476c09a82e1027a131c32f82868017000c5798009147e201c4f58ba703fa003c05d8dbb10e2230c44588a71652251c44389e9181e2c6c4f888791a2624f40388a6b000e2adc2b180b30002018c00286df0ade46fc54885c508c2004452982c712be002c5888db91dfa36740e38073011e08040768edd00da1064605882d0be100460bd83970135003e0048a3f00e23782004c0090002018c3818007000600145798a27156e172498c89eb13e227a45c28ba7179a011468989531636303c0fe8a6b205a0bcc5298dcf15220b1c0448db7214a0d2c0e08011001e446c05d84611129004655b85c903de2a94844813b205e2252007caf30cee15bc412905715da33ac77c84e31e26139c3cb92b10931)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2304538 : (runProg 6 (evenMask 217) (s2304538,get4 s2304538 0) p2304538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h58 h59 h63 h64 h90 h108 h122 h125 h127
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u26 := (R (R (R Z4062 u63 63) u90 90) u127 127)
  have good : Claims4 f s2304538 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z973 u52 52),Z3876,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1636,Z2330⟩,⟨⟨Z475,Z3351,Z475,Z475⟩,⟨Z1132,Z4103,Z1132,Z1132⟩,Z1789,Z2450⟩,⟨⟨Z633,Z3563,Z633,Z633⟩,(R Z1346 u59 59),Z1958,Z2676⟩,⟨⟨(R Z789 u72 72),Z3722,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u26 Z1488 26),(R Z2138 u58 58),Z2792⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u125 (R u121 Z3138 121) 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z4028,Z1003,Z1003⟩,(R u65 Z1679 65),Z2351⟩,⟨⟨Z507,Z3403,Z507,Z507⟩,⟨Z1174,Z4120,Z1174,Z1174⟩,(R Z1824 u52 52),(R Z2484 u108 108)⟩,⟨⟨(R u70 Z676 70),Z3602,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1380,(R u71 Z1999 71),Z2692⟩,⟨⟨(R u26 Z847 26),Z3773,(R u26 Z847 26),(R u26 Z847 26)⟩,(R Z1528 u90 90),(R Z2191 u59 59),Z2813⟩⟩,⟨⟨⟨Z368,Z3198,Z368,Z368⟩,⟨(R Z1054 u69 69),Z4063,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1722,Z2371⟩,⟨⟨Z552,Z3445,Z552,Z552⟩,⟨(R Z1213 u72 72),(R (R Z4139 u63 63) u127 127),(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1866,Z2548⟩,⟨⟨(R u71 Z720 71),Z3635,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1406,(R Z2035 u8 8),(R Z2722 u61 61)⟩,⟨⟨Z898,Z3806,Z898,Z898⟩,(R Z1560 u63 63),Z2229,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u26 Z427 26),(R Z3315 u127 127),(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u70 Z1097 70),Z4084,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1751,Z2395⟩,⟨⟨Z583,Z3505,Z583,Z583⟩,⟨(R u26 Z1275 26),Z4155,(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R u6 Z1918 6),Z2613⟩,⟨⟨Z755,Z3677,Z755,Z755⟩,Z1430,(R u57 Z2074 57),Z2765⟩,⟨⟨Z933,Z3839,Z933,Z933⟩,(R Z1612 u64 64),Z2277,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z977 u52 52),Z3881,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1640,Z2334⟩,⟨⟨Z484,Z3373,Z484,Z484⟩,⟨(R u71 Z1146 71),Z4108,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1798 u67 67),(R Z2460 u64 64)⟩,⟨⟨(R u6 Z647 6),Z3569,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1356,(R u7 Z1968 7),Z2680⟩,⟨⟨(R u1 Z798 1),Z3737,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u26 Z1493 26),(R Z2143 u58 58),Z2797⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R u125 Z3155 125) u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4033,Z1022,Z1022⟩,Z1696,Z2357⟩,⟨⟨Z516,Z3417,Z516,Z516⟩,⟨(R Z1184 u8 8),Z4124,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1829,(R u57 Z2490 57)⟩,⟨⟨Z686,Z3611,Z686,Z686⟩,Z1384,(R u71 Z2004 71),Z2696⟩,⟨⟨(R u26 Z856 26),Z3780,(R u26 Z856 26),(R u26 Z856 26)⟩,(R Z1533 u90 90),(R Z2196 u59 59),(R Z2832 u63 63)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3303,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),Z4069,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1730,Z2377⟩,⟨⟨Z556,Z3470,Z556,Z556⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4143,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R Z1876 u5 5),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z727 71),Z3645,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1410,Z2045,(R Z2749 u113 113)⟩,⟨⟨Z905,Z3824,Z905,Z905⟩,Z1565,Z2233,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3320,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u70 Z1103 70),Z4088,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,Z2413⟩,⟨⟨Z596,Z3512,Z596,Z596⟩,⟨(R u26 Z1283 26),Z4159,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R u6 Z1924 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z763 u8 8),Z3696,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1451 u61 61),(R u57 Z2081 57),Z2770⟩,⟨⟨Z942,Z3858,Z942,Z942⟩,Z1618,Z2294,Z2902⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z3099 u108 108) u122 122) u123 123),Z161,Z161⟩,⟨Z986,Z4019,Z986,Z986⟩,(R u1 Z1650 1),Z2339⟩,⟨⟨Z493,Z3380,Z493,Z493⟩,⟨(R u71 Z1153 71),(R (R Z4112 u63 63) u127 127),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1803,Z2465⟩,⟨⟨(R u6 Z653 6),Z3575,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1977 7),Z2684⟩,⟨⟨(R u1 Z806 1),Z3756,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u26 Z1499 26),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2803⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1031,Z4037,Z1031,Z1031⟩,Z1704,Z2361⟩,⟨⟨(R Z526 u67 67),Z3427,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1194,Z4128,Z1194,Z1194⟩,(R Z1846 u108 108),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z697 7),Z3616,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1388 26),Z2016,Z2700⟩,⟨⟨(R Z868 u2 2),Z3786,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1537,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2838⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3307,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1073 6),Z4075,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1741 u66 66),Z2381⟩,⟨⟨Z574,Z3483,Z574,Z574⟩,⟨(R u57 Z1231 57),Z4147,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1901 u69 69),Z2579⟩,⟨⟨Z735,Z3654,Z735,Z735⟩,Z1420,Z2054,Z2756⟩,⟨⟨(R Z919 u3 3),Z3828,(R Z919 u3 3),(R Z919 u3 3)⟩,(R Z1582 u127 127),Z2237,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z451,Z3327,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4092,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1774,(R Z2432 u127 127)⟩,⟨⟨Z607,Z3521,Z607,Z607⟩,⟨(R (R u26 Z1293 26) u58 58),Z4163,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,(R u70 Z1938 70),Z2639⟩,⟨⟨Z772,Z3710,Z772,Z772⟩,(R Z1475 u89 89),Z2119,Z2781⟩,⟨⟨(R Z950 u67 67),Z3862,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1623,(R Z2301 u61 61),Z2907⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3103 u108 108) u123 123),Z187,Z187⟩,⟨Z999,Z4024,Z999,Z999⟩,(R u1 Z1659 1),Z2343⟩,⟨⟨Z501,Z3386,Z501,Z501⟩,⟨Z1163,Z4116,Z1163,Z1163⟩,(R Z1820 u52 52),Z2475⟩,⟨⟨(R u70 Z668 70),Z3589,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u26 Z1376 26),(R u71 Z1991 71),Z2688⟩,⟨⟨(R u65 Z824 65),Z3761,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,Z2170,Z2807⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u125 Z3186 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4044,Z1041,Z1041⟩,(R Z1715 u2 2),Z2366⟩,⟨⟨Z531,Z3436,Z531,Z531⟩,⟨Z1204,Z4132,Z1204,Z1204⟩,(R Z1850 u108 108),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z704 7),Z3620,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1392,Z2023,Z2712⟩,⟨⟨Z884,Z3792,Z884,Z884⟩,Z1546,Z2225,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z3311 u127 127),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4079,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1745 u66 66),Z2386⟩,⟨⟨(R Z578 u108 108),Z3491,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u26 Z1270 26),Z4151,(R u26 Z1270 26),(R u26 Z1270 26)⟩,(R u6 Z1909 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z746,Z3661,Z746,Z746⟩,(R Z1424 u90 90),(R Z2063 u72 72),Z2760⟩,⟨⟨Z926,Z3832,Z926,Z926⟩,Z1587,Z2241,Z2890⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3335,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1126 7),Z4099,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1780,Z2436⟩,⟨⟨Z618,Z3545,Z618,Z618⟩,⟨Z1336,(R (R Z4167 u63 63) u127 127),Z1336,Z1336⟩,(R u70 Z1947 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z781,Z3716,Z781,Z781⟩,Z1484,Z2126,Z2785⟩,⟨⟨Z957,Z3868,Z957,Z957⟩,Z1630,(R u125 Z2316 125),Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3052,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z974 u52 52),Z3877,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1637,Z2331⟩,⟨⟨Z478,Z3352,Z478,Z478⟩,⟨(R u71 Z1139 71),Z4105,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1794 u67 67),(R Z2456 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3564,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1348 u59 59),(R u7 Z1962 7),Z2677⟩,⟨⟨(R Z791 u72 72),Z3724,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1490,(R Z2140 u58 58),Z2793⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u125 (R u121 Z3148 121) 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z4029,Z1004,Z1004⟩,(R (R Z1687 u105 105) u113 113),Z2353⟩,⟨⟨Z510,Z3408,Z510,Z510⟩,⟨Z1176,Z4121,Z1176,Z1176⟩,(R Z1825 u52 52),Z2485⟩,⟨⟨(R u70 Z677 70),Z3606,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1381,(R u71 Z2000 71),Z2693⟩,⟨⟨Z849,Z3775,Z849,Z849⟩,(R Z1529 u90 90),(R Z2193 u59 59),Z2818⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z3210 u122 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z4064,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1724,Z2372⟩,⟨⟨Z553,Z3446,Z553,Z553⟩,⟨(R Z1214 u72 72),Z4140,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1869,Z2551⟩,⟨⟨(R u71 Z721 71),Z3641,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1407,Z2038,(R Z2724 u61 61)⟩,⟨⟨Z899,Z3817,Z899,Z899⟩,Z1561,Z2230,Z2859⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3317,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u70 Z1099 70),Z4085,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,Z2409⟩,⟨⟨Z584,Z3508,Z584,Z584⟩,⟨(R u26 Z1277 26),Z4156,(R u26 Z1277 26),(R u26 Z1277 26)⟩,(R u6 Z1920 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z758,Z3682,Z758,Z758⟩,Z1431,(R u57 Z2076 57),Z2766⟩,⟨⟨Z935,Z3840,Z935,Z935⟩,(R Z1613 u64 64),Z2281,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3076 u52 52) u58 58) u59 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z979,Z4015,Z979,Z979⟩,(R u1 Z1644 1),Z2335⟩,⟨⟨Z486,Z3375,Z486,Z486⟩,⟨(R u71 Z1148 71),Z4109,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3570,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1365,(R u7 Z1971 7),Z2681⟩,⟨⟨(R u1 Z800 1),Z3739,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u26 Z1494 26),Z2161,Z2800⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3158,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4034,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1698,Z2358⟩,⟨⟨Z519,Z3422,Z519,Z519⟩,⟨(R Z1186 u8 8),Z4125,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1835,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z691 7),Z3613,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1385,Z2005,Z2697⟩,⟨⟨Z858,Z3782,Z858,Z858⟩,Z1534,Z2214,Z2833⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3304,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z4071,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1731,Z2378⟩,⟨⟨Z559,Z3471,Z559,Z559⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4144,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1880,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z729 71),Z3651,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1411,Z2048,Z2753⟩,⟨⟨Z907,Z3825,Z907,Z907⟩,Z1566,Z2234,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3321,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨Z1105,(R (R Z4089 u63 63) u127 127),Z1105,Z1105⟩,(R Z1768 u3 3),Z2415⟩,⟨⟨Z599,Z3514,Z599,Z599⟩,⟨(R u26 Z1286 26),Z4160,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R u6 Z1925 6),Z2626⟩,⟨⟨Z768,Z3706,Z768,Z768⟩,(R Z1452 u61 61),(R u57 Z2083 57),Z2771⟩,⟨⟨(R Z945 u67 67),Z3859,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1619,(R Z2297 u61 61),Z2903⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z3100 u122 122) u123 123),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z989,Z4020,Z989,Z989⟩,(R u1 Z1653 1),Z2340⟩,⟨⟨(R Z495 u3 3),Z3382,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1155 71),Z4113,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1804,Z2469⟩,⟨⟨Z656,Z3577,Z656,Z656⟩,(R Z1373 u123 123),(R u7 Z1978 7),Z2685⟩,⟨⟨(R u1 Z811 1),Z3758,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u26 Z1500 26),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2804⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z4038,Z1032,Z1032⟩,Z1705,Z2362⟩,⟨⟨Z527,Z3432,Z527,Z527⟩,⟨Z1196,Z4129,Z1196,Z1196⟩,(R Z1847 u108 108),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z700 7),Z3617,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1389 26),Z2017,Z2703⟩,⟨⟨Z872,Z3787,Z872,Z872⟩,Z1539,(R (R Z2221 u108 108) u123 123),Z2839⟩⟩,⟨⟨⟨Z391,Z3308,Z391,Z391⟩,⟨(R u6 Z1074 6),(R (R Z4076 u63 63) u127 127),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1742 u66 66),Z2382⟩,⟨⟨(R Z575 u108 108),Z3486,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1232 57),Z4148,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1902 u69 69),Z2583⟩,⟨⟨Z739,Z3656,Z739,Z739⟩,Z1421,(R Z2059 u72 72),Z2757⟩,⟨⟨(R Z921 u3 3),Z3829,(R Z921 u3 3),(R Z921 u3 3)⟩,(R Z1583 u127 127),Z2238,Z2887⟩⟩,⟨⟨⟨Z454,Z3328,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4093,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1775,(R Z2433 u127 127)⟩,⟨⟨Z609,Z3524,Z609,Z609⟩,⟨(R (R u26 Z1294 26) u58 58),(R (R Z4164 u63 63) u127 127),(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,(R u70 Z1940 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z775,Z3712,Z775,Z775⟩,Z1481,Z2121,Z2782⟩,⟨⟨Z951,Z3863,Z951,Z951⟩,Z1624,(R Z2302 u61 61),Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3104 u108 108) u122 122),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1000,Z4025,Z1000,Z1000⟩,Z1661,Z2345⟩,⟨⟨Z503,Z3388,Z503,Z503⟩,⟨Z1168,Z4117,Z1168,Z1168⟩,Z1821,Z2476⟩,⟨⟨(R u70 Z670 70),Z3591,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u26 Z1377 26),(R u71 Z1993 71),Z2689⟩,⟨⟨(R u65 Z830 65),Z3762,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1511,Z2172,Z2809⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u125 Z3187 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4045,Z1043,Z1043⟩,(R Z1716 u2 2),Z2367⟩,⟨⟨Z538,Z3437,Z538,Z538⟩,⟨Z1207,Z4134,Z1207,Z1207⟩,(R Z1851 u108 108),Z2511⟩,⟨⟨(R u7 Z706 7),Z3621,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1393,Z2025,Z2713⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3801,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,(R Z1557 u63 63),Z2226,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R Z3312 u127 127),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z4080,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,Z2387⟩,⟨⟨(R Z579 u108 108),Z3495,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u26 Z1271 26),(R (R Z4152 u63 63) u127 127),(R u26 Z1271 26),(R u26 Z1271 26)⟩,(R u6 Z1912 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z749,Z3666,Z749,Z749⟩,(R Z1425 u90 90),(R u57 Z2067 57),Z2761⟩,⟨⟨Z928,Z3833,Z928,Z928⟩,Z1595,Z2242,Z2893⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3337,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,⟨(R u7 Z1127 7),Z4100,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,Z2440⟩,⟨⟨Z619,Z3546,Z619,Z619⟩,Z1339,(R u70 Z1949 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z784,Z3718,Z784,Z784⟩,Z1485,Z2128,Z2786⟩,⟨⟨Z963,Z3873,Z963,Z963⟩,Z1632,(R u125 Z2318 125),(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z975 u52 52),Z3878,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1638,Z2332⟩,⟨⟨Z480,Z3353,Z480,Z480⟩,⟨(R u71 Z1142 71),Z4106,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1795 u67 67),(R Z2458 u64 64)⟩,⟨⟨(R u6 Z642 6),Z3566,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1353,(R u7 Z1965 7),Z2678⟩,⟨⟨Z792,Z3733,Z792,Z792⟩,Z1491,(R Z2141 u58 58),Z2794⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u125 (R u121 Z3149 121) 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1013,Z4030,Z1013,Z1013⟩,Z1693,Z2354⟩,⟨⟨Z512,Z3412,Z512,Z512⟩,⟨Z1178,(R (R Z4122 u63 63) u127 127),Z1178,Z1178⟩,Z1826,(R Z2486 u108 108)⟩,⟨⟨(R u70 Z679 70),Z3608,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1382,(R u71 Z2002 71),Z2694⟩,⟨⟨(R u26 Z850 26),Z3776,(R u26 Z850 26),(R u26 Z850 26)⟩,(R Z1530 u90 90),(R Z2194 u59 59),Z2819⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3301,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z4065,Z1057,Z1057⟩,Z1725,Z2374⟩,⟨⟨Z554,Z3456,Z554,Z554⟩,⟨(R Z1215 u72 72),Z4141,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R Z1874 u5 5),Z2560⟩,⟨⟨(R u71 Z723 71),Z3642,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1408,Z2042,(R Z2725 u61 61)⟩,⟨⟨Z902,Z3818,Z902,Z902⟩,Z1562,Z2231,Z2862⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3318,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1100 70),Z4086,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,Z2410⟩,⟨⟨Z590,Z3509,Z590,Z590⟩,⟨(R u26 Z1280 26),(R (R Z4157 u63 63) u127 127),(R u26 Z1280 26),(R u26 Z1280 26)⟩,(R u6 Z1921 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z760 u8 8),Z3689,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1434,(R u57 Z2078 57),Z2767⟩,⟨⟨Z937,Z3841,Z937,Z937⟩,Z1615,Z2283,Z2900⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z3078 u52 52) u58 58) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z982,Z4017,Z982,Z982⟩,(R u1 Z1647 1),Z2336⟩,⟨⟨Z487,Z3376,Z487,Z487⟩,⟨(R u71 Z1150 71),Z4110,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1800,Z2463⟩,⟨⟨(R u6 Z650 6),Z3572,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1973 7),Z2682⟩,⟨⟨(R u1 Z802 1),Z3746,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1496,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2801⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3178,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4035,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1699,Z2359⟩,⟨⟨(R Z521 u67 67),Z3424,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R Z1187 u8 8),Z4126,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1837,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z694 7),Z3614,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1386 26),Z2011,Z2698⟩,⟨⟨(R u26 Z860 26),Z3783,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1535,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2835⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3305,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),Z4072,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1733,Z2379⟩,⟨⟨Z565,Z3472,Z565,Z565⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4145,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1892,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3652,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1418,Z2049,Z2754⟩,⟨⟨Z913,Z3826,Z913,Z913⟩,Z1571,Z2235,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3323,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1110,Z4090,Z1110,Z1110⟩,(R Z1769 u3 3),Z2419⟩,⟨⟨(R Z601 u5 5),Z3515,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R u26 Z1291 26) u58 58),(R (R Z4161 u63 63) u127 127),(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,Z1926,Z2627⟩,⟨⟨Z769,Z3707,Z769,Z769⟩,(R Z1453 u61 61),Z2086,Z2776⟩,⟨⟨(R Z947 u67 67),Z3860,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1620,(R Z2299 u61 61),Z2904⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z3101 u108 108) u122 122) u123 123),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z995,Z4021,Z995,Z995⟩,(R u1 Z1655 1),Z2341⟩,⟨⟨(R Z496 u3 3),Z3384,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1156 71),Z4114,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1806,Z2470⟩,⟨⟨(R u70 Z661 70),Z3578,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1374 u89 89) u123 123),Z1979,Z2686⟩,⟨⟨Z814,Z3759,Z814,Z814⟩,Z1505,(R (R Z2168 u105 105) u122 122),Z2805⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3183 u58 58) u61 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z4042,Z1034,Z1034⟩,Z1707,Z2363⟩,⟨⟨Z528,Z3433,Z528,Z528⟩,⟨Z1198,Z4130,Z1198,Z1198⟩,Z1848,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z701 7),Z3618,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1390 26),Z2019,Z2706⟩,⟨⟨Z875,Z3789,Z875,Z875⟩,Z1540,(R (R Z2222 u105 105) u123 123),Z2844⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3309,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4077,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1743 u66 66),Z2383⟩,⟨⟨(R Z576 u108 108),Z3488,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1234 57),Z4149,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1903 u69 69),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z743,Z3658,Z743,Z743⟩,(R Z1422 u90 90),(R Z2060 u72 72),Z2758⟩,⟨⟨(R Z924 u3 3),Z3830,(R Z924 u3 3),(R Z924 u3 3)⟩,(R Z1584 u127 127),Z2239,Z2888⟩⟩,⟨⟨⟨Z460,Z3331,Z460,Z460⟩,⟨(R u7 Z1120 7),Z4096,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1777,(R Z2434 u127 127)⟩,⟨⟨Z610,Z3539,Z610,Z610⟩,⟨(R (R u26 Z1295 26) u58 58),Z4165,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R u70 Z1944 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z777,Z3713,Z777,Z777⟩,(R u26 Z1482 26),Z2122,Z2783⟩,⟨⟨Z952,Z3864,Z952,Z952⟩,Z1625,(R u125 Z2305 125),Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u125 (R u121 Z3136 121) 125),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1001,Z4026,Z1001,Z1001⟩,(R u65 Z1670 65),Z2346⟩,⟨⟨Z504,Z3390,Z504,Z504⟩,⟨Z1170,Z4118,Z1170,Z1170⟩,(R Z1822 u52 52),(R Z2482 u108 108)⟩,⟨⟨(R u70 Z673 70),Z3593,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u26 Z1378 26),(R u71 Z1994 71),Z2690⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3763,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,Z2185,Z2810⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u125 Z3193 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4046,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1718 u2 2),Z2368⟩,⟨⟨Z550,Z3439,Z550,Z550⟩,⟨(R Z1210 u72 72),Z4137,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1860,Z2541⟩,⟨⟨(R u71 Z714 71),Z3629,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1394,Z2028,Z2719⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z3803,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,(R Z1558 u63 63),Z2227,(R Z2856 u127 127)⟩⟩,⟨⟨⟨Z421,(R Z3313 u127 127),Z421,Z421⟩,⟨(R u70 Z1093 70),Z4082,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1748,Z2389⟩,⟨⟨Z580,Z3500,Z580,Z580⟩,⟨(R u26 Z1272 26),Z4153,(R u26 Z1272 26),(R u26 Z1272 26)⟩,(R u6 Z1914 6),(R Z2593 u122 122)⟩,⟨⟨Z751,Z3670,Z751,Z751⟩,(R Z1427 u90 90),(R u57 Z2070 57),Z2762⟩,⟨⟨Z929,Z3835,Z929,Z929⟩,(R Z1609 u64 64),Z2243,Z2894⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z3339,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,⟨(R u7 Z1129 7),(R (R Z4101 u63 63) u127 127),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,Z2444⟩,⟨⟨(R Z627 u69 69),Z3547,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1344 u59 59),(R u70 Z1950 70),Z2674⟩,⟨⟨(R Z786 u72 72),Z3719,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u26 Z1486 26),Z2132,Z2790⟩,⟨⟨Z965,Z3874,Z965,Z965⟩,Z1634,(R Z2324 u105 105),(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z976 u52 52),Z3879,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1639,Z2333⟩,⟨⟨Z481,Z3372,Z481,Z481⟩,⟨(R u71 Z1144 71),Z4107,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1796 u67 67),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z644 6),Z3568,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1354,(R u7 Z1967 7),Z2679⟩,⟨⟨(R u1 Z795 1),Z3735,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1492 26),(R Z2142 u58 58),Z2796⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u125 (R u121 Z3150 121) 125),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1019,(R (R Z4031 u63 63) u127 127),Z1019,Z1019⟩,Z1695,Z2356⟩,⟨⟨Z513,Z3415,Z513,Z513⟩,⟨Z1181,Z4123,Z1181,Z1181⟩,Z1828,(R Z2487 u108 108)⟩,⟨⟨Z682,Z3610,Z682,Z682⟩,Z1383,(R u71 Z2003 71),Z2695⟩,⟨⟨(R u26 Z854 26),Z3778,(R u26 Z854 26),(R u26 Z854 26)⟩,(R Z1532 u90 90),(R Z2195 u59 59),(R Z2830 u63 63)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3302,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z4066,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1727,Z2376⟩,⟨⟨Z555,Z3469,Z555,Z555⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4142,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R Z1875 u5 5),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z726 71),Z3644,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1409,Z2043,(R Z2726 u61 61)⟩,⟨⟨Z903,Z3823,Z903,Z903⟩,Z1563,Z2232,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z434,Z3319,Z434,Z434⟩,⟨(R u70 Z1102 70),Z4087,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,Z2412⟩,⟨⟨Z593,Z3510,Z593,Z593⟩,⟨(R u26 Z1281 26),Z4158,(R u26 Z1281 26),(R u26 Z1281 26)⟩,(R u6 Z1923 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z761 u8 8),Z3690,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1450 u61 61),(R u57 Z2080 57),Z2768⟩,⟨⟨Z939,Z3854,Z939,Z939⟩,Z1616,Z2289,Z2901⟩⟩⟩,⟨⟨⟨⟨Z141,Z3096,Z141,Z141⟩,⟨Z985,Z4018,Z985,Z985⟩,(R u1 Z1649 1),Z2337⟩,⟨⟨Z490,Z3378,Z490,Z490⟩,⟨(R u71 Z1152 71),Z4111,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1801,Z2464⟩,⟨⟨(R u6 Z651 6),Z3574,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1976 7),Z2683⟩,⟨⟨(R u1 Z804 1),Z3749,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1497,(R (R Z2165 u105 105) u108 108),Z2802⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1029 u5 5),Z4036,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1701,Z2360⟩,⟨⟨(R Z522 u67 67),Z3425,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1191,Z4127,Z1191,Z1191⟩,Z1841,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z695 7),Z3615,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u26 Z1387 26),Z2013,Z2699⟩,⟨⟨(R u26 Z863 26),Z3784,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1536,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2836⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3306,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z4074,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1736,Z2380⟩,⟨⟨Z567,Z3473,Z567,Z567⟩,⟨(R u57 Z1229 57),(R (R Z4146 u63 63) u127 127),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1900 u69 69),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z732 71),Z3653,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1419,Z2051,Z2755⟩,⟨⟨Z916,Z3827,Z916,Z916⟩,Z1572,Z2236,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z448,Z3325,Z448,Z448⟩,⟨(R u7 Z1113 7),Z4091,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1772 u3 3),Z2421⟩,⟨⟨(R Z602 u5 5),Z3517,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u26 Z1292 26) u58 58),Z4162,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R u70 Z1935 70),Z2630⟩,⟨⟨Z771,Z3708,Z771,Z771⟩,(R Z1454 u61 61),Z2117,Z2780⟩,⟨⟨(R Z949 u67 67),Z3861,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1621,(R Z2300 u61 61),Z2906⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z3102 u108 108) u122 122) u123 123),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z998,Z4022,Z998,Z998⟩,(R u1 Z1656 1),Z2342⟩,⟨⟨(R Z500 u3 3),Z3385,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨Z1158,Z4115,Z1158,Z1158⟩,Z1812,Z2471⟩,⟨⟨(R u70 Z664 70),Z3579,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,(R u71 Z1988 71),Z2687⟩,⟨⟨(R u65 Z821 65),Z3760,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,(R (R Z2169 u108 108) u122 122),Z2806⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3184 u58 58) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1037,Z4043,Z1037,Z1037⟩,Z1710,Z2365⟩,⟨⟨Z529,Z3434,Z529,Z529⟩,⟨Z1200,(R (R Z4131 u63 63) u127 127),Z1200,Z1200⟩,(R Z1849 u108 108),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z703 7),Z3619,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1391 26),Z2022,Z2707⟩,⟨⟨Z878,Z3791,Z878,Z878⟩,Z1545,Z2224,Z2845⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3310,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4078,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1744 u66 66),Z2384⟩,⟨⟨(R Z577 u108 108),Z3489,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1235 57),Z4150,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1905,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z745,Z3660,Z745,Z745⟩,(R Z1423 u90 90),(R Z2061 u72 72),Z2759⟩,⟨⟨Z925,Z3831,Z925,Z925⟩,(R Z1586 u127 127),Z2240,Z2889⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3333,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,⟨(R u7 Z1124 7),Z4097,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1778,Z2435⟩,⟨⟨Z612,Z3540,Z612,Z612⟩,⟨Z1322,(R (R Z4166 u63 63) u127 127),Z1322,Z1322⟩,(R u70 Z1946 70),(R Z2643 u113 113)⟩,⟨⟨Z778,Z3715,Z778,Z778⟩,Z1483,Z2124,Z2784⟩,⟨⟨Z954,Z3866,Z954,Z954⟩,Z1627,(R u125 Z2310 125),Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u125 (R u121 Z3137 121) 125),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z4027,Z1002,Z1002⟩,(R u65 Z1673 65),Z2348⟩,⟨⟨Z506,Z3401,Z506,Z506⟩,⟨Z1172,Z4119,Z1172,Z1172⟩,(R Z1823 u52 52),(R Z2483 u108 108)⟩,⟨⟨(R u70 Z674 70),Z3596,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u26 Z1379 26),(R u71 Z1997 71),Z2691⟩,⟨⟨Z845,Z3764,Z845,Z845⟩,Z1523,Z2188,Z2812⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u125 Z3194 125),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1053 u69 69),(R (R Z4047 u63 63) u127 127),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1721,Z2369⟩,⟨⟨Z551,Z3441,Z551,Z551⟩,⟨(R Z1212 u72 72),Z4138,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1863,Z2547⟩,⟨⟨(R u71 Z717 71),Z3632,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,(R Z2033 u8 8),(R Z2721 u61 61)⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z3805,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,(R Z1559 u63 63),Z2228,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u26 Z424 26),(R Z3314 u127 127),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1095 70),Z4083,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1749,Z2393⟩,⟨⟨Z581,Z3501,Z581,Z581⟩,⟨(R u26 Z1274 26),Z4154,(R u26 Z1274 26),(R u26 Z1274 26)⟩,(R u6 Z1915 6),Z2594⟩,⟨⟨Z752,Z3674,Z752,Z752⟩,Z1428,(R u57 Z2072 57),Z2764⟩,⟨⟨Z931,Z3837,Z931,Z931⟩,(R Z1610 u64 64),Z2276,Z2895⟩⟩,⟨⟨⟨Z474,Z3341,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4102,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,Z2446⟩,⟨⟨(R Z628 u69 69),Z3550,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1345 u59 59),(R u70 Z1951 70),Z2675⟩,⟨⟨(R Z787 u72 72),Z3721,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u26 Z1487 26),Z2135,Z2791⟩,⟨⟨Z972,Z3875,Z972,Z972⟩,Z1635,Z2329,(R u57 Z2928 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2304538 ok2304538)
