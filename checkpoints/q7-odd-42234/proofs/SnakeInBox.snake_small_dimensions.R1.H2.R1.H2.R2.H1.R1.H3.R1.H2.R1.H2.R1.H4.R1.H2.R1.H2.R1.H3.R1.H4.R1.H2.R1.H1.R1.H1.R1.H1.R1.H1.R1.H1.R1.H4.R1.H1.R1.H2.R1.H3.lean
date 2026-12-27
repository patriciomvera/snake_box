import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2476231 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3293453) (lf 548869) (lf 548869)) (node (lf 792726454291169416) (lf 119859653066816) (lf 792726454291169416) (lf 792726454291169416)) (lf 15369543875) (lf 9371954918371161129118)) (node (node (lf 401425) (lf 3391829) (lf 401425) (lf 401425)) (lf 3288703017) (lf 15906513101) (lf 108202919607636519910162470)) (node (node (lf 50029725442067) (lf 3441023) (lf 50029725442067) (lf 50029725442067)) (lf 8120705065) (lf 990910679573217476) (lf 138554371571884)) (node (node (lf 2617548835) (lf 12080783412) (lf 2617548835) (lf 2617548835)) (lf 8523358271) (lf 990912328639266970) (lf 141304224653533))) (node (node (node (lf 565253) (lf 3375389) (lf 565253) (lf 565253)) (node (lf 102266125508770) (lf 126458467762266) (lf 102266125508770) (lf 102266125508770)) (lf 1892551) (lf 141302345474265)) (node (node (lf 10403111059) (lf 3440993) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 14027448519) (lf 1908841)) (node (node (lf 2214830107) (lf 14228168788) (lf 2214830107) (lf 2214830107)) (lf 105015911276715) (lf 1108007568621060246) (lf 140203773452495)) (node (node (lf 55528357404707) (lf 16644186232) (lf 55528357404707) (lf 55528357404707)) (lf 140200551866527) (lf 68725718556701) (lf 1720444884026638398))) (node (node (node (lf 630801) (lf 3244337) (lf 630801) (lf 630801)) (node (lf 15906218155) (lf 138555109113976) (lf 15906218155) (lf 15906218155)) (lf 972891882010476680) (lf 811075)) (node (node (lf 99516339626131) (lf 3539307) (lf 99516339626131) (lf 99516339626131)) (lf 11363464594523139899412) (lf 15101206735) (lf 15638257833)) (node (node (lf 2080595991) (lf 1187975) (lf 2080595991) (lf 2080595991)) (lf 68723570860061) (lf 15101272217) (lf 203416228479026)) (node (node (lf 125906229502117) (lf 139648178307096) (lf 125906229502117) (lf 125906229502117)) (lf 141300197630113) (lf 139103053717709) (lf 141304359002337))) (node (node (node (lf 253969) (lf 3293509) (lf 253969) (lf 253969)) (lf 4228243495) (lf 1679437) (lf 130307766132963)) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (lf 434217) (lf 14698569923) (lf 892973)) (node (node (lf 53330676293663) (lf 15033491552) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021021) (lf 51133398278219) (lf 206716307046488)) (node (node (lf 127005338427555) (lf 123157382692916) (lf 127005338427555) (lf 127005338427555)) (lf 13624713411) (lf 15101321435) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 1044931881915941000) (lf 136352327729216) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 14295867589) (lf 53332690018337)) (node (node (lf 1450129) (lf 3342681) (lf 1450129) (lf 1450129)) (lf 97318524526761) (lf 8707854109071898132676) (lf 128108608643271)) (node (node (lf 10404224882845128286226) (lf 1187845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638710399019) (lf 990909030104334484) (lf 909391)) (node (node (lf 3422871587) (lf 12886089792) (lf 3422871587) (lf 3422871587)) (lf 4228341791) (lf 68725987057755) (lf 140754468831452))) (node (node (node (lf 1613957) (lf 3195173) (lf 1613957) (lf 1613957)) (node (lf 3020251173) (lf 125359358771296) (lf 3020251173) (lf 3020251173)) (lf 14027382981) (lf 9445746397716005191840)) (node (node (lf 7748434236364146507923) (lf 3391845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959840803) (lf 14966972619) (lf 8121032807)) (node (node (lf 6241624093) (lf 15033475168) (lf 6241624093) (lf 6241624093)) (lf 855787295844221082) (lf 1777753) (lf 131407076245678)) (node (node (lf 55528894308389) (lf 17046839422) (lf 55528894308389) (lf 55528894308389)) (lf 1144019871287591070) (lf 139103322218715) (lf 141304358887647))) (node (node (node (lf 630829) (lf 3424567) (lf 630829) (lf 630829)) (lf 12684992677) (lf 1044953874766004360) (lf 15369789603)) (node (node (lf 117110136316053) (lf 3441009) (lf 117110136316053) (lf 117110136316053)) (lf 103366241173668) (lf 6107603027) (lf 16712016041)) (node (node (lf 10805829787) (lf 11275395112) (lf 10805829787) (lf 10805829787)) (lf 68723839311901) (lf 15101272277) (lf 1859795)) (node (node (lf 8412526040113556504708) (lf 116559507521576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9445602264933595480224) (lf 9298154428528259072156) (lf 141304358772929))) (node (node (node (lf 1302673) (lf 3227975) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 7315497035) (lf 130307766132901)) (node (node (lf 119307817394325) (lf 3187075) (lf 119307817394325) (lf 119307817394325)) (lf 532505) (lf 48933972369477) (lf 8389501029)) (node (node (lf 87045020344130017658339344) (lf 15436144742) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472877) (lf 12765570287955625000986) (lf 140754200477928)) (node (node (lf 1035923583015338118) (lf 138550545711156) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15235342531) (lf 15101321423) (lf 3326211)))) (node (node (node (node (lf 1335431) (lf 3424531) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 123159530176596) (lf 3959808043) (lf 3959808043)) (lf 8412670172895966150788) (lf 12986944728738600517712)) (node (node (lf 3422724115) (lf 3490139) (lf 3422724115) (lf 3422724115)) (lf 797232803100295312) (lf 6376005711) (lf 135805324288167)) (node (node (lf 120409073885339) (lf 11275378728) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455804051482) (lf 14967005335) (lf 7449927727)) (node (node (lf 15235063971) (lf 14630920282) (lf 15235063971) (lf 15235063971)) (lf 8523341871) (lf 51133398294557) (lf 139104060407996))) (node (node (node (lf 1122439) (lf 3162411) (lf 1122439) (lf 1122439)) (node (lf 4094042157) (lf 139653010145376) (lf 4094042157) (lf 4094042157)) (lf 14564253833) (lf 1859683)) (node (node (lf 46732801122323) (lf 3408231) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 16040845519) (lf 7047258153)) (node (node (lf 12684861595) (lf 15436128358) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 66526963769369) (lf 1657385143260479568)) (node (node (lf 99517145063587) (lf 105563317338136) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238779502624) (lf 121510733455517) (lf 140204310257855))) (node (node (node (lf 1679505) (lf 3522875) (lf 1679505) (lf 1679505)) (lf 1433647) (lf 6107521091) (lf 1876069)) (node (node (lf 7822230220957683957892) (lf 3391859) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366241058964) (lf 6107586579) (lf 1630363545496207402)) (node (node (lf 10671579287) (lf 12483354682) (lf 10671579287) (lf 10671579287)) (lf 106115557187765) (lf 14564368537) (lf 17114800375)) (node (node (lf 56628003282983) (lf 126455112319016) (lf 56628003282983) (lf 56628003282983)) (lf 4765294659) (lf 69825498701915) (lf 141303956119745))) (node (node (node (lf 1433735) (lf 3244363) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 7315497029) (lf 1062977070778040484)) (node (node (lf 972865490711134356) (lf 3416479) (lf 972865490711134356) (lf 972865490711134356)) (lf 991257) (lf 12544200349672429731860) (lf 8389500973)) (node (node (lf 106113677893785) (lf 16912539772) (lf 106113677893785) (lf 106113677893785)) (lf 7084401006900703232156) (lf 121510733439179) (lf 140754200363224)) (node (node (lf 3288670245) (lf 119859250413626) (lf 3288670245) (lf 3288670245)) (lf 1613893) (lf 140202833862815) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3277077) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 138552693194836) (lf 102815948431523) (lf 102815948431523)) (lf 1630403) (lf 123710025212121)) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 7449731147) (lf 8781695141208057757862)) (node (node (lf 120409073868947) (lf 12483338298) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559979) (lf 16577716375) (lf 7449927759)) (node (node (lf 15235113123) (lf 15302008932) (lf 15235113123) (lf 15235113123)) (lf 140200686117051) (lf 53332555767837) (lf 210015244632126))) (node (node (node (lf 11342651529) (lf 3326251) (lf 11342651529) (lf 11342651529)) (node (lf 90673421238059478307651620) (lf 139653278580836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15637979273) (lf 6778806307)) (node (node (lf 83417800140907063963435012) (lf 3359083) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482805) (lf 6510223437) (lf 15638257893)) (node (node (lf 14832378013) (lf 16912523388) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 16711885013) (lf 1657384043480219696)) (node (node (lf 125906229436579) (lf 125354526933016) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744801) (lf 139103322218709) (lf 1153061708849987774))) (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 120410282221763) (lf 13134568226422340206628)) (node (node (lf 10268893331) (lf 3539315) (lf 10268893331) (lf 10268893331)) (lf 319511) (lf 14295916691) (lf 1941613)) (node (node (lf 14966579351) (lf 14228185172) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 136904298930329) (lf 2089207)) (node (node (lf 6912598055) (lf 102266661453876) (lf 6912598055) (lf 6912598055)) (lf 5570617411) (lf 69825364451407) (lf 1157564758855778496))) (node (node (node (lf 1695919) (lf 3211601) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 14832738507) (lf 1892455)) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (lf 3557105689) (lf 121510330785941) (lf 139104127590573)) (node (node (lf 7084274890716363292816) (lf 10201735192) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1564735) (lf 122610245001371) (lf 208915598639164)) (node (node (lf 128104984289447) (lf 136351925076026) (lf 128104984289447) (lf 128104984289447)) (lf 11953868503918561476612) (lf 140202699612367) (lf 3178765))))) (node (node (node (node (node (lf 548883) (lf 3326221) (lf 548883) (lf 548883)) (node (lf 1044931881915957412) (lf 123158187999296) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 117111747289283) (lf 1843297)) (node (node (lf 663569) (lf 3424597) (lf 663569) (lf 663569)) (lf 4362477613) (lf 14832738501) (lf 13208337187768711561254)) (node (node (lf 50031738724379) (lf 3473791) (lf 50031738724379) (lf 50031738724379)) (lf 8120705049) (lf 8117540287063797563540) (lf 1957999)) (node (node (lf 2885984291) (lf 12482723857) (lf 2885984291) (lf 2885984291)) (lf 69823350956079) (lf 999919527894007962) (lf 141304224653501))) (node (node (node (lf 1122437) (lf 3490077) (lf 1122437) (lf 1122437)) (node (lf 102266259726498) (lf 136354072559706) (lf 102266259726498) (lf 102266259726498)) (lf 127007486173379) (lf 141302345474257)) (node (node (lf 12013723795) (lf 3490145) (lf 12013723795) (lf 12013723795)) (lf 483379) (lf 14966989007) (lf 7047274597)) (node (node (lf 1946378261) (lf 14630469637) (lf 1946378261) (lf 1946378261)) (lf 105015911276699) (lf 1108004269683425430) (lf 140203773452463)) (node (node (lf 55528894275619) (lf 16912449553) (lf 55528894275619) (lf 55528894275619)) (lf 864796144299262110) (lf 105180088500219139439820828) (lf 141304358953199))) (node (node (node (lf 368645) (lf 3309873) (lf 368645) (lf 368645)) (node (lf 11879686309) (lf 139654620758136) (lf 11879686309) (lf 11879686309)) (lf 1044949476048404616) (lf 811043)) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (lf 103915996995733) (lf 15101206733) (lf 16712016101)) (node (node (lf 6375596059) (lf 10200743943) (lf 6375596059) (lf 6375596059)) (lf 35738221977629) (lf 2040025) (lf 2023651)) (node (node (lf 6641602578041397330052) (lf 98967321215016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 869299194305052832) (lf 139103053717661) (lf 141304359002305))) (node (node (node (lf 385041) (lf 3342661) (lf 385041) (lf 385041)) (lf 11879702699) (lf 5436448843) (lf 128108474425541)) (node (node (lf 88520954929301) (lf 3449251) (lf 88520954929301) (lf 88520954929301)) (lf 434201) (lf 14698569875) (lf 8389501029)) (node (node (lf 53328528777241) (lf 15301640199) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138605) (lf 52232909840411) (lf 141303956300009)) (node (node (lf 783718705347707014) (lf 125356405981236) (lf 783718705347707014) (lf 783718705347707014)) (lf 14161584323) (lf 123710025195727) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 138551351017536) (lf 1400875) (lf 1400875)) (lf 15369609413) (lf 53332689952801)) (node (node (lf 1712273) (lf 3359067) (lf 1712273) (lf 1712273)) (lf 106114751783085) (lf 1695823) (lf 135805726957799)) (node (node (lf 10404368998033204142098) (lf 1187973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064487979) (lf 990910679573102740) (lf 909359)) (node (node (lf 11208532131) (lf 14227767313) (lf 11208532131) (lf 11208532131)) (lf 8523341883) (lf 53332555816989) (lf 140754468831420))) (node (node (node (lf 188423) (lf 3227941) (lf 188423) (lf 188423)) (node (lf 4094009387) (lf 126458870415456) (lf 4094009387) (lf 4094009387)) (lf 15637995717) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (lf 3959840787) (lf 16040714443) (lf 7047274537)) (node (node (lf 85837127663781805736280084) (lf 15301640197) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855787295844155546) (lf 66526963769429) (lf 139654017433774)) (node (node (lf 55528894341157) (lf 92369177608216) (lf 55528894341157) (lf 55528894341157)) (lf 1144019321196232862) (lf 123709890977949) (lf 141304358887615))) (node (node (node (lf 9887797121271134814212) (lf 3522871) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 1663051) (lf 15504007363)) (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (lf 103366241173652) (lf 5704933443) (lf 1117020816129425576)) (node (node (lf 10805829783) (lf 12080021511) (lf 10805829783) (lf 10805829783)) (lf 68723570810925) (lf 136904298930389) (lf 1859763)) (node (node (lf 8412526040113757855876) (lf 119858042454056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1153027620231053472) (lf 9298167940976408625308) (lf 141304224751841))) (node (node (node (lf 1433745) (lf 3342663) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 5436448837) (lf 128108474179749)) (node (node (lf 119307280490633) (lf 3219847) (lf 119307280490633) (lf 119307280490633)) (lf 991297) (lf 51132995625029) (lf 7315693645)) (node (node (lf 106113677910169) (lf 16643981319) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472861) (lf 12765561280206010400794) (lf 140754200477912)) (node (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (lf 14161633475) (lf 17114603743) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3522835) (lf 1597575) (lf 1597575)) (node (lf 3959775267) (lf 125358553464916) (lf 3959775267) (lf 3959775267)) (lf 1630279) (lf 12986944728738600517664)) (node (node (lf 1812127763) (lf 3277149) (lf 1812127763) (lf 1812127763)) (lf 864788446912544912) (lf 7449747535) (lf 135805189808295)) (node (node (lf 102815008776339) (lf 12080021509) (lf 102815008776339) (lf 102815008776339)) (lf 11584825526706189451290) (lf 14161600663) (lf 8523735119)) (node (node (lf 11476983971) (lf 15033171985) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 68725718605853) (lf 1153060608667254972))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 7315267629) (lf 126459138850916) (lf 7315267629) (lf 7315267629)) (lf 15637995657) (lf 6913040483)) (node (node (lf 46731190542357) (lf 3424615) (lf 46731190542357) (lf 46731190542357)) (lf 12550824099) (lf 8781650092566125297862) (lf 66527500738601)) (node (node (lf 14832345243) (lf 16643981317) (lf 14832345243) (lf 14832345243)) (lf 35738222026805) (lf 1549291054346960920) (lf 1657385143260479536)) (node (node (lf 125905424130211) (lf 116558433779736) (lf 125905424130211) (lf 125905424130211)) (lf 106115691421857) (lf 139103053766861) (lf 140203773386943))) (node (node (node (lf 1286277) (lf 3277117) (lf 1286277) (lf 1286277)) (lf 3288719403) (lf 12175256455500821782594) (lf 59930162520133)) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (lf 516147) (lf 1745107) (lf 1630363545496010794)) (node (node (lf 12819095707) (lf 12885426183) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 136903762026649) (lf 16712130791)) (node (node (lf 6912548903) (lf 136350717116456) (lf 6912548903) (lf 6912548903)) (lf 5033730115) (lf 53332690034719) (lf 1157564759124410592))) (node (node (node (lf 1695879) (lf 3293515) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 7315628109) (lf 1044961022799544484)) (node (node (lf 972861642219094152) (lf 3441021) (lf 972861642219094152) (lf 972861642219094152)) (lf 4362510377) (lf 12544182333624451366932) (lf 68726792429645)) (node (node (lf 123705863938201) (lf 17046683655) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401632412) (lf 121510733439131) (lf 2072701)) (node (node (lf 97318121824421) (lf 123157785346106) (lf 97318121824421) (lf 97318121824421)) (lf 46734412128323) (lf 14967070927) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3162395) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082649251) (lf 139652204838996) (lf 102816082649251) (lf 102816082649251)) (lf 15503777987) (lf 141302345490653)) (node (node (lf 10403094675) (lf 3342687) (lf 10403094675) (lf 10403094675)) (lf 434227) (lf 6375989319) (lf 9076843046387410583718)) (node (node (lf 837756402579759250) (lf 12885426181) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559963) (lf 16577519767) (lf 7449927727)) (node (node (lf 8338730055520019054755) (lf 15435874321) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200686117039) (lf 68725987057741) (lf 210015244501054))) (node (node (node (lf 6198790635083801870468) (lf 3522861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686315) (lf 136354877866086) (lf 11879686315) (lf 11879686315)) (lf 15638143185) (lf 843875)) (node (node (lf 86321931657363) (lf 3391851) (lf 86321931657363) (lf 86321931657363)) (lf 33538661834789) (lf 12396644407632502292496) (lf 128108608659625)) (node (node (lf 12684861589) (lf 17046683653) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 14564368537) (lf 811091)) (node (node (lf 99517413531813) (lf 126454038577176) (lf 99517413531813) (lf 99517413531813)) (lf 106115557105825) (lf 123709890928797) (lf 1153061708313116862))) (node (node (node (lf 1679517) (lf 3178821) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 120410416439491) (lf 13134550210374361710628)) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (lf 4228276263) (lf 1794259) (lf 893029)) (node (node (lf 14966841503) (lf 14630469639) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 16711884953) (lf 2023655)) (node (node (lf 96218610196643) (lf 105565196386356) (lf 96218610196643) (lf 96218610196643)) (lf 5570650179) (lf 69825364451359) (lf 1157563659344150720))) (node (node (node (lf 927837191354318982) (lf 3244369) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941189365801) (lf 15906480331) (lf 61029942616163)) (node (node (lf 32437673631771) (lf 3359103) (lf 32437673631771) (lf 32437673631771)) (lf 8120606761) (lf 121510599237829) (lf 138554371768524)) (node (node (lf 8264866511433774596240) (lf 11274616849) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4362592315) (lf 999920078253867210) (lf 1711436585126035516)) (node (node (lf 97318121808009) (lf 138550948364346) (lf 97318121808009) (lf 97318121808009)) (lf 11953940561512599404548) (lf 140202699612319) (lf 3195149))))) (node (node (node (node (node (lf 548899) (lf 3162383) (lf 548899) (lf 548899)) (node (lf 1044928033423917192) (lf 125357211287616) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 125907840311491) (lf 53332690051153)) (node (node (lf 1187977) (lf 3473749) (lf 1187977) (lf 1187977)) (lf 4362477609) (lf 15906480325) (lf 13208364209916567142438)) (node (node (lf 50031738740763) (lf 3506559) (lf 50031738740763) (lf 50031738740763)) (lf 8120508441) (lf 990910679573217428) (lf 909415)) (node (node (lf 3422855203) (lf 12483436602) (lf 3422855203) (lf 3422855203)) (lf 69823350956063) (lf 1810525) (lf 141304224522429))) (node (node (node (lf 1220741) (lf 3277089) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (lf 15503777987) (lf 9445746397716005191888)) (node (node (lf 12013756563) (lf 3514795) (lf 12013756563) (lf 12013756563)) (lf 417827) (lf 16040730831) (lf 66527500755045)) (node (node (lf 4093878299) (lf 14630821978) (lf 4093878299) (lf 4093878299)) (lf 105015911211163) (lf 1108007568620961942) (lf 139654017630414)) (node (node (lf 29140078370853) (lf 16912621692) (lf 29140078370853) (lf 29140078370853)) (lf 1144019871287689390) (lf 123709890978005) (lf 141304358953183))) (node (node (node (lf 368669) (lf 3326257) (lf 368669) (lf 368669)) (node (lf 12685025453) (lf 139654889193596) (lf 12685025453) (lf 12685025453)) (lf 1044953874094915720) (lf 15504023779)) (node (node (lf 99516339658901) (lf 3375473) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 1008921229322190992) (lf 136904835899561)) (node (node (lf 6375596055) (lf 10201653272) (lf 6375596055) (lf 6375596055)) (lf 68723839311925) (lf 1777817) (lf 2023635)) (node (node (lf 8412490009117514285188) (lf 102265856147496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1153027620231151792) (lf 8265136760400524181660) (lf 141304358969569))) (node (node (node (lf 647185) (lf 3162439) (lf 647185) (lf 647185)) (lf 11879702695) (lf 5167996997) (lf 128108474425509)) (node (node (lf 119307817394327) (lf 3473785) (lf 119307817394327) (lf 119307817394327)) (lf 991285) (lf 1744981) (lf 7315693645)) (node (node (lf 53330676293661) (lf 15301927012) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 50033349713947) (lf 141303956185305)) (node (node (lf 1035920284480454790) (lf 126455917625396) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 15235326147) (lf 140202833862875) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 139650862661696) (lf 3154485291) (lf 3154485291)) (lf 15369674949) (lf 53332555800657)) (node (node (lf 1204243) (lf 3391835) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 5436465227) (lf 131407277777095)) (node (node (lf 120407194837147) (lf 10201636888) (lf 120407194837147) (lf 120407194837147)) (lf 34638576115755) (lf 14967054535) (lf 8523735143)) (node (node (lf 11476967587) (lf 14228267092) (lf 11476967587) (lf 11476967587)) (lf 69823216705583) (lf 51133398294605) (lf 140754468700348))) (node (node (node (lf 319495) (lf 3309861) (lf 319495) (lf 319495)) (node (lf 7315234859) (lf 136354475212896) (lf 7315234859) (lf 7315234859)) (lf 15638077639) (lf 9445746397715736690848)) (node (node (lf 46730922074131) (lf 3457381) (lf 46730922074131) (lf 46730922074131)) (lf 12550840499) (lf 14966972615) (lf 66527500754985)) (node (node (lf 10805813403) (lf 15301910628) (lf 10805813403) (lf 10805813403)) (lf 846779546229620890) (lf 53332287332377) (lf 7449976937)) (node (node (lf 88253503491431971867082756) (lf 98966247473176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1581121) (lf 121510733455565) (lf 141304358756543))) (node (node (node (lf 1286289) (lf 3359035) (lf 1286289) (lf 1286289)) (lf 15906349229) (lf 6107537483) (lf 15504007331)) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 99517749035156) (lf 5704933395) (lf 7315677259)) (node (node (lf 12819112095) (lf 12080701492) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 123709622493337) (lf 1728691)) (node (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (lf 1153027620096835744) (lf 1826911) (lf 141304224751809))) (node (node (node (lf 1695889) (lf 3162443) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 6241787981) (lf 130307497435301)) (node (node (lf 720660063086346376) (lf 3375485) (lf 720660063086346376) (lf 720660063086346376)) (lf 335897) (lf 46734814781461) (lf 7315693613)) (node (node (lf 123705863954585) (lf 16644104312) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971885) (lf 122610379350227) (lf 136905708339416)) (node (node (lf 26940786663461) (lf 105565599039546) (lf 26940786663461) (lf 26940786663461)) (lf 15235375299) (lf 15101321375) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 3178773) (lf 1335443) (lf 1335443)) (node (lf 10994520702001000833058) (lf 126458065109076) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1468216364241534982) (lf 12986944728738600452128)) (node (node (lf 3422773267) (lf 3342685) (lf 3422773267) (lf 3422773267)) (lf 864788446912512144) (lf 5302214727) (lf 9076870068535266394310)) (node (node (lf 120407194820755) (lf 12080685108) (lf 120407194820755) (lf 120407194820755)) (lf 11584834533905444192282) (lf 16577716423) (lf 8523735087)) (node (node (lf 12013854883) (lf 15033573472) (lf 12013854883) (lf 12013854883)) (lf 106115691405487) (lf 53332555767885) (lf 2089087))) (node (node (node (lf 1368199) (lf 3244331) (lf 1368199) (lf 1368199)) (node (lf 4094009381) (lf 136354743648356) (lf 4094009381) (lf 4094009381)) (lf 15638077637) (lf 827491)) (node (node (lf 46732801155093) (lf 3457383) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 1712209) (lf 8121032745)) (node (node (lf 10805813397) (lf 16644087928) (lf 10805813397) (lf 10805813397)) (lf 35738222026781) (lf 15101272277) (lf 1657385143260282928)) (node (node (lf 99517413499043) (lf 119856968712216) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744829) (lf 139103053766813) (lf 1153061708850118878))) (node (node (node (lf 1417349) (lf 3350935) (lf 1417349) (lf 1417349)) (lf 3288719399) (lf 113813212455107) (lf 55531981545509)) (node (node (lf 2080563219) (lf 3473779) (lf 2080563219) (lf 2080563219)) (lf 417831) (lf 14698586323) (lf 1630362445313294378)) (node (node (lf 14966579355) (lf 12886007872) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 16711950553) (lf 2040055)) (node (node (lf 56628003266595) (lf 138549740404776) (lf 56628003266595) (lf 56628003266595)) (lf 5570601027) (lf 69825498701903) (lf 1157564759124410560))) (node (node (node (lf 1433759) (lf 3342667) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 14027432139) (lf 1062975421309026468)) (node (node (lf 972865490711134344) (lf 3473789) (lf 972865490711134344) (lf 972865490711134344)) (lf 4362510361) (lf 12544200348022960848916) (lf 68726792429613)) (node (node (lf 123708011454621) (lf 17046757502) (lf 123708011454621) (lf 123708011454621)) (lf 9298010295745849426076) (lf 121510733373595) (lf 208915598770268)) (node (node (lf 92919941079177) (lf 125356808634426) (lf 92919941079177) (lf 92919941079177)) (lf 55531042021443) (lf 17114587355) (lf 3547567)))) (node (node (node (node (lf 172037) (lf 3244315) (lf 172037) (lf 172037)) (node (lf 95669055742114) (lf 123159932829786) (lf 95669055742114) (lf 95669055742114)) (lf 1695943) (lf 141302345490641)) (node (node (lf 12013707411) (lf 3375457) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 7449862223) (lf 9076870068535266164902)) (node (node (lf 981871590655615122) (lf 12885991488) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399648923) (lf 1108007568621060294) (lf 69826438291535)) (node (node (lf 1351717) (lf 15436226662) (lf 1351717) (lf 1351717)) (lf 140200686117023) (lf 68725987057693) (lf 1720444884026638398))) (node (node (node (lf 237585) (lf 3178801) (lf 237585) (lf 237585)) (node (lf 11611234469) (lf 138553901154406) (lf 11611234469) (lf 11611234469)) (lf 15638143113) (lf 6913024067)) (node (node (lf 99516071190675) (lf 3441003) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834773) (lf 14027448525) (lf 16712016103)) (node (node (lf 14832345237) (lf 17046741118) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 1843417) (lf 811059)) (node (node (lf 125905692598437) (lf 136349643374616) (lf 125905692598437) (lf 125905692598437)) (lf 141300197728433) (lf 139103322218701) (lf 1148553160883421374))) (node (node (node (lf 1679533) (lf 3195205) (lf 1679533) (lf 1679533)) (lf 4228243499) (lf 113263389532354) (lf 13134568224772871192612)) (node (node (lf 10671546515) (lf 3375481) (lf 10671546515) (lf 10671546515)) (lf 1396149972701069334) (lf 1728707) (lf 1024109)) (node (node (lf 1318945) (lf 14630838362) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 1794139) (lf 2039929)) (node (node (lf 127004935774371) (lf 116560312827956) (lf 127004935774371) (lf 127004935774371)) (lf 6644392003) (lf 12913153249393756454942) (lf 3162371))) (node (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 14027432133) (lf 13208364209916567371846)) (node (node (lf 50029859676187) (lf 3383707) (lf 50029859676187) (lf 50029859676187)) (lf 8120606745) (lf 121510599237781) (lf 138554371768492)) (node (node (lf 8265006124671624773776) (lf 11275477032) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356244511) (lf 999920078253867162) (lf 1711436585126035516)) (node (node (lf 128104984289445) (lf 139650460008506) (lf 128104984289445) (lf 128104984289445)) (lf 13758931139) (lf 17114587343) (lf 3244301))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1044931881915957384) (lf 126456722931776) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 125908377182403) (lf 53332690018385)) (node (node (lf 1319057) (lf 3490133) (lf 1319057) (lf 1319057)) (lf 91880723694654925561987088) (lf 15906611405) (lf 13208364209366475784230)) (node (node (lf 50031738707987) (lf 3539327) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 972894631594852500) (lf 1040495)) (node (node (lf 2886000675) (lf 12885426193) (lf 2886000675) (lf 2886000675)) (lf 4228341807) (lf 53332555817045) (lf 139104127525053))) (node (node (node (lf 1351813) (lf 3178789) (lf 1351813) (lf 1351813)) (node (lf 3288703019) (lf 139652607492186) (lf 3288703019) (lf 3288703019)) (lf 15503843527) (lf 8302034753247350751392)) (node (node (lf 14161240211) (lf 3375461) (lf 14161240211) (lf 14161240211)) (lf 417811) (lf 13893198023) (lf 57731273498665)) (node (node (lf 4093878293) (lf 15033171973) (lf 4093878293) (lf 4093878293)) (lf 855787295844221098) (lf 1108007568218308758) (lf 139654017630382)) (node (node (lf 55528357437477) (lf 17046683665) (lf 55528357437477) (lf 55528357437477)) (lf 1144019871287689374) (lf 123709890977997) (lf 141304358953151))) (node (node (node (lf 630813) (lf 3424565) (lf 630813) (lf 630813)) (lf 15906250925) (lf 1044953874766020744) (lf 15369789635)) (node (node (lf 117108525703317) (lf 3408241) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 1728595) (lf 15638241449)) (node (node (lf 6375858207) (lf 11274616839) (lf 6375858207) (lf 6375858207)) (lf 68723839311917) (lf 16711884953) (lf 2023603)) (node (node (lf 8412526037914533249156) (lf 105564391079976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1153027620231151776) (lf 9298167940976811278492) (lf 141304358969537))) (node (node (node (lf 9961593105864873607174) (lf 3211591) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 6241755211) (lf 130307766132933)) (node (node (lf 119307280507017) (lf 3506553) (lf 119307280507017) (lf 119307280507017)) (lf 532521) (lf 51133264076883) (lf 7315693613)) (node (node (lf 53330676293657) (lf 15435874311) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472885) (lf 12765570287955625001034) (lf 1153058410315186392)) (node (node (lf 1035923583082487942) (lf 136351522422836) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 13624729795) (lf 123710025195679) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 119860995244116) (lf 3959791659) (lf 3959791659)) (lf 125908377247941) (lf 53332287299617)) (node (node (lf 1812111379) (lf 3440987) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 5436465223) (lf 131407277777063)) (node (node (lf 102814874558611) (lf 11274616837) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455804051498) (lf 16577667223) (lf 7449927759)) (node (node (lf 12013838499) (lf 14630469649) (lf 12013838499) (lf 12013838499)) (lf 69823216705567) (lf 68725718605909) (lf 1153060608667254972))) (node (node (node (lf 581639) (lf 3326245) (lf 581639) (lf 581639)) (node (lf 3288703013) (lf 138553498501216) (lf 3288703013) (lf 3288703013)) (lf 15638143175) (lf 9445746396616225063072)) (node (node (lf 46731190509587) (lf 3359079) (lf 46731190509587) (lf 46731190509587)) (lf 12148170915) (lf 16040714439) (lf 8121032805)) (node (node (lf 10537361557) (lf 15435874309) (lf 10537361557) (lf 10537361557)) (lf 855786745484361882) (lf 66526426865689) (lf 7449944145)) (node (node (lf 95119098552483) (lf 102264782405656) (lf 95119098552483) (lf 95119098552483)) (lf 4362575921) (lf 139103053766869) (lf 140204310388927))) (node (node (node (lf 1417361) (lf 3391803) (lf 1417361) (lf 1417361)) (lf 8707709976289488486564) (lf 6107553867) (lf 1035953273856082082)) (node (node (lf 7822122132367603810436) (lf 3359091) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846776247694688404) (lf 6107586627) (lf 1630363545496207434)) (node (node (lf 14966595743) (lf 12482723847) (lf 14966595743) (lf 14966595743)) (lf 95507501207548606221221916) (lf 16711885013) (lf 135255098540210)) (node (node (lf 56627600613411) (lf 125355600674856) (lf 56627600613411) (lf 56627600613411)) (lf 1597507) (lf 53332690034767) (lf 141304224555201))) (node (node (node (lf 1302663) (lf 3195211) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 6241755205) (lf 1062977070778040516)) (node (node (lf 7969714099905612644488) (lf 3391869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 991273) (lf 12544200349672429731908) (lf 8389501005)) (node (node (lf 123708011454623) (lf 16912449543) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971869) (lf 122610379350171) (lf 1153058410315186392)) (node (node (lf 3288670247) (lf 116560715481146) (lf 3288670247) (lf 3288670247)) (lf 8338874188302428700867) (lf 140202833862863) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 3227925) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 136353669906516) (lf 102816082665643) (lf 102816082665643)) (lf 13893165251) (lf 12986944727638820388896)) (node (node (lf 82814444134824463330082835) (lf 3277151) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 864788446778294416) (lf 6375989323) (lf 9076870068535266394278)) (node (node (lf 120409073901723) (lf 12482723845) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559987) (lf 14966907031) (lf 8523735143)) (node (node (lf 15235080355) (lf 15301640209) (lf 15235080355) (lf 15235080355)) (lf 106115691405471) (lf 68725987057749) (lf 210015244632158))) (node (node (node (lf 1630343) (lf 3309867) (lf 1630343) (lf 1630343)) (node (lf 7315365933) (lf 138553766936676) (lf 7315365933) (lf 7315365933)) (lf 15638143173) (lf 6778806339)) (node (node (lf 46732801187861) (lf 3539303) (lf 46732801187861) (lf 46732801187861)) (lf 837768498751226002) (lf 6510223439) (lf 136904835916005)) (node (node (lf 12684894365) (lf 16912449541) (lf 12684894365) (lf 12684894365)) (lf 68723839311931) (lf 1777877) (lf 1657385142991847472)) (node (node (lf 125905692565667) (lf 123155503644696) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744817) (lf 123709890928845) (lf 1153061708850118846))) (node (node (node (lf 1679493) (lf 3522881) (lf 1679493) (lf 1679493)) (lf 4228259887) (lf 120410416455883) (lf 13134568226422340206660)) (node (node (lf 87421443301523) (lf 3506547) (lf 87421443301523) (lf 87421443301523)) (lf 516135) (lf 14295916739) (lf 1630363544824922154)) (node (node (lf 12819095703) (lf 14227767303) (lf 12819095703) (lf 12819095703)) (lf 139101174472891) (lf 15101272217) (lf 17114783975)) (node (node (lf 6912532515) (lf 139649252048936) (lf 6912532515) (lf 6912532515)) (lf 5033746499) (lf 69825498701855) (lf 1157564759124213952))) (node (node (node (lf 1695903) (lf 3178833) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 13758980293) (lf 1062977070777794724)) (node (node (lf 972865490711117960) (lf 3506557) (lf 972865490711117960) (lf 972865490711117960)) (lf 8120705077) (lf 12544200349672429617172) (lf 139104127590605)) (node (node (lf 123708011454617) (lf 10200743953) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808193998979228) (lf 122610245066907) (lf 208915598770236)) (node (node (lf 128104447402149) (lf 126456320278586) (lf 128104447402149) (lf 128104447402149)) (lf 55531042086981) (lf 14967070879) (lf 3383707)))) (node (node (node (node (lf 303109) (lf 3277083) (lf 303109) (lf 303109)) (node (lf 102266259734699) (lf 125358956118106) (lf 102266259734699) (lf 102266259734699)) (lf 15503843527) (lf 141302345490593)) (node (node (lf 14161191059) (lf 3408225) (lf 14161191059) (lf 14161191059)) (lf 3557187619) (lf 14027448523) (lf 9076870067985174806694)) (node (node (lf 1286173) (lf 14227767301) (lf 1286173) (lf 1286173)) (lf 103916399583387) (lf 999917878626533526) (lf 69826438291503)) (node (node (lf 55528088969251) (lf 16643981329) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866543) (lf 68725718556749) (lf 1720444884026638398))) (node (node (node (lf 368657) (lf 3211569) (lf 368657) (lf 368657)) (node (lf 12684992683) (lf 139653412798566) (lf 12684992683) (lf 12684992683)) (lf 1044953874766020804) (lf 6913024035)) (node (node (lf 117108257235091) (lf 3457387) (lf 117108257235091) (lf 117108257235091)) (lf 4094074917) (lf 123709085573325) (lf 136904835915945)) (node (node (lf 14832607389) (lf 1187847) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 16711950553) (lf 679987)) (node (node (lf 125906229469349) (lf 138548666662936) (lf 125906229469349) (lf 125906229469349)) (lf 141300197728417) (lf 139103322218653) (lf 141304359002361))) (node (node (node (lf 918828892453732484) (lf 3227973) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468971) (lf 119860593524939) (lf 13134568226422339960868)) (node (node (lf 711652314142883974) (lf 3408249) (lf 711652314142883974) (lf 711652314142883974)) (lf 532533) (lf 1728659) (lf 893005)) (node (node (lf 53328528793625) (lf 15033171975) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 52233044189259) (lf 8121032793)) (node (node (lf 127005338443943) (lf 119858847760436) (lf 127005338443943) (lf 127005338443943)) (lf 13356277955) (lf 12913288357932668928030) (lf 3187075))) (node (node (node (lf 270353) (lf 3375445) (lf 270353) (lf 270353)) (lf 4362477615) (lf 14832771277) (lf 13208364209916567371814)) (node (node (lf 32437539397651) (lf 3408255) (lf 32437539397651) (lf 32437539397651)) (lf 4362412057) (lf 121510330671253) (lf 130307430383788)) (node (node (lf 1335331) (lf 12080021521) (lf 1335331) (lf 1335331)) (lf 69823350956091) (lf 999920078253801626) (lf 1711436585126035516)) (node (node (lf 128104447385737) (lf 116561118134336) (lf 128104447385737) (lf 128104447385737)) (lf 14295802051) (lf 17114587295) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p2476231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c04280f4983f0cc43bc4c1d87e2306e209844098330a143994c178dfe1e2260ac4e30235304e3838b6196c21962608cb530cb12fe65fc89790ab6303e4d088390a52303635786350ec2237c3f688a90db61962605cb8f0cb1302617889a0980f153c4d04bf985e22fe2602c5a90f19300e22e858295af1d6456b48578c9e1d3a3fac7f510ad300638b867c97ff0bfc4bc477d969e1df25fec2e712f92fee5308be697f3150c4d04bf78112021c03580690ed20f2c3a883aa97eb07b43994a6194c222aa5f9c6a50ec12fc638b867e97df17342bd4bed8b2e1dd25f5c1d30d0520e641c8be98a8a25e241cc83912fa150c18289a08dcb18d437283f70cad2f9e371877697cb0cc41644be38c6a1b6c357865690732f8c41c47e191d61f8241cc99d033a02240428838900f201c03348398d8208223f5c83908a61fac43a4be38c6a1c14351819d0a520224042854313421d8446e87f7115e19fc5f0c1cd04012f7e36b86d108d2114a5eec1cd0cfd2f6e0e9867e97b31c5c5bf47f98ff2012a5ebc2e513412f262e685d117912f5600c845c97a70b944c04bd18dba2f3e53188e0979b0e641e44bcb816a13c25e4c57b13212f1e3cc8379064d2bb62aa89a08fbf2bb432b47dd8fbe1f725e2c55712f12f0e4778bc18dc61dd25dfc8e70fe613c25dec3450ef129d610782130ad2159c081810708a2113453c479d86fe1e7245cc6350dc6195c45388a911561fdc3f687ef1172231c4798aa50e621dd4233848d14e921b6474886c97770f8423b8410977313542be4bb78ef22ed64768bb38fee23ec5384bb18146037a443c36b110d2ebe240847d0cdd2eb60f0869a975710845244ba7974e2ea62de86f70f112e9e58a87890f1616fc4434ba58f6a1ee41ce8a9e9747120c2084b9f86d21bdc37c8b9e974319143394b9f94fe017c5cec36b0f190da63c4878b06d229fa5cdc53914352e6626d85830af6149c05085b5023529fe2da8a7e972f05dc07a4b9586ce0b2a5c9c41f0d292c0e29d8b02972310043394b8f95161d825c6c273040d2e2e0ed820497132cb43b04b878db219ba5c2c03901e92e0e57588de9703092402f4b7f87021e625bec8a70e1a1fdc47d87a096f71dd45bccae111d92dde35086c30d7a2da25bac6c30ed92dce1c0879a96e3156c3b84b6f8ab61daa5b6c55b0ed92dae55c88a696d324bc56a892a96cf1b743bb44938922124a5b2c4210a4d2c3e010801d161d2d8e15683510591226e44d880f80ce1fac4074b6196a61e5a5afc7f711f62d7638387969673136c59c4b5b8a862d663aa876a96af04641974b5586ce1e3238ec71d0f2d2d4e57088a695ab008400f8ad496a310343374b4f94c2220a5a6c70d169718cc33e4b498c661a0a5a3c63b0cfd2d16319870d0d4619fa5a1c5fd16831c843da4b3f88421a5259ec79715c2227259dc27100f5124e2498796967317842904b3791e222a259ac75515652cce567879896631c5c3434b2f88121402596c7ef11c1206e474881a965710842914b298bfa01ea593c54f0ed92c9637486a3156d2c8e38b879696430d741944b1f8aaa1daa58ec40f00bd2c6e19b877896331b0c3b34b178806140258ac6f900bd2bde3ac8af6962710642914b118d7e1da2587c59709ed2c363fb88fb0f2d2c2e2e687969613237c583c8f111dd2c1629c876a958f008400e8ac69607134c2914b018d922ba257fc39914e52bf63f688b095f71b243b64af98d921d9a57bc4d30a6a17ac2904af58bee149a578c4d515e12bce364876895e316942be488786d2017a3f9c7f3110d2bbe3e6876a95db13cc456c8ad119a2212575c8f111012ba63aa8ae78a861db2572c1bf04052b8e46e8ae191fa23ea56fc6e912552b7633e8ab911b92b6e47088e311912b663a582c895af17d42934ad58c66196a426c7f710992b4e3e1878895a310845624acf91c62402566c4210d3521a646d886895971c5c3cc4ac9882619f2563c4c909e52b1626985370a452b0e3e4853d0bd618b2560c36707992afe3e18abd86ce1e2a55dc75b08421af42a1869b0e92148a55cc8fd115d2ade3198658956b1d443e285590ed52a5623c8a949567134c29c85209563094c10a4aaf90da23a442d4a9f895e2a7a556c723095e01ea555c6350db61b42554c1dd0d7e1a6a553c7530e9d2a9631a86e30d9d2a8e4768aa191fa22e254fc27500f52a76326801a953711ec120805e953307340cd4a918c8e2a4254bc70514552a5623d878895271d3418e857c9523192400d4a8f842e0caa546c3a1073e01ea545c8a911e2237a544c8cd11692a1e0eb81d914cf299c0034a85815613c2541c759074217fc3de4a81823215f23f8c7f1115929fe2d9805e94fb0acc15a801a900f201c3fdc04b0fc71f8c3fd4a7b8e0a19fa3eec7dd000d29e6003804b0fba23a43fc4a778d5e196253ac453097621b4474887694e70ab41a8832894e30e2c3cc4a6f8dd229b61a2877694d7108428e4417882e29a622d83ee94cf019c3f088eb100d2996403806694c71dd4530c7ef11e5297e26e84df003529760ee869a94b703242834a5985d6281c52bc6a90ec1295635489e494a329445254a538d522852528ca4d05de0bac0df89c6949f10342804a4d8592292e17282eb13b529265248a350d4628ea524c6af0d5228ca523c025013604bc08d806900bd) (ReplayFast.packedGroup 6 0x250453e83e70b060c7419183c305be26223f7c8a300fa26844d28be90eaa136c2908ca7195a1474034804d00da014466380d90e9e31043f7811a988331043a74cc7930233161718978995b228c653807d13422fa43aa84db0a4201a44a0806d00a2318c5ff80de99570ba44c44ca797d201f44d089a50116021c02680510b0a172c31687c50fa226a44c483810e0e316c3cc4c838322193a620c3e9180530e63748b4d18961dd25e1c53719592a4631d871717b524fe06182ca909721644254909951219f241cc6af107122e60df8200910301a402680ef814a046a03ec07d0a8a308a056c75b002e109406f852680fb228c26d8be900fa32ac4ce407d984202b44d28c411146136c5f4858500fa147407789a917d2022c043804d00a2319c17585cb13121f2431640ef8e1a104c04480851216250417782f105ca25f44bc898101b2106400d81b1040208240e686c70d0a26645e188b080fb308405689a51882228c2ae808b010a01f448580510eb2146c4d4870d1906319c177898d12fa30b4220844707e21b1c4cc8411079e22e2056cc411146136c5f4893f010e021403e89090b0a16a42d78995131a14ac61688df11ca238447888cd11c6220445a8901152226a4653851f0a42104c3ad899d0e1a19f4342873b0c7a1e6461c84f1072617540558a8701de02b44bc4cc38c622a74600899c994f2a444d488a30b5226542d7898d188230b447088e31202329c3ad899d0e1a022404382eb05ca26244c08367078633061bc8798994f2a445f488a309b60224043806b00d2242c4a0851d05d60bbc17882e5131225f44bc898106ce03641e183ab16c60ab40d8874f07d2006a548cc270f862a425ffc0170142300a451cbe90116021c026805111462ffc2e285c90c5a329c657c7cf18f52ffe5ff8cae997f1d84571cae30f2d32f615b874e97ff2ffc4518b58997718cc567c70d0e821e5c56788d2996725f43648446989b1a8c5a68c330f352ffe65985b9132a26443df89a90ba21f344c48c4d114632ec0458087010a110422384ff0d9203dc5ff897c997726642098cb7133a1a8c3868b4d197330cc3cb4cb78ea632d635e876c996731344cc88a317d2022c043804d00a216144d285c70c5a1ba43ba88f311c622cc63389a10f8a1f4465989a91312134c3aa851d0eda104c5a6899d0d7e25f417f82f312f2318c4c04cb393321a8c61f4cb183ba1a5a5e1c8f1178531364518c4d009a01442e48c9d195f319c4d04cad89a632ae3ad8a6a994b1c1c3cc4ca38f8a1f2463d4c9d8d86328a626ccab194a268462687cf184d315605580f69883022c04286a10d5231042234c4d989a26a44518991009a01444ca85c519461a8435c8c55133931366558ca51342228c5f4808b010e01340288c9d0f8617144c48ca30d8e3132655cca51522268262ac70d011602142e887971202238c459840d0882104c62a4ca58d863292654c8cd1195329e3e5862c994b1d54451804d00a21d9c3e585c5194710340458085089132863b08b8309dd327e35c866e993b1f043164c9b8eb2147264cc4d30a39325e32281bf0d7619ca603c37f0f312bb63ac87b49147228c6038aec992b1b6c6174ac18112021c56048398db620e4617c6350cb120264048066983b2f3c3b04bc585e22f12603c8a3009a014460385c90a9a308a603c62115230b9461789809147013402885c50aa2308c60347f7914a228a3f6c7ed11de31423f7c4d517d216140368051191218c44a0890b153a26743f78a9113311fbe38286dd01160214351877511da23cc3fb87ef115e22ac33e854f1839324e1ff850699232a8c3684c8f843a0caa646c41b07dd322e37486569913005c08c8c02990f1d642904c63810e02142a78c62990b1b743994c1d983a195a641c8e10fde23cc63e4c818112021c1e187ad079931fe19e877898fb16146284c7b984e268263cc2eb134131de3f688ef0ee931d63aa8b0498db1ba45e74beb8c662faa625cab911d92fa66258be90b9a16146364c738e6231c647d8c6f91fa2312636c9a918ba26925afc77516be23b2635c2ad065131a6159821c98cf021c04282e505e22604632c9790a76318e06480f698c32de43bc4c5f8eea2de43cb4c5d96ba316e47d87f718b323b4628c6dd0ee92fa65f4806d00d216bc2dc86009897013402885eb0bea171c5f48c511342308c5f485370116021c0428c4a98af1c1462ac63b0cf9314e382867c98a31d6429c87bf0ed5313e06182ce989b0c044be4c4b81ea03dc28b84ff08813126615874e988f06a455b4be980a201345f485eb0bea1712616c52b0ec12fa66168995135226342e68be8988b1b6432b4c41884226725f4cc39133a31044d0852b08422fa4621cb5f11b92fa604580850ec21a841788be9088d310661c8c3f933a022c0428c3d88421af42a1844698731c343cb88fb12021fdc3f788dd116630ec4d0875518722b9a61dc52b14ad30e635086c30d9226644be8c378c662f6a616c6190c3630b45ac89a0986b1b244be4afd83a61d0433f8afd11a12126471884898672404618c8e3116530b65e9861b185a30be044808705d62b044c44c2d80a201342e585e10b910cce1998310919f1fdc46787409857005400b864e98531b2417f897c984f0bac4c44a9d9282242c3258a9c984b0fc42204c219842308e17889789843)) (q (ReplayFast.packedGroup 6 0x34de1ab878a96e31b245b84d358d922db2699c09b025e03420e4c18d039134c65098d2f8f1e3452696c23d043934ae0ca8193064d34a62c487749a4f00e44d94d0b96da342a692c6e9185d346e01c8448951b2de43bb48b5866223c44778776915f08f419345118a22285436088af124225642888a1508421b04693875b131a22d468e8a8d142e286c69285230a4e14a42e68c430ec122d649089590a22285421086c11a4e1d6c4c68d1b051a34945738a170a46149c29485cd0ec223844718901116a2d7450d48b58f5222d2693c75b0e92297452f4d259a360a342888a150eb61b042108d1f142e34444ac898d1242151401c80db088e111403d847d0946104426e851c9a47187c1e14d1b924226344ac8511142a33dc4d98d1b1a3f1d6c3608ae699ef1d6c36084210a8a00e41048207088e062c0ef8a5f0a46147406d84a300f5144667b8510971b075c31f867e951b1d643db87b91a3e17f401c8a8d051a2e3245ac759116934862e68b5c9a3f1d643db87b9096217fc2f58a8d051a0f141e5835502f534763aa8af28a2314444d98b011a370bc450b4b298ba22c8a45aca8316521ef233cc5d1197d14ce3a2851e8a23284c2888545007203d40b588b50cf2286457c8a1712b226342998a1b0eb21ee42fe8a8d05ca0a344ee835107892be63aa8af89a330ab419348b59242151401c80f301ea04d41df8d0f142e05ac6808959131a22d43e982e513ba0ab453980bd064e04745b1818d047a29fc00d805f0f2210641fe8481088122d607a816b01e604d43ac82e513ba29cc05e88b5023a136c2904d0f8eaa2bea288ccf70a2122be3c789dd15d222ba67bc78f13ba342c3c789dd0d8e15144578cef8eaa1db2457c2e5142d22a6200866e8f1f06fc5b145119602285c2888d108dfb0cc41e245118a22284c6878a1b1602285c06d80390cf214cc50c4679807215144ac898d12420d5c1e283c7051a0a3c0b8807b00be107425e844107fa2e8c242878e8a67247c4ab86e90cf22844172817713ba0d441e345119602285c688803914262c0450b8d0f1436247c4ab85110e8e14cc50c87cf14221b6c33cc70d10ca22a43cc87970ec20b5c3038cf68a67286c3868a170c6619e44ac891f12ae1dcc37487d310ca05dc3cc82d70dfa339414683bd115e0c9c0c981e88a23284c6878a1b160214cc2888a1894fb1b6c45445118a8a284c4ac89210a2233bc3a68a7d1a13106428e4cef86ae036401c854501b6284c194888909b60474677817101ed22262a28959131a248444445118a8a25644c689210a22222636d8d088a67286c38680390a8a038450b89591316247c4ab898d12421dcc37487d31a122194454860309b61e643cb87610a66283c1c98391111217644074d0f8eb22c0450b8959131a343c3db87b90bfa2a3413483c506a23452687cb01142e343c688c2f11365343e3e18a190dd200e438288a91a221d8245ac5f51a1e05c408e48a98c66237c47288f1119a22a446588b51a271964399867f033a344a68bc5f50f7934463e18a190dd21f2450886331a2219640ce8b631a2b0b944ee4d1384f22f82688c6e9115222ac47888e3118e23cc398860d0ee9343e4ac898d0bfa01ec14686fc9a1b136c3a74d0b85c626ca432c70d0c6624044818d0511c6233442d88ab1166232c4748657169a1cc443283d1091e1052684c70d0c66036c01c80d91a121e5c2e6851d0826107420c8b4d00f6006c0ed88ae9a131c3431989011206238c46688ab1166232c32b8b4d0e620fc4683c41319f9341638686331202240c47188cd115622cc4658657169a1cc423583d107f1340e0a4812d02f5340601c81770aae03d267fc20b155533f625a8440915f22c445788f111fa22a446286590e66067467dc279040133e63748cf499ef33943988c6f98de22ba67ac73319e71ddc678cb07118d3126205866e8dfb0b944ee835107851bee37d805d0df9029e0538c4899df04f4676ccdf0f2133ae1438067100a20f2674c8e910c9339e32c865f0c6e0fe2672c63317e1338e3588c1899c30a8c1c5831099bf016c02c86fe99bb15ec1268131152a017a559c41f0d350e9e0ab815b15650e961d38075074931ce6398a7099b72ccc4594cd98b86170402f4cd78b7a16fc02f4cd580b601741b84cd3859a0b2409d80ce99a300a433948d191a21d02667c1b30ce12cee01a8b3a999b009401485069997134c664c5390a092a3603d8a8d0bfe1ee21f5c57d0afe0fac22e480591d22012663c3e108b932b62a78a2296d719f45b58656993b0094014850898db1ef43da83990fb53106636876097ab1efc3a887b4969f0a1439c4a638cae291e53188aa921323cc3ba48a38d46195a441c54f19391fbe3ba8b4f09dd028e471888280fb238c455404d80fa26842a1806b0fde01f44d0804d0f7e228c3aa8be909b601b4576851d0ece1a34394404d93522fa4451807d13421fbc26d87550a3a104c29085af010e0214034804f009a242c4a0805115de26241c0876d0d42028c3a786310d123294383899d1212240a051c0a3176203dc06882ad055e291c00d83e70b051fbe3f7807d1342013402885390a7e172a3f7c07d13421d5445184db17d201a4026806d00a2148465689810fde028c620811b056e2f542c14ca78f8e1daa620c8a300fa26845f4875509b6147404480871216) (q (ReplayFast.packedGroup 6 0x11024bac3ff088125c6325869492db1ac435a8a3492d30abc3a781910591259616582d1055e07124b0c2e705d226aa4aaca290a6226e2475c8eb12aa1dd24aec507027a14024acc2b109b21d3a4aac777067a27842c489de92730054158893892a331fc3ba86e913c5253602d811a9293009c01282d0928b00dc01a869e91e3063447849418d46274249cc0c3124b0b341658249038923ae47587749217153c65a48fd8a9e2dd2478c23d038523ae4f9858913e11cf614d873c91d31f3c5d340ad89ba02b2471c6a31699006e490801a91b7247446d48d99272236246bc92911ad235649a88d491a724f446948d1922a2342461c90d1185229649888a4913324b444c489192222242446c9191119222e492888a90ab1d4c55441c992162152018c023006101ee01381c88077008c01d4013802601ea008c01100f5003e007807a8037256400d48db92aa006a46cc9710035235e4b0801a91ab25b400d48d392ea006a468c94d0035230e4a2801a914b25a400d489992ca006a448c949003522364a8801a9117257400d48559282006a038c071003501be037801a806f00dc00d4035806a006a018c031003501ce039801a806700cc00d404b90aa012a003c855000d211642a8844905f215441740679132019a3f3c8990fcd21ce44c88728fff230c3ff47e991861fa23f2c8db0fc920ae46d882a902f236c40b486f91d621ba419c8eb106520a64758828906323a4418481191c6204204bc8e3012d216647888d090a323c4446484f91e2213a41dc8fd111508e642c823890072164401482390b22142405c8a51015208645288908e8323643a0481391ae1d02408c8d30e81203646a8740847320ec11c412b904204aa405c8230255025e40880969007204c04b4067901a019a3ffc80b00cd012e401804a8ffb1ff402547e98ffe012a003c7e9000d1f9e3f380068fcb1f940034bad8d4630e25b5c63316d52a1e0168a86814f02940534ba589c62ffa056c01301592e8e2718c88966700dc5d24b318c762cc2590c2ad16412b463538c46958319345d64aad806e2ab20b4c07f02d10a1e0408286835b007c0d64415805e10521fdc02107f50fe601083f88977020c25d4aa98c9a2aa205cc01d01712ac63618ae8839308f40e443a78eaa0e9a54fc7cd1a6d29f63e68ac094a700a45d1498b80662ec248fc75b15a1131604584c4819b009406640cf804a033a068c02501a10a460448290852b022414a429781120a5a0bcc08702f100ee018803a91f7089c558417b810e05ea477c037153d037e01980de83cf00d40f341e3806a078a149c0890525072e01381ca82fb021c0be41e5806a07920f4c03503d110460148410838b009c0e241c7804e071a0e1c027038523860438d02919b009469948b388ee331a455c02917752196362876c8e7b1cf415281ad0cb1217e09f85cb0a2301741bb42bf8a2223bc50b898d1242233447782be8a23217c3ad851114221f3c50c88ef142e285469788fb14251446288875b10bd1446288839911de180c3e98a17142a294c6978a131a2a25644c68511072a0e5c03d841d0c660e6450d870d11de285c1da83b710be1d1c1bc891f12ae24845b182cb033a06ec3cc890110ca238c36c88ab11c222cc3c8865b0ec207fc09e83f10a52017c25e844091df1d5442f48898e0e330242fc889142e217c4c68921057e233650c8d1506ae1e3c3c5878d16c6337c24381bb00bd0afe50b85110732286c1bc83ad060e0afc69848cb98e21e623b7c5550edd222642f8af290c30bf44d942bf8dd21abc4c5891f0e0e1e6448088ff1206238c47888cd115623bc4658775057e11b4398485f90be144443083b7142e25644c6892105e233dc4d9485f9a3e218215fc6e90eea1ddc09487330462012c3ff87fd1186236c429885f069e0afc673486190c2285c4448d3094bf175c6754889942a14441cc8a1b0e1a218450b83b706f2222459988b38d4a22cc67281cd05e2349c1034889942a14441cc8a1b0e1a218450b86a5111214a421e8a7d0ec122264308a171a2a28544308a170d4a14441dc8399143625644908b63036207fc17889b314be222407a48fb8a220e6450d870d0c66285c3528959131a0e541cb807b09160de44c5891f0ee61ba43e9879911f61cc46828603120223fc42f88e311e2236c45588ef10f6195c3ba846f0975218650a85110732286c1bc83ad03d6262c48f87cd14321c343cc890111fe240c47188f1119a22ac45988ef1196218450986c51a15218638686a319ca18cc3748ab7169a076432b8777046a218245fc8cd117d3596210853d087d358e0fa84429ac314f428e4d5f87221e62685c78f1a1535763a98ae69ab700e407b4b3f8eb62cfa6acc7531621211e47188469aaf1d6c3a745119aae285c28886af1a6122ee47888ba9a17342c4ee4d578a221a845744d55825a0f1a6a9c7510f6d35460aa8328900b20140334d4f848208726a6c7590bd61ee26a5c59d069a1de26a4c3931a8f175c3cd48fb9192231447188fd116623ec3cc82e505ae2774672878f1425200602588991001351639d86569a8704f43134d418b12283a679ccf30e6121861e888608fc31f8400348618e661cc4143846b10860fe444c88609a7f162462847e3850e012c3f1883e9a7b012c1fc87fd1a77236c42f4d3980ea087242ec8eb10b9) (ReplayFast.packedGroup 6 0x20c0408736871b0e3471ac7150f312c5637b8b1497d338d4043808b17d218ba71bc4d30a0938d6043808b0c5932560d48c949c6716a42f086289c6312ec025887c9c5f23fc5ae4e2d8db6195a6f5c2fb1bd538ae5e18a069c432374535cae11b75254629e8a6a828338846bf89eb13c2270c0a085cd0ba2277c26d89509c53389c70287f90b361bbc3ba4e058b3a0d043bc49518eaa150c28e841308422794355870d071638120a0c1411afe38844f589e112a2270a713c33f0de21dda4a8c38b0f36240447f890300fa30c45838ca90e0e38a44a889e51c4e2fd65a286e917ea2ada4a8cdfb13ba165c55889509c531ac4713cab113c5389619f8776828335fc0a089e91c421f346d24e058f3224046188e049b4b36944e14e2385560c42710cd7f1b4d073e31f81cf0cfd387e37087329b331ae46cc4d7f9c0e35fa70ec4d30a6e140270dc633147d386626a85af0a09385e2ad8b749c0f381c70ac38b1c27329419e88ff1c232c1c5b34e0f8d8619c2706c2810de21cca705c33d16cd34be0418d2e9c1303cc07a813502f9381e17081411b3627543e68d9e9c0b074c3424e038d7a2cfa700c867082932d62ad8cb49bff150c5354dfd894213126fdc753121537e620983ee9bef33242c04df5998e16026f9c54f149d2096412857a9be313245674def897218426f5c2f31411162e2c58dea9bdb18d451a46418c8221626f5c1030ad137863228de0904b05542c0416982d21ffc4124de9916616026f3c12f01360332119c7310e6e08cc1434de5825e026c08d8de387c211dc03b845c9bc31ae459f4b2b8eb62caa6efc1cd11ca2a24342425f871e0e3453241418282270c1768d6913ce36fc4d641a59302003c009801111a105066bf825f034a0b840a04d418b2e35020a0c9cd13960e2c0a04ddb881a2e8263fc13901ed05062c485d118fe2de43cd40938282024c08548938b461fa4449425f84be0b844e48d6913a6376c17189aa9bb7154c5ac4dd5802222426c5c01111a9211e5308776903f103433b42c1881a141a12fcd7f034a0e2c6c5859718fe23b457087990f3617346cd825f0a520b8426d87550a3a108438689d084bf165c63f88ed15c21e6c2ea85d70f320cf414e884d061e097c18888f3108e028c2ae8b0f1b9e0b844bd89470ffe299440f810b016e0b0427881831b95373e26680b109e12d6e544880c87e720141f98a64834b06945ad89eb13d2270c6b489e7071637544f18ddb1b4a260448a83690db21c1c3cc8901120601f46548dcf1bbb07c43994ddb8d421a9c3b4875313c937663a9869e9baf1c344f24dd5922a26045cf8da49ba71e343c586f914fd0fce3fc83f30fc1374631c86370fc1373e4c08915173e278c1b486d9185d37363668bcb1b97132c26687e09b93201453288090fca1fe436683f29b8f233c453865896b72d6c6cd4b2b8a8a2caa6e2c7171475370e19880f906210fce26583f309dd37062a28520973b16d45ce4dbf8eaa2dba6dec4cb0c8220426dac013001e00d26cec40d0a11360637584b90e6133763c6878919ba15f2664c4a9116531d626a85af1991069663a81a513d6369c4ee89e113be360458c89e29b030a8c2e88bbb099236020d2c1a5139a36740d28db5139936ee3838a70920f208c4834db58eaa0be43b58547136d06960d289d71b6a0bec5214db593ae1d5417c8b6f1381069663a8db505f60692366c5990b2a1fea276c73b09da196a13dc18b03c506960d28bbb0ba209ec51143398e1a29c213dc7550ba20be45b789b48473104c47141a591fe2144480829d16b6285c499896b133e288c26485870ba220442b485670206041c08283dd11fe21444838a750c86113422786cd0fc21f743fc8a650672069413d823896331d542a18b189b73132c26687dc9b6f150c3b54db5939617444e48587099236d25e5c52d179536d64a3890f12f60a745dd890111fe204442788511b62190c53a85690ace040c0838105089a113c3f287fd10120ce41c6830e98eb36d463a8da69b6b0b846b48c7513a536ce4cd8967100d36c632084cf10b136be6cd8da69b5b2f0c48f8b3f096205643004dab99d2216a6d4c4d1099e04145334da793860bbc4f34da585ce276a6d1c2e1138d36863a987689b3f0b7c4e34acf8c762b3a6cdc2e11b35367617d8a2c9b3735a44e94d998c8a2d426cbc2fb13ad364e6c98bba9b2b0bcc5064d939202364615188109b1f041c53c4d8d8aa61daa6c5c2e1139926464c88013001e00444454d898c7628ca6c3c3fb000e218a6c2c9cb05c2277a6c1c7530ed536064808635102135fe17089d69afb1d443dc4d7b93d20b844ea4d7990762a8453a86d09aef216447f4d75800e21aa6b9c7530d7a1da26b8c9c505f627626b7c63b10b135b63f288709ad735ac18082f7138535ae4e382fb13b535a617782e51385359e2fe85ff002534ce25184ad088d34c667583e90a4534be25c84b7100d349e5848be69a3f032c1b282ca9a170bc417789aa9a0b103c33a4d0384de09cc0cd4cf783c21a7a675c0370066148a673cbbb135d2fc631d8bf0988f2eec6234cc199821b8c51c4ce5947e334638286ce998f055408d4cc197fe28e2644c6351915311e5b989ec987322645ffc6350cad2fae0138cd097770e2c3cd4bb19472275c5f58a3e974f009c01282cc969b0abc3a74aa98812)))) (q (q (ReplayFast.packedGroup 6 0x3ae609e82ca9d671d6c34f4bc7801201c46a78bc69d5f1f043c44ea584c2002a53cc1a7033e29e25c1c5551b0513ce5c184f29d4317ac5e14e8f8dea0d1c3bb4dfd8fa60f1a49ec41d088524d635e844292631f343b4492d8956117248ec285068a33d248ac6c70ced244615384cd10b1214e6b788de80130024429490d8b1e1de2163c4c90b1e13c2004c00905be2472013c39f064d0096058880280471afc3b6400d87ea1f92005c7e11cc9002648880090016003401188d9004a24d43e6802716c623446df82e3118500a635e8ea08047008c4968025156224d2011c025126a3acc49e8029121a156c0118dfd092624c2014c00b00120034013891116c63ae2012c9110052009401382e5122a0d441634e598e0e2aaa5d3c1e30d3d246626a850892232464488800d0016002446a88d91d5e3ab2488c0090016003448c88d91d5e23443e682e305c224345b88910923324645d388529aff167c3ba4023804a008c72c4ba7804a008c17182e5121a24d42ac8e5892333acc49e8919001a002c0048ba711a235fc74789350eaa0b8c48685470eda21947524ec387a6114a75fc6af18593ace759800b001200345d38ebf11a13b063a287b49d7f0b94170893512221d445794eb38016002400687c71d653af62cb8c418d5e3102429cba712290d3e3f48853069d3aee2cb8c5098e31ac46384eb985c623425d3c029174d3a7603a8e9c999b1aac6664eb7919e237217cc2f911a13ace74788d49d630d5c1934eaf805200940138367059d3a3e01482e5174e24526a3c351064d3336382863b15f93276134829096670e3c6a34949899213c2494c7c31665014e38985d50f2d00a6014800d0016002402988d51d660b9446d89151d1e2522014c009001a002c46c80291d5e2232490c5e50f7100a664e89290052248446f8b070eee0cc47584921801600340048eb311b6014c46a8921004a008c1788761121a14a472c4c9d80520034005800900a623544908ccd193a307275acb8911e53a563e7878c92430034005800900a623543a586a10d5e2482014c74b0052009c74a4eb3801a002c004805305d62352758c33d12922452757c05311aa0ab4756c2e511a13336006800b0012014c46a874d00520094294852b0a0e006a64ec74d001a002c00485850b2e327400d4653960e194c3ba4beb89d62162329caeb10b2194c277492197d624b217cc2e511a901560ad81550655014e3a3800d0016002402a88db00a624f402bc7c71b6d014e17c8915055a2464004800b001a252402a88db06ce23641988ccd12421d1c75489290b2e1de4476884d15c2015c02985cb0e9a2eec67085cd0ba203e42be888a9d5314fc7234055875a0b9c48886c900a93a9e6dc882703590be6006800b00120be446c8ea70f9a1f2c754890d0a8e014c01280231d3d3aae31b86390fb93aa6004800b001a0be446c8ea70f9a0bd448e405580aa008c0138205041209941494ea78e8e36da737c7470e9a17ac7374ea38e1a33d217cc5431d4e1d1c006800b00121dac17c890d05be0b8446d89111cd61b1435f8ea312790be617c8ea912221b144964ea9801a002c00482f505f2236c48887c70d7e3a8449e4ea78e8e2b9a498c6bd12613a9635f8ea3925a3a8624988a49d3f03dc079814b02f937f6014802300ae11146fe84489d3b01dc3944e9b8f8e236a74cc3990f8e1ee274bc3f707ea29e274ac6d90dd219d44964e93919e23b2748c4a90b013a3e005800906ce0d5c15b4ccd8e9a14e46664e8d84960b22745c5351c6d30be0d58c2e9d1303241654e8786da0dbc02f4b818f161e24338813f17013a161af836119b2017c24287889d0713242c38bca9d0328341bd89fc9cff0ca411f832e9cfb283417389d69cf7096c0c382149cf331ac196826d1a9d39de0df86709c771ac431a87070cae32566718b37118d31c631a8e3b19291e763ce8c7119c539d60a781789ce711941fc4bad9c76195a42ec9950022003c46b482d86961bd43bb44938dd218cc351870d105a1e5c42e867d16d62eb44588c31004211bc59b8b0711922adc3bb80810e6204a411a804b0926181443e84ba90bb1c3441687990f2e1a8c31986e9005e126c73988c9118e01f46188b07156e195c56a8b450eea0f44700846f030221743f083f9099a0b6c4084e738e1a20b43cb849b005e1e6473981470d4618cc37480810e622014407887710d639d432b87f111ea1dd42368605097539d624d8bf587a21052416c70d0d4618cc374890111fe240c03e8c31160e32a455b865715aa2d145fa87750eee02043998235030211bc12a81290ff6200441f882d050e29b40d64e738e1a1a8c374826104ae2d14738cc6f0e6539be599851c9cdb1d642fe87210f7939ae3e38dbe9cd31f246a64e6782a2037a732c49b1cc7051c5324b1d8a0a141c09f8b1c9cc31b1c01c844494f718ec53d4e5f8cd219ac2444e5d8812387272dc011002600ca72cc17701ed395e1f885009c2b13242b44d9b9c2a366a72ac6af139d394e081880a9ca31b7467a4e4f8dd21cc2726c8ed1076159a725c82311f1366e0a08d9b05c239244ea47f38fe6204a724c53f0f962d621b8c24d06e1391e3e8876a9c8b13542d2850491371ac464a45dd91361772721c5bf0f1939062f685e91b6938fe5f18e3d96a62d7271dc7f1101938e665487308103) (ReplayFast.packedGroup 6 0x2646694c21921626840e4898118a60144789808b010a110428b8c209d93057c3094c538c6226044cc890b13421a943a187490a3a104c0e4898d010e01340458627132a30b44728a8918a52a763e0878c83933c644c08ec907e2242c4d08999011602140e48447082610844ce86a50e0a1b6c5b541c98e92013478c85051d920f943a1842b158a026454e81c90322065c4c0890b0112021410086ca9e33242c4d0855118453c5e3b08a8b0cb53b264c0804d13321d247644f158826314a788c11906592606324890b13421914044808500d607a417782e512fa22e44c04f0f837e1b1c1044f0b8dc6302a784c6af13413c1e3cb8901165a295a633cc6713193c0e2c78c5c981f242c6074e859d0a1d826f9c6e914c51fbe36e87ee9987163c3ba4cb3986219f2485c54312152f263b2820892171d0c783898d121637cc4cc899d0d461d240268f07131a14041f88f030e8630ac36d8705179226a43e387bf131226946448b37118e338c57d897c97931c146f989990db61a8c0268f03011602145e4849316ba269448089030f9a30c465489891986338c2098cb29be71d240268f071be62632783cf0f00a213947848f1313323c0c026808b010a112422086a10d921a24209897d133a3c444d487bf0f8a26944ca85971e0e22c43828f0a9e0f1d2c3188b37160e1964568877f033a3c1a788cbc91e222a244818b5c9e270f942084f118116021422484410d12104c471899c97931d243a1808b010e01b402885cd0c4e265428e8bc907d21172787cf090db626625e4c74917913c3608c85809e1718c4355867c9e131d0c5ba4f0797ca2602782c7ed118d3c0e3a1876a979b02240438bcc9e0334ac0f1469d8e861a725f0cbe116893bfe06485049a330d7468c4efd8db61b3a77dca9113f93be600b80ce9de70b34164813b1de53bde15682c906b70d641ad805e9deb0abc32482cd059219c4339813b090a3bce126805e9c6b1abc3b0425784ae38d2778c74706520cbc09f823f00bd3bbe01d84429ddb2b6c3994ee989a63ba2775c6490ce93ba629c85009dcf121c09f805e9dcb0ab47444ee386be1e2a770c2110dad3b7e1ce87b89dbb1f0c391839b0f6d3b6e3e38d589d531d547544bc7855e0ac45e34ed98042007c32f4ed7883600da76ac0c301960472748c4d51d222ee2769c9790022004c00788c29da305942cc8612813f0b3404f8cd29d9f0a0c4034ec997f21402742c8df166e20e2004c0091d093a1e0048e869c8300247204e5b8012396a58ac00916292e060048b80963b002458e4cdd801233726e9c0091ba50da600483689b6b00246da4071801201c2037c00900dd00ce004803280e700240394035801200d2675c00919d500de0048036928b00244a24d31801234c266cc00919b1335e0048cd699a700246694b9f80122e7a474c00911d1221e004888694ff002453f4a9b80122a6a02fc00900bd3b1e09f813306553afe58388590eea352c1ea859b0b2e34f271cce3911c93ade2a880cc99f73adc3b04bc780121d1c3a6853919d52b3e098811a91171ba455b451f80123b1c3e188d30f9a23543e788d706ce01bc019803700e201cc445888d07562b3c3c88bc70e561c1c5388901165a3afc300851f0e861d24293451f8012235c46a8035006e33ec1658ec90a3e1a643608ecd85de224228fc0090e8a23540198037114a30ec28f84fd00353b260048035006e1a7c3a788a509f230ec00d4cfb801200cc01b874d0e8e149a5e3c0091d8e1f0c3e787cd11aa222c446836700de01c41d58acf0f22235c164874b0e8e00244698035006e01c4018807303921cac383869f14e2229448086a90c7630c4596867f185a074c00d889119b20a3c1004acf9d8e1f0c46987cd11aa0d9c56782c900123b1c3e188d30f9a23541b3807103922b3c12582cb19f622640df8b15052204d41e1488b80123b1c3e188d30f9a23543e788d706ce07241568b6305962f1c48080a3165a222c3c88e79025e2c54764488b801202ac156806f0392161409e8ebf11160474196823d19b2006c29589489d7f00240e48a7f0b5e070400d8ebf11312f1e1568bc70f2200240e4870716ba1e642e8837911160c9c11e8a7e978f0ab43838bc69d8f0024763836700e207245aa878b048e121c148805f0dfe04f4765c1bf05a13b2667d88989d8f0d9c3c6800906ce0f340e48ec700de00d4018878b162a121c37f824b04020b2416888910e8e3b24074876b05de2352764c17b0b72033a763c367079a3b161b381390f193a3609c817a9cc704cc08e4cfd8922398a67dc7070db2194431a86fb19f61c1c3cc838b07020b9444688db11a20ab41ab8bc699f70024357803700622404481807d165a32a432b87610e620fc42948cfc959f0024567879500de00dc038803100e607243a5874d05321d1c156888d071633ec58a811b1d8a2264395847b090218d438389450b021e64452888b12022cb44088bf3099214a4554801a99f70024156888d07161d1c3a587950db200d4038803100e61cac66f8707128a1e6445289030d520bbc65488910e6606fc67d4acf80121e5401a803700e201cc2438e8d0e960a643a38ec50b8616fc2da801b11ae222c26485d1159e2294395869e9d8b002401a80310392017c125824705de08044484e8d80121e1c24381c91d8a3a3402f4ec58f0e)) (q (ReplayFast.packedGroup 6 0x315a669c2750e51331602680110026003c46c4cb5888a111c23e84109957099c1034c8182ae23ba63dc039041131de1398069809a01a2633cd410ee9319636d8e3a985f1e546324169857205a224ec4d3093930a63738c2e8e4f1d0c614469d809a04bc02f46998d3a1a62392c72500f21c9a53cc01f14f1319615c8d9a82d31e54703407f80fe05a2631c92f1b6530d631a8efc980318ec6004c298e9234c25a1c7591685309e0418cfc982f00bc7324c098ea632d25fcc64d19ed2e4e1e98e729677028473344a1888a128422449a1809a004400780131149266625686bd0d29211e0268011001e004c46d4085972601b6026800f002600444a2406b809a2cea034c0111b690136036806b00d202140d28cc5009a266442389a117af1b0c5e9c55b19dd2c361ab878c908f01b40358069010a211a396c70f1c01022646e870d161902165e989a10e5a01344cc8089010a3c3a5e9c04d156226625e6c0150372334a5e4c2b30e9d2b263ac84d30e9d26a600a80cc934b1514224499d8ff633f238ec5d50e39265606482cc931316143ba497d867a1dda4bcc1bf0591220e3ab874e8e5b0bbc4be408b8ea21f1c6c6404d80d601a403688831352022c4bc804d15921f1c4c4872d18c606945e4804d110626a45fc875115f51cb644189a9009a2fe43a8876d0e5a30d24c6c7f111ea2f02396c04d110626a456487bf134a1cb44ca898d0b2e1b6c4ce8c77118d2676026888313522b243e389890ea22fe43b686db19c61af4382899c97930bcc4be4ac9910626a4026875101162dbc4bc404f831a0712026c8831352013c02687c318f507261ae8790810f2b24220404d80da01ac034804d17ae0692026c04f0e5a1f6c4d286e91e1226840458979110626a44ca806b00d201b4026876111be2c1c6208777179a16142c48bc906621d1c4c88c810391013e4d086af1342022c4bc8089010e013c4d286e317a6013461383cd06622ff675a8776809b1cb44ca85290a5601344c680c91c6d2b5e26d8ad6979b022c4bc872d132a1ddc3ba83310b2e3a244c64a7d95d62cdc6324051802a0342027c651009a013c0288c16930b15440648d5a908f0b940d2408b979a2ff44d286e30e5a265453e899d01161fc4472888b134223d444189a900d601a4036884706621dd42c48bc9132230240d28345067a26144c44c098ea2013417481c919022622423cbfd134a1b8c423808a97fb220c4d4804d179a022c3f888e514fa26743968995111630a44d04bcd81161fc44728a7d133a220c4d4872d132a222c4d087c719552f26396899500d601a403685970b122ff44c6488b8a622fca41cc3990f6d022e53e899d0c66319c4d286e90d46195c1f8888b033a1cb4045808510722f344c487db05ce25f45e486c908912f26044808517912f3641c888313521f1c6044985979a261241cca7d133a351441c89a09a8b220c4d487511b6d319e63389a1110626a402687bf18531e343df87510ed2351461489889a8b01ac034806d06ce0b8c0d24c798f862d52633ca7d133a20e635186330116021463386db0cae0fc441c4c678e5a265453e899d0a622fcc4728a890d4618cc78a483990721102632cd4509dd31863e183a28c7318e40c0865894fb220c4d482e905da0bc44c4897d1db62682441c06d00d601a444181a514fa2f5a441ca7d1342021c0428883131a0bc46324c5587e2195a441c883134a1cb44ca8a7d134230fe2958ebc9107220c4c48367009a1e44328804f00a21bfa5fbc01701991e7e619879e94fb30fc3ca806d00d601a444189890926269453e81a50f9a022404383cd06ae26145fb86c91b3530966308798984718cc33f4c218396066a5fec4d513212fa6371863517ce19641988bdd833a0b22441c88317f92f1637687f893030e0431986a703a6336c33f48cb8e0e232c671490b97ba066a441c88305d61d544d0488398f20ba469a89789103153c57d472d98422694396898d178a22044d087c5110626a44cc8493187d2206633872d8e5a2604045808700d601a403684c9009a2644344c5410d111cb64c0855711023c7c4c48c231352260461089a50116021c042806b00d201b45f487d113420134313890b0b9a26442c7872d18aa13c2396c87f15d6028c57088df11e61e5c3b0872d0ee9220661089a5184626a44c0808b010e01ac034806d0a520134313890b0b9a26442c784c9184a21fc0518ae111e61e5c44087030e1a26646f0899c984b022c043808501ee03d40558517184a13d278fc9810aae3c7a790c3490b421de278fcc21134a260461189a9010e022c026862700d201ac036890b1322163c26485cd0116021c04280f701ea02ac28b8b731202110405183f109e93b3e2ab8626994709fc7674c2399462f124c0c97913023022329c65307f526064c08979184626843e88caa9e3b033c1654f1b8aaa1db278cc6dd1239357e38a8d5e9503138c5404e8583720b3a440cc21134a0134035806900da14f448589910dd2330a0e4c1c90afa1d3c1568880995f0cdc3bb449d8e9a137c06782ce8923124424e873098432f143e58cae981f067455b4bc597d226045e289a0930315545f4490b8116021c344c5e10c4d0726607890b133a01444c081c91e26022c04284490d121102607c981181e2662485cc21121626844c089990d4a14a47424c53859a) (q (ReplayFast.packedGroup 6 0x1d3c3138f430d3a03243268191049e09e45259012a02b0bdc505501393ce28ec51a8a4114120d143828cf8a0231d6c291500f89262262806c15702a20cba805ca3d0b1e2882721c52b0bc228c2474c7cf1c8623a27f0c0111fc12d6e31d8b5a9bd313547488de8a0130ff4221847507dd401e02f8fb30a653c960d88f24a00b120c7d950038556233a800c74f055e0ac401b4fff8e960b327fec6450d2a1a7c35d81e281bb137c06e85269ff7134c7fcc53b1dfd3fde29d8f89019214142418cd91d0e3fd60dd82d09f1303247c44d8f8206363a7e5c4211f953fce5e1891f0bfe17f471d4ff181b202a27d0c6451f413fbe32286b91e913fb644d86db19293fae19e897d1c97392c1884fe995a61e341b58b149fcf0ffc2804f3f8a6e3cfa066c50712ba03327f2c6c11f213f8e14682009f231c847c84fe1801e004c4694fdf8962056c13a80109fbb3f4434f4fdb90561ff27eccf29064d3f5e1428cf49fab04dc0bc4fd3827a033a149c207040a090c1494fd18c9a192c0194fcf960e34a27e6c24305213f2e36086989f9315347a685049f8f06e41664fc58e421c8c71d4e5f859a0b2c4928e5f1f653bce0e08ef30ce93f0e20e85249f8328fc4eb89eb192e28e259ecb3d0c293efe15882af11a53ef6132829098d31f341e28487048e017c0998ec70652098c6344533818a0b2a292c5330a493ee63b08c2d0a5228a47dc82ef139d3ee67dc8fbb85d628127dcc039172e05dc06d8d5b018a3ee4146828f1c76017c20e85e90982110424186269f7300e45cb80d902ee356c0628fbb01a61e5410081cd1f720f0c1a88f2b13e93eee0dd81b100be2264261841907fa11027dcc039172e036c0358271083a13041d5844703ee2d8a7dbc58f0ad53ed603c805f052a1bec1274fb386ca0d8c02f4fb18eaa14e464c4a9d8b722a727d7c7c11a993eb617882eb136139d63178e750c493eae3c587890b823a1a7d4c3670e8e0b243c58b550496121c37f41b3836619ca65cc71719722fc27d3c1b105910c2e48088ff1176204418586d08f670ecc3d9862a9f470a8c4674d058e461eda27cc4f906da0dbc68244f98e9a0b3c7d184f9162a1e427d2c32d02a604727d1c74d01960b3a1aac35506a6017a7d0c6b901093e7e3c88f9d86c23e6e1af805e9f331e343c4836116293e5e22688069a0b1d2402f8b151a0926164f28a1513a226144dd4f9584320c9a359c2cd1ad11ab635989cf0d5a28ca359c6a50d662742773ca2d0b0e288a026c04d1dcd3bc60268ef09de701347794ef7809a3bda777c04d1ddd3bd60268ef4925301344944009809a0022743c04d1d0d39060268e40962b013458a4e6f809a39ba5c0c04d17012c760268b1c99bb013466e4dd3809a374a1b4c04d06d100460268010801f01340074013809a004a66cc04d19b1335e0268cd6973f01345cf48e9809a23a2443c04d110d29fe0268a7e955b01345564a9b809a2a6a01dc04d007523be02688ee80bf013402f4f93846e0d3a731c32d064e054c7314a87899613345434d378f8634da7c8c41f0d313e3e0268069001e004c00880370d313e3631986a50cad3e2e02685b10b5a017a7c4c4d30a76141a7c3c74d09ae13647c2c2cd036200ca7c1c0c9026e04e4744874d0a093e063fe80fb10113dfe326864b11a93df6323864911a93dee0268e870f163de612582ce9b1701340098d8a9acf01346b385ff0bfa003a6b3c04d0bfe17f40088d6711a93dde0268cd90e013dd602681bf1cee19cc2428ef29ee71d0c3a28f489ee3137c06f435b809a0d6a7b7c249027e0dca7b6c24d04960b424b2c0c512c93dae2cb8bc09ed3013435e8443087e156c01d4f678a3a149c2a280de9ecb0134270805f14fe11642bd4dd5809a004c6ea4f638a5229627b0c2eb140d3d7e67887309ebb12ac7adc4db0b062b5c2bd8f59826639927abcf550a42134c26f80ce9eab026406f4f53873e0c9c13787bc9aa3056c6a84f518e8e1d2c34d89711e9f09cc0f14f4d809a16dc2dd805e9e9730cc611479f8e1a1e7c5a2488d809a0044007801311193d26026840d149e19bc339895d090e092c02f40238ea6008a653c751194d200e33786770892192401c81c281ff1fec3f080af01fe200a566c6c115993d1e0d98d029e8b1c8c3de4e6582a239927a1c13502f13d060ad81530af93cfe20e851c9e7b278c24989e89e770bc44d64f3983a6075c0d64f3782ee18b279aca4b13cd3cce01c84409e630e741cd81a49e5f03740374f2d91fe29c2795c38b05460b72794c20b0da13c9e6038b79195d3c960ee82049e4714fc28e480b87161e8642c88ff0f41182e2cb8bc111ea22fc5558aa511da20ec65488f300fa23dc37186351be61b9432c87310e660fd40c18229096e094c6978a65106621bc6e587e111f6114c08380af0b160d04305880a9e3f1c1c4f54f158e2e2602787c2a31df93c2615189d89dfb3a4c3ba4edb85c2271275ec15707453ad62c1857b0266046a739c0590b95399e37489f49ccb028408d4c81809a1ee464087b49cb70ba44d64e3b809a003c72d4e3785be281a6dac6331b69228e31988a29c0f1c144f24db58d4619f26a0cd411422163c50e4db381b2034407b4d9b88f211726a2c21b064d34c667e85830af604cc23f85ca99fb127c23a84c499ef22ac2c1857b0266120c2e54b5b96b6) (ReplayFast.packedGroup 6 0x10dc61086bd213530862e68c20a0d31d8c3a74fdd821a3f744559061075622ac856908d20d142b62fc90ab8af642a627084e300e54236009800f129a10427eecfdd211a0da41da8790a11b22ac08690a10af63f7484683a4a14f04c473250a594722f8c521508d8f5a1e227eec8ab021a42842c0857b0b9a0de41f886a10bea3f74816c6bd21193f7621b85cd214209c413a842b06f20fc43508c2198423ed2748c09b1d2130862e690190dba17847ee8d89208a40b43cd890100fa2cb432b8c20a05b173451c8e43205a38d27eed0110eb602847ee50a385363faa850c4e109c601c284dc5cd211b1b248474e2d9c5a28da83dca19185a28ba809c2e513c533066608a44984330b451443739f72284a0fcc05b00ba0dca086c1f920fe0044610810d0c9219ac83d410d984207e4086907f00220e7c6f4831b0f221354459857b0b9a0444159839504ce09b41bc83f120262a9c84d8d890d42428451b908d1489428636e909d0f36240447f807d160e195c3bb909f940a0d144f1509d947227ac5068cc114c229ba84dc40900be06d412750998ec625a2809cc21021a37a418d879109aa07e4459857b0b9a044483f8011073e099c136837907e21a84809908f0812017c0d7824ea02730840fc810d20fe00441cf8de906361e441ca84d5116615ec2e68111056609b41bc83f10d42193483d819d08121b0402f90810d22404c6b48a3514861e6c5a98d24984307e483f8c21002141fe0ad815320fd425e1428a04a12b1b7436d8a36a127290c82cc2e513d5308603a810d09aa005482c8de8821b07e40868c210c9219ac83d8011022e056c83fc8b30afd41ee15982711fbf086c0cd4f17873e0e840084c21821a0acc0fc801906f20fc435084111156017421c842b20ea056c7ef801100d6086c1cf907b1e2e1b2484881c920fe3082848c5cd211f36248359073211b1e6c845c90100fa38b278bc15b0022099c1cf839500d6420c78b50899f5a421e504908585d226f2841c4db0bc216043ec831b0f25420683e8a42a0ff1d243c8831b0b013c5e6c485cd06f21a8482286cb1f6a41f43cd8901165a30b410085e1033a3c5c514507d85d6283283dc75b17f141e651a89d318ca282283bca39148618d478b507589b615ea839c9cf146641c65658c33152141be6328a06a0d7275c5228a3f1982074c4538ab914f537d64eb83011419043600c8015021a1d2433184111156016c6fa857a821b07e4835866b0d8e1b0c459810ca0bf05046b489f8821b417c086815b002201ac136819b055e36ba836c9d305c2279a086c57f021a0044035826d03361d342bd506b80321044455906100b6005408d906989b61602833c9d7148a28e451f89fd141a0a14382833719f13c5e2e6865b1e2e229c570879b20cb390c50d5045a08a290a831c9d7141a0c04521505fa0be41860ad81530afd417e00a801100d6046c13685810e9a066a82ec07720b701e41d544a9895205044fe89f5092627da748c12f023512a60a089fa83f312a426a81f900ee00547489059823604bc82bc4370a0941565f18a36a06f1d5c34f81950e9d12a60fc807900ee40dc25384a9086e413c1d54e51850a1c1472844f389e61d82829c2ef1391414652082ef13a9413e26d8c9aa06f07e403b8079206e0eaa826c8870f21412621b842b0a3940de826866b0c9207e403c8077002a17e4824857b02361d3402c86b90d8e087c81b504d83f201e403b8019002a1044455805b023641241d5504b8cae1dd480dd01b142541262fc857ea08f2b2c51e5045946a28ec5208acb16a63222821c7990e2e28ca820c1b51ded40fe3b08a3aa07b1b1481b41f98be607e280ec1d3197107e680e81f909aa15ec2538fb0a077275c17089ea954f193455341f9a03a1b0c0fc5039940e40d64e882ff137507e680e81f900321044455847d08561af42f990349b2b275c6ca89ea9b1318d46c4503783ce066a819ca45197228f280ec5f32066407281ac725096540ce3358649056601e426d874f0afa1d6c192902583361b1c0f3501d83f240947488325063640742bc84570222017c03c807717861b2c1d481af20630a3c127501da04a135480e502f8926281a816c8df11ba2cdc815cae116ba3302814c90319521c1c39946918c9a06d434850278f362d4c32b50259156136c80e50238f221e241ab87d8a04328a42498a2aa03f303451b501d8be615ea80dc59714511a460cd86910e9d40665229013948238fc51b4fb59426286c71f8a1683f317e480c81f90d8617e480c81f90ea20e6415990131d221354192831b022215ec3a7845703221b247da5013803217e480c81f90ea222ac80984370f561daa80cc31908ae3e7a18cc57f06361e420fcc1f90cd619242fc82b300f20c645a086c703ce066c192857f0afa12ac76043198cd619242fc8399056601e43ed87a70e9e131c21b84350d721b1c205862703ce066c18c821900be04d41678da71ad628ec4e98f43853633320fcc5f903f20c6c2bf8e91115507e62fc8f4316821b2c21a81f9086e189480c41f98bf20acc74884d508120c94088857b00be12ac0d787b5049e1d0c0fc819aa033136c67b501785c626f25a0c75716813d0e2fc80190d421eac7a190138af61354208847d085612ca7a1c7a707321f6c2fc82b300ee115c24f88ab1d2213542a48e45064a))))) (q (q (q (ReplayFast.packedGroup 6 0x291447f8aca9beb1a8487c84e10b060c8c18d832500321b046fa8395002612cc345874e9beb2df41bc87d521020ea4316826702f2093c0ce8df5038d2df651a863516f937d684a87071be944163ad851c9beb37d43cc890100fa2124596865f06e543e6270858306460e7c00984b30f5e1d3a867c8c70e65405680a9047873e17e4009501582b617cc86780129e6b43e420680a521f21ec4241910909fe10dc1d283f10d4210ac3608f350b5e16141bc9105212a362484990c7208623fc8234f358b5e3e2c2c28379220e3cd2645ca391916291279ad095208a3cd48219014a21343e420683a5221243e41cb83950d96442e5e1891f0be638ea884c0a509060e9487c84ff1f161ec47ee9107855a0d6c861823d036a0cb408b811900e20ea2882cf8b06a60ab48618e89047a0cb42b78b3b0a4941de0ad9076a2070acc0e351018bea413c4778aeca1ff10ac82750fd855a0b2a827c5f5209d430e15690c2a1f302941d286a114a619ac35c86c70f6243e487dc3791ad241c652189d320e228ea87cc4831ded43de8288d690643274c51d8a0913ce1b74382891c862f0c8418b824e8f6317d43d850cd85920b4415880ce8f6310dc86643a58f6210041d24b9f8f9a2e7a82dc5ab00bd383e0ad875b0be601ac00982750d3d0e963d8840d20b6056c05287b10cd6198c24184371c1e1b1c2fa90f714fe0e941d58b9f110e0edc136824ea1ef43cc6d750f58be60042879c56d0bc2172c87690f18e8e0abc1588ceaa1df3ecc16450ed827a04fc167505b8f62103482d50e99f663b2a82dc0a5086e10ac82790e90b6a416a875cd6b13a6282417989e6a1d343a42d5905b89b6416a874c4830b9604cc26d852502ae160c1d580791165439e3e18b9e9e6f1f2479b50e593f2274c51d90e38546333280bd01713cd437e8418582a1bb0ac416650d1867a0cdc4ed4bc793ea2c6c50247b1a1ba029486887b10b5e13fc2d284830b0a0de41f886a1074a0ffc36486bd21be2f1c870cfb30595437686e85cd21a202943d885af0b0a0de41f886a1212a40643ba88f311da01f4570879b1981437e0a089f513f61b8c82150dd814a1ec421584d50b6213ec868905ba1b61494459815720b5436e2928e650b0543462fa90d0a1b3282c17389d4a1af42543ba88f300fa195c86aca0521a70b9c4e750d18f62029427d90cd8856413a863d095218d41de03b81531166160a789c1bb04012df651a8df314811ec6052848307e222ac2158a531e26005c2708437218a2df42c1815b0f6241dc3aa85230e9e262c1d290c98f9a36fa83bc7b102b60eac53f86a104ea09c475986cb0b9a09d41388eb31b12099c1368379074a221c127819d037641dc3cd890100fa196c8098a348f63138400c80170f5a1ec43c58e8719792df605284831e26294c21588ab07e24324866815b16fa432e2f9801296fb17342c283790d42433c36486bd20d636248658e2d16fa28f2837c9d120de28ca867c5cd203209c413a858506f21a8475986dd2085433605288ab14a6005c86284e10b05432e84a8379208736243ba88f311da01f45708cc10cae410a864c017218a13842fa8582a18f2cdc58387751c59431609981530235430e1ad82cea05b1354816857ca17f28d45218a41092628ea830c2f11371415e3c8835f06c20c66205805e814b0c6420683190d860292086cc331595029608683190cd60294830905706f21a8485f84db218217342f085f31fc2004c007879b11aa006c46b8901165a30b2860ca81210615ea85fc399217d418603c826d04ce42844598f0d0b0201c418d8111080a4182786c4e31e1942fe2fa839f20ae2a0484190ad108e0bac6c550bd93f2290470589e6989f0ac462740a586321b0c05250b3947a2a444ea50278a4e14742a38b3a814b42cc82b83ab00f222cc08690a1063219ac05287470af6160474882cd217902968598319021a029481390bd8bc21b1c82f5027821a0c6481390b320ae0eac03c88b3214219ac2058fb321770b447488580814b415c1d590a10cc6029277dc9f71df6271285cc72b00d942de4fc89e7053a1b747f550b38632043433184db0eb242ca85aca2b21362732859c5f50149409e81383a4a0c3093c02f50278bea409a199c29d066535de31d8d771595409e086902709c2138c850806f0745409e2be857b02a622cc610c079074502963a7857d0af602948414319821a0de41f886a10632135482b8c211bd2046418d8791210615ec83083950732409a857c1bb0591409e2e685f3204d418618c8c21021a37a408c908320ae42bc83083a8a15f13542fa857aa04f3f840099026a10722cc1f08072a0ff27a417189bea04f331444c86350dc6409a830c3ff00e1415e03b907ea05b3a4482b4fdda11a3cd2610c3191bd2054c74884d520ad0c6645590611fba308481683190f121eb484187cd0751420e7ee88ab205a420c1ab8790a1070c643c487ad210540b66108fdd021a0de485790b3205a42d25d3c6bf0ea62e9a816c5cd07e21a8481650b591562a042bd84e1005323644698029113142ce85788ab20c20fc483a85cd0be63f84009800f1b1638fc44c50b186023752545ca8b191142be4559061085642b471d8ad6a137074c53d4c219fba22ac086837904ea09c41cf90a10b0215ec18d87911841423652582df1411308621583f10d42) (ReplayFast.packedGroup 6 0x1ec435090671e320ce25d9c23f21e61af436487b10d42397c1f89021212a362419c870722061dd489a901b0cae2ecc4535125871641ca881c8f311da30c489d50219472291451f8a1b146218cc2cb8df29cbf08fc87986bd0d9210dc208805b115610d452987b1014a408436484370fa2391c88187450e8e445c2c08e5f002a331a810ca531156104402e805b03f20a5c8a581c5031a062c00a912520421c942f182771c3545466258c50a29f30bc4e182ed1359453638686849e3339f478c8c2f1b49379626a91171bca37a278cc9c513ee27f44ec89ed0e1a3c628a5cbf905913b6e76d89d8862f135418b514993a20b9c5034191832224928a3c70519c5448e1bd8a06a1e71b0c11f506d942a30ce8918a3c97f31d342c0882501dd24863a887c5124108fe350823f0cd62fe421b906d0d721b1c3d88c33227a290a619c5a921e630ca8a2c2ef138943ce53f836d09b643c4164506d847e1ae4836468d8eae413c3468d16a0db1ec45fc84370906161411f90f31476290c3868a4113f219ac363906d226628247d982c922871d34878513396362de460350f38f622fe411f8437090619ac20686c709b644cc6b490f31f6641248a0c747059144ce21a842b086e120c3ea8d6b21e644cc292813d0132172c06780e30c5944ce26d8437090643cc82491318e8e0b32893d0d1224e27626b8c2b111a930ce0a08d7097f308fc5fc8c330f2143ae26d85e10af530ce363840b1d0e221c8754339a16630cc19c505f952230cc5384e43948a286c5188e430b2e1d8446f8aeb160e13dc82f8778a22b153477f50bb8f361c5c8994bf9a2621ec45fc823ea0bf0cc405582ce97f319ac35086b90d8e444489e8bf9227e417c85d91151b5d42ee26d85f3116642ec6b4513f89b610d421584370bc2189c2928175188f39942be4bf98d8e36bc26d86c7222219ac88a85cd0be6311c45988ff21762c1c5fc511589b610ac21b866b20921d1c2be90a7222944f64fc838b20e144ee5708a711df544e6050803295eb136c57a51378e8a209289ac9fb13e6165c4f7513393ee0dfc503511fa23e1e5a898c0771166136c412512f8516093a896c9eb05ee2832895c13101dd44a62f090a789b615f48538524a0bf1b1c2058fb320bd449e1a289eca1430bac4234d558262355284bca7b145541163a68d0321413f6e4e98e1985ce28225fcc3310d8e2d9c82849459fb606b23d2d097139d08fe26d823e80db01b45fc8944847f08fc64187a500ee22cc4124cc1813200ca3d2c23f190641142f0823f1906411405286a1198210dc70c84111156016c02e85810236005411087a50e4a03e46c485cd0be62f1c3c487910fb20cc41de836704ee424c0e687070f2e240447f8c31109e19fc67089f68f4b046c3c487a5014d330611f8c83198208fc6418411115610ac02d84370b02399480851258bce4082891c5971455448653889f4a23f1c345dd89f6a01f06bc1004e1b801e403a645ca391c36322a807ccc5134200448078fe0a21f06bc0cd50f9978e04540375047851e06bc0ca8200847f136c11f50218afe189c0a4811a9beb01f432b9012971f1ef488e857a847f42541f886a1047e1ec45c78585086e294c2d8898d08561b046c48707218e23fc3cb85cd21b6112c87c8338971f2e3c660c437062d2d4e5a98cc0971f1ec41f886a111561b042bd85e10d2317347da9019171e411c6fa8c2d204108fe1f886a1086e10ac3d8910f062e161427f8f8b074a08fc0a08d7b13ea18d46f9423f8d422df4365823f0eb6404467580d91a1508fe1578691036a08fa18bc3171bd2444c282511d895622ca11fc23f059d443e1f886a114a61044455805b00ba15ec2c09117104a173466380ef002a07145c786b3221d2e3e5219065171d446e1c089ec86270cf418951198a46026467551178af6444c2c051159d220b3a784c29b1e1138666f48e1922270554748511194860bbc4eb510f93f228d452086e317762d4c5ff4bfb97f63222886ca2d137a14b450b504791be237459b8ae106721e6c660c38b208d263651c8a45131a3302884ca43220f0bc44e05103886e10d4312433993f60ce451e5047991227d25c7ca43171e3302822c57b062e22aa821c9f506fe28126fac9f907164112641c5af14a52f1e007811a874b169452943178af6378c816429597822f1a052c29508020e9414a84e120ee0f941f08df5014a120c1f886c90d7a1a842708317190616141bc9047208542462f184b2a08741ac84a8d892086431c45890b2a08f2a7c1af83a90f16383c18d906899070de453f805f022242442c1431789c2411c3a8858306461d3a14acdf50d8602942418df5074a16141f886a10822135427f85af1f161b2435e909519060c5c14a8d7b089643e63ba8f359b1223cc47a807d117e195c6688a3299070ab41ad82ca862f42541bc90431af50a561cf83990ea20a5418b831b19061d3a18dc2ad22050c5e18b874f0c9e086478b824f0bf20c6c2c14df59e6a10046fa50158bc6004a707c26d04ce093a6facf3507fe029421b84351e6a0f941ef83e109c20e9483b8df51c1e413c3929015072a004c2f984b2a02b29fc1af85a90fb21e2a707c4e11c1e44126fac3a51e6a138483b80a5090610dc21a83e507be0f842c2837907e21a8484a901519ee16ac02f90f91bea362482190c7147a)) (q (ReplayFast.packedGroup 6 0x37d44808b5d21252a4e200802895170e045044a6d87fa0d5218fc21717ce093a0f3c2eb05de271a014c1e709b6064411f83f10d4229b419880290af615f486091371526112c459831f0d7a0d7c1248079151642543648cd51af52a2e331903c805329b40f384db032208fc2e68cc90b020c740148a9f0f121efc3b19069187218c435e83f10d421b2481d87070d1a422c3cb4029832229b426d8cc90b020c7c18e8111104a0cc40f3823f014a00a435e8bfb0ea217e40088c391a8a065c6c4909506620fc43508e510822017436483770f8e2a2c6a94e519b12425419883f10d421b24204805f048a09dc545cd7b0e062d9c479807d1862195c5458bdb139d35163a88c390d7a41a472882490d92072a61cc6630e9d2fee0f38a6d06621af42e683f10d421b0c362cd8917f61c1c3cb890111fe01f45838b671c5900a66648f0d07e21a84468807311b200a43628b670dba298461c4a6d83ce136c0c8823f014a1e4453690c1226e0acc7ca4a6d87e233247868581104a3ab449085f914da0acc6a2801094db1a8446888d911ae1b743628899187218d46f987f10b2e23d400d8a6d11b61f1c04588e1078d1b1636e80710d421adc36288a50e5222443828d53123a3a6a756ccc9104a00a415991468053332478685cd00523c3446986a10d6e1b14452901d11212fee51c8bfb14892a2e51e8c891465079e0f387b103223ab426d823f014a1a848858cc9104a40ac3c8819109b6029411f81e71d5a1ec48858cc90d422094545902b8b9a0acc1f8901920562d9c1989147864e086c87a502b91e623b403e902aa2170acc89b8219064e0d4c7ee4f3594822fec51a4cd59e6a2d9a0f3c19109b63ab466a823f014a442c0f390230f220d7c2f0913683cf1b1c0f351378af615f423b811100bd079e33182b30cd61a8420581e719921604088805f04320c9c1a990f683cf0acc2bd857d1166044403c805f03ce435a885c19109b6198c75682b30eb21d3a756c19109b643046648f0d11aa08fc7565079822e0cba66ac6b909b6064411f80a519aa37a408b8119226e442c3609078a05340a45ae5079856637a408883f10812017c10c832706a6418c6b49078a2170fc486085cd221544de3ab8b8f0bf210ac17c864d00221c8c0364cd58d72136c0c8823f07e21044455805d0d823c34412857b039617342fa910b0be60acc3268cd503c20042885c8d5113238fc46950d78432066a867c7470566230a848c8ff11762aaa839cf4313ad324636e8c9116cd39463dc8d530bf2386e681872897cf07dc13b4a8b86ae3f72461c07100e601bc85c48af8702281a1d2c8bb0da10c5e1a28b66847f064405282ad047e0c5c24184ff1f160d6c45790c2862f10dc1d286bd047e13542828191074a072405283168d1b28141c09072862f030c0658317055a1024346835b00be1d44193874f0432193a346c2ad08120d6c02f8f9522a50e9621b83a48aef0ab41a88e88874b064411f84d5014a141406583a5055a10241ad805f064e31ac10b811722150e961d2823f09aa141406180cb1dfe06440e480a507e21a842068409055a0d6c02f83270432235444c88d911ae230c4528a8b11150e960528191047e135428283170186032c77f82ad07e210241ad805f064e086446a8899218217342f28e3f22110c5e335840f1ded08fe0c882ad047e120c529835b0cd60b2211fc4370322029411f8f0d03920fc43508317082210d4215805d074a1b2435e85770d1a413c8a9468d8d1a0cc41a88d89212a1a2c32b87f1166e23d44638be713aa28f48a38a0a8d1b0ab4193818d05911a2e6c49095146628dc4e78a0520361c1414290c7219d15de78681c9055a24847ef91531b121c948488e1b04360c9c19883511ca20a5c383906f04ee073433f914f1c2222c21d2c317082201742158191014a08fc78681c9055a0e9436090d70d161f4c34691370aee0d44193821b05220f122bbc29709b644142f98576a26f193403b8075022e44dc395832f03261a7a346c8d50036226446c8c3f11ad1a2e1d280a50d1915de156864d0022078410d8277065e1a2c2bb874e874b435c18b8191039210ac052823f1e1a0ab41f886a10d9645540d89095209e1c9426d857b104a17342f990191c36086c0ed8277064e09e41d283310e0e33d28abc577065d45560198ad722a544ee50a89c91e2a27fa86bc191014a08fc8754fdf822e179c2bf43178d860c5a728ca45147e275c7288a0c9c871c147eb4cd59fbe00421d2ce4314850c5e0c880a5047e3c3433582ad0d8e102c1ad90c3064e31ac34e82191d9a235211fc2ad08ee22ac1ad866b064e31ac86181190d3a08648414191847e43cc1d28c830f121e443b287cd0322335418b841083230e948798c83047e1e441b78e8708ee2fe43c486c909b641a488b81911ffd2ece8219072874b08fc35e83a521e61ec411f86c90952435c5d98409047e1b2487987b11f6624e489d84ff1f160b440da915380e201cc0378e1aa1af1ec411f86c921e60fc43508e7d227616148a78d8921ad453e51e8a3713aa3c5450551318e8e44c412482caa297124c4fa513b886e2ecc26a8de50a093c6661789e29cbf05dc78c903a874b08fc5d9854b1c8a43cc1d28de4976743cc3d8823f0d921af45d984a921e6294c89f8e5e9e33453c76d4e5f976608fc87986bd0d92) (q (ReplayFast.packedGroup 6 0x120c18e80a51f1613fc2b6858507e21a845be86c11ad10c7e18e8029090610ac0e38263082210dc2709104863b1ae40e3423f8eb62bd20e3c1c704c60c740148483047e104427086c485132ecc51c41c7886e10ac827831d047e22ac01484830822138413181c70b6a10dc21590db063a08fc4558029090610442708263038e160c53f8435085602941af81170d961c94259801305120c7a0e3c02909060c7411f841109c2098c052866b038e248467b41c7838e0c740148483047e19ac364841109c2005c21b84351156098c2c283f10d4233dc2c185ab0236052431687d1131a0ce4383910305291b163aa9048838f0c740148483047e19ac364841109c210d4455842b04c6161405283f10d4233dc2c185ab022e017c39284b30026085c6fa87d10d8a071a6fac725212a36244c690c70e0e41bc45888c70cfe073413b82790e6519ae18e823f0052120c20884e10856098c0528cf70cd600a4241831d047e1044270826319ee16ac4558437085637d486d4e3d94120d144f34df58052120c18e823f11561044270826319ee16ac02f8583022e10d421580a5217e1b2c39284b300260a2418f835906aa292a6aac7550a4d08fe11f840121e535161c58e809a4727f44fb8bd913d91ec63a685731cfd08fe3d8823e8cd73534310904e847f1b0c11f4663855a0b222b8c7551e4508fe33582630052120c052823f14fe16d42d4835f1ba61f6464e842b086a1c942b88ba30d8e100421b866b0cc6136c82483170e8e3c0486b423f84c600a424180a5047e017c088813f06521d3415982b521bd08fe1318029014a10ac21a8725047e15c625985710aea0be211fc0a50052100411f8263090616145d186c7080210dc26d9049062e1d1c828911104321c1c193833106aa1de44768ae11ad6424c54587989873074c4e44b5383760b3218ec31d04c610ac7d8456da1860ab411e8d22863b00a427d90ff005216bc7c584fb09aa098c052840d08561b2c21a83ff03221c9417c81190aea045c28e852522a612cc3a187471c7608640ed910e862f00dc019852485f3160c18b8e7f056a420a131c2f9005215bc2b685cd090602941f886a10eaa17842fa85f30bee0c7421b842b0d861b2435e85231c76098c5a983c91cfa36245d9868ba1162d72131c263151e29fa131c5850d42172c09c813f1d8e1a2c13183c2863b0be43aa80290ade15b405284fb1f160ffc18e819094db0d54195468b8d1642546c486570fe223d419482ad178235ea1e4c7cd06d10be62fa802914da0be42d483c90b9a0fc43508401187134162e68c399f6a30e46828cd5148534162e68761185a419471f8a289873237c46e8b3715c22d748524be784de09ac7594a8f86be2a3a536c2f9005217342c283f10d4217d4200909520322d7c4c643c987fe0be601480a5032208fc241856f1de215b41e4841118720ad415982f88793120c2b78ef1086e15b47c5831d862e39fc15a8cea862f0acc10c832e805300a400b84e107c20f941e4831d062e15ea18ec7910f1216044129069063a2b3a18bc5f5062e173401483c9014a0fc435083ff14da100436486bd16a74084847833916a62d72536c3e109c2005c1f884010d921af4350858117ce1f44536440589621caa18bc5f5062d0c6e156874e862f0c5c01483c908021b241f886a10d7a2f9a18bc02907c213842c08111104a0f2405283170bf21f1c00986c50d92071e2028019038e355218bc31700520f842708581022220941e48d051a8a1b243aa840507ca1d3c18d8d5587fa32726a2c5cd002612c436483e507be00641f886a1174e3514361906a9a8b0fc43508b5d120223fc03e8c31160e42cc20090951b12412a682c3ff00511b161568351198d0c5e01484e107c220942f18013014a0f24490858102221b1436484e112420f941f886a1080217345f387530e9e0ab418b8b5d213a291218bd095120223fc03e8b0717fe28dc4f1831714092f9e835906f0d1a1bf6249914e8d8b17341f886a10fa210145f386bf051a1bf43624cc7864e098c1e24be7880a00645f382ad06a22d8c193823d03892f9e20285cd0032071c35e840507e21a8436283fd06622f9a202c66b080a32761aa8be797ce017a536cd55198d0f2601483e109c215ec01483e109c2005c53683c90b0220945678790879317d41e446918eae34121e4c02907c213842c08a6d002e331c09688250b9a02941f886a108020f243ea8437086a0ffc3178fb5193a1b043484c9da12a418c66a8c9d060314ac4e683011405327666a876111be237459b8ae10f362ffc82143c9802e331c0968059159e0f941ef8d450d9644fc3e983c9193a3ef47594d459bfa178c009828d07852a4e85d879694db00a41fe802907c213842c08111152629b266aca350db63512549cf9b0f2129b62fa802907c213842c08111104a2a4c1ff8a6d07fa10042f98013014a017c10b86c120c633541568d2386b60c9a536ca6d022210042f98013014a348c6a9c3fd00bd348e691821717ce0c6c1934cd58032071c66a4d45946a38f45ff4d23851e351469183c49a8b1f4c1e24cd58b9a35a44f38a41142e1b7438382df18be28242cb835317ce40545164bfb86a62f9e10b912e952700a41f084e10b02044441285cd014a0fc43508a9307fa1b1402f833117ce0ab4193821721952f9e85f8d89212a) (ReplayFast.packedGroup 6 0x3b3620c8036839f073c36391109bd7030c48c4b7b8606270256cc44b06732dec46f41cf839e1a8419c86c722790ce63638c1f0672199c56c8b150cd20dbc273c4e71a152b6656c879106ce079a56cc5b314fe3a1c0e08ad90ce9348e5388d22839f0ce40e786f70cd23bdc3638dea9d37112c3674deb8672073c58a81110e0e1bdc36c86a11ad237aa710c8bf120537ae51d863b13a641c484d8379131a22c453688bb1e510ce636383392221198619b8fd686731b1c19c86a10cc244f26e9c55114b50ce660f86610cce1a84363833889cf031416843398672451471087610a52342c52d8dbb11fe2c1c36e877505460bbc4e889c909ce35ba52dc4d514b535b6248849b119230c4600442f8a4e10bc2904c1f8d8e35a2545c4d50196412a528c4d50b4a4452333c667038d22d63cd87970e1a22ba330ca8b039e19a433386610d421b1c5b188b5131a41c245ac2ad0db2307c380847b090e414488890750b9a2d7447f88b514a1307e156805d1de52a2e0e786670cc21a8454586c7183d33961a98241064d307e392911121f6307c380847b090e33942bd85cd16ba24046188d691476426c4e94ce5898e35a451d89d31e86279a60fc05d06a6091c12083e1064e29b43a682b3022e105c0f28d6904ee362a5bdc8bb0d9d2a2e36386a121ed26365458a4291a73e2c5dc47eb82220dda190c98d2159098e191845b0b0509261af8a7e839f073c35082490e96098c7be86c702321fac2d481c906411fae8118a7f1d3639fa190c9e716f6274a131c6c7049219940e78263204629fc1af8dd30fb22d8c6b442638b521e240e488d284931b1c3f581cf005219d4190872511e2307c8118a7f049206dc6e983e10fb2098c46a4c1f93a60c844f38b7b8b521e243e78dea8fd71b1c0e780290cea0c843f581b714fe1e2481188d38f9e35aa3f5c675064223c439281c304921e446e983e10b521f64766826391e2070c12483e109c2105c1318397072a004a2bcc2b3065e09dc2b6c11700210f8615a8f10864307240e08a7e84c7070c12188f104c6045c7ca41cf8d42073c5218a4505f627ac156832107c2191c324866511a615b446f876120ca030c166456d947e18ec36e8b0711763144672858508963c321f0ca4305f627ac0148675037e4442190c1cf14860bec4f583210e92191c324866511a6412402e8ef68643073c5218a4505f627ac01486a10cea07040dc902b11be0c8427084e311a50bee17d86c713ad0c8651f863b0dba2c1c45d8c51202a33920e7c6a10aba1c1c19081cf0c620f842e68b5d120223fc4818c31117632a42b6893312d628ec5208f7d032232e436e808d0d9e1b44398848d08c60f5c22981871ad915b63328b630d8e079a1f0c749055a1c1c1f08a411efa1b747da8a8106f2161428ccb7b0f310f8633286490c8e1d245b18ef700ba4124039806f00e2236c36390b0839f0c84383830700521a842ae8675037e0f842e68b5d120223fc4818c31165a2c1c45d8ca90a3228ec4e98a410322073c36e863b20521b3c368873111f6123423183d70fd5146626d80290cea06e40e082ad0e9e00a435087610a5215b42808579023210dc1628519015115e615680290af210dc2c0904306b515e601481110af2017c244842d09860fbc452801b1876235a2b6c2ad0b0a15bc7c58e51086e307c83d43e1864200a433a81b903820ab4350903d14821b742b6874509c60f822b6ca412092235480c904911aa0ab42c2856d0aea1dd41f788f320c7104c82dcc31032140f60dc81c10e0e1a8481e83790f322404596902b89b641248158760a0973e2c2845049855a04642b68a80a05714a4815857d0af6044402f904388b211d401b8031088140ae29482ad0ada15d4815503d837206fc81e84e109c63b3281ec1bf03720ab47da81c1207a15f42bd811100be1164766503d855a3ed435085850ada15d481e87610a5240ae8158316a07b0ab446f8b0720a21de41988327043a01c4815c41907dd0c863638320a043138480cc57d0af6044422c805ea02b16147dec44b0af50c8638386a121f60c84318874b1d5a0464197832904160cc46b48c9114813ab67568f7c9f6b04645408e7f0652160c7c58e51027e11e42e54ead8c92191c76643218d4243ec0148321022e19d4478826305660cba190cead0d4200a419081c3056605fc4788707060e0c9c1988d69133e28ec4e98a4116ce1b7431d88f311da33d46488c3115c20a0413e821503222d743cc8833182d3e6e728843a864323c4392805d048609240db8d6914820c8474d8a6d064e04643a688d5082e3e560f282770025105e20b80729d5b00a433a4e9b86f241c2739c625077e189a21dc62b087618a2131c8f104c6070a6c5c00f1b1539462d3905a9c7f16942804df5855a135400a81191502030c2b685ad0382430a5d9ce7f1f15263622d80728d8b116c009466b80ba39ca2b6c58308f20d6c21bcc6b065a09b410e43e19efa1d3c33a84e1037223521efc23f0e9d0c7e504831d85be279a131c249065508fe3238649006506466008a3a8053071c35e8028814b138400981170b0500a6014831d038e02940c883df0b6a138413183e1047e160a052c029063a29fc0e38263014a1ec4215843722090c760e3826300520c740c8842b09c20f842c18133047f399400b823f02350c7618f81c70052)))) (q (q (ReplayFast.packedGroup 6 0x222c2d98a7f0b6a1f540dd83f1085622ac77b8d0521b5222e26d8cdd0f121e342fb8cdf06ba3a1c0be8a95222e03da3eac5450072136c2d98a7f1d0e06ec164874b05620abc878841708320f3e2628440830b136c2f085a90afa061487541c78376017a0c2c707089630d445f89030f32348c1bc8d190392044454d408981121a840e78185038e0f3c849472d89aa046415a8e2485772c1c3bb82bb1d7d0f3e5188a39148a1ba451f86331276269c85f8c3f143613541b989c10a62222c78588df033a2cdc5838b63191627f47028e2718821ddc2cd83310ffa0b2469d8fbf079e0fe2118c5851881071e04481cf217e28340e382f713d5071e04481cf217e2dec04481851462073c51c8a45217e1a8426d823111be30b40e38a1a8c0b3db47c542318dd228fc3198b37160e31147c48bed143506160449093039e42fc04487d50d421d8483e86cb030a27042978a1b0bc2440a0c2c1cf217e02243ea86a10ec241f429486cb14a2286c83284db046234244588529147229143748a3f0c6625cc49d86a10c0a23cc03e8c8b164a13a41fa8811030a0b54153867f16921f84396460582ee1dd430285850376189c4cec4c3200d20ae58387771e4221641a387fd030a20ac0d647d5839e022451c8a3f0c66237c59b8a45164a1a8464586030dd224ec4d3855d046227ac0d58b070eee1dd41a682bb08de2fac4494231839e17840448a45147228fc59b8b250c661a8464586e912e624ec4d386cb057208c41d6910314363f5c155cb070eee1dd411a85a1069e0aac3fc460597ca1dda118c1cf0bc2022451c8a45160e1ba43658a0d0faa32bc86b89fc8113073c11890bf2026136c04481cf046228a487f90bf0d4218143b08c2d12aa0dcc509460589b6073c1188a3714661c340448a2921fe42fc35088df11ca23745758b0715122b843cb87990bae0de4302912106a231ac4708dfc8c0b28a402982b90e1a258c4cb892b075a0dcc509901b17da14ac3bc8d5f171a29c43778f93024e29946e584f08bbb13540e3cff90192374c0e38f8a8463073c36590bf21fe0224118913d09264442118c4db0d4208c42ee83730c0a28f451789bf0e1a14c465f46058a6e124c3748a2b137614c43b08c4111be161458385050a021ddc065840907fe0cc402f90f1215d177635090fb0e1a124c571907a86e715147c4837307fe43c2118c6a10bba267451e8a2b13761ba42ea85d70a621d8462088df11ca18142cd859d160e32a439c87310eee09641188c62933b124c17889be8bbb173426d8545007234241b990fb0c6615142e684db0d42124c83d88df11ca2cdc5448c4511c634c460d43739f123fe48028e88811343fc0e790bf0d960224519870d0d4217743cb890110922cb43b090130bc21a848818373133a284a2eed0130bc21a848818a130bba24044248b2d1f721d844cec52f13711776519870d0f320de42ee91210bc2136c1a8901918d63ed485d82d08bbb1e640a383790a7a258c4cb86030aba05dc01c80f52242036c6af835118d61774885848b1c75022687f81cf217e1b2c0448a3d0dd22674888853d0bc228f43509103142a310c3b0852f137605dc3838c5f0f2e16144818627195212d4398499d947a1ba4350899d0ec2443c888c2e513c9443e29e85cd147a1a848818a150a5e26ec0bb803901ea036c383910f11fe240c5838ca90eea1cc42c284b50c4d443e4b3899b0c0615746af879914e20de40a389f70bba0d442458a73221626824ceca3d0dd224bc4b3899b0d42237c47288dd160e32a457087750eee1c1c09487330e621e64118825708da2672885c28d02ee00e407b83c3072a3a42044d0ff039e42fc36586a10926442c04487610bc2443c4df852f05fa286488189e8a21f178438686330d42443a885c49321fe073c85f86cb0b9a444489e9103a216440a888c5cd09261c3431990ff039e42fc36586a1216244bc3b0852f137e443e17289e9221e2404481807d186232a462288e3168a104c0e691109fc7076c7f1512f892643fc0e790bf0d962374570912f227b0b944f4512f8b9a1c3488751118aae05dc01c80f70882031425a84c30e6e017c13c8f12a21f136c53889fb20322d8a03dc07b0401442e2048e3ea20715242d284d51a1243bc71f9019227d43fe0e790bf1f763d8424990c6a1f728cc51e90f7942a28ac61990f38a56310286fc2f713c5435e15684db0a7a4064859835b0591432e7328419180504d609a8137059534263a38d0921e1431e1758a0aa17704440675019837606c472890191502454a859c5a709861892858c4931431071e7b681c6a00736e480187dc85570fd4275885905560aa43ee426d84da0ca260ac57b182a15fa856c217064d427655088a69d372a8474d485d80262172847c015019d422e6159071856a1d3a837c4d50a013fc643583d8905b30a4530882c9c4b02fc7f8466386b206ec33146f58dea3892835c07308b941a60bb83cc9f6b0ad47da504b828227d26eac00f1ba9410e247867ca07b3a1c3c841d183a21c7c611447388e6195a7cdc05f02ea3e6a815c6d90cb14056017802d0d0538fe26a85491c7d311635083f1188a071a027c23d009d3f5e1fb86f30cad3e5617789d09e23125c7614ef397d21d347084be9966e2c1c5f443d989360f6420a4e1191762c1c5e0901515490c2e47f830b1c21) (q (ReplayFast.packedGroup 6 0x89450480b50a5a2b8c2ea87df0996133454c890100fa30c455b8191034635d420a4a9994fe091c3c087870f320de41e24861810e061404485a910c2002c36d8a3b0e1a06144f381cf0d9607ac350855d142e26b41d68a9919aa32e4591902907ee240447f890304aa01f445d8ca9185230d43988287091a2c2e761884390e6210a54cc089135a1f3c2e685a909b6337253ec00b0db6021c4de818513ce28ec04481cf0d9607ac350802914fa28b44d683ad1532234658588d1142d2c2e51686db133e25ac4998b0b19722c8c814890104aa01f40518c290c720a1c6e6883e961728b436d870d133e25ac49985cd09b615ec2258c35117a22fc45d807d014630c448188c7156e30a45a287990e62068c1308dcd184d2a661d68a3b12d624cc0f585850b5e16cc53f8a17110e089414780b50a5a2a64571c6db19722c8c814890104aa0a1c03e80a3107a18e46dc8bca95331b6c51d8633133e24cc2ea85d70fbe2a6432c88a715722a1c5a24a99899628ec386896b126606740d1824f1b96082c4338aab082a416c45e47df8db628ec3868633133e25ac49987df09e20fd443f8ae11572233c3cc8191168a0a7c1508ea4935b002c0438185135a279a53ec6db14761c34319896b126616a471f8a17135a1f3c3c9888706ae130c24489f908960a7461a88bd117e22ec03e88111b7a240c4638ab7099a0e343cb87990e62068c3f08c26935b26f417a8a0891a3135438685371c3a141421c8de715c62c2c5dc400b810e06140058a5e85ef379c282400b8d42073c0448185010e0bdc005870705ca18cc4688a9910c315247228e3f1bce37a2005c6d90aba16142d785a91b12297c383800b0e0e25fc4f0851513ba1d8446f88e511ba2cdc45d8a7d19522a2457086e5186a1ccc4718b5d1596014c761825710de305a17bc087030a02240e786a1005236244308a5f0e0e26b454c8e1d05ee2f845f98beb991633fc4d94be18e0e237c47288bb19521b6c61a8731089612d4244904c95331454468876109aa2faa4d6c7071c7e0b94468c9dd135a1b6c2978c0b0ec2067446f88e517d622ec54487490e9a13842718aab168a23441058a9890c3073c6c48087030a022436586a10b0a16bc2d98a7f0b52218452fcc4513c921863838be114be002e005886094bf27844ee8c2d11ba2b8452f4be18e0e3e745f082f7057e002e00582fd19ff30b44db400b91be239446e8b3715d622ec6548a8915c22b54040901511c62d1417e89b70a561b6c5f18aab16462b2c6e7863907ea096c00542f785fa0bda645c5310a5e284217bc2f713612f864f089dd0a2a30b4606878b11be06743ec88bb051e2f82622c2fd1375303e26d857d085e02845674a5f94e2276228ac9e10a6226b2043c089039e1b2c35080391916341452f8a3b0e1a1b6c60785cd09b6151428a8ae3159629c41bc89f906ae31142bd844b19fa30d445e807d1862021a622ca7f0f020a3c1e24c0f8db62d7465c90291202073413c8c0e8a2b14540148a5f0db628ec38681cf0d9602246458d0500721a8426d854515c62c8c2e6857b089633f461a844120c622f228aca5f1476073c3658089191616cc53f8887051e1452607c07d181e080228ac0290db600e435085450a2a0674127820117df09ac0c981e894bf061452f911097d7237c46e88bb15c230d45ae844b17dd2f8667f824e94bf073c3658089030a322c69186d90c66341401c86a10a8a341c5f58a5f185a344c70e8409188a1bfc453828f04962ae45f04d23839e1b2c0448185191600a468280390d4215146838a5f0f220d5c70e8d13185a239446e8a8915c2238c5ae84130b9a429a52fc70d0c660eb40f586a10b0a16bc2d98a7f044a344c2958c2d11be23944738b3719522a243fb8081202a2d1404384b5098a1cdc308848b04aa297a689c70d057e27bc36d8ae314e1341e17289e09a0b1f3c0bb85571c65322e2a28c8b0db628ec38381cf0d9600e4571898d15952b8e3508ae2997f15442804ae39202240c03e8c3119522b8a645c18514952fae38686a111be239459b8ca915122b8e39884b5010f1a84319870d188a021a28ac6330e1a2adc4538b371572231c33e8d070e61061604481cf0d961a840c28a3b0e1a1454645836717d62b8a645c1850a2a421a60dc2e9141114560c28a3b0e1a02240e786cb0d4200e428a836718362b8e3c88cdf19162d8c16489f917f22b8c6dd4c8b8db228ec319819d0376196402f88a708f62b845ae85cd20e914560e786cb0072061451d870d0c6602243508a090db61454645835d13f2301c480890300fa30c46548d1299171e343c887d90aae1f5626d90eb0bc211ec68490af0dfd145604485af0b521f520c2c089039e1b2c0c2836718862fac0ffc79119be07fc5b182c905a20ac45fc82af019e420c70e41ff8db23624350819d03fe14542948c0a98870d9c5f28039187f306c3c88cdf0072136c2a28ffb0a2a2d8c1648bf921e233f445583e70881145626d81bb0362017c240848508f611042c0857b083214540538cea98370d9c53f81bb051e3c4c16482af03d209c413583c50f02093a5f5c3670b5e29fc2da81bb21992f963e78c0496f73ef461a4ae3889623fc45d8c34830b022426d81850fb2222c2d78a9b8a6e3874282878d06ba3792445cfad0fab02243ec84db039e1b2c35080390a8a) (ReplayFast.packedGroup 6 0x2c57183698afa15ec255875906d12b8e05a8e9d0112002c244c5b30b6a29bc5714369885e3994050805b1ece106422e42db981a281205ac089001602d424482db06d112263e18fa90f690b6e05a86cb011229fc1b681bb0016089653f875915da345c16d8781044902d6044800b016a33743e18a4a86d315f43ac842f05b639946078cec816b1b2c044800b0d4229fc2da83690db21e1c3c0824b048e12243dd876111be22ec52580b507360f347468039040207a400a811b0b06112c172823513c92e9603b8c2086d302240058a4b0f860da2571c759085e305c2a28ba501bd0b6e3ac82db1a2d25f603b801708b6046c2c144738b521f047608cdc88df11bc23943df93c618cc4f242259c1e0e8a0fcc1f908b9022626d800b0eb2002c044822512fa35a429e8ae3085e342419c83de95ab150406f443d8f923b7a112c22515aa25f4044800b0d42136c3ac842f06723ab43a78bd911be10f48284bd989b61d842948d091ad110f626d8b07117631442c2906d0af61b7421e4b7b88323d9a19cc0a1174a160c23c857c844b089456a872900ea0224333800b03fe1d6419c4ad5844a002c537c4af1eb925f63638088844b022411286c720a110f62258234844b089400586a1087a23cc59687610a52210e20e904e887b10f400545038e961994164443d80ee136c3ac842f083a3d9c0508c7d0af9089600584db15da08943ed42358c763342112c7591a2e2f6421740898112002c0c081738eb21ee413a84db05b610bc4778f5d1c7502260b9800b01121f248634173801602243e48225087a1b2c35082350ec21d6400586cb0f9214a46c48f6102e61ef4381872904d209cc82786a1082610cc33e82011162067459b8b07164a2d9c4fa8337140905ce294800b0f92002c26d82db209e1484281806b086610b413381730402292c0dd8e50846b3d8430181eb0aba08d2281c4db0a4238ec155c0db1f5908d67dd88df11ca2a245838b370c662b545e09015046a1ba45928f8d195e25f42378987055627fa11acb07178227b45378633160e2cdc4c18e67164a1ddc11a8f8c82e715f43138e6502e62cea044c2250d9607ac350855d0fb60eb46c49095011228f451b89fb143241ec38288df11ca2cdc45d8ca9030a415437286cf0da21cc4399848d1d86083c421828681131bec0148d89044a10f4365800b0d421d64281808921ee28ca044c70309b642546988089117a23cc3ba858516f6406a044cc31165a19f43b08089082614a47994c2783620b425f5ca3320da2f02281c7db00161ef41cd839d1c76136c21742258df600a471f86fb0052135421e800b0d421f6c1128a3d146e2fac382882b0e521e8c03a8339177215ec748844b0a0630d42948b8911790ce62d685b109aa14dc60b42258df600a484a8d8909aa10f400586a1044a1c0c39487a300ea309c5dc857b1d22112c281852906721d82613d09509aa1a842c285b10b5a1dd44798b2d0ec214a460bc42f2196413a112c7db001608941ce882a844b1f6c21e800b044a13542d885ad0faa0e6c4154beb87360e746624be1851e0f0a5ecc39b05b638ea21ec00b15c610f25d9c8bb19a12b8e26d8759083a358221ec7db212a01e403b86cb00161a8426d8759085e10747ad851d095614a42a2843d0f7a1d841db88df1ece2cec58380150afa07a42c282010eea067480f4a9b8eb23cfa54cc3a100de2a2e2718fb494fb0b9c4e149ad88f2160a4aacbb91232054c74848d1996623ca415c7591a2d08d6237823502520d3c44984eb1055222e4e78a0505e6278a430c0110026226241ec56f17651f7e8458f668fab2f1c0098c028d8b1b1422e44898a52413c26d85f50eb2320429042db8bea055c3ac842e84c343443bb4225a05a07fe26a857d1d2214220e7c059151506463a382ca830317d457640b5873a17ec3dd408997d61d82043c0d90065002e0058a4320b2022400586a1039e1b2c0f58a3f016a28c404383ad0302286c2d78a3914860d9c62181fe83031c1451c86db148625cc49d89a7185a14ac46f88e5181a2cdc5758ca915120614852873314f60fd41178287030220f441f87dd10521b346e781ac830b2a246548711184609543994087801602d451881cf147e290c04486cb03d61a8450687d9225a1c1451c86db14860ae40438a1b185a14ac46f88e5181a2cdc6548a89214a1ccc3988c5714f60fd414184b7030206b44138ce9082902d60058a43011216a405a8d050f9e2d544e082fd13d502d60e7800b147228fc52180890d9602d48968a431f5a155c2d490eb0faa11ec74340b58d4200a489687050b52072481e8791098612242258c35117a30c45968c5717e6104c2949128810f16bc26a8a9a801702240e786a10016265c4b18a33146a021c5148d89016a25543b088df11ca23745448ae1180229ec5918acb00a6175c130880f10d60f6416d8858816b073c0058a350d96022404380b5202600e41b38c3e816b073c0058a35140a437c0e786cb0112002c51a808709b63fdc44540879466021c4dc80b505fa278a05ac0b506ce2f9205ac3031409021e6828a0521be34143508a511426021c4808849165a3ee2043cbd91409002e04481cf0d9607ac3508185010e002c51d89e7137a1b6c53e8861016a26b41d688d0816b28b436d8a3b0e1a25ac49981eb0b0a16bc53f82f5142e))) (q (ReplayFast.packedGroup 6 0x1d5c76e404d849a0132483c1610c251c4638881d50cfd1c6e38d81d9168d0cce1bf8c07120e0cca67fc47b0dfd33c64ff8ced85be277266ec9eb05be2832085c81b0215335664881bf0412081414681e899a3084c5ef4cb388f619ba648c1b91de930563a88c1498fb1d0c63e4c219842396a63ec7471ee9311e17389cc988b0ba45014c4385d226ba61fcba50f791dbe3a887c50edd308616f8c1785c626c260ac7c70ed1303e5178a291456124c5184c03a162284a5ecc08915d104be04d812f019d2f363538d24976b0a6439f8a85950a0b2a5d8c9bf05d2282a5cec2a31d252df636d89e295c7029c2ee47a793c6270c67189da8bbb005c271892d0b0510be0a089f682df1fcc2774089811205bc3aa84db085e150c0ba851d07ce129c22e805b0b66311a1e4c3c90f9a2e741b38b551f5229fc5b7809d84963db404e82c88487271478a89ec82df02241218b7d048602240b787a70d9227442a78ca7140e0bfc2ee89ba8f4f2b8c1218a3f13ee02245d887a713c92ec61218a3d146628fc4fb86a10e0e3bcc796416f848605bc0448b7d8d92279417089d082df0224361816e813b027406741f98f8a2c7a0b7c1f9048605bc4f28243147e090c4fb80890f4f1b24617416f81121b24044824313ee28fc51e87070f4e1b7435089d10cc205bc50347a7947a1b7450a8a2b176a2fb2121c0890d86090a254c6dd0f4d090e121808909521d4426d86c9085e150c64d8c810f8e436486a8da51db61ba413088f300fa2b446cf462d801e2262254c0890d92090c0448b7d095215543e8875509b63c8c2168e5f0c592df66bd87a31b2a124c78c4b5384e207a2585c70d148912a612184a895c71b0c044424381121b0c12147638c922d32121c0890d92090a21dc06f00e601c43ea43cf9bd60ac40618b531f15090e0fc8242851300dc03983ce848710ec044854f09aa1a8437d8029039e2b8c6e985010b5a3e2c1448fb316161d1c3b182c904860f141e6814d02f51bf68908a388513419c37e8288961710ec04484d50a9e1bec0148507018614042d68dd300762b8c0e790951b121a843b587d71f6625a48a9897d098a110420983e70b06238486283c304f21c14738867c95c713542d28a618a96140221dc0890d8610ea460c2af179910ee04486c9118228dc0fc8a450e1a27ec26d80890eaa27542a1842f0a3a034c2098db5116e212c21d48c183f202243d188c10d9207e45308a3883f3022436484db01121d542a1842f193634240ba841d083232043e3892503f24262492ccc11249230604486c901121a845718ea911812b8e26d80890eaa150c28e84130d42124c5188a1b1762312c7b54a618d424492460c49320cd05be2aa87d11c8e42cc3a287471f363ecc02c91310592090c1e283cd20ba05dc0b780cf1d22005c60148619ebe1dd23d3c9c90cc227fa3d1d14b13f91e0e48086b398622f6a333c00f10c119964e4850385ce27fa244c18b006910ee0e98f2a86d33dac5308bfe863f0b844ee4225802e037a0c0c38b13dd05ce26a85af19b903ee3ac8aed02e61ee2044c0fb0d8e02220b9ca6f19a50226044817314821b7451d800b0d42274c3ac84db085e05d42258235117a30c484d41758af63d642c1417381f61b1c04489d301f6002c8738e1881f702244fc8a3b00161a842ae86cb03d6060407d83ad1d3a05cc52085030e8a135450b82250b0a165c51687c908761ee40ba8bd8844b29046288cf1063d05ce07d818102e6002a07dc4db0016060474e836900161574350808913f21b2c0f58a0901f6060474e848883030224365800b0d42089433287c30301199651d84db0a0729041d68a350db61c144fc81eb0aba3844463873304f20c7c2c2857d0af6112c55288bd117e01f447a8b25217a2d9c0ce833105a23a441ce814907850c7e3828a350db61ccc3988a4116fa314423588f311ea01f445f8b25046a2aac1178ae2844b136c04489f90d4228242818a350db628ec38282250afa15ec07c844b046a230445d8823118e1ccc15183af06210896005855d0d4202244fc86cb03d6282407d8a7f063e0db40dd82248a070dec504431f81120c7a1bec759174a345a07dca350db628ec3828633133e25ac4998a41195e0cdc67c88f311ea3cd464881e5050601f465488bf04262c94398823508d60f4c2468ec310ea20bc025880f000e06b41be80fb05423faa239c39b073a362a14bc2a3066e32bc1bd8e4a83cb09fc3888cf882631be40db86748113136c04440b58e0a0a5a044c089001611cc05a81311d3a30540f28cdd0afa1e8c3328b0a852f271460c89ec83cb3054005808908e602d433381311d3a439c53f85b30df235ac0e0836d0cea1d2c32382cf125a3a442c141318112002c23980b521ce199c2818cdd0afa15ec60a8d690d661d0c3a387a7181e1e0c098836d1d0e19d414b8f6508ae06e40f2822104ee43e2607c791162a19a460746b38afa1ef47a086659d22199489580ef0f2219a427346658e9e19943594c158016022423986c70169303e09782ce8a0702240058473016a199c53f86f916160db40e085030ce92c2e005808908e6307c05a44738f8216a42398e9d181e1d142718c050f722b3c5858cd2981f16a43e08cdc816b136c05a4bd999a612ac60a4b0b895615fa0b9c7c302e52b8e246821116160a1a05ac0b51d3a) (q (ReplayFast.packedGroup 6 0x1d5426d853f0a4215c41248197055a107457d824515323cfc34687071e160ef2122c74f067222920cbc17d0bc22f64124875509b614fc29085711de2107420c8725211600dc159874f0332065c806824506f2037c7b58344848b0acc2bc8327065e09143f54ef189b6178429f875516b215ba315c62b137d0ef61de902e9dbf18ec3684ad18d5630621a2d03b212a1c1c568879911fe240c5838ca90eee427c81783450f4d2b4651e8a37141627a456889d49db7191c32480709d7f191c32480729cb7105c200807296af0ad45ab4a8d951a1e6a721c7451de215f2602ca810436085c810807096ff0ba47694a958dba40a2541c4330cde11ec02f4673a0e627aa315c9bb092626e22accedf140d10ce339824b0cdd0ef63838b7e84931f2c2d48c0504922c341b08f9d09022a5431586251fbe15640bc417d89b61d541de85f517b23a642a1904f0a42104c20e841919021efc1e48e3b073e20ac545870304de2e7c1598bc91ea60cbc84a8d89066204440be80df1ed61db4350843301ee23343598a83140e274451e8ce31c22231a541cdb511623bcc7ac46b3a12a390a217c3990f710f2674e8a82877b0ef45ec85cd0eaa150c5588d890792300c607909516021aca1e4c42f0a860ef43e683c915f2050476d4a9393ca3cf44f543bd877a17342a18a9316021d545588c03181e362484a86b38d661a843b646b39cb6165c5af8775147e275c47987050d65396e51e89d503a640ca1dec543152610bc3aa84db0ade147429080db1c2e107420c83391c761c948a9839504360acc193875509b61dac3a783bd032e15e2403c92b12c6265c4034c4d890e1c025cfc0370066149a549c42f0eaa136c3e68b9f0f0e36fc8458397072a150c54990f51e6530e60f48206985701dc03a811700de029410e847914d91e1e3e68786979319245e4426d84da0cb25acc5210a3a036420c823f179233aa549cceb01be2c4a2b7c4db0a3a14847ad841d16b110be580842f0ade28344eb82ff138115be5808ab1085e15bc5ec85f70b9a1d5426d90390e1a3b041c590d5189a104c2a1852301be262c6158d0c8f3f111c222847d098910be5808e7d0a8e2c042b78bd90b9a1d545eb842f0eda1a8415c8a9311fe22ec4808c3100fa45243868ec118720e2c86a88e30f3e18cc01786db15563afc4658ab70c72083c72d8d92987306045098c390f3d3b064f689c5130227d2217cec1209605042178f659e2a27125f5cbeb14790a4e03482929d8305044f6456f8a8615ba6cdc4db0a3a148420e84191b7e2d6659d88b58b06366c2be456f8ade1f5c5ac456f8eaa136c558908b0a862ac46c4875509b615bc79985cd0bee037c291841315f61a347608707116a24044818c31195236d47db8a069e67136c2908f5b1676037c2c1857d00ee366a600c44507ca32d2086c10d180115be5588d8909b63dac3468f7b0ade3b0651f8a0d1d82275a2b7c5cd0eaa136c5e986a11eca0ab41ae8f9b05923ccc0e2856f049607227b2ca7d1ec93ede4e88fb58db6338a7bdc7550a3a10646758f7b1f370d744b44f7b94fa3dde6d189da94fb0b7c53e4f6b8d922f4a7b2ca07203a271a7afc5b514fe2c547aec1bd0ce13d6e26d851d0a420f9c59d8582979709a410347f38fe62f2a3c3c78716190036051881109de0a9c152800c9c8728cc50289cf146e1aac7214f598e0a282c75689d49ea30a9c3f24f3f9e7e28fa7a3c8cb13993d1611e82c88d1b28cc51c89cf0d561a32799c2ad086e0cb402e804f1ded300e6018a149533453c52248db8bf62a62452c6490c8e236444888db1e6622927a0c05b00b21c0279fca0d148a275c799c6dd1e5b1c143558ba918de3062791c2ad06b63bdc16581c1018a017a78cce7f04393c4e2fd83a10f71325616f8a0482c716640b1861295a33254568427f84fe1cca124c78904921e2a316c39f1e2e0e84009862c9e230a6c77e4f0b9c2223fa601cc0314353bd63d189fa96eb15545ba4edf892628126b8c1bf0d8e19cc6488f75080235c276ec1bf19220812132c1bf192200e4102c209040a09940f44ec58592070480343c9973e0f22761c2e713a13b0638286db1d593afe5d489c693570b9c4d54ead8d46338c6378bda9d4f2be461747718aaa1b0c3b84ea592020a6c4084e9196f22eea678c2b919e139e624084c49ce30a3c0de8c7a9cdf22fc406416d8aae05b4314467b8e7219ec39a4e5f8dda06ac55b42bb803e0aea185c6dd0615232e36d88ca9c970ad472547878f0e2a7a388c3650e212ea6355909a854313247db402585420092474c7cf11d22ea444340ff9b9603fa144c03105111cf676c873c83cb1a8c0f241858d46061272dc01f1d4d392e3a590ce998f0e546634437855a10da3d9c7ab0f6531a632690368f0f1e1c634496580ba3dea388c05912c91a9e1568e788c7f18fc3884417a152105a0e8c6a703a1139e2738d689bcb13fc6f24e458eaa409a719c4d31fed389e00c8f509c4b17d47ad4025899a0092684c74d1a110dce2698372887b17c421e4e19851e3c4a189c29d062538161578fa692a31d6c4a84dfd890e3dda6e6c6491e8d367e3ab8f44959b1d6c5664d9587723b126bdc7c91cdd35161838d4498430eb461041318c9204c26bac5af20dd35ae2328f109ac30ae48464d238e92411268bc2af1f8d344e2328ec29a0b) (ReplayFast.packedGroup 6 0x1d5c190485f89aa19145e4866f08661d3c6fe9021056a1ada190c4770c9a0c820c9cdfb03251cb626a83eb0e5a0ffc01880370f3d1cb626a85010b5a0a242628699883610fa302c17508ba22d402d8e648bf3077c34c450d855a430c1ac823d0659098e3908c3e832714343df82630ea2135442f81930bea14e42b78afb16b217e20c9c85f0a1a1efc131875109aa17d429c8b351f620f24209856f15362d6420c860515f61cb471d9095062e2c141cf821b056620ac19387030662064c22e857b0b0a1dfc47988f5186232a46da8fb71c552c1684f86b295a331bc5684aa780fa2c9252dc00f002600c24d6c70519e524862a9876c91b71ac46f9485f8bea02243a88b2685270a4c63b8bca8f8b2e941d1806b19551a4626a86908f630b7c6d246058aa6135477f80c90c0a154c52d80290ed91a4688b85048bf726c417689c68bf342546c48a3d1eb228da286c7511609108e2fc8b4086470e6c34842638a9e329a0f0c7531bfd02160be8753014a02142fd83a11e263a6449087bf03c20acc26d8aa683c3045c1d085fb00ea01dc46d8cdd09c20ab42be82630cd6323a042c0a50bea0784052817d04d60c8c35e8084864705f4052826b002a138c08c8a81001e160c390845717aa1ec2135c39f1b3d02160be826b0c9a02943a980110e420212135c1e1014a05f43a9826b0e92192c3228037006201cc3f58a53088611fc262426b8d6e09ac1918d9f002509ae39084230d2907860be86bd014a05f43e28da0814b05f405281e10c961934135811702b62662135c17d0d7a05f40f0864d0c9602943a985f304d614343b6440594fe217a135c26b00d6065c34c426b880a3e3c34c807104d62d5a202c40504de2d5c038499980ea01bc15a8cdc83c302944d6815b02fa266403a80770e561d4c15981e0935b05f435e80a502fa1d4c69190b9064626b4659874d22ad32ce0be8be702fa1d4c0528cb31a4712b4258869483c31af40f04ba388b216024ccc17d0d7a26640be87530396348c03a89ad06462e8a691c17d133202943a990b9022e056c20d8e4b19bb3c641974cb3864615e485c89ad17472d5c76b49ad84d609bc34b46198c32186c3b3499982fa1d4c05284b1133124d635e817c9117275c6718a3890ab1f445c140a582fa1af40be87531e360292288c70714710fae08c88551501098e42f83eb0327016c28840a582fa064c03c82630e92192c326807302322a042c18479014a1ec633585cb043a04fc1f040a58326098c3a4817d0c9a192c03981190b062a0423c807900ee02947ce83e11a9e2a7c1d4426389b6098c1598aa702f90d1610c832c84c702940c9817d0ea642a4659874f04c601ca0c9c193068a1d2449a87b1023221564d68ba2868b05f435e80a5032605f43a98323072e0d12191c57900d623bc34b419382fa1af40be81930c8a193432587b10b66294c42a419382fa1af4052817d032e1d4c34b806b072e045c0c9419784ea1caa0c9c17d014a0c8c159837903ba064c196835d1f3a16cc0cb857f089633744458c178e0e1b6c31a88a58d9e38843cc43238ea632cc19184e111850c8e3a98cb3182e1d3c191858311860f9c452827504e23762659c4e320e1305e3a986b709c21d3c191858307ce072a35bc035006e1a6a052c17d014a1e1c54584db196605f426d86b717cf0acc55346b782fa02943c38a8b126a1adc26d8cf70ea62f9c60b857c8d6f136c3c38a8b0ea61adc5e48ed7039529a62118a68926b05f43a4864b0c9a191449a4d0d8f9a35623d8c17d0e92192c32687b10d7e1faa17cc7cd161902960be84db05f22a2c0528cb380ee109c8828d550a8e037a5f3c66b11863b5c1f784790b963b1c5f3821c951f004c0088b9e85f305f465984db05f2109c2a1910485f316cc26d875305f22e8c64142f994fe16cc26d87531a1a2e8c1598e4b182e3b5c17c8a8f039532ce26d8a810afa1d4c60b8c838c9619345cf4c178ea61d3c1598ed71c892f6614d89e2926b33dc6988037006224d2052c0a50fae09266b9817c83971a6c34a82730e550296124817d014a072c325864d0f6216cc64184c5174600dc7b447b182fa19343258749150215ec860803719fa3da20e5c0a502fa1d4c0e58a7f0f621d3c72586bd174f106c7134a8f94fe1ec41f78575151e22963958ba68ed31c1c51841cb814a09240be875315021af43b4874d09c2230c0f0872b180a348c193835f1a32072a0f0c69703c2064c83c8f8e814b09240be86bf014a1d24325864d0fd616cc6418855898a2e8c01b803108851fae540857b218200dc0188cfd088502960be86bf0ea6215453f87b10e9e392c20d87eb0d36077c052485582fa1afc3a98a810ed21384461885503ba1a5c395826911492a6660b89da914b1db421882068ed31d3c2bd857d0ed2392a3f5ca7f07ce15d434a8a8f0e551da61f381170af31a6c63b8694849305f435b875304920d163eb8768849305f435b86450ea6092403b8079156611dc20f8fa1094a15e41a28f691502102c72d8f9d1a5515e63228f5f03ba42aa23bc4ab094e1a521a2c5b31f3a3c02124c17d0d6e19143a9824914fe10cc3d884011c961d3a124c19702222c5482b866e832f15fc1f58477196505f60cb817d03f31d440fc42458b0604641918ebf0e9d065e0be87550bc214fc0cb87d11b35065e0be85e117b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b42d7824f011210cc31886490c8e10ec1c38a3b148242f438286dd11ea22fc367844b0b06026c29b8506870f17d40a481b70b5a3e2c0da824f011210cc32485b109aa191c21d85af03260e1c54d88b4870f10cc3248743049e026c283855111c235a40de8677009a091c1c38a4b079a1eac1e143878f6a1ef43ed839b03d2080a189c1bd0405093e35c8645086505260da819309ca157427e85850b5e42540a48a3513ce29044fc90bd067a23d445f8a5b149228ec3828235135a123464e419593f2279c4cf896b126642dc189829706f20e1c1c482130f7a1f94381884110120a1c25b87348293064c27e85af0b0a06d42fa84d5032a2924044814919fa15d41db824f087d0ede25383e7116905260ca84fd0b5e16142fa819309aa160c0a4809b1492093c283414989aa06d42fa81750b06064c0ca8a4909fa16bc2c28eb5029235a41278b850199093e294876104472f4489e41958bea13540ca858319fa064c27e85af16ae1d5c0da86fb0b5a3e2c36282230ada005c2ee845d0f6a1ef425387db1ad20edc1da8fe50d82358c12746c58032117449684a718d115b62fa84d5032a160c3ab81b509fa16b4835864b19790ade84a8b0711761dd45934195832613f42d785f516ae1d5c0da90950df63e2c2c284d5032a005408a800f0136088c3908b410a0e1ef43ed8529076e0ed4144824f11be06745838b58832b13f42ba85f50eae06d42d78f8b0326135475a8bcb218a1d3c3dc82b70fb6063c0ca8d690d820a3c823869b18f610c406644fd8bea06da20bce9d02a61ef2144cdd90ec1086e02d845900de046a0dbc4d5197e35520dac5f5032613542b681b5081a37d439681cf082e06dc2bd86c508963df451d8a410dba3bbc54141b7881a0ab47c585ad03820d643658c05036e430c10d801309fa0a22362c5f5036a15b4206872d1bea0ab426a857b0afa246408b877f00ba0d6460281b70d891dfe08b869d08ae11ec3bf87eb83723baa3bfd02100e21fac3638eb6882f16bc58a81c8836b15b415685f5032613546fe81b5146a2c141f88c1b1482105c3bf8585149237ca60dc19309aa16bc0b98ff9210d2c160c981b5146a1b6c51684d50ada17d4272855d0cce29043bf8a4914761c1470888c70e6212dc64e8aa38b0a3872333c1931ba626f41f4c173183506d62b685f507d20ffc20484171f1613ec27f850d218604640da8316882f102426a90c1208244da1f4c56d1c3a3e2c2d6904107d2046458243e98ada0ab470e8f8b06b23014365858503262a8c2fa8bc31ba6199c20b80730e860fa463684a50cc63682333ccc510ba3b4c3338531188130161cf90ac804f30140134aa38bea15b46e9885f82e63eb22b6c5f5032613542b6840d154616147c585af0e5a217c5208a3b0dba314431d870511e623d461888bf17521b3c4e9844b0d8e160c21981191ef9217e2fa856d0e5a10345518f8b09aa14dc283885f036e046405f858319fa129c21f84410d8e00ea42fc5370ada217c60f8f7290bf13542fa83eb0a6e15b42068aa30b5a3e2c5e482890c8e307c21941b780f2103475f8417086606dc10c82b320491cb620687570d72217a2b6c5f503261354272855d0ada28b451a86350db61cb4520877f149228ec3828e11118e1cc425b8c9d0b0a15ec2be8a810896044455288bd00fa31546ac4c9d8c6a31446f988f5117e2abc5524aa389aa15f454081111ab11dfe0c98a4109aa1d5c1358c6d0e061c846c581170afa160c2c2844b18a22a8c552472d8326279c0b98d608d970e8408b8e7e8adb064c2fa8ef30b5e1b2c27d86fb005215b45248d8907fe42542d685b10b0a135489e872d15363c2a396c07900ea32741f588f300e233cc3bf456d832613543ab826b18da447439085830ada1cb2365c1930d96296c5248ef30b5e42542c285f509aa44f478080cd15160e647d64f018a52307252dc5f517851b2e77985f509aa154428380bf14b63c040c985f51de616bc2a88f8b1e161b2c6368743082e086478c839914953c6663687470f760c9c1a987da8d9712bc25286ca9e17064c77985af0bea1ca43ac8c6c9e0317d47798a5b1de616142d885ad0b5e064c5248d89212a1bec89e8909193b01f48098a4b0cb2067464e4a5b8aa216bc2d68f8b03261d5c6368721098a296c1d081171e261f6c536835502d63bfe11d83c294b709ac556801114b61102779c4d50bea15f4088857b15023564778ca9b11653bbe363823513a622f46188ba89db71b7447a88bf04693b1e32386490c8a3b6c4d088d917a2295a75bc2ef1ba9396e3b08e4b85ca295261fc7570d7230fa722c279190937fe81e8cdf0dfe03bc6ff4e3982be34ba17ac2f513792abe5c98aaf1a2538ae84a8b37160e1dd482a4e2191ca2a2462b4dffa07a3a1c7bc46cb887e110401c86ca9bfb18c44418d889bb30b946dac6af13c536863658eee9b3728f451b87051649356626a85011d6e24626aac4d50afa379c48c4cf38662086a17ac2f513cd313e627843a99672f0451941738f8605ca655c0c905a1086e159801104363c5c193437199be0dc2004c0090f19323e2fa875704c531be08a88b4987f191423b88b30cde3d045414bcb8c9619340374b598eea407a5abc7570e46367c59ac7b507361f6a593cc35146d2c9636d8e390ec12c16061850c94d3192c53480128643) (ReplayFast.packedGroup 6 0x2ab456b456d98f6062c0f4421b9b1227dc5ce821a886342545248c1c87cf1d5c19c43cf8d5e3eea1c4c7c307320d5c3dc878b0e8e339453f8b0c86eb1ca41ba8d8a870f0a0c70f4375822e0e843de87451c8616cc2be43118e0a076461142938e423e82138c2a304d31abc31a8cfa832b2f746064175833a293208dc96d1caa274a044c0890bea136c01481e102f902262fa811b145a1d641498a410112136c1cd87bd0dba367c51d8029142e3aec47a88bf046a112c2c180f90e063b7c476884d195223cc618863b04d201e403a8c771752274c07389f91c4a3ad40ba82a3041e104c04685211b7a19f4218819511722922073c07509b60afc381807907d601c47b382b308263734524867c8113046c50480290526285c5168a410b2e17d43ac8339073e27e458d88ed109a0cdc1bc82a306220ba407c89bd09b6160c1cf827104ea282403a8079116a0edc1c38ad70a3a022417380e70f8a274a19cc7db0f710a4e3ac85f505260e6c3e187b88527046c1498a090bea1d6426d807500f20afc30285210a8a421215fc01716f50a4e08d85f5079e279c1c48d6083ff27bc29589f2823700a415f81ff0bea2d5c3ac811b04d201e403a8c77011213f426d82930d52295c4728a8906ea0ce456b841318ad0dd60ff85f500f20afc03a87590236136c75a8375116a253449643758bea136c3ac8b7a852728f48369111188228cc5728f94847f27bc4f989fb06ea2c2475d41ff8bea01e415f84fd07ce03ec3e18a59057e17d41f380fb0f8607fc4728a8911be22ec2fa80fb0f8601e4044875909b601d41498f6118ae104c5cc8ad7089622cc19c823f170e08d2149c8e51512237c45d85f501f61f0c03c80890eb2136c03a8293105609c41338f610e0a315c2098b9915ae1474225833901be30d4073820721a90a4e2fa80fb0f8601e44728a8911be22ec044875909b601d43818f6118ae104c5cc8ad70a3a112c19c80df186a039c14990d489fb1d6426d8529209e148420c860487cf1d6426d82bf00ea01e42fa8d9f0e4609c41c383218c0a108456b42bf87ce15d42fa839f00520c843ac87b90fb620ac03a870309b62a2c13582bf09fa00a415f8c3b11be2c1c75d90510f1e44f227ecc3b11ca2a243548d890ad90afe15f905287cf0c841cf85f50aea2a2c135807507ce2a5c3ac87b905de1f6c4e684fd0f1e341a27ec4db145e28a470888b109fa315a190c39f0bea15d4545802904d601d403c8a15145628f483684db0eb214ac1908c4111e628cc5968ec71ece2dec81f90011c9515d62fa83cf0712292a2b6c67d09fb104c7b344fb94fe408221dc2eb14050fa67b086a51f750f9e3548a2a86430c84515421b843628f21c4c39f0f860d5c3dc874707110f3e156835d0713009c6028a7e870f005c325869f09c20f9c75a4375987627da1b8ccaf13dd04de1e283cb06aa3ecc126813706e90c8675d8a3c84c70fd43588a791a49086e6198cb283ff1aa47b041e385d627fa0e7c6c10bf106de3c683710f1106d61758d8a83670edc2c1419387360f2a0bcc6e913a905ce0268f7882931ba431988d10ee904b651b8b4b1479046e59a87bc81df1b1c0d940a785ca3cea014c19309aa00a42d285e50a922bc42bd80a7116601dc26086250c4e1f24096817914a23f72053ce3f0053064c26a85f5036a052405380ef07e210342048029146a3624524817314761b6c52087051be632242c288a71d3615ea077c193014e03bc51d8705036a17d404481491ba626f426a84e50aba199c52081ff212a28d45248e111162231c1748c5714f62ea439887331412123c0e689d304f232742c282030afa255448c82c511c20f0a077c149032617d405387571ba626f40e781b509aa03bc52081ff212a2d5c51a8635023616142d68c51036e23d43818721117e362c367844b070d046e0c98dd3137a03bc520875709aa15ec2be8deb12aa24644708f7f0f721ef43a787db0e060abc1618e1111aa086c1e188c708361a7413c828f190a1a8471340ef83260fa2053c149036a17d408d875900521034204817309aa029c2d88389223a3a745718eb4814f103426a857b0afa105c0539083159e25a2014c193081a10240b98b570df600a46f283ff09aa0c842d884fb01de33f42ba88b30d8a0edc7c89083088e437408ac1f503c503be3ab84d50b0603bc08a8bcb169a01ba077c4d50b061d5c5e380ef21c2098a190c7570af62e3c459907707460c847d982b1059505ce6f284d50b5e15f42bd8de31bfd046e0a481b50bea05cc08d81ff839e13541e7808903fe1d0c54184331f1615ea0ffc089039e13543b181ff1f1616b40e084330cee191c0268c4e83ff13542be841703fd0f3e3ab8c3f0d7219143b18c8d12b21ada08dc75914b638742d68173036a05240e785f509aa0e2474e8ae31d6a046c1db8f668713064c26a87b50f7a1f6c1da839b073a25a43ea897d00e6193c4ac43878b0604545e58c8d0e9e0abc21d41b783262d5c3ab81cf09aa1ed43de87db073a0ed4534896908760f3c49c41738292374c2fa885e8293064c0db85f50292103451a83f10db618d40da8173217a23cc03e8657178629220dbc149081a0fc40c98173036e161452d8d891492425489e8a63202506de0a485f509aa3bc42bd41738bea064c0b98fdc829306d42fa819309aa05240db85b11f16)) (q (ReplayFast.packedGroup 6 0x122e6a0877888af237c4728b0715122fac3bb8c23146d109e61c842380f201d4146820700d60f0a202c0391ab6111c222817108fa0eee7d98ff500bd039601c819101ca081c1dd83eb8a8a356a072c3eb0e8e0b340d890e1007205dc0b580e50a8a03ca072c03901ca10140ef869300d212f4223440583d201e428d879e87d700e4076850f1ab50f9e3228c9e87c31b0c2a78f72876f032c2a98f8301ed0e262648a2686fb0d9c3e6878a86eb1f2c3c5878906d316f4743433989b605f42f0895086430ab41658ef70196092c02f431d8c8a355a122c02704890bd617889ba8513078c1758c2d140509162f9875b0842072a044c183091a12ec0d6882f10f900a631a868a804f0224013876f004e00a449a4223838219c2073c4c11a35037635d8e76804f009c06e80770112179426d8d4d048a2bb206ec0e701121f2401380770bca0df408c80dc8287082c76f40278446009c04485e51b16050c1908d4c8287009c1118d8b01121f243e08a0914821b7407380f9022e050a13ac8f519521a8460c86c113a5088e04485e504ea088c1448a6f15d90a2613a80270112179426d87591a9a0c842d8426385c62762111c275004e02242f2822309b61d646a6826315d909d6013827501ce1d6426d80890bca0a2420b85b10a7a210a144c0e70eb2136c04487c90bca323c2d88151167215047d6427581ce1d6426d8089004e179408c81170b62037620e80dc84d71bbc6bf42638b62091647784ab22022b5c2c185411675088e04485e50742045c7898e430e8a169c2be40278112179401381e19a9a09d4576415f897604fe143884510f9009e04487c90f8204fc5208a090dba039c07c802702870a5c4fc40e78eb2136c04485e50afa06cc310851c804f04fc04487c114821d643e485e5073e09ac4158a3b0c76009c4798c311752039c4e94027804e2d9c1568e3c827f02243e087c9218e04fc36e8f610c761aa40a188b111be315c7b18413209d050e0448b0717663144225858521d504fe26d80890bca254206ec75909b602242f28ad715aa1472013c0890bca31445b385850662009a044c029011205f42fa84db03c102362548a18811303745168029142e088c520813f05123894225808914763b6c75d4089848a04fc14485f514de1d6426d8089011a31a47fe408d8052037450b8223145a29042fa84db048a04fc1448e2508ae01dc75d88f70fee23d445f88f3014601f436e8a6f1056112c3ac851d0a522b5c1bc848b0b2e27e44cf896b126628d431a8c351ece151436a870b011a02844de8213041e15f42e5811f1b92057c30b86130e5e12e40a18d2506d2428c131894485131074122c5f5011203746c5832110561c0c0148a17044604fc1228e250e52112c5168a411d7623d445f8aa5187e28d2122c0dd0bea02246c58321105610843944223827e17d41118a6f15da1f0c1be422381ba17d43ac80891b160c843dc87c314121d6426d82ab210904fe09f875909b617d4636822300ee12ac2578244844717d43ac8c6d011215d209fc0dd0eb2136c04485f50712282409f8bc904460f9c56b828908ae116c7ce906b19820f8408c821d0a1a0c72144c4db0eb20f9c03b82458b0604647b3422389b61d645e485f5011203746c583eb06ea045c46a858309f622cc127413f8eb2136c09f8ad704461f7c6c5838914120edc8424223871228241d0811701b62c8417a413f827e10741ba413f89b6109c2128d8b01f7045c45a40dd8bea03741228a6f15da0df441583b501f601dc3ac84db027e2b5c28e85290446151459d8f55131615f42c282cb1cb6237c5838c5120fd088e2fa8245044603745378de08447037412285f514de2bb41be813f09b61d6428e852915ae20ac1da80fb00ee151459d8f55131615f42c282cb04460a22122c0fb01ba01dc3ac84db0bea04fc25385f50eb2108c07d80dd06721d6426d85f5048a2f2422d8404894f0e645458f66884717d426d8759027e108c06e80770fbd108e01484db01f617d467b80dd00ee022473684270e4229a41cc8c69080b02242fa802900e62a04335821d209210141f0413f883a037207dc0fb21ce03742fa813f06fb29bc1be413f81f6439c06e87590bea136c1f3813f0a390f9e3ac84db095e129c122882a81f70f9c06e85f500ee02242118a6f01f63184415442387ce037403b875909b617d420e87de87cf17d406e84230f863eb41dbc4db0eb2109c2a2851c856f322c4d9852b136d0aae06d8dc081bb17d404484db0eb216c4190882b01ba1ca209fc5451f59045656e876081bb136c2fa802901121d642d88321055634c441583b701ba19142108e2515ea44740a886050afa006435c866b189a1a6c22181150ced03761db85f509fa022426d87590b620c84155802907ce20ac381842101ba389457a8c830896052c06d81510c0a15f422c85850b960adc09f813d11be0a2468582d1078607cc56645dd93ea27ec89a8c408643136c0ab815303662b5a155c089105617d439483b709b60c84044882b0bea1d6439487b90f86136c2d8842505562bd22d8c00f151d0ede26d80890bea0fac2d8882b076e15d639485f50112136c1f585b1105600a41f38575022e22d42be80190cd630aa2d8c75907423c5c0098b9e876f17d4044882b0eb21ca42ba811709b6160c1db8af501b60e247d645759c76) (q (ReplayFast.packedGroup 6 0x3e2a180110026003c01b8e3b0a4a01a42f5885d0aea211c3aa8ceb09b626442b6801b0b0e17343a6831700621dac3df8cc5034a184c0ae816701ea3b4a0d2c587062e228444f80a3160e0b1c4868bbd01560cc416581a48aeb329c034c0130eaa003c0088ceb09b600dc71d85250c0201a4723884680d3004400780131fc21d5438380371c76149467584db0c0215b40188069157626845ba8899196a260436488908adb1d5429c84d319d50f861f088fc862f004c294800f002215b43aa8ceb09b60c5c3b585750c02329c4238b0105ce37522bac56d0a52004c008800f006238ec3e8861f108e03d45bf456d9b1642840088013001e0bbc448851f85e20b94769800b0349146e2a485b9149d145e283848319950f8e29e84210a4909ce3ad8421196a300400c83e312e21a6c4a882731c81144e3eb8d728a23286c2cb8a448a1f1d6c28b81590af113ee63c837d19be038a279c0b309e112f62108c3d1c0612940e544af9e9e1a6a256c70d1e0d11c622787190d9d0af63e8855515f1081626b84070a12013433a4127931e009c4d34091960e2bac264890d0eea13bc11b812708e21fe43f4804b1032218c04880b9057a1904102409180060244329420595d6373c10287dc89171214443447580b2171a234ca450ba2289222bc9610bf510d67408d45223510ae50f86e314491016505858f13fd0ff65228b0b0f2d0f963ba877908d204947c943b38a72343a1afca7122361e621a2c5851dd10c661598344858b42bc02f429f8dd62f1213bcab70e6618e411781ed128908fe7738a16843f35045128a2f0b0e286210dc78b0f120d7c66b4205853e07a63218858838f3a2406487851d0e1024285419b8a221bf2072ce710631035e20d8401088501ae02f8b151891002e2a2800a806b1d2c3a683ee806700e42b68206801700cc01c80f3170a02f40b5800b006a035c2928419062d00d600580331f85002e0358033007203cc06480ab172e002c69984ad09461a8436386c10d92109c22083f10bfa42fc6018c0f0a5613cc2648a27144a28842498a1e801700cc5c2816b007203cc05e80d71d9a00e40198b8502d6035c5cb80f3017a09dc005803481af06c47f18010806b01ac01c803301e602f40648b970036235c393803511b22b342cb80d70d8e1b2444c90f311a9035e66a8cb48017006426e87272022148c3ac87550c02002c1029009038d01ae0198b8502d600e407980bd019209dc5cb8367080a147c06b841900d6017c0dd828f18f60b2436086c903d21d34213821b0c01035e06b8033007203cc05e84050832147a06bc0330a4901ae1fe8441097a39e423f8790806700e42a280d701ca1b2421380d901b609dc0358367080a00cc20c84dd043e34247b382c90e8606ec02f83fd0336110210fc54501ae0394364842706e609dc03580d9080a00cc20c84dd04360d9c06d803903d238ec300828d0f9e41a20f4c079094607a42208e191aa5086e1b387c318f2326c3c585eb01c7121c2e2406b81c6151407286c901ae1b1c1b980db01b2109c35082b9007203840f58d890df601ac8a18033047e06c41f88435085622ac2088fe300ba38ec1f283990bfa0b1410f8f3709660b24263870306620ecc25788b104361d24485421b843626121f2cd89180642fc39284b30bd2303c61688df166e38ac6a08e2c858b17f464d406b8a8a09dc06b80e50d92109c01c801908321374035819b08820ff47d9805f0376386470781e884ef0314110c1711ab5066e21a83ef08ea127c22f406b89ba106406d80d701ca1b24213854500721d0c3a583e5057e11042518e3b00d60e6c70c899d0c01038e07286c901ae1b1c1b980db01b2109c35085450072066c11f80190832137422084b508ae016c02e84c3097a11d408e8e3b07de0a3453990950442038c6ad83c306620b1410081cd04ee122c4798c31165a13ec27e8c2d212d13f653d8a3a89f726b450a427794822864517852b1b35038e3a586310d42038c7ff82cb033a07dc19882770e0613ec59b8b070cb2122c51b44fb918e1cc2257cb37160e122c71644578a8a115c6ad81710775115e06280e3095d08fe8a1803303623f8c71d841d088212f4877419b81b6036406b85450072066c0718171047e38ec1dd83fd006606c47f1423f80f208fc00c83fd03d2386402f423fa2863e120cdc37301ca1b1c455842b086a0fc436480d701b6036421386a10a8a00e46ad80ab018a12bc02e83fd228633040bf81b11fc638ec0cd8c03217e08fc3e98c0f078e14ac616835109e617745c488dd0e76132426588f3144a256c4c78923200638a211fc5e9083d066e1b98ac30eb217f47b384b316c60b243a484c71b12425410f87030662066c79a81cd047e115c83d8d411e1d109e013800a883f130c2208a530c4d10160d882af06ce0b22072c0db0a8a107c20280e5083a38ea072c545080a03941468c7b0362036420c85130a2e2e7a20fc0d70a8a00e406480c501c6109c660841f08321112213c019036232445c58011083a32d220fccc107fa3ecc02f828f084d035e2a280390d823c9425580d71c76107c2028447088a032466084a50802300459f40d78d8200e4792854501ae055c0b5806f1ab6106c0628447088a11f4257cfb317c2017a255c1df051a081a0f9c1f30d3512a620f84bd0885129e874840b192d) (ReplayFast.packedGroup 6 0xa42347c6bf17a517c62f88010856b0ad4037448980320054244868f0ce11b1626f831c8d6f1a8c38790430e611a963aa854309be148234fc2ad06591a5e7528b7289bf137c26e806e8d271414241850683130f8450d40958c660fd40108c3109922d143868811202a1e5c0c488ff1206214445d8ca91c2a020404a87e5106a1b6c8148aab14ea23ea2c6c1890d4618cc2c6859104ee3a5c349865a84ef1a8c72f86ed04ed1a4e0c4829b12890ea6196832702a60ea2345ccdf0f15188e1d0839f002118062e88c5e8b770ca4672813300bd0ff61fe8a3c826b04d40bd45798b123934694452f873a0e6c008452389b2135c03787490a1f103407744779482290c504913313f1107e88285e9082340442879104856f1ae415b414b8296189a15bc06d0a5202647f74275819616ec282409989b2135c03781b91bb501b604c84dd09be01bc460806c82af1c1c4e0406d8a5210843ad80990e92137426f806f08221b040508d0b09be137403784db0e921d6c50b8a2300da0f8c15b88c1146a104420f8eb30e063f1436d843d02ae28247d78a4104ea330a20fc68f01be055c3de42b789be137403788c109be137403787490eb60adc208ccb50d36077401d42b789be13740378749056e3acc0c5809e856f1d3426f86c113a600ec3508a4300da0f8c26e806f0e921c0c23b8a41056e28241428411088212d426184a51d0e14bc39b841f118a2b84291452f8f16188c3c8452382ae0544590835e883f004437f824b1a0510462088a53090a107c3c8814b1fa911de51a84db1446285c26e86e90b1e330c43088f311ea12d403e8ca9088230641f8841114a6282432f805b1ce6067424e443599ae18943c484810dfd0ade1b387cf16aa1e2c7e9817319ad01b626f84dd00de1d343a4875b0b9a17a42f685eb002215e4335806d14861a8451a87031a06067436d863516c10266050875b084214a4291910502b2178404c80de81430adc886409981321b0429484210eb644142918159002e0ac400a866b1249026629484210eb644142918159002e026405082b10cd617343298cb50c6200ec34b81f505963f2c19884b11f8a00440cb860104de0cbc34584771f663a1c21a90950a5e1a4a23bc68b0662130c6b283f11f5a2e5423b890111fe01f45838b6720a91a2e34589f88d2f10843ad85290a460ac4629452f8a5e078a349c9c1151a26fa345ca171486288c2648d928cd7191435c86528ccf092c0e246539a4615e204fc74d013d19063ba8a448c7328e451485d1143d138676c892a83fb0b1c2c7877c83e707f40f941f7872e0c9a0e5c69503ee1a7a060c397002101ce005836700e6072c1588b9505920304125805f090e2d5211fc69715661caa0e5c07306ce072c7658b55090e337c1dd41cb80e601c47e98b54819f1d6c5b240738d8201ca056c4e309c201ba039c75b0f860d9c03880cf12d208fc3a582b100e63b5c0e580771a4602b211fc36712d21e043e787c31a1a01c436c8b9505921d3c18e80ab025e067412586310c961a9c67f8cc1222e2d942e68477120201f40518639145a26f411f8a23142e14b44a4463994ee418223bcb5d2211033e3a4874d09be3dd40678b94858b38d483041df99be027437f40738e960abc15888c280e301cc101848508f6121c16281df06ce01c416441df80e6080c24281de858b030c26c850880e306c4037864b09ae3232037c06f00e1080e68f8fb30589077e64b86fa80e71b043a382b1055e1d2c35b874d07fe325c0ef86ff049601ca0efc74d0e9611ec64640738dfe0a3c10181df0836323434a84770e56009c22f407180e601c4008461fa12a23aa30bca1f0d62272a302ca370d622752191c7c9064517ee2fe85ff0842073c00845f98a92293a2fac4c91df9179635e8ae68b9720ec476457580721b1c0df8f7519223b745d087470562100435b456d8bfe17f400844378b721e321b0c6c716a10c8610d8b150b7e0d843c6426d89062e020f0cba50f6e12c43dc41b5890a14020c6c0a5031a00540f087cb036a09b41ae82ad031a026c165426d855a0d74196843700b2017412085c5039106d60c682ad06ba24fa052c18d03c21efc052856d15023c346648dea831b0634156835d04da07240da83210596033e66f80ce86430ab41ae82cb04da072437c835d036a063409788c1086d06d613681c906ba06d437b8320836b15d413681c90a9e1bfc2428d75036916c62a78d748aeb09b40e4835d00ba0c82136c1e10f7e0634156835d0ada398c1368f4519b109b675c8f1c83c30d743c6826d03c2009c2b6c5af014909b61ae878b0f1a121c15680151d72017c353809b12c907861ae878b0f1a121c1568e6304823ae402f418d855a0d7477282c90596021406280bd03c208f402f818d0f16121c3c6418d855a0d7416580bd05923b9404280c503c2063411e87cd0f7e34e4156811d04da0ea463541e1855a0d740f0451f865a0da61368317831a34b20dac1b5055a0d7416482cb1272013c06581e19f4a34620dac2ad06ba381485782cb0186032c353811d00ea054c10e8d18834b34cc3cf4167855a0d743c5878d162a1be409990ed037210da07ac6e91a5101a62f581e0806f0db43c540318db6284a008c0111baa003c1778d8a80371f0475783690f15004e1e983fa80230044423800f03690046007851f1b15)))) (q (q (ReplayFast.packedGroup 6 0x278c4e186b111e62cb43b385290ec2150c4f347679b4e1e5454989c305ce05044ed87458fa2360a1a2cb37160e195c3ba83f1068902462c780908e531d642b680d105560042329c53b1931186608b8a7284cf099c008451d8bee17cc00841e9854a07a206cc75b0ae2404428e80db01b2194a2b8c75b0e92297426f41518ae2054400a4571a272054408e448b8e8a2982131c263001a27e417282f1228a276400589ae84c715c4006c00d0d7a122c131800d0b1b1d4c2a18d7308421f440d280230075122e4f68c4304c7302400642438842136c2f09104801b2ac400640b38c8e01ba006c24301661d44440800c8487090c39489f684872714059800d01160bb44d740b393ee1e8c4fd80b3014a27c2059c9f70f4627ec05989f30eaa003412187cb0a961d9c4fb86c90e51090e2a58aef016b1f2c2dc854b0e8a14043c6848b0f1102ce4fe89f70f4627ec38689f50d4600342e88797120230c405987cd0a9e2be477d40b393da310c4fb89fd0e1a3dac760400d8c3226bc0be80b513fa27dc4f789f113ea003405985290eaa391c57d8242816727dc0be89f1016a27f430c89f513de26bc0068263135e27f44f784c913ea18cc48b8983129e1e8c351870d13f61f2c3dd89ed06be3c5448088ff120601f40518c31102224446548b45171a163427884ef0166012474b47bb9f52155449f400d93e617444fb8633122e253c88f852d0ba2161c264890111fe2414006885112221fdc40e8e1502c62494084461982fa02d44fe89ef13ee27d430c89ed1ed63d9205ac0b509f7150c65340b582fa27c44f784fb13f6163c3a889f713ea399c14a86a311ea32a42a18afb016913ee3a8817d13ee1efc0ef84fb15e61ca64f6870513ea1b6c47589c489f727cc3a889f509f62764394882f110a1fc444d89c50d923052394c55b15dd18664f884c913fa27d4319855b0f461a8c38689fb15de1f347d48b711e122bf44e241df8f8201a40ef85f10c321ca44fc82f1135e1dc62ab84c11e6d149629e8f370a3a3dc429247298f821d4458f46198f8218642f8852f0e521eea30cc5f10eae2d0421e888c83bf077c2b8c9ed05d627e20efc7c103be1dc44fa41df83be17ac5ea41df8ca21f0430c8cdf03be06dc3c68e87156a12042aa8e7483bf186432884870b7201342b889d9156a077a2b8c5b90ea21f042b8461986ea27643e087890b721d442b8c29b03c22e0c01389f113de13243a889f719a633346be89c50d921862222c2b1059d09ce2a1875515f600ec6b98c3d0d7a108422281a504e618742698570927f2bbc6538ef489f313e40dc80c2927317b406d83e2925b0bc44d749258bae3b22048caeb01220b1a485c5371e91241e1fd84f48c87190c36848fd8f921cba038c0711ced23be0e0840b200d1ade11a855f0ee909de061874e8093012413b45dd8c661ada0ffc1ff0bb923ae3198eac856b1aa415a470f8d521c3a20bc155082d23863578b2488e318ec23842bf89ba0afa089c1131331058e296816291b31a8c72f44d989be446226bc0ad21810c46351831081a3134c54d40c389ae0342037c0c300dd043e087806e8227044c03740bb817601ba05fc0bf00dd02f605e806e8233046403740d189b201ba04dc09b00dd005e00b80d0823b005c08e4015802a047206fc01501bd023650a89ef0e0a023246bc9cb0b1e272246ac41d0a8a1492468c587120d0ff623483fc91871aac5a748a1879a22841e345118a2228c215ac6ab1ae2274a159c2b305691a662008698917305dc76748b5890e0f1c1e28139048e017a459c36700e61e2a455cc79090e1e2a450c2671f9922660648c791f563db466c46018b12180206cc0d91fa11a7642d8863106220143ee804b11f6174c268858a881313547c585010a0a37a4204869c9123032474f44e38e9624fc44840cd89aa138c2c190830199138e271801700ee31ba3b2c5550045092612383cd078a053474640a5814a05f412488990eca357244cc0a5196e05f2124c0a504912246325864d00dd16c62128970814b02942d88de518e902962d782f9112202944ed83b31b4522462a780a50b5e13542808de91132044444882df13c61d8c1d989c2913302942d784d5004e27ac2a785011bd2044408c889114722c044eb8fed0e0a0ffc51f8be700dd22462078b151f3d21ce7cc8cd90df23b8a42fc01101b6149242ec5eb15d9172e2e585688ab31564505484793b6232c4f1462b8c562702421c6f1068e3a8a420cf43139920e66108a9883bb0774566482f93e227bc4d78e8313b120ae2278f968fbf16f444347d59442132450a47c5943e132450947ab939613244e441818302286a3cfc5d11b251dfe500837f13e102a6054806e8efb18d44f143898712286a136c26d0f1117963aa85e48edf1d443e388388ec70e044654497892e085441b887300ce176c6b5473b8f720e7400845bb890e01342dd472f82ee155c31746958e0e31ca257c4af0d291cb62058e868c27184c71c86108e4f2144717472586ce1c663e787928e1f1a843558677037e274a345c48d1c61038e3c680e30f150dbe1b7868a8dfb031463f41a5834a1e7c28e852500ee3dc2158c2af056201ba365c6cb06da0dbc58a86fc8d971f0436546fd99ae3aba371c0270f821712365c78b0f1a1be466b42238df2088a2f8c5ef0be10a461e383cd04ce) (ReplayFast.packedGroup 6 0xd2e17189b4860b017402c85c885fb0ffc5fb8506857702b46fb84d6849f12dc2e7861084631d3474284de83574204522824f0dd20bf446f8b070356144432041ab948a093c3748a3121020bf446f8b071a52289c59b8a4303560aec26a8a450dd21abc29b86350cae0fc411885008577290c518853106e627020d5d081049e0bf44728ca911be290c51889eb03560c146cb41ab948a1ba458389eb09ca2cdc52186af134e24ec1a581ab05750d2e605865f0eea1ddc31b859d0b360d2c69e42bb966e29143748a430d5e19444d390a51a4a18d415d430583d629143748b0713d62cdc52186af075a269c49d87751a9634942cd860d06d90bf652186af14621d846168531143627041b99092849f291436e824e85f7030c29b8f891c3a141c4ae803b00de017c20c848a849f28e451884a70e2a093c50d8a4514862f3c6168c3b0d6a28fc4eb8c9720b1093e51c84a7148a28c41828a271a5223cc596824f0a52134c70e895d0b8e1b5417d424f9462290c5228305144e34a44798b2d1472129c52b8761147e1ad46cc824f13ae3f0436a805f0a460bf433b895c85f701745218a311b3228fc52b85290a62270470e8f8908fe27ac17d88028dab121c70e46778aa22702182ca390e2a129c5228a4309aa19dc3e285ad0eea140447985290aa22cb44e0830514ae1bca33bc4a7148a290c345877516a2366433b88f311ea18c436a8a3f186232a43d286a90cfe1ccc7c581ef037a275a3e2c4a7148a290c38087750d16093c219824711e623d451f881d0c6230c465486a90cfe1ccc0e681ef0626275a3d2c4d50a0214a448c866f1b3218c43238649147e026c52b8ad90b011c562888a39094e2a8a379c2fd1f811bb63b08adb0e711bae33784330e01129e253840d0a211b56322881c894f29148408a4312120fc42068b2d014628c450d852b09ee30b461d80ab0d6a28fc4eb84a720b11a2e35c84268197032c58a46399b560fe2302c5d311a111a620a84950936159a231c4b70e1223821fec05f04963bda1c1c63510021ff441b87e507a630d436a870b0429087e2d281170bce2ee20e8c0bf0a0d04b604a812d0fae36fc22b412d825a302404a8456825b180c04a8ab1001205f42ac8c03043e1c1c3cb890111fe240c6188b0710a232a41c1893712de268c4ea8a37144a28f4302812d050a30640e887370dd61bb424784bb10ee21e440287fb0b2203f470a43839e4209ac1fe8997143e28cc4e7892b0f4a1f142c786ab10861cdc345856683a3074438f838319b50a863798a471fad087e5588c03001202542ac817d0c0611a431c900b13a22884497899b12ce28cc35885db0bb21ba41fe88f311ea23b40518ca9107630645a78715100a299443b84bb07ee118c15087d5043d18e65588009012a156424990d288d32ac4004914f012b3aa404a43fd89261ba48058774843f236c27a808f1ba102560048ab115d21af40be87bb08d2087c6078c030d4242545af8a37144a28f41fe8029012a2402234cc0f0c721744234849314411eee1b387cd0d230dbc071467396f2330a2a5cbd708ad13fe261840b089104e609c829087130e2407a44bd974e0ac2245c47f08810e2655388f286eb032427f415382a600520dbc7d1028105ee5128a0113961ba448e40b5908228aa004c00911ea32a4479807d0ea22c044eb80b514721ac40bd8a45031334940f88c8482f72c043aa854302f502d658089d7001223cc61880b5175228fa05acb010eaa385c01d86c30c8a12f2004c7550712286c339854b1c8e22040048a45141a06245b3834714721b6c3ba81290c6a19cc3018389134e24ec4b9875113ae222c35888c9118e01f445d8d2508de2a940cf87f9112611442b087dd054e2042004c1890712286c3398375111a16e43e580b5091600240db43758ce60e2450d86910b721f2c245843706ea121474346918712286c446867283130e240c446738712286c1f083890ce6291436e8a311436269c49d8751147203d45e08a270b0a16742cd84d51602275c358854f0a020fc45ff88a7166e2a844638aa51556383464287310896200402584b7106e21d4229800511f60c1c348467396021d545cd817b95de39f20a6c7cd06ce0f141e6814d1b2a05ea1c4c7bb071219cc5808755126239f2339ca311d7629121c4c4e5126a1eec3618a390db628c4272838918ce291436489d70d7a28fc33990e3031a00323ddcea9160239f23a8c7bb1aba1c1c40e87bb182a1d4444249499b123c423a8c707103a1d443dd8b6c910b22143828b0120691fb63f6889e927f17ec5e14925899235ba48bc64b0c9a01ba446c54b0f961daa442c705140d092666c804d049120be2a58e46876f154c1db8890903b1c1451f47bb8d7a1c1c3648705147e13ec8a4476994621da453847a38e0e30d23b3c36711420b2227fc20503822c7428382cb080e0ac2102c2cd040a0b421b6c7310e7208bc12c87e2859f1c1c1af42058e960814158413199b20db409840b38c9202ca098c5c319b22c540e08131059e1d2c15884070ce904c666c81c10b862c5427f8675026202ca335c75b1656151406d866b220918963ac8aed0f6e0e7c2b643bd877a0d1447f447d80be3d34312847d0a010cf6198833d064e00323a2c6e9195d09863ca8a9313c61ba43b382610f46369c3a281408f471e5429e81408ecf)) (q (ReplayFast.packedGroup 6 0x1514015803d0016035c01a89cd121e038413389c90a5603ac4eb802713961eac07889d502f208dc616809111bd08de158874b0d4212f445486ac82f3161c14c86d91a523bf44798b2d185a1a8425e863b13a103c601383670f86038c2738171114103ae0058267139203ac4808b2d185a1a8425e8c3b13a103ae15680eb138900d615882ad0e9a002c0bb855704ce272401a83311f660d941b382c313aa03c47328d7b13ae05e44e585a7174505e615689c5121a23b457080eb846e2eea01ac55704ce002c01a817701d605e43e7878b04d70f34123829084cf0ac43a682438192324a0bcc00b1396155c0bb80e1075a27240bc89d711fa1f24182829082f30ab44e282b9046e2754264858f02f108de2e68d0882f308dc5dd40eb85620ab4005875d17ca27540bc80eb00b6169c22c8bf882f305e44e740eb880203aa0bcc02713ae155c249824313a100d60bb800b055a27143ae84b5098613047d98035139e046c13389d704d62f940bc869484d7130c00580350e22017c7d984c102ee09ac1e683c711420a2c12382d100221e2c064815b060a05b2135c5570c3a3422133c7470f9210f41e68267078d00d626084c305621d2c3ae88e9080203ac22f86eb085a00d2075c74b0d161baa06bc00b06e6272406b85290a5627340bb80eb13aa0b1c21389d704d6090c2f089d10c4e124c26189cf1f663b12135c00b01ae14a41b989c90a5627340bb82c7084e275c07589d50ebe235c15a8627096a130c7d9826b1d8a273a135c9d502f21c1c4304237807a2754487890111fe028c58388510ef21dd413585690ace08dc092817907ca1ff46c98107102e34ec1ee80b9120d0ad600589cb01ae14a41b989c90a5627340bb82c7084e275c07589d50b9a0ad4005837301ae14a44e4852b139a03ac4ea8177058e109c4eb88d70b9a10bc3af83c304f22a52217c37918b61e6a213c7c90bd618a2163c0d700160dcc4e4852b139a03ac0bb82c713ae009c56187c9060a130c7d98290858f002c06b852906e6272429589cd01d6275416382430b4e39444e88fb30926273c0e082c8858f002c06b8373139214ac4e680eb13aa161462c800b06e6272406b852b139a03ac4ea89cb058e16143af8ae11e0a002c07589d502ee1c1c3cc83791c8a0f0a163c33106a224344e28a6b11d90ad61988351121a3a444e241958bd217b400840eb82ee002c3e7876681af002c06b89cf085e065206bc00b085e0dcc4e4875d05920b2c0dc81c10156031405e90070c8e035c46f88e511ba2bac5448ae10a62451407589d1056a10fc213866913961eac16384f113aa16140e4443f8802191c0358a8313aa0b1c4e58c57015a37e2075c4010c8e1ae420d8baf087e03ac22145318a6236ec4eb40d78c8e1d8452b86a113a22ebc06b80eb0d3114c615180270f5614c44e8885314ad14c632386b908361d5c257442f86e610bc7d9800b06ce2754198853111e62cb43b086a119221aa432089d08a6327243bc85850b2e235c4e6817709861a22217c00b06ce275419889cf0d5e1672139c4890d35036621086c10ae22542016c6c10842151406c402b805a2ac4015896704e600ac604896688231af4604858c805700b40158d1d128e00ac0168dbf05da250a016c02d12d500be3ac8351055a10bc663856c805b104417282eb05de252c4a9800b128d00ae016802b0d0225ac38b894b0ea61e944b1802f0f9225cc38a88b710960bbc4a3878f1e56253a017c6f3005e257c71087530e2e252c340896b1876255c1b989430a62295a3d2c6f30ea61c5c4a5868112d600b40178b49151223945f987b512be30ec29887a48f6b1d4c3e787c912de124c4b947a592ae0dcc4a146f38d021bca3a9c9530d020bac4b547178d020b944b54715805a00bc354914c8d032ac44b1868112e61c54249896f0f9a0b7c4a9471592961a044b98ab112c600b4249870d168a25bc54487cd031a240c4a98c07129d1a0655889630c6600b401780270f7e07e44ad896f12be1a8c07a88f318621d4434046f38d5225aa36ac81f037a3362252c1d11e911046178894283a3192432381d083171ae4322875b08422cfc34d843f1742062c25284df082119de1528f50816b02d44f043d78e2e04341eb88a48cd71a843378a4880c701d41d4403d807a25ec0318b01133d190626f84210cd518de29b840d0a462572222c1310a12103c2038e870889172636381bf05921d2c2ddcb910561049e1ab8747161a020e2dd878a81031b1c7b940658f82086a030c6c70ce10106030804080c70b9417882eb12fe25dc4c3803d001625ea030c9950362030a020c0c9132a06ec7e4403f851e403a01ec6370ea2020c4d18127134e1efc0308063007e019401e80410b92318c3558081119230c458c8c37100d049e32081268cbf17445ae464180c2018c01f8065007a01042e48c630e1a1aac04088c9186230da041c06100c600fc032803d00821724631808303f21902041c06100c600fc032803d0082172463180830c83269c24981279562265a041c9930f2a049c2c4806100c600fc032803d0082172463186ab01062ac440386e90ea221822e4c6371812172231bc2ef133d172617689768b8f1ae4338459d9a4e1d822cdc5ed1ea9144602f8f4d165d135e3a987d71621129e4b5893314cd122e3db87b5073617c21b6cb071c15) (q (ReplayFast.packedGroup 6 0x1614195874d05ed03365588b010c2d02561798a1d0eaa025441784b2812b2c046c280cd00122c044e58ab1143e0254500877f1195033612382f3143a1d5413e89df019a28044178676819b2ac450f8635048e10ac512830705e6002458089cb12461d4430b828518ca338c67c88c9118e0d1c1a4807d160e22ec6928775033e11bc0668911070509f65588a1f048e289418380091602272c49186170e0e226c41688a70fe22cdc55088f5118e2aac3d18c5116ce32147278467069a09f424682c3106221b410a800508a5091e1798a1d00121f2c0c6821b13be10cc50082f906ae335c12386cd06950bce0048ab1143e1494512849314420bcc6fd8a0e8a4b0bcc50787550eba12cc3e68cad0ed510ce5808433139512ce580800913962804219cab10ec6287a179c00905e610cc0c6800d071613943018b0113962ac450f88cb0f762802219cb011b090bce58089cb0866280417989df09ca2c040964433801228945588a1f09261044510439d9e961e62112c4330cde11245d78700823f0ab46a340df8f86037c68287571686359c23987b881bf1f0c3c6878b0db2009c51d855f07320e6c4fc8267096628b406f87591ace24a408f8cdf0ca6038a08fc7050c76009c51185850db224cc58a811f0b86285c264880d102222fc44782351dbe0ad4108820f0ba61ab206fc7c30f161e344de82250db2157c259839d0736009c3ac8d671252037a112c6d90abe12cc516839904ce28ec31d80271446161458a85c3027a285c26487f321ca3b2c4f340df8f16337c07184d30a4e262c06f822510ad12ce1cc8267147614bc1ce839b0c76009c51188e9153a17c45248a1709922d6c40684c1082622fc11a844b09661ebc292455f8f8622d224ac8870e3111d6443903088bb084410786ac87db21a421643af8096218a1d2c6db1409071e3aa854f16de02440e3414d8eaa1f346c6814c870b1b1c1c243978d8e087c1c2c637162a1b52068c5fd01a10dde02e8474829b05345aa824719b10dd6037850486b303241ba8d1701850aee269890a850f0d9c74a42559c1e42b2079c0c90aa200e47fc8f8701e508ee3258c8c84571ac44a04205819206fc102421f881a387210ec5c11cb90586569878b0b82221a0afc159131504a60b0868880031aa400080d78c761c346b68797120223fc61888bb0cfa125411a40018d521c3410f823b16ba000445e88bf11762cb447a88c70ec21dd4398860701ad0006354821d02be051c1ee8875085e1c3411a8edf000223cc61882d717e100063bb8775025208ac233855f058e0004229423b8d52240447f8903165a2c1c45d8ca90ec21dd411a873108ce183425d421f82be1aa410e870d10ee21f410f83e5108a1e5c65c9029070a23fc0f78b0711760a1c3bb822b1dbd057e354821d0c761c343cc8519021a229448088ff1206119c24a8c31165a2c1c45d8ca917e21d843bb8edf0e661cc4306822b075e07bc0af421f8c7633a41f28147021a0f5c20a421d8c761c3410e8903194a095c12e83a5190908763868ca915121ccc12a8bf083671c3447288dd19522b8412b873282b7191c32480bc829f148c6ce40fb83622d8a066c1290b19015626a8075022e03ec00c8055055a33740ad88d30b060d641f6869f0e9e08f48a0405580ea045c02a84d50a3a06cc7d840559fba03ec00c821f022e009c1cb861900aa2ee446985af0b5a0d4c536823b029e05ac06683c50a9e1f4a0a7c397022e01545dc85ad14da234c11d811386a60f0a02ac3970c3203ec00c811709aa053c10e8825057611640898054843b053c1cb81171f1616b4089c3531dfe29b207dc2b3022e01dc26a80fb02b60cbc0898199043a1d543a7421d89aa0acc03b80fb02b620f4412845d00b6045c0898de91aa217342848501043a009c19881170c322c840648bb10dba1ddc4768ae11f5a290c4c6879a843b15444d44055803201d426a8f8b043a2094284805508b23e7409d835506ed1c46435886711b2068c025810108d91be613388ce874b0e9446346f383722d8a085c16502c2042c16141278f860e6409346eb8b82336444386f90f151b363e890688cef0af409644a7887e0b0a015c02b0ced00f601e84a6870700f401583828d3b00ac01e869c8d5b00f4015882a892f00ac01e8496809300f4024429f807a0a7a309c02b0c251a6601e89448d2300ac6c3468b807a1f8a344c02b007a328a1a7c03d069d1a06015803d1b1d19a60158eaa8c5300f40158f808c1700f4015860a81ff00ac01e80fe8c4f00f4543461d805600f46bc45ed8056372a2f4c02b1b71167601e86cc84bf00ac01e825e8b1b00f4449407f805601fa1f9c02b007a0fca298c02b1a5d139e01587e6800f00ac003446d80561f8222fc02b007a36a2221c02b0fc910fe01587dc885f00ac01e8a64885b00ac01e880887cb00f4015880487bb00ac01e880e879b00ac01e87fe80cf00ac01e806686cb00f43f44305807a2002025c03d00950b4601e87fc858f00f43fd42c3807a1fe215ac02b007a29d2148c2ed0517274424989ce84d73d347454267854627e2121ca4313f228ec51a86331b2508de01383670f861a420bcc2a3099209a2078cef9198103ae15880ea806f0d9c148826b006d03ae05e82ca81af11b425d4093861e0c540928092806b0bbc01a409185621d342a88242806b) (ReplayFast.packedGroup 6 0x16ec7ba412d82b63ffa02bc057140604b45068027012a054450283830352271c00983b313fd054600983e113fd04b63b98013025a27fa02bc2df03f2002402b8773025b0f842ac4057802633c2027c44310e1005e00b808680271d540098b7500ae003400985550ee613940fc8009009e04b43e882bd185e0542096c01303f2015c006800902a630bc02b81530026139419c80950ee607e42aa804f224e002448688ed15c204b40fc800901b200b42e682e319cd054e00984e50ee607e42aa804f00ae0024006826115261a3c41c415183f22e0c549412d85be156202bc77309ca004c02b8085012a163c26481f90dba17944a48a9280af15540fc804f8eaa2bec09640138026015c2158333004e02543aa854315f6329c0278a071236271c03f86ab03a6281470b86c30076069420987510d0a03866188246809f0ccc2a18ca70eaa2bec0278e1708ad013e02b85970666009c04a84c9009e1de447980a302a208dc2a180130b9a34243aa8afb0856038427880ab21a6165c3bc88f300fa1ba411582cd033a2adc76141518042007427a40e18b2e1de447a8ca90c0e434c374822b169e0542027c237002617342a18d090eaa2bec02b8333004e025421584c90662013c07a822b11e623d40518ca901c2181c3a88e4e81c3165c542404f866610ac11b80130b9a0cdc00685431a121d541988f53009e2bec869404f8a861d5457d8e17055e1b0c01d81a5083a004418d8f2f0d49004e027823706662c04009802f08ad013e02b842b0666009c04a87550a8e2f4c070804f01ea1ba447988f500fa32a45bb8afb0ea2338c0a8c07f13a1013e5eb82371b7e151c00982ad066600bc21580270eaa2bec0a983310a660b2402783270d3e1eb4316815111a9054e3b986b281c308dc0098333005e10ac013809500ae1d54503891b00fe385c50240b982a60cb203fc6330925004e02b823705720ccc01380950b2e1d5400680e10a5214b4653807f0dd21bc437781a117a6004c70b82948027132447988ed00fa028c41d8b770ace15a42c5810706ca0b4440c8d3b0172004c27a41a18a521d540d0407f866603842948ca700ae14b43aa807f034326c457d89aa80ff0ccc0138095001a132402b859709ca319c476883b0ad20414083858b11ee1fdc47a8ca911e6028c03e857901c214b4294823705722f4c3508b77049e0ec410681a11c9e185439c868904b201fa1d8c597049e119425c84f510c21ce405c8259102e10b2127c48d09322182106c333194e13720d0c0e100ae183c1998027012a13242bc848d097200342cb84e518ce23b441d8569020a041c2c588f300fa14a46538ed903420b0c29886690e1618720d0c333004e025402b84e518ce23cc03e8ed90ca223e43fa842b067e06841c18ab70d12448c1d841a1845e1d4467a40e1801a015c11b82b90666009c04a84c90b2e139425980e117a61fb43508611049e12e42898c670af223cc47a88ed00fa028c45f883b161e13c427785690b160f4c08381050172083440a88190cd210fc1b281a10cb1144e1998e6b0a8e1ba426ec7551c2e2bec86a44b3866613ec252420d87a60fec348885b10c60f94025870b041a1bc432144a59602115a11bcab1066610ac25282370f8e38dc19984a5046e1f1c2598c94846f347411b84a50666009c04a84c909662f6466689ce89670ccc01380950992015c2cb86330dd23c4211bc4a508560ccc01380950992015c2cb8a3305361ba411b44a588560ccc013809500ae279448983df13c6124e264859701ea1ba43518b071dfa37cc15383f508df1c1417f442b866610ac219c6bf1ae6150c210857119361ea42fd442b981200ec3aa86bd0a8610840d24383940a0e245034109811e048c084437d88a200aa199cb01066600242728773156204b41a6ca9305c20a2a199c77306790a0e2e48c9708163eca0e8ca031456273435587510dba074202bcab109ca2ba435e817d012a13245148a2b1a821dcc607875500ae1a8c31986e9124e280c3ba8df31dfa23cc47a83f507ee0a94153802b00fa30c4654843f10f6177441384bb11861ce4141873c853b0a746038333120223fc40888bb0aca1e8a1a5c451089a083c25343479c920bca19ec4110a250bce2a182f28657134c20684a486370ab43aa864903723c5c70d87bc85e70bcc67742ff8d4622c44638b4b171a177417bc46d1c010bce35086c3212a1af451e8a370c661b244ea8ba911622cdc32c8751186223246ee42af8c8e13743ac831a850b0abc742427d906610ba123c6dd117a23cc35b4245887e209a058c0b1016e129a11bcd891df9074651589cd15a242d2063c0c7044106261228bc280e70d9c039879082f71d240e8414d80721bf444840cd8e0a08d476f8d810e661a745c940959562287c58089cb012a28043a880cd0db60a1439988c918622ea451082ff181226d2071c78b19be038a04acab1160202540bd8a251b0a07e41be814d046d05ee5588a1f0dd2033458089cb0ea205ec4ef81891402198460c800d118e0ab45f441898ea22ac450f86e9012a07e40668a1d1602272c1238c6711e623d403e8ca90311091e04a8ca70eba32b2017c7c7005d05ee3a88ab1143e1ba404a81f90ee6033450e8b0113961d5415c889b02f6229c3f887c7154223d4555861f16ce319c628820b07320cc419e854f1b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e219cc5490a2107de09883388163017423a401d803a02c2031c1f700c5103e326848881cb1b1c0724409803e1a62073c55701cd0f8602e850c8043008434840c78aa2031a1ecc7c909150ef62698728876f0d9c45543b3809a22d21d8c7c311310e9e3638e7081df192407742c189a60b020eec64d03b90e7e3ad85b081bb191406e43819b6a03a21bbc51501d10dce80980b886a73454081434da0b20dd21a3ca5501d10d162008e60867b15fc04a432f8b060252193c6c715250c8e38380c901724244591431f8d5219fa121c0c903321aac148423386ea0324386817d0206090c26585ed107e219c20a848f046500260048dc482b700240ad42fd80123f7217dc0091b5d046e004811a81bf002406f42f980121be2179c009210106ae00481aa84cf0024133403d801200f2121c00904850bbe004866a85c300246f642d180121c3a166c00908ed01b6004806c856f002415b40a180120282148c00909f90a2e004843084fb0024239427780122632115c0091ac1085e00490be83f3002485e41d18012405a0e3c009204506de0048baa833300244e9418d801228b20bec009126505960048a0882bf00243ec413580121f4a094c0091481041e00487da8207002450b40e98012279a071c009137903260048a3a8173002451a40b580122922046c9e90b12278202bc0091fb5004e0098ffa80ab00248444031801224cc4fc810702060d92009cf8909063a244ca8e3306b63dba007c009141a28242ac8fad149604b40f3400d85de0b42004c03109f62ac400480310822150c3aa8aef05e6004c601400980aa00243aa803100ae153c0068aef07c20dcc31582f307660a42006c3b300ae153c0468ab11526002405a8031001e06dc00640b5801e3a9c006408d801e00343b983b3068e050202bc03110aa35cc3e6833c80ab153c653803180622c0453e8b01138e00c417089da8063129401881c700a900c63aa84a50bca385c5b78d8900ae003c006817d012a00c400984c905e61efc3cf8008806317940be80950eaa12942ad876d0d4234d470b8b6f0ea2015c007800d13fe0234509803113921efc00485d10f39009e0138094814b0ac4684841902be2b1202ac0c90aa61d544908055076e003c04884391d120b347b7850a8117059409440858da21174367405780aa311402a8a03188e01547b589b680ab015402b87650aaa0d1c009877303f21d544328c0280af01541a380130cc901561d983470ee607e400483e11bf61564173828a805f03a409a402384fa0852007c02f1602003c179818d1eee2c04017800f05e606343d8400f811600bc5808ab100460214013809500aa003c4e783811465015601181d0801f008c5588d8900aa2c0411586dd068a231c0428027012a1dcc045853909a600bc3a887551a5223cc03e865707e23ba4283837700ae034400787a7004e0ab456482fb03320c8a042cab10dba01540178b010046362400480850d19022e02a802f1602008c5588d8903f20d1c004868d0dba021611583bc80ab00bc5808ab1004601540fc834700121a34009913a80ab021404a802f0ea22c0455880230eaa022c264801305e6063405a8db70f7e0152045ca151392284c4ff803111d5015604280950992008c5808ab1031a00bc6c480091b4a174434b8f76805f150c5588023005e1dcc052818d21920d5c3e682f90f0e2a7c1a380e319b20e9c66f84d304820cbc17e80b904ed00be5808ab100460bcc009805518062724017831e80ab1d5441780231562022c00482f316020e7c04a80550aee0d3202ac0550eaa0cbc2b784090be614741a9821701820c9a197c4d30eaa0ec2045c4d30eaa3a6404585ff065e0ec6159898b16250cbe3b787551d3215b4137808b073200bc269832f064e379c1d88354879b2e34066432386460cba1cfc75105e61b74011839f00110e0669f8c4b1751008e6fd83810046004c17987bf1ae50e06011801305e60d1c04283810f9a0d5c55880e287032c04011801305e60634042809509920e044ed89c7053631c45588a048703008c00982f3160200240c6838105be270c2a58846804710444ff802305e606346764023879a27243b98411004614fc21984d6879b104428141b5890e06d21cfc601181d003e1d0839f001d015e16f8056876314e428b40b981720c9a13bc7550c9e09da1c1c00d13f10dd60048a4286cb114422684a686c720c443682151a261b4a13fc70b04fd0ce62848445081e19b481e42c18a6e0b02199c08716050c8e20b8ed48637013c22942ef9a0a15b2168c7c31a0a1d5c5a0873a857f19fc342863d08290af61e68896855f0fb41ec42958f861bac132c7c31fd1098615f808684b30d4487e41a181863f9c0d0424f91761b5a123c4b1002108de261888681830e54060410f821e0ca2106c7570f920c8c21e848b0e420042102cbc3123e166c745414d819201043a68fc906c63fd2076c0c3162e068204ac095144603b417789ca81db03b404a8a2305d60bc4500800b136903ce0058551029a03ca076c0ed13bd04b60df812d0ae906a63638264834b0fd432a802b119d03b604a82e5144502ee05d80ec81331ae4322890b0a461ae404c8dfb1b5d0566324850e829705640a541a181860dd2038c64500e208147d640cd846a11c422880cc82b7249450b41538a8205dc2134151837e) (ReplayFast.packedGroup 6 0x2e436c8061056210041f34061866602e436286d90c8a042a004c33301721b640048645012603a403080d3021706e42e340618666002404980e90172018435c84bc81a70ccc00486c50171024e030800902821e5419980b90db2024c1c186dd0252071c0698431063a0acc35c842681a70ae432286b90ce219bc478826d09061e1424980590266070c0c7832c812705a4030c3330172002432287950db21aec36e81290cde01840af826c80c31b6419980090dba04a403080b90c8a1aec338866f08ca101c06e80e90526024c17186bb01c602ee01c84aa81271d6c65289010f2a02e432286bb05c6038c424823f039a07d416e80d3080201ac0b880ba80c302e423286450d7619bc20383790d761914200806b06d60e2c1c182b3021d00260a08293066602e436c841901260024219879502be0e4a004c6d9066602e4149814103a6106404980c90c760024218843306ae1e44244847300be06f45fd80b1048e082c10c806106f20c94565832f11fe112c127406182161d0c030410b80c21d2c1b4832881270ccc05c82930282074c20c80090192040c1c1810b086618ec53888ff1222213c48088111b7a21241c5818d02fa1b8436f809319c20c3c10882130bd2110c21486290b32048423b409387161b641988791091211cc02f81bd0162082c18a81250852206c2f4809303ae3caa085c3830c761e540c6817d0db205941668a71120223fc6de884f122211c4085833102be1e2a085c38b19c20c3c108822d04261b7c221810b0c5211de2ea84b7167911c636c8470859b04a42cb82cc87bb0f7401e887519a1106606482650205074e0e9805687273e643c584731f39074e20c83830332032431d80090282040c149818d03a611dc1bc83930722126457e8cb917e2132426585d5116210bc45d886f17be082c08f82fa8933066435580c888ef066406481d31596240461882428833066406480090d56417a0a0c1410865101e3248cce84bb082c08f402384ba008a1c2c647080e19ba0a0c419066602e40c686d902820d5c3c884750ba202645ae890118620e140648ba9033105060a08333043e02e20a0c383066602e40988795070a0502232c6450d763d7220cc3330dba04a405c879508320e0c0af8872883304a405c8419026203a41c28168883304a43ca86d908c90d1616582c9055704bc16f427384e60324323840108320d1433781990d422f6a130c4df0a420aac13042738c8a1ae43ad86411bc2108413941a985fa06a417344718b0a11960af8788862f10c418e42938dba0a4c0b28333017204a418b829904ce0d744bc814888531b8436f82c28527099c2148299066602e436c829b01d22d8c1a886f31e4603ac02d84331a6e1e44154829305bd10ce36e81288853038c19980b904ce0a6c074878f07370bb40cc43778896123a1b4c11908ee191c3a743338ca2033218bc29b01d10b7e1b4869e855301d418b8062852704742394265831a17446f8424788ca10cc008424585be0592112c59909e5076e133880a82ab123c889809482a7154459740d190a20344228856681a3214442c8e1505521a02066c6db0171020e20a886710d611b431f83dc807f0bf407480cd13c2020c29483770a5627746b48039007e0a5420686c702f6089201fc0e9019a278404183770a5627740a983df13c60d1c6b480c7007227941de87590a52244c0138e0716fa055420980d112ea2aa4199805f03b600fa068c0e9019a278404183770a5627740a9834701a2009c25a8e790e6205844638fcf13d1055662b8b6b116230c459b88511176232432c86cf155611c46c0873308a22e4c0c1804882a700b46b4408381d2020c52b89e5014e023601682fa8107237c58380cd004e020c04640cd9cd203a406680a6824f1d5c14940cd873617c43b88f30811b27a40468c508107020c06687c30532054c78481271d620d5c19487b70f7209bc0aa82468297073418f40cd93c60e044728a891952237c45d8851166e244c013814b13c22df43be8bff10b2132400689e51c0e1c6c53d8b8d00860332041c1530f86099412282991e120d5c0414245804e0a544ee84c9048a237a0a9c8df004e0e647988f0902a60a544ee84c9048b35bc00689e482a7237c013877d10b2132406889dc8297239454488df11762cdc4898027029623a4106839907020f7c4f189e513b23c245be8e071b6221643688a7b156e2e34268820f048a3ce20a5cfaf11be2c1c01389e90eb217ac62885850b1e054c4ee8e8b15ee14d464c8e1d1eaa10a40a542e785d6052617381988093094c02440458d460522021c0450085029629b80a480e31aec03842498b72092204ec059013907de27c81f680031b7400041618f8605821dbc7c3076d124e2ae85c4802b157400a411d8aba047204ac5810129123e2bd8094891715f404a41198232025222dc45b012912262da80948223044404a4117822e025223bc573012911d62d7809488b3116404a44738b660252232c5f7012911762f3809488af178c04a444d8bc20252222c5ab012910fe2d48094887b169c04a44398b4a0252219c5f3012902b605680948863136c04a442b89aa0252213c64b0eb6006421284ae8093089c34e404380860122145c7730515029604880a4831306246d642498f02092204ec24d0139105e0f1810283ff07fc1c144119f76)) (q (ReplayFast.packedGroup 6 0x1c1c30080e511da2b845ae88890b9a04dc1d9843108f6123a072c1290eee07e419880bb81820f12049c0e700f2018409a812901d200cc36c82fd017623fc583836d0eee0e0c19880928177039c03c8061026a0634094834d0db20bf444483c7194a0e2c1c1835508f61c1c5ae86010b9a10c4072406181ce04a403c834d01d20b8c07180330db20bec17e817700c20044146811511fe02ec44483c281770bf436c80e901ce01e409482e301c605dc019806100220bec146811511fe0d3408b8383071602ea08bc07901ce0d3436c8129009a0bf407482e301c605dc019806100220bec146811511fe0d542408126822b2c1c1b6877707060cc41ca83c281771e6438680c90d7602ea030c07901ce0d3436c812900c20cc43bb88ed15c2093402680e905c6038c17e870116ba12042e688b880c30bf417d803301d20b8c0718079069a039c094811502ee1b645f0811700be3134240812711fe2c1c0fc806119860344081412796ba1734767411781ce3d0208ac3790182384c1c140e780660bf407482e301c62c540b8836b01d20b8c07182fb05fa00e436384230022036e06d80c78a8a2e1203cc2fd01ce0bf417d80e905c6038c03c83a70e0101e617e82fb006603a417180e304fa01e473c848500721b1c4d2407982ee1f241e583b3051a00442f8816c80671b6417e80c7007e0b9417180e301ce00cc2f7877080ef0a3c1269068806700fc1728129031a00fc17282e301c60a6c013807900ee0bec363811506a6049c2c384c9007234a447a8ca900f203240198efd04f219ec25a841d0a8a111a073cb1506d6037a063c6d905f60bf41a680c701d20a6c17180e30d8e04540738b150e0e05c408b8781026700e403c802d083a151406480331ab6111c6998279119a12d424f8735067a056c463411782e20dac03c8077078e0eac7cc810f827a0faa073c6c700720e9c3808481090a24f2072c3790766123a063c0e7014e0bf407282fb018e0d4c295817105ca0d3436c8f4106d6043c13c8117005a2792072c2e5014e0d3417d82fd162a27a400089e50d7600e41d380e50952017a073c2fb01a2039a092c0390d8e13042ab8d5b1a66350a073c35301ce0b9417e89e111d227a4053834d1e8204cc0a080a705f6048e1d382fc81cf0d3417d82fd01d2063414d82e301c605dc0928b1502521c1c07380c901a20d4c09981230283017c62684bf1171048e31d86d900ba0a3c09185191aee22942c2858f098e0dda073c2fd01d20b8c07182fb074e0bec35d80e905c6038c02f848501cd04ce2e68f0308ad04960c682fd00b60164474870082470de41c583c306aa0e0a090c457091d04562a8832a81071c34354852b1876045467d84ad11ca132c266849b0bae2a2404140518d52029c2a282fb00720bf41d386c701ca398402f84490942104c23f8011043e0a341a982071bbe30ea00bc051002d045e354870d1dda295a087c2fb05fa029c01c86c7084600b4019410b85ee2d22084c7cf19ae18ba082c4f109ee13241f88027088208e41a6403b8a6e38747c48421178600ec220847f09461312080c6ab0d520662077c439085617e2068c099010102ce05381d081031b1c15d82c10166034404082e51c0d034629b82c10d8e0aec206817b01660742040c3970d8e0aec31882c1016614dc206817b02b2020432384d9082638742c2907f14be1aa48a8867c819b13240be885101a238541c180f90659023e21e844500bd002608e809a8007000c0478008812703041e34061822e1174194874d0915002617e86d900060184004843300cb10fc0e4400980c2002408180030db2132436e812901260334190806506ea09dc6528901014608ac07481c9055a0d742c2862119ae16f430d81c12186095405583a909ea08641f886750e861d243238cc10a41034e17680e280c30184049c003011f033436e88e90251018617e80cd070605941bd82670012000c36c86dd02521b2c1ba8ca511fe213c02b80dd019218ec0ad8859087e131c22687911b86122a004c0cd00061b6436e81290b72146c3c487490f9e023c0b240038db20ccc05c800906ea1b740948003052a0594206808f00c215440bd408f86c20522030c2e901c5000e004837506660a4c0138061019218ec37086df0eb20634081858709921c1436e8129017205f436c815b119e204c40888b1118e21fc41088bd000614a405080d309ea02ac04785cd0ba6173c130817f012610a405b80e90fd61cb4142409389921c1431d881b19d20f94049856b08a2007420a80e918ae04b435581988127158c7708108811f02ac3ac80270b0e13240be85671c2a03e4047812306ca05fc26f826104e6024c04380a905660e0a069c0c90006132431d88131042161c38280b902fa0fc406985671c2a114422783fb10b6218c674804b082a03f4080868707ca075401040d38a52032438285cd0c0e098432480ef05de066412181ef0e6d000e31d84c9102222f44098821119e21fc2c3870502fa05bc27880d30ba6173c0828003000a11441e8856b0dae1a1c091825b07e504161f880b902fa0fec42d886319d2012c20a80b718ae0b4407440d38992159c70a845107f6048c1d74093804e161c26485cd0ada38542b3858b04a20414356406180120dd436e812900c203a419980b90c8a1b6435c83e704da1f0c12240618666) (q (ReplayFast.packedGroup 6 0x151402480c9009e05743868633016206bc01f85cd0bae175413087470f160ee4758838314e2240461888110c4e2d1201fc2fb003a122402f800d05fa02cc01c828f00a200b402780b1033a0dcc00080c90c661c3405a85450b0a00cc0c6803f0f2e2cf448084b500fa028c618865b09da13a40824053831a17442648cbb005a0322028c2fd003a221c17d80b3001a0e9c02f8171021e1e4201fc00101b5007600e82fd007e02cc17d800d00b6087402483bf0f21013e5f7807a8093151401c8db3018d007617e82fb01660034019801d011a02ca01fc2fb016600b401f82fd05f602cc0068033003b000406485c106a611cc264858508c20634074829b001a0bf400187050c762044467888f117a08d400e8d3704ca0d3200ec45100061b4443f84c902fa0e0c109820f056a00c400e85d309e20214304833b025500fe006878880671f3c00b87df046e1cba000c0b305f600b400040178f9e41a43c9828f19ad0006019833105f60b9401f89eb001a02cc17e89e51bae00041b98a9300920d4c0278e35187614a44f081770f9e34046ad8793027a005a027c8e511ba2a24570804f16890126172803f00022a4c4f58dd7068e0122000c0530102017c17d82e5007e27ac6eb834713ca003405982fd000201444f480490ec20d4c2948221187604f424a89e081030bec172803f13d6375c1a389e50166000402889e900921d841a9852900721b1c61d84ff13c1014e17d81230165014647288dd15122b845a3804f85ae1e62019c05100660b9400680b305f60bf404086a101060e042a68177070a101c02780c3017e27a4029850481070204350803305f60b9400680b3010627a40438b070ef216146ec8385080e02fc0a7408785ca278435082fb007e27ac00680b311fe29c43cb89d909a617446ec8385080e0acc0438119017e02a2041c08100661a8404185c30211020e350800d05fa1e441b58108810300cc17d82e5007e02cc024802d01022a4a029c03f13d63d3414785851e9a2edc61289d906f2044a027c7cf0b721e22024c0b305f60b9401f89eb1226003417e8397005a08741b983df13ca2df482685b908ea27845948093060e0122019c2fb05ca003405982fd06a6013c4f48053006630b43b089e10a5205dc6808d5b002e04f402d8494806702cc17d82e50065014e172803f1e3e0b9417d80b30066039c172804f13d22374570803f13d629c44ec835301062784295805311ca2a2400686790862045c07281110912348424540e585fa0b9417d803f13d629c44ec8357001a0454072805e822f00fc07b40e585fa0b9417d80b3051e039208ac791080e11cc02f828f17c211945a9831281cf0d4c172808313c214ac029804f13d200fc4f580b305fa05c4084867901cd042617280b305f60bf41a383810c8a0e9c03540e785fa02cc00682e5009e27a404188dd15c200fc4f58a7113b205c402988e51512039c02f80f788e6071a073c2fd01660bec1d382fd05f602cc00682e506ae1e2c1e080e5807200b410389e507be052a041c8dd15c20b9402789e9007e27ac05982fd02ee1f3c028808280a7237457082e5009e27a401f89eb01660bf402989e102ee1f3c78f80838f3229c41bc89d906ae0f1a029c2e5007e27ac46e8ae11abe1a844728a8900a635242168869010627946eb879905ae0afa041c6c105f5013e05982fd05ca013c4f0817705f600fc3b985571a02356c016801715260c9c0928078809f0bec1728353016614ac2cb877911e62cb43b08033805a0d1a006c00d016500960da8886801b020c074803306e61b6417d82fd009e009c072818d0df60b8400680b5004a040c10e888701bd00960648705053605f427284c90b0e056c46788130e822eb45ad88b1114e20841fb83f508d20a445c6865910ce0b64388802508d9013e17d803305fa013c072c557014f05dc05386fa809f0d3404180e902fa00cc1b986d905f60bf40c686fb01ca1c1c66f82e101ce013c26485d100522d74814802d120223fc48180c9064630c442888bb1952061411383cc809f131c01c86d9009e040c2a8847502a6140402f83f1051e092c5ff82090402229c36081cd15722d14064404f82fa1334265802d0192035c17f8b371176228c32c87a30346013c68940e785362164467880d175a231c47f88a7117e1ccc5ae8a710cb230a436887a304ae068c24b40e585f600cc01680b481b703a414d8e2f05c22162041c03305f60b9401f8083005a2a4a041c03305ca0e0417d803f05fa3c7c3be808313c205dc2ab80a78f9e01dc37f84810211020e17d82e5007e27ac489803306e61b640498307009232945ae82d305ae17440168545086227945a2808311620d4c59b84751cae2f8a024c90111fe240c03e8b2d10a222ec6548be314ee30b43d18aab0e661cc46c083d3045e2e4c1298183096e216c02483628127244c78489d9071636ec34a8c17120223fc48184b7097201f4596881110a222ec6548be3185a0f6c5558733155e2e4c109804880c31324616852b0b0e2efa019c03300c20146172803f1e3d00ce17d803301a20d4a019c2fb0d8e018417282fb09ca029c01982fd00f200b40bb816b02e2279402889e080f3151401c80c701b603dc00880170276108a030c079069a03a417180e300661b6417d82fd01ce04a4030818d026a024c0b58011051a) (ReplayFast.packedGroup 6 0x93412581e10746127449c8cd2802b00540448fac8117191403280a906ba0ab40b3888301161b141188781027a1fac24186e281170ab40e486c50dee06e477b40159f760194013808b02f2019401380150d5e1d8446f8aeb01162b1c26488e70fee23946548b3711ba303436d8be30126039423181a513da09fc302842c81270194013808b099209a414c8c0d033a0d7452640159f760194013808b09921f041b7800904e2077a004c01b0f82009c1ae82ad0f1a335c12081731a321a7c1d080150011022e05481e280f318d437381a70cb1019604980a30192000c032816505e61c1c0af808b00f223fc45d8edf120a1fdc48080a9020618ec0c6817d122202dc06b83830102084c10785e9022606a405041139da20b0c2ca8dee81af059c00040b78ba217542eb81130706099c1088dbd07b901e603c8c0702260e0a045c0930146032431d806505e61c1c00180a9020606340b2817d017202d406b8117120223fc481890500fa30c445d8ca917fe1b9432c8c5714f63b7c11a8fb50e660e1c0c18bf50116219c414883310de0b1c2ce81ad1cf6344c05b83431ca5028e05180b1805a0152049c065015202c4049843b05d627fc61d8a068127024c03282f30e0e057c46e8ae105d6280c32f811306bd024e0588065015202d4049828881d30bac4ff852b1405024e0588d89016a019417987070152237c47288dd166e22ec5448ae105d627fc5018a05074a281c04981210a562d745558c3505b606cc18f8307030e08a424b40db91762cdc0748be28163019405480b101b60bac4ff8a03022a24045968c2d0d6a0bf47d6812d138d036e058806505e602a40f180db0243246c5018707140a27b429584630d5e1d8446f88dd11762b845558b33071a1e641868213085e17b413440db824214ac05080db145200b47a34121822e240459687610606046c357802d1371045e0588115859e0bca074cd130f4502c6032815f01d201940af80b105fa04461ae878a816302c466f84870221044e7cc839309122c52088c3fd05f902c617e806506ba02c2074c16705f902f60008f7501450196032800100aa022609680a2810710bc1f282c7053e0fdc45140658152019405e816506ea1c1c05c82e10706020c074837f182e0a7408a40838152019405e837502ca0e0c1bf82e101721c1c08180030c060ae460b88cb0112112c0cc80b501b2044c2e68267010502261bf8c07182e232c48088ff120601f445d8ca90dca022432c40bd817a41f2086c421039e065406c40bd9f761abc30182eb13fe1c1c1d289ed06be240447f890300fa22ec65486e5017a1e8c55587310e661234108820f097607c409f408995561cc41c3808880cb0bcc03282fc819709dc3cc406580ca000c17583a480cb019438380b51b120c1c06581650192035c13b8ca5021a0f5c48088ff1206105461888bb1952219c14886d1070e20cc73d40cb9b123eec1ae82ad01963294480807d17ba29da065c35d055a0de468c820b115e3b7c45e807d02ea2ada032c35d055a0b240328cdf06ba0ab416f824b0552017c67f84c3090a044c6b280150d82071205ec63514ed01961ae82ad0392019410d861b0222137c4a8406386ba0ab466b843f02e6018c06580bd021d04562258113889a10fc218848e82231e4466b85bf00c5008e5ae8ca50e0e12440a38022821f423c09786a682173cb40cc410982fa000c3828084820b0af42ef40db81b6280a073c4d30eb214d42f580b2815302a4000402380462aaa072ca2904e227ca06dca3106fe27ca031c2190632018c00a40cb80321a9c08e80751a9e018a063c45b024102fe06581f68167321c6408c9a8163057c3c640a980aa38cc051c2e703ce0592049ca05074a195a046cbc31fe61c8c2fd4087800605f4367834b0da1020e08184c9000605f440688110f4222fc447838f0da202142c882b48103076c1c1407b8572000203cc18d16520dd2029c3ff047500c61c180030da20844367817d010a113c01883351c4600f2028c2b11f4e01ba027ce890e9a4452024c74d1f4e030a01fc58f0be900ce0cb872b04de047a00ec3910e3e07641ce400d8c9a32c2000c00101d20a6c05982fb001a04a400e8375004e00cc1a984c90b1e00b401f80031df900fe31d80c88067000400e837501660bec17e80d1006605dc3e483bd051a064a019c001003a0dd4013800d025206342c480b305f600e4074829b02fa0bf41b986e901ea23cc47a807d186232a401683bd019202d414683890c66228c2ee819d03463bf41ea820109a20734085401d8002003405982fb0f2a00740168216803b00043838003001a04a405982fb01d20a6c17e83a70d8e03441a9801d18ba165c2c780330319007636380e9053605f40168545019200fc0c681771ab6007409e8048807f18ec75d85970bae175447985191dfa189c6188391055e2cc2019c177011e00760998078801b0bf4006801d110e1e4402880b305f600e417e803f19b20a3c019823d009e1b0463d403385fa0bec006803f19b2014400080b1033a0b8400082fd05f602cc0068033031a00fc0b0834d08ea17440288373005a02d40018c12807f007417e82fb01660034029803f0699014e0198027092605c4087403f86a601441b982fd003a221c00082fb01660034019818d007203a414d817d00a6122402f828f005a)))) (q (q (ReplayFast.packedGroup 6 0x6fc48a40b1800214ec1ac409181220102054c0010a920682053c7050dba3b7c38d8b8d042902963198e930e89028e3ad86450062026435c853d08422cfc081818b083e1a6c381858f0816137c20783551a561b641bc8518811734a4045409d8d721d5c3208de10842151456087210ada217a045ccc3142102161cc8e688107163c2e58774810319cc3cb400f960e22ec3ba86cf0b0a0dda004c009001d01de00481aa80e70024315406b80121562032c0090809017e00481fe80b700247a0404f8012300a023c009181d00f600482168073002409a4031801204a2014c009141500960048106804300244df401d8012425200dc59f0541005e22684310a410026012800911d20024012801b00020d9c00b8199003a16e402780d2803b005c0128001003a0dd4383801b023600c41708003017206640be802102060e0c26482670102438c4678811175a00542ed85d9019221fc45e83f5042608440428065007a164405784f0804b000401280a300020094023800906ce006c0148475002e1e4401c80e300360e6a014c01705c202e4001818d00360664012800106ea174408d8b5d205224046088c3103da090c01483f10075009600b800100be00741ba801b0332002401283831b7624046188ba90192191435c8223097a01ac02d900701a5009600b805f02060634000802506ea01cc07c8077014e029203bc5870ba21c9c70a4073855a00241b382df16c5017e000801d002e0b8400180b90206063400d819902fa00041ba811b0e0e017c039826707060e2c34a8dbb182e12dc25c890111fe30446de8911033e0c6a039c01b023600241b382ad17ba018e6088659213a010a02fc0170206063400d8199001200041b38587099217440408b5d205200a415688ff05020fdc45d8f290199016601a80a0804b00241ab80de803b005c004836701bd006e004800106ce1724000808b002e0024000836701be07ac1d6800b014a006c05a801c8037005c004800105c20d9c06f801b031a02e41ba87070206002c05283830142038c0be82671b76240447f8905102222ec3fb84c91556020c108820f00e617342c281630c2500761ba838301720324319870d020605f41338a71003a240447f8903186220444888ca911c62e3426580071fe208ca00dc009003623a40008063016a005c00482e1017203241b380df06ea00c4383800302060084264838304ce02045d6801516b617642ed8bf504220fb200bc009002e1f0c000805f004a017c004801700020edc1b38c790f86009c03b849300b204e203bc017008e000202fc009002e00041db8abf18f21f0c01380470152124c02f8077013902a60048017000231e455f8367027a3b2c66f404780122afc63c83b1049100e66558e89031e199a00bc001001200e40238016814f3c8c37b80f6802f005c68540a3826200241b380bf0f21005e00b800900020d9c2e440578612329200bc017008f00dc0044017802e342a021cca50e0e0de412e8aaa802f029c00b80a301420b1446e8ae116ba011c2e885cd033623945448ca911be000402b80830d5e2d742ea85d70ba22bac59b8ca50086097c43780da810710c4004807303ba033c244847301e20eea021cb6913ea26bc4fb870d0622308c0218627044a020a053c001014602960048367055a2d8c1558b9481470004045c009043a080c034c7470149011e3b489f2806f00d40004017802e23a400440178002005c00487cf004b00dc685401780020094023852900121f3c1b3801700d2335c04e8abc804b011c29484d3004901a6143800880cb00243e7806d006f05dc01b40178012029c00b40258b7200243e78437004a1e22031c0090f9e22ca023c00911d2011c000801b00120084031819b12022cb401a82c480c7006c01080311c6a237c46e8ae100ae1324357863515d62cdc004836710b20a645da82c90b0a0674815872480af0604652402180121f3c0108b0c808f41640048039806a441a018c009087e0a1a010c5bf00121f3c03181108037000400485b9050d005673786d080130bf400a8065003602a400486cb014204b402b4009802a006c03280270152040c264800305c2028c004838304ce0be4409880d118a208445f8069031a161c06480b902fa02d43828aab0e62181c15a4009802a032400180b9003614a4054816500ca009c1ae82ad001202841e4870511d6066401c82cb0592382406281b105be047466040098f820dbc004401b802a028c0648065004e00c41c182670152040c00d86cb031a161c32884c902ca000c31d815b119e05bc406889f10fe22fc30284f10e0a042411a86d1008e02bc2288213004100c600a801b0116032400a81650006042c156835d12f2006e00a80b9014603243198065004e02a40818069031a161c26481650036099c17c815b101a1d040b788a7113a231445888bf10460fd4302838306f602e40648633016a0a4438281d7008600c200dc01500d2028c001801a814700540b280b10291024e156834480d301943e0836f001221740348faf0bd61d640f08ebd07c6334a044cf2d0191006e00a80c90172019401380a9020606342c384c906ba0ab416582c9016a02ac0ce84f1115a2ada00ac01500ca02a400d86cb014204b418090528037005429480a901d201943ac87c1003617ac7d7885d00d20dbc21a80b30012) (q (ReplayFast.packedGroup 6 0x39a00cc007001600240c6858900fe21840228df3096e12e45fa83d10c71003e003800901920dd4386803d001e18ec00b819902022a440708018802f001c00486dd012a0344133802e801f001c01080c9007a03bc29e844d0862037c001800f00b2045c36380a101d2005a007c007001218ec1ba870d03320404548800f11610086003818d01920dd40188009000e1c3436e863b00420e0c03080288063001c01e80b101c60bb406881988007001c001402d805a0e6a017c03f020500a6003800900ca040c2cb8bed0a3223d41bc88bf1fb10086003800b001218ec081859717da146447a88ed117e2b84368871d04260c3412f85ed1df9007648088ff0b2615844088b0703d20a9c747836480331e0c3cb400b800e05f2004c031000f007401080070012002c02c80dd012200e424280a90156016c087400b803200bc014800a805f00640108009000e00dc7d64019805e006201cc0990041006600c800b879e002a00cc0410032002c01086a10012019403080f101f6022c079809b022a030c083833900de00e420d8053201211540fd80ba80830024030800700ca022c038812f0a3d00be00480950031008600c8021016a002e00580190043002400380951a15002e003800b0041007e03280fb01e616dc076400b800e002c0178027008201b436e801f041a3eb2020c00700aa0024017800b000e342c01bc06100ca01240838882805f001c005802f00da1d8446f8b0716ce0cc40498008805f0074005800700120154269875b00ca018407d80f30116041c038806f080610941f781f30396115423c80c10e5603b41e180750a6a00ba016c42b00ca0184079811500a21164029400b801600760038d0a8017001c005801d00aa00a6004800700ca0184085812f00e1007600380728017002c00cc0071f59002e36e80070012019407d80f3011606746c490611816196429487f101da23d44c44007801600dc0f38117006e079c016804d005200dc00e804f0eea23cc20b84c9016a01f402f88f5195230c400c80410bd61d642a0826102fe0bac5028a070c663e342ee8efd07ea0a9c16a80070d0621ac5fa404f806e163c20b4041806e0102026c019089a10c44a88037004e0106175806b20f900a600c800900ca010401440478eb62d0c31286230e4615b43dc4019806e079c0168029022e00dc0268019009a009c02780470b2e14ac145400180c60002021c0430001024e0498000806700cc000410f821e0002024c049000100ee01d800080a30144000402f805e0002076c0ed0001045e0968000822b096400040fb81f60002089c11f000103ae0758000808301040004111897a0002085caff000101be037800082130ac4000410789c6000207bc275000101b6036800081bb037400040f5856e0002079c203000103c6331800081d331f4000407b80f61022072c3e10001037e684800081af01ec1a740cf83220002059c577000102ae861800081530d6c00040a198a6000204fcc910001026e68f8000812b1e3c0004091992e0002045cb63000101de164800080e30b2c0004065855a0002030c351000101760dd800080b306fc000405783620002026c001006e0024156801303cd006636e83e9003100a601b81e6801700dc01440098016015400581e7000204b400581e7001600a40048027079e1044374804d01220194476802d082e13241318f610c663e8a026c001001600a4004802701e60066074801e8017006400080090016036c02b81bf006a0bd43548059000217243638fb318fa130c20580b307b201343d98e6880b300040048027004234442c784c90142035c00f8ca100c21b641f880ab1ffe19d202bc0010012009c06d8021001634442c784c9125a418462086e90eea01b44798d891b21007e045876080170344004808d01b60bd483080010012134c00587c90a6a17ac6bd827500ba11f2005c0210dd218cc4968009004e035c07a838911da2c1c00f82a3119e1344267846e8013002c0f3800b00aa00b400582eb0011002e0058019806e342a005c001075a07ac02b86030016006406d910700423444496806d006a418416286e918821abc46f88e511ba2ff42d0859f166e32a4570833f09c20e3434582c70e661bb443c8713097500d632280ce8033000402b80590042002c03890610dd200644768ae10069006600087750eee161419880a9184e0064028403580ae0164883892d07160bc40ab87988017015c03b800b000206fc01a86c70b92441c01088c1013e34440a883311f66191c7ff840b0986026c38380ab01661b6423d804d012a07f404085290b9a39ca005c001001601ca03bc05700b203440394059829a000202bc00101be0a0c00080df00ee00d4010806900b20b1446f88dd160e22ec570805680d3000436084210ae214dc0348189122e1a4c10140df80ee036c01080d700e600040df86c70b9205447d987491ffe102c38380b30db211ec243860102a901ce178807280530bac014401380260002010c2f10041036e005800081af0bc44db406980d20002067c0010d760542066c001011a00b4036406580ca1dd205bc593016d017e56f84e080bb0174101405798a22d9c02f901b00ae3962062c001015a06c404f40bf80021ae41f388ef0ce10196032858f06e1024604880008117237c583808a816f0d043bd40b38002) (ReplayFast.packedGroup 5 0x163c28c83910bb610b466188f5117e02e41708c3506fa00fa002c00f0132001c0018009001600041ba870701720b84002816504ee032c28c801d182d00160038009000600141c180b906ea1c1c0008601031a152400f81990236004c47988f511da01f465488bf15c201e4692819f0045004e004800f000e000c002838306ea1c1c0008601031a02cc05c8bc10b0a0812002c0070006002417080b900020dd43838dbb07160c2c28c8561182d0006004800f000e000c002816506ea1c1c793838300ca000432286b9017900160078001000a019418b40058012001c007800106ea0e0c6dd88ff160e2d9c19880050332191435c811105da038c05f8077013e016c33680ad01d62a0c11d4005806a003a000c0070012002c00183750e0e02e4170801307060194000816504ee032c28c8c17120223fc233807d160e22ec7478b6715560cc41a4820b060a012c1d4883710c6094410a800503d2060c32e84eb07f1000600380090006004c1c182e101720dd41d680150206005c0cc811b003600040d3801911ea23b445f8ae1008500660038009001602e45e08b670b42035a00bc003000e004c1c1806106ea1c1c170801500520634007806100ca036c062808b00ba015c28f808f023204bc32580c70836033c01981ca802b003c0038013070602cc01680e2802700240058003000e003c17080b906ea1c1c6dd838b1e4e23fc1858519182e059458388bb07b6119c5b386f515560d0402582c3042621d444a85e908a6168c081848d0c0631cc034811a801f001c009800f002a066408b8054802b002400386dd001e02240b240138016001c004800f02ca032405c803d016a1ba43198027002a0c1c00981030b1e00fc6f98775054e0a941fa88f311ea139c6188ca9117e20dc3828387014d004e004800701721ba4007816501921c144758199007a0054032875909a60f2400980170a6a17ac57b80f71eae2cec072826a802f001c00480c90e0a00f401380b90c661ba405a8018802b001c004800b007a009c05c86e9016a003c0b280c90706099c3a2833706f60a5c05288f311ea23b40f2807d186232a44268ab70bba0c3c0c1845e801f001c064800f002a002400387050c761b740138017033204045ed88b100421cfc0ad80b101a5008600387050c7633345ed826711620e6408988bb028500560048007002a066405a80b901921c1431d86dd001e009c5ed80191162021459b8b0711760e0c5e680b721c6067c2688086802b001c00481eb016a02e406487050c761b740078027003202141c182670042040c0ad84c911620be400a8dc7175a2e34476820f07ee02dc03d40218f92))) (q (ReplayFast.packedGroup 4 0x44264858f0a4e31443f78f2f11ea0fc411d88bf089630d2001c0030012001c005801300320b8405c8017020613242c78c5110c237cc47988f508d60fd403e8ca9117e34946428aab186a094c11780050306113c1838215106e20d40158067060a139c06a80fd015e025a002c0090026000c002800b000e02e400b81030b1e3144479807d1a4a006447a8ca9190a08bc45f8aab04a60b846f983f510c211ac47c88ed09920e0c30e84910426006c25d810510f2051413380fe8037002400580130ba6182a00bc001001e3fcc391801680331c0c00c800d801e0054000811b0d4200340db8571073e04342fd85270212330457687bd004a0ed40384019802600240058001001e001c00180190206163c62888f300fa02e469282e1007e37cc37288f5195223b426487090e06006c02381a510f600740b280250c0617ac06c84bb169e066200ec0150002004c00180090992042c1cc80f90f7a1734041401b800e099a00cc001001e1c0c00c8703002f000400780070012004c17080b9002e3a841f8818d0b1237ca00cc93f0235005e000800f1d4224fc01d401580021d5c0074013804e0002002c7950003003c003800300120dd438380010c02063400281030b1e14641c582770706028c00380030012002c1ba80010e0e001408180810bb2) (q (ReplayFast.packedGroup 1 0x378421080f50e461a6c3f783f1012209ec5d04003800e000400980150012003c00c80b90842000c350811b0ae2003404681dd019a1c8439181030ada) (ReplayFast.packedGroup 0 0x70026000400a8009001e000c04c81030b1e132435c8645013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476231 : (runProg 6 (evenMask 217) (s2476231,get4 s2476231 0) p2476231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h53 h56 h58 h59 h61 h64 h91 h100 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476231 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z998 u92 92),Z4093,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u100 Z1722 100),Z2432⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3708,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u56 Z1176 56),(R u70 Z1947 70),Z2617⟩,⟨⟨Z587,Z3883,Z587,Z587⟩,(R u28 Z1393 28),(R Z2164 u122 122),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u1 Z795 1),Z3984,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1541 27),(R Z2327 u125 125),Z3198⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3451,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4134,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u107 (R u100 Z1780 100) 107),Z2473⟩,⟨⟨(R u65 Z405 65),Z3760,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1226 57),(R u71 Z1991 71),Z2647⟩,⟨⟨(R u6 Z635 6),Z3918,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1465,(R u107 Z2219 107),Z2849⟩,⟨⟨Z852,Z4010,Z852,Z852⟩,Z1576,Z2348,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3547,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1093 70),Z4165,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1847 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z453,Z3809,Z453,Z453⟩,(R Z1294 u58 58),(R u100 Z2042 100),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z697 7),Z3942,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1491,(R u107 Z2256 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z889,Z4031,Z889,Z889⟩,Z1633,Z2372,Z3293⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3639,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1127 7),Z1905,Z2568⟩,⟨⟨Z527,Z3860,Z527,Z527⟩,(R u28 (R u27 Z1377 27) 28),(R u121 Z2107 121),(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨Z749,Z3964,Z749,Z749⟩,Z1517,Z2281,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z937,Z4055,Z937,Z937⟩,(R u65 Z1673 65),(R u107 Z2409 107),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1003 u92 92),Z4099,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u100 Z1730 100),Z2442⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3732,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1190,Z1952,Z2623⟩,⟨⟨(R Z601 u5 5),Z3900,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1430,(R Z2168 u122 122),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R u1 Z806 1),Z3990,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1546 27),Z2332,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3489,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1063 6),Z4140,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1826 100),Z2484⟩,⟨⟨Z417,Z3776,Z417,Z417⟩,(R u57 Z1234 57),(R u71 Z1999 71),(R u56 Z2652 56)⟩,⟨⟨(R u6 Z653 6),Z3924,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1477 u125 125),Z2223,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z860,Z4014,Z860,Z860⟩,(R Z1585 u91 91),Z2358,Z3245⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3575,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1100 70),(R u100 Z1851 100),(R u121 Z2523 121)⟩,⟨⟨Z463,Z3828,Z463,Z463⟩,(R (R Z1317 u92 92) u122 122),(R u57 Z2070 57),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z714 71),Z3946,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1497,(R u100 Z2260 100),(R u121 Z2942 121)⟩,⟨⟨Z896,Z4037,Z896,Z896⟩,Z1637,Z2380,Z3300⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3645,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1146 71),(R u6 Z1915 6),Z2580⟩,⟨⟨Z566,Z3866,Z566,Z566⟩,(R u28 (R u27 Z1381 27) 28),Z2119,(R u56 Z2764 56)⟩,⟨⟨Z760,Z3968,Z760,Z760⟩,Z1522,(R Z2299 u61 61),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R Z950 u91 91),Z4061,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u65 Z1682 65),(R u107 Z2413 107),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3405,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1019 53),Z4115,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1744,(R Z2456 u64 64)⟩,⟨⟨(R u1 Z376 1),Z3739,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1212 u120 120),(R u7 Z1967 7),Z2629⟩,⟨⟨Z616,Z3906,Z616,Z616⟩,(R Z1451 u61 61),(R u107 Z2209 107),(R u56 Z2813 56)⟩,⟨⟨(R u65 Z828 65),Z3998,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1552 27),Z2336,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3517,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1071 6),Z4146,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1834 100),Z2488⟩,⟨⟨Z431,Z3786,Z431,Z431⟩,(R u121 Z1252 121),(R u71 Z2004 71),(R u56 Z2660 56)⟩,⟨⟨(R u70 Z667 70),Z3928,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2242,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z873,Z4019,Z873,Z873⟩,(R Z1611 u64 64),Z2362,Z3256⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3596,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1110,(R u53 Z1869 53),Z2541⟩,⟨⟨Z472,Z3835,Z472,Z472⟩,(R (R Z1321 u92 92) u122 122),(R u57 Z2083 57),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u71 Z723 71),Z3952,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1508,(R u100 Z2264 100),(R u121 Z3026 121)⟩,⟨⟨Z905,Z4042,Z905,Z905⟩,(R u1 Z1644 1),Z2385,Z3309⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3665,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),(R u6 Z1924 6),(R Z2589 u122 122)⟩,⟨⟨(R Z576 u92 92),Z3875,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u28 (R u27 Z1385 27) 28),(R Z2140 u58 58),(R u56 Z2768 56)⟩,⟨⟨Z777,Z3976,Z777,Z777⟩,Z1528,Z2307,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u28 Z962 28),Z4081,(R u28 Z962 28),(R u28 Z962 28)⟩,Z1693,Z2418,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3417,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1035,Z4121,Z1035,Z1035⟩,(R u107 (R u100 Z1774 100) 107),Z2462⟩,⟨⟨(R u65 Z396 65),Z3756,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1216,(R u7 Z1974 7),Z2643⟩,⟨⟨Z625,Z3912,Z625,Z625⟩,Z1456,(R u107 Z2215 107),(R u53 Z2818 53)⟩,⟨⟨(R u65 Z837 65),Z4002,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1564,Z2342,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3525,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1079,Z4152,Z1079,Z1079⟩,(R u100 Z1841 100),(R u57 Z2497 57)⟩,⟨⟨Z442,Z3801,Z442,Z442⟩,Z1269,(R u56 Z2025 56),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z674 70),Z3936,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,(R u107 Z2252 107),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z880,Z4025,Z880,Z880⟩,Z1623,Z2367,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3620,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),Z1883,(R Z2563 u58 58)⟩,⟨⟨(R u107 Z504 107),Z3841,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u28 (R u27 Z1330 27) 28),(R u121 Z2100 121),Z2753⟩,⟨⟨(R u71 Z730 71),Z3958,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1512,Z2268,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨(R u27 Z916 27),Z4049,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u1 Z1655 1),Z2396,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3690,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R u70 Z1940 70),Z2594⟩,⟨⟨Z580,Z3879,Z580,Z580⟩,(R u28 Z1389 28),Z2150,Z2797⟩,⟨⟨Z786,Z3980,Z786,Z786⟩,Z1534,Z2317,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z984,Z4087,Z984,Z984⟩,(R Z1715 u36 36),Z2422,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3380,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z999 u92 92),Z4094,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1724,Z2435⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3710,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u56 Z1178 56),(R u70 Z1949 70),(R Z2618 u59 59)⟩,⟨⟨Z590,Z3884,Z590,Z590⟩,(R u28 Z1394 28),Z2165,Z2806⟩,⟨⟨(R u1 Z798 1),Z3987,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1543,(R Z2328 u125 125),Z3199⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3456,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4137,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1784,Z2475⟩,⟨⟨(R u65 Z408 65),Z3762,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1993 71),(R u56 Z2648 56)⟩,⟨⟨(R u6 Z638 6),Z3921,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1466,(R u107 Z2220 107),Z2850⟩,⟨⟨Z854,Z4011,Z854,Z854⟩,(R Z1581 u91 91),Z2351,Z3242⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3550,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1095 70),Z4166,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1848 100),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z457,Z3823,Z457,Z457⟩,Z1301,(R u100 Z2048 100),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z701 7),Z3943,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1493,(R u107 (R u100 Z2257 100) 107),(R u121 Z2936 121)⟩,⟨⟨Z892,Z4032,Z892,Z892⟩,(R Z1634 u92 92),Z2374,Z3294⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3641,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1139 71),(R u6 Z1909 6),Z2570⟩,⟨⟨Z554,Z3861,Z554,Z554⟩,(R u28 (R u27 Z1378 27) 28),(R u121 Z2109 121),(R u53 Z2758 53)⟩,⟨⟨Z752,Z3965,Z752,Z752⟩,Z1518,Z2291,Z3083⟩,⟨⟨(R Z945 u91 91),Z4056,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1675 65),Z2410,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z4100,Z1004,Z1004⟩,(R u100 Z1731 100),Z2444⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3733,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1191,Z1958,Z2625⟩,⟨⟨(R Z602 u5 5),Z3902,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1433,(R Z2169 u122 122),(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨(R u65 Z821 65),Z3993,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1547 27),Z2333,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3491,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1065 6),Z4141,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1828 100),Z2485⟩,⟨⟨Z421,Z3778,Z421,Z421⟩,(R u57 Z1235 57),(R u71 Z2000 71),(R u56 Z2654 56)⟩,⟨⟨Z656,Z3925,Z656,Z656⟩,(R Z1478 u125 125),Z2235,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z863,Z4015,Z863,Z863⟩,(R Z1586 u91 91),Z2359,Z3246⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3579,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),Z1852,(R u121 Z2528 121)⟩,⟨⟨Z466,Z3829,Z466,Z466⟩,(R (R Z1318 u92 92) u122 122),(R u57 Z2072 57),(R Z2695 u120 120)⟩,⟨⟨(R u71 Z717 71),Z3947,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1499,Z2261,(R u121 Z2943 121)⟩,⟨⟨Z897,Z4039,Z897,Z897⟩,(R Z1638 u92 92),Z2381,Z3302⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3651,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1148 71),(R u6 Z1918 6),Z2583⟩,⟨⟨Z568,Z3868,Z568,Z568⟩,(R u28 (R u27 Z1382 27) 28),Z2122,(R u56 Z2765 56)⟩,⟨⟨Z771,Z3973,Z771,Z771⟩,Z1523,(R Z2301 u61 61),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z951,Z4062,Z951,Z951⟩,(R u65 Z1684 65),(R u107 Z2414 107),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3410,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1022 53),Z4116,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1746,(R Z2458 u64 64)⟩,⟨⟨(R u1 Z379 1),Z3746,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1213 u120 120),(R u7 Z1968 7),Z2640⟩,⟨⟨Z618,Z3907,Z618,Z618⟩,(R Z1453 u61 61),(R u107 Z2211 107),(R u56 Z2814 56)⟩,⟨⟨(R u65 Z830 65),Z3999,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1553 27),Z2339,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1073 6),Z4147,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1835 100),(R u57 Z2490 57)⟩,⟨⟨Z434,Z3787,Z434,Z434⟩,(R u121 Z1260 121),Z2005,Z2662⟩,⟨⟨(R u70 Z668 70),Z3933,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1482,(R (R Z2245 u36 36) u43 43),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z875,Z4021,Z875,Z875⟩,Z1616,Z2363,Z3257⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3602,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1113 7),(R Z1874 u5 5),Z2547⟩,⟨⟨Z474,Z3837,Z474,Z474⟩,(R u28 (R u27 Z1323 27) 28),(R u121 (R u107 Z2093 107) 121),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u71 Z726 71),Z3953,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1509,Z2265,(R u121 Z3027 121)⟩,⟨⟨(R u27 Z907 27),Z4045,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1647 1),Z2386,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3668,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),(R u6 Z1925 6),(R Z2591 u122 122)⟩,⟨⟨(R Z577 u92 92),Z3876,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u28 Z1386 28),(R Z2141 u58 58),Z2770⟩,⟨⟨Z778,Z3977,Z778,Z778⟩,Z1531,Z2309,Z3158⟩,⟨⟨Z978,Z4082,Z978,Z978⟩,Z1698,(R u107 Z2419 107),Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3441,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1041,Z4122,Z1041,Z1041⟩,(R u100 Z1775 100),Z2464⟩,⟨⟨(R u65 Z399 65),Z3757,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1976 7),Z2644⟩,⟨⟨(R Z627 u69 69),Z3913,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1457,(R u107 Z2216 107),(R u53 Z2819 53)⟩,⟨⟨Z840,Z4003,Z840,Z840⟩,Z1569,Z2343,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z188,Z3534,Z188,Z188⟩,⟨(R u70 Z1086 70),Z4155,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1842 100),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z448,Z3803,Z448,Z448⟩,Z1274,(R Z2033 u36 36),Z2677⟩,⟨⟨(R u70 Z676 70),Z3937,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,(R u107 Z2253 107),(R u57 Z2926 57)⟩,⟨⟨Z882,Z4026,Z882,Z882⟩,Z1627,Z2368,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3632,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),Z1889,(R Z2565 u58 58)⟩,⟨⟨(R u107 Z507 107),Z3854,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u27 Z1333 27),(R u121 (R u107 Z2102 107) 121),(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨(R u71 Z732 71),Z3961,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,(R u100 Z2269 100),(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨Z925,Z4050,Z925,Z925⟩,(R u1 Z1658 1),Z2398,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3691,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1164,(R u70 Z1941 70),Z2595⟩,⟨⟨Z583,Z3880,Z583,Z583⟩,(R u28 Z1390 28),Z2154,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z787,Z3981,Z787,Z787⟩,(R u27 Z1535 27),(R Z2323 u125 125),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z989,Z4088,Z989,Z989⟩,(R Z1716 u36 36),Z2424,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3382,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1001 u92 92),Z4095,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1725,Z2437⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3712,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u56 Z1181 56),(R u70 Z1950 70),(R Z2619 u59 59)⟩,⟨⟨Z596,Z3885,Z596,Z596⟩,(R u28 Z1395 28),(R Z2166 u122 122),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R u1 Z800 1),Z3988,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1544,Z2329,Z3200⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3472,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1057,Z4138,Z1057,Z1057⟩,(R u107 Z1786 107),Z2482⟩,⟨⟨(R u65 Z411 65),Z3763,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1994 71),Z2649⟩,⟨⟨(R u6 Z641 6),Z3922,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1468,(R u107 Z2221 107),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z856,Z4012,Z856,Z856⟩,(R Z1582 u91 91),Z2356,Z3243⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3551,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1097 70),Z4167,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1849 100),(R u121 Z2516 121)⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,Z1312,(R Z2061 u120 120),Z2688⟩,⟨⟨(R u7 Z704 7),Z3944,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1494,(R u107 (R u100 Z2258 100) 107),(R u121 Z2937 121)⟩,⟨⟨Z894,Z4034,Z894,Z894⟩,(R Z1635 u92 92),Z2377,Z3296⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3642,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1142 71),(R u6 Z1912 6),Z2571⟩,⟨⟨Z560,Z3862,Z560,Z560⟩,(R u28 (R u27 Z1379 27) 28),Z2117,(R u53 Z2759 53)⟩,⟨⟨Z755,Z3966,Z755,Z755⟩,Z1519,Z2294,Z3095⟩,⟨⟨(R Z948 u91 91),Z4057,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u65 Z1676 65),Z2411,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1008 53),Z4101,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u100 Z1733 100),Z2446⟩,⟨⟨Z368,Z3735,Z368,Z368⟩,Z1194,(R u7 Z1962 7),Z2626⟩,⟨⟨Z610,Z3904,Z610,Z610⟩,Z1439,(R u107 Z2201 107),(R u56 Z2811 56)⟩,⟨⟨(R u65 Z824 65),Z3994,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1549,Z2334,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3495,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1067 6),Z4144,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1831 100),Z2486⟩,⟨⟨Z425,Z3780,Z425,Z425⟩,(R u121 Z1249 121),(R u71 Z2002 71),Z2656⟩,⟨⟨(R u70 Z661 70),Z3926,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1479 u125 125),Z2236,(R u56 Z2860 56)⟩,⟨⟨Z866,Z4016,Z866,Z866⟩,Z1587,Z2360,Z3247⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3589,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1103 70),(R u53 Z1860 53),(R u121 Z2529 121)⟩,⟨⟨Z468,Z3830,Z468,Z468⟩,(R (R Z1319 u92 92) u122 122),(R u57 Z2074 57),(R u53 Z2706 53)⟩,⟨⟨(R u71 Z720 71),Z3948,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,Z2262,(R u121 Z2944 121)⟩,⟨⟨Z898,Z4040,Z898,Z898⟩,(R Z1639 u92 92),Z2382,Z3303⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3661,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),(R u6 Z1920 6),Z2586⟩,⟨⟨(R Z574 u92 92),Z3873,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u28 (R u27 Z1383 27) 28),Z2126,(R u56 Z2766 56)⟩,⟨⟨Z772,Z3974,Z772,Z772⟩,Z1525,Z2303,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z952,Z4077,Z952,Z952⟩,(R u65 Z1685 65),(R u107 Z2415 107),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3412,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1025 u5 5),Z4117,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1768 u36 36) u43 43),(R Z2459 u64 64)⟩,⟨⟨(R u1 Z385 1),Z3749,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1214 u120 120),(R u7 Z1971 7),Z2641⟩,⟨⟨Z619,Z3908,Z619,Z619⟩,(R Z1454 u61 61),(R u107 Z2213 107),(R u56 Z2815 56)⟩,⟨⟨(R u65 Z832 65),Z4000,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1562,Z2340,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1074 6),Z4150,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1837 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z437,Z3789,Z437,Z437⟩,(R u121 Z1261 121),Z2011,(R u56 Z2665 56)⟩,⟨⟨(R u70 Z670 70),Z3934,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1484,(R u107 Z2250 107),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z876,Z4023,Z876,Z876⟩,Z1617,Z2365,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3613,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1116 7),Z1879,Z2551⟩,⟨⟨(R u27 Z486 27),Z3839,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u28 (R u27 Z1324 27) 28),(R u121 Z2096 121),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u71 Z727 71),Z3954,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1510,(R u100 Z2266 100),(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨Z911,Z4046,Z911,Z911⟩,(R u1 Z1649 1),Z2390,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3670,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u70 Z1935 70),(R Z2592 u122 122)⟩,⟨⟨(R Z578 u92 92),Z3877,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u28 Z1387 28),(R Z2142 u58 58),Z2771⟩,⟨⟨Z781,Z3978,Z781,Z781⟩,Z1532,Z2311,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z980,Z4083,Z980,Z980⟩,Z1701,(R u107 Z2420 107),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3445,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4132,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u107 (R u100 Z1777 100) 107),Z2469⟩,⟨⟨(R u65 Z402 65),Z3758,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1223 57),(R u7 Z1978 7),Z2645⟩,⟨⟨(R Z628 u69 69),Z3914,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1460,(R u107 Z2217 107),Z2823⟩,⟨⟨Z845,Z4004,Z845,Z845⟩,Z1570,Z2345,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3545,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1089 70),Z4156,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1845 100),(R u57 Z2502 57)⟩,⟨⟨Z450,Z3805,Z450,Z450⟩,Z1275,(R u100 Z2038 100),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z677 70),Z3938,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,(R u107 (R u100 Z2254 100) 107),(R u57 Z2927 57)⟩,⟨⟨Z884,Z4029,Z884,Z884⟩,Z1628,Z2369,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3633,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1124 7),(R (R Z1901 u69 69) u117 117),(R Z2566 u58 58)⟩,⟨⟨(R u107 Z513 107),Z3858,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R u27 Z1348 27) u59 59),(R u121 (R u107 Z2104 107) 121),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨Z739,Z3962,Z739,Z739⟩,Z1514,Z2276,Z3052⟩,⟨⟨Z928,Z4052,Z928,Z928⟩,(R u1 Z1659 1),(R Z2404 u43 43),Z3317⟩⟩,⟨⟨⟨Z315,Z3696,Z315,Z315⟩,(R u56 Z1170 56),(R u70 Z1944 70),(R Z2615 u59 59)⟩,⟨⟨Z584,Z3881,Z584,Z584⟩,(R u28 Z1391 28),Z2156,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z789,Z3982,Z789,Z789⟩,Z1537,(R Z2325 u125 125),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z990,Z4089,Z990,Z990⟩,(R u100 Z1720 100),(R u107 Z2425 107),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3384,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1002 u92 92),Z4096,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1727,Z2440⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3713,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1184,(R u70 Z1951 70),(R Z2620 u59 59)⟩,⟨⟨Z599,Z3886,Z599,Z599⟩,Z1428,(R Z2167 u122 122),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨(R u1 Z804 1),Z3989,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1545 27),Z2330,Z3204⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3488,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1060 6),Z4139,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u107 Z1789 107),Z2483⟩,⟨⟨(R u65 Z412 65),Z3775,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1997 71),Z2651⟩,⟨⟨(R u6 Z650 6),Z3923,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1476 u125 125),(R u107 Z2222 107),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨Z858,Z4013,Z858,Z858⟩,(R Z1583 u91 91),Z2357,Z3244⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3566,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1099 70),(R u100 Z1850 100),(R u121 Z2522 121)⟩,⟨⟨Z460,Z3827,Z460,Z460⟩,(R Z1316 u92 92),Z2064,(R u100 Z2689 100)⟩,⟨⟨(R u7 Z706 7),Z3945,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1496,(R u107 Z2259 107),(R u121 Z2938 121)⟩,⟨⟨Z895,Z4035,Z895,Z895⟩,(R Z1636 u92 92),Z2379,Z3297⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3644,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1144 71),(R u6 Z1914 6),Z2579⟩,⟨⟨Z562,Z3863,Z562,Z562⟩,(R u28 (R u27 Z1380 27) 28),Z2118,(R u53 Z2760 53)⟩,⟨⟨Z758,Z3967,Z758,Z758⟩,Z1520,(R Z2297 u61 61),(R Z3099 u122 122)⟩,⟨⟨(R Z949 u91 91),Z4060,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u65 Z1679 65),Z2412,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1013 53),Z4114,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1736,Z2453⟩,⟨⟨(R u1 Z373 1),Z3737,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1200,(R u7 Z1965 7),Z2627⟩,⟨⟨Z612,Z3905,Z612,Z612⟩,(R Z1450 u61 61),(R u107 Z2206 107),(R u56 Z2812 56)⟩,⟨⟨(R u65 Z826 65),Z3997,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1550,Z2335,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3496,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1069 6),Z4145,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1833 100),Z2487⟩,⟨⟨Z428,Z3784,Z428,Z428⟩,(R u121 Z1251 121),(R u71 Z2003 71),(R u56 Z2658 56)⟩,⟨⟨(R u70 Z664 70),Z3927,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1480 u125 125),Z2239,(R u56 Z2865 56)⟩,⟨⟨Z872,Z4018,Z872,Z872⟩,(R u28 Z1598 28),Z2361,Z3255⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3591,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1105,(R u53 Z1866 53),(R Z2537 u117 117)⟩,⟨⟨Z469,Z3833,Z469,Z469⟩,(R Z1320 u122 122),(R u57 Z2081 57),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u71 Z721 71),Z3951,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1502,(R u100 Z2263 100),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z902,Z4041,Z902,Z902⟩,Z1640,Z2384,Z3306⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3663,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),(R u6 Z1923 6),(R Z2588 u122 122)⟩,⟨⟨Z575,Z3874,Z575,Z575⟩,(R u28 (R u27 Z1384 27) 28),(R Z2138 u58 58),(R u56 Z2767 56)⟩,⟨⟨Z775,Z3975,Z775,Z775⟩,Z1526,Z2306,(R Z3103 u92 92)⟩,⟨⟨(R u28 Z956 28),Z4079,(R u28 Z956 28),(R u28 Z956 28)⟩,Z1687,Z2416,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z4120,Z1032,Z1032⟩,(R u100 Z1773 100),(R Z2461 u64 64)⟩,⟨⟨Z391,Z3754,Z391,Z391⟩,(R Z1215 u120 120),(R u7 Z1973 7),Z2642⟩,⟨⟨Z622,Z3911,Z622,Z622⟩,Z1455,(R u107 Z2214 107),(R u53 Z2817 53)⟩,⟨⟨(R u65 Z834 65),Z4001,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1563,Z2341,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1077 6),Z4151,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1839 100),(R u57 Z2496 57)⟩,⟨⟨Z440,Z3792,Z440,Z440⟩,(R Z1263 u91 91),(R u56 Z2019 56),Z2675⟩,⟨⟨(R u70 Z673 70),Z3935,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1485,(R u107 (R u100 Z2251 100) 107),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z878,Z4024,Z878,Z878⟩,Z1622,Z2366,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3619,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1118 7),Z1880,(R Z2562 u58 58)⟩,⟨⟨Z501,Z3840,Z501,Z501⟩,(R u28 (R u27 Z1327 27) 28),(R u121 Z2098 121),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u71 Z729 71),Z3957,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1511,(R u100 Z2267 100),(R u121 Z3036 121)⟩,⟨⟨(R u27 Z913 27),Z4047,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1653 1),Z2392,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3689,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u70 Z1938 70),(R Z2593 u122 122)⟩,⟨⟨(R Z579 u92 92),Z3878,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u28 Z1388 28),(R Z2143 u58 58),Z2796⟩,⟨⟨Z784,Z3979,Z784,Z784⟩,Z1533,Z2315,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z981,Z4084,Z981,Z981⟩,Z1710,(R u107 Z2421 107),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3446,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4133,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1778 100),Z2471⟩,⟨⟨(R u65 Z403 65),Z3759,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1225 57),(R u71 Z1988 71),Z2646⟩,⟨⟨Z633,Z3917,Z633,Z633⟩,Z1462,(R u107 Z2218 107),Z2824⟩,⟨⟨Z849,Z4009,Z849,Z849⟩,Z1575,Z2346,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3546,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1091 70),Z4157,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1846 100),(R u57 Z2503 57)⟩,⟨⟨Z451,Z3806,Z451,Z451⟩,(R u28 Z1280 28),Z2039,Z2682⟩,⟨⟨(R u70 Z679 70),Z3940,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,(R u107 Z2255 107),(R u57 Z2928 57)⟩,⟨⟨Z886,Z4030,Z886,Z886⟩,Z1629,Z2371,Z3291⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3635,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1126 7),(R (R Z1902 u69 69) u117 117),(R Z2567 u58 58)⟩,⟨⟨(R Z521 u91 91),Z3859,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u28 (R u27 Z1376 27) 28),(R u121 (R u107 Z2106 107) 121),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨Z746,Z3963,Z746,Z746⟩,Z1516,Z2278,(R u28 Z3072 28)⟩,⟨⟨Z931,Z4054,Z931,Z931⟩,(R u65 Z1670 65),(R Z2407 u43 43),Z3318⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3707,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u56 Z1172 56),(R u70 Z1946 70),(R Z2616 u59 59)⟩,⟨⟨Z586,Z3882,Z586,Z586⟩,(R u28 Z1392 28),Z2161,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z792,Z3983,Z792,Z792⟩,Z1538,(R Z2326 u125 125),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z993,Z4091,Z993,Z993⟩,(R u100 Z1721 100),(R u107 Z2427 107),Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476231 ok2476231)
