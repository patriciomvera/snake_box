import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2471392 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2072701) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 3506553) (lf 127005875298467) (lf 127005875298467)) (lf 6778691653) (lf 123710025195735)) (node (node (lf 954848893111279762) (lf 3482023) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12684992683) (lf 119858981978166) (lf 12684992683) (lf 12684992683)) (lf 14027432139) (lf 13134568226422340206660)) (node (node (lf 10404224882845128286226) (lf 3178801) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12685058213) (lf 131956831289446) (lf 12685058213) (lf 12685058213)) (lf 51132995510293) (lf 136905372803241)) (node (node (lf 1297089471455674396) (lf 3490135) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 33539064504365) (lf 999920078253801626) (lf 16040911055))) (node (node (node (lf 1417373) (lf 139104060407996) (lf 1417373) (lf 1417373)) (node (lf 57728186064937) (lf 3506559) (lf 57728186064937) (lf 57728186064937)) (lf 5839118407) (lf 9371954918371161194702)) (node (node (lf 118207768879251) (lf 3211535) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468971) (lf 136351925076026) (lf 7449468971) (lf 7449468971)) (lf 5302214727) (lf 61029808365639)) (node (node (lf 2214830107) (lf 3227961) (lf 2214830107) (lf 2214830107)) (lf 105015777091751) (lf 1761367) (lf 68727060930661)) (node (node (lf 10699552938607316860963) (lf 3408225) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 851282596235411612) (lf 68725987057741) (lf 13577312604388730732592))) (node (node (node (lf 1812127763) (lf 140754603065534) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034123428) (lf 139648178307096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294601) (lf 141302345490653)) (node (node (lf 31338296188951) (lf 3424537) (lf 31338296188951) (lf 31338296188951)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (lf 16040845519) (lf 1071984270166769830)) (node (node (lf 12684894365) (lf 3178821) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 999917878962077846) (lf 15906676909)) (node (node (lf 10773348923201055662114) (lf 3408231) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 105015911309471) (lf 139103053766813) (lf 132506789224625))) (node (node (node (lf 29139004497941) (lf 1157564759124410592) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550791339) (lf 102266661453876) (lf 12550791339) (lf 12550791339)) (lf 120410416439491) (lf 6913040483)) (node (node (lf 119309428007061) (lf 3309861) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482899) (lf 126458467762266) (lf 1482899) (lf 1482899)) (lf 131956429430990) (lf 8121032805)) (node (node (lf 6375858207) (lf 3342667) (lf 6375858207) (lf 6375858207)) (lf 34638710399003) (lf 1117015867454554264) (lf 69826572574767)) (node (node (lf 56627600613411) (lf 3408241) (lf 56627600613411) (lf 56627600613411)) (lf 5033746499) (lf 69825498701915) (lf 206716307046456)))) (node (node (node (node (lf 1597587) (lf 1711436586065690684) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999074) (lf 3375485) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 125907840311491) (lf 123710025162959)) (node (node (lf 30238247673875) (lf 3178761) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906250925) (lf 131953610063926) (lf 15906250925) (lf 15906250925)) (lf 14027432133) (lf 13134568226422339960868)) (node (node (lf 102814874558611) (lf 3375413) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 136355548954736) (lf 103915996881045) (lf 103915996881045)) (lf 12544200348022960848916) (lf 1117024664621465768)) (node (node (lf 123705863938201) (lf 3440987) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860061) (lf 53332555817045) (lf 140203773452495))) (node (node (node (lf 385055) (lf 69827243532351) (lf 385055) (lf 385055)) (node (lf 89464347826474012186542088) (lf 100065759117336) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687948871) (lf 9371954918370892693662)) (node (node (lf 118208171532435) (lf 3326223) (lf 118208171532435) (lf 118208171532435)) (node (lf 91277957943850287122169894) (lf 1753174) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7449731143) (lf 13208364209916567371846)) (node (node (lf 2214830101) (lf 3506491) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 52232641372183) (lf 68727060930605)) (node (node (lf 11476983971) (lf 3514795) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 105180088500219139439820828) (lf 132507192107185))) (node (node (node (lf 10134659219) (lf 141304359002361) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034107016) (lf 1376296) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1477237857080344584) (lf 141302345490641)) (node (node (lf 10330428896601853558792) (lf 3195163) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1369155862660497452) (lf 138552693194836) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 6510223439) (lf 66527500755045)) (node (node (lf 14832607389) (lf 3211591) (lf 14832607389) (lf 14832607389)) (lf 101717107875993) (lf 119311441764505) (lf 132507057823949)) (node (node (lf 125905692565667) (lf 3539303) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833775) (lf 139103322218701) (lf 9445818464107209818288))) (node (node (node (lf 10182836931263069331474) (lf 3162371) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288703019) (lf 119858847760436) (lf 3288703019) (lf 3288703019)) (lf 981897982156300482) (lf 6913024035)) (node (node (lf 7969714099905612644488) (lf 3309863) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1532067) (lf 139652607492186) (lf 1532067) (lf 1532067)) (lf 5704933443) (lf 66528037642281)) (node (node (lf 14966595743) (lf 3342673) (lf 14966595743) (lf 14966595743)) (lf 11585104750433446215706) (lf 51133398278171) (lf 13503584177088541343790)) (node (node (lf 56628003266595) (lf 3359091) (lf 56628003266595) (lf 56628003266595)) (lf 13356277955) (lf 53332690001951) (lf 136904835801273)))) (node (node (node (node (lf 2751668233) (lf 1711436585126035516) (lf 2751668233) (lf 2751668233)) (node (lf 31338833174565) (lf 3473789) (lf 31338833174565) (lf 31338833174565)) (lf 125358017388738) (lf 140202833862815)) (node (node (lf 47832447000599) (lf 3293449) (lf 47832447000599) (lf 47832447000599)) (node (lf 8707709976289488486564) (lf 1523770) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15906480325) (lf 129757943210180)) (node (node (lf 120407194820755) (lf 3506485) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307581975) (lf 139654620758136) (lf 34638307581975) (lf 34638307581975)) (lf 119311307415701) (lf 15906463915)) (node (node (lf 123156108116120) (lf 3277149) (lf 123156108116120) (lf 123156108116120)) (lf 11658900734477227884572) (lf 51133398294605) (lf 62129856946281))) (node (node (node (lf 1433759) (lf 1720444884831944766) (lf 1433759) (lf 1433759)) (node (lf 128104447402149) (lf 117657945423896) (lf 128104447402149) (lf 128104447402149)) (lf 127008023044291) (lf 53332690051105)) (node (node (lf 963857191877664914) (lf 3195157) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16040468655) (lf 1884262) (lf 16040468655) (lf 16040468655)) (lf 14027448519) (lf 131407277777095)) (node (node (lf 6241361941) (lf 3277117) (lf 6241361941) (lf 6241361941)) (lf 31339772813337) (lf 1540282755446259734) (lf 13429788193594314162220)) (node (node (lf 29139809902627) (lf 3309923) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705583) (lf 123709890978005) (lf 141303419363505))) (node (node (node (lf 1237139) (lf 141304358969569) (lf 1237139) (lf 1237139)) (node (lf 1342097980676988962) (lf 123156577386536) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 50032947060803) (lf 141302345474209)) (node (node (lf 101715094462613) (lf 3490077) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 125358687682646) (lf 132503030833321) (lf 132503030833321)) (lf 7583965261) (lf 7584161895)) (node (node (lf 2214846487) (lf 3408201) (lf 2214846487) (lf 2214846487)) (lf 136901614280873) (lf 136904298930389) (lf 139104127590605)) (node (node (lf 125906229469349) (lf 3309933) (lf 125906229469349) (lf 125906229469349)) (lf 1144019321196298398) (lf 9298167940976811344076) (lf 1007699))) (node (node (node (lf 99516339626131) (lf 3227907) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703013) (lf 131953475846196) (lf 3288703013) (lf 3288703013)) (lf 6241755211) (lf 57731139264581)) (node (node (lf 7969822190145161560200) (lf 3457321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661720085) (lf 136354475212896) (lf 33538661720085) (lf 33538661720085)) (lf 5839151123) (lf 136904835916005)) (node (node (lf 12819095703) (lf 3424597) (lf 12819095703) (lf 12819095703)) (lf 12685107371) (lf 104576584816600607743361050) (lf 16175194319)) (node (node (lf 10847144907794660253730) (lf 3506547) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1613893) (lf 69825364451415) (lf 136904768684216)))) (node (node (node (node (lf 368669) (lf 140754468831452) (lf 368669) (lf 368669)) (node (lf 57727649128485) (lf 3383707) (lf 57727649128485) (lf 57727649128485)) (lf 1630279) (lf 140202699612367)) (node (node (lf 10256632915856673923090) (lf 3260685) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4228259887) (lf 123157785346106) (lf 4228259887) (lf 4228259887)) (lf 5436465227) (lf 1062977070777794724)) (node (node (lf 981871590655615122) (lf 3424567) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579666835849238) (lf 120960776315028) (lf 130857723052202)) (node (node (lf 6644080675) (lf 3277151) (lf 6644080675) (lf 6644080675)) (lf 139100906021037) (lf 68725718605853) (lf 13577312605488510992464))) (node (node (node (lf 1204243) (lf 141304358887615) (lf 1204243) (lf 1204243)) (node (lf 128105521160357) (lf 126454038577176) (lf 128105521160357) (lf 128105521160357)) (lf 126458200121538) (lf 12986944728738600452128)) (node (node (lf 18143619768341) (lf 3211543) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 2080894) (lf 12819226791) (lf 12819226791)) (lf 14966972619) (lf 130857454854342)) (node (node (lf 10537361557) (lf 3277119) (lf 10537361557) (lf 10537361557)) (lf 66524279136281) (lf 122609976533143) (lf 16175177933)) (node (node (lf 55528357437477) (lf 3424613) (lf 55528357437477) (lf 55528357437477)) (lf 11732412989545260630046) (lf 121510733455565) (lf 141303419347153))) (node (node (node (lf 46730922074131) (lf 141304224686305) (lf 46730922074131) (lf 46730922074131)) (node (lf 102815948431523) (lf 136350717116456) (lf 102815948431523) (lf 102815948431523)) (lf 13893214411) (lf 9445746397716005191840)) (node (node (lf 119309428007063) (lf 3277089) (lf 119309428007063) (lf 119309428007063)) (node (lf 131953275011240) (lf 138552827412566) (lf 131953275011240) (lf 131953275011240)) (lf 132506252353743) (lf 7047274537)) (node (node (lf 4228112411) (lf 3162443) (lf 4228112411) (lf 4228112411)) (lf 1116994424628740264) (lf 1117015867454570708) (lf 69826572574823)) (node (node (lf 1026919682362613922) (lf 3285391) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 4765294659) (lf 9298167940976408625308) (lf 25233924200))) (node (node (node (lf 117108525703317) (lf 3326211) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315234853) (lf 102266795671606) (lf 7315234853) (lf 7315234853)) (lf 7315529805) (lf 55531981545509)) (node (node (lf 50031738724379) (lf 3244331) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387141674136010772) (lf 131956697071716) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1744981) (lf 136904835915945)) (node (node (lf 1318945) (lf 3359063) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 121510733373595) (lf 132507192058031)) (node (node (lf 100617059377319) (lf 3408249) (lf 100617059377319) (lf 100617059377319)) (lf 55530505150531) (lf 69825364418639) (lf 8389615675))))) (node (node (node (node (node (lf 548883) (lf 68727732019261) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 3539321) (lf 127005875364007) (lf 127005875364007)) (lf 55531042086981) (lf 123710025195727)) (node (node (lf 954862087250813074) (lf 3514795) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 15906218155) (lf 123157516910646) (lf 15906218155) (lf 15906218155)) (lf 13758980293) (lf 13134568226422340206628)) (node (node (lf 10404368998033204142098) (lf 3211569) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148056213) (lf 136354877866086) (lf 12148056213) (lf 12148056213)) (lf 1531274456545771588) (lf 1117024664621465828)) (node (node (lf 88521357631641) (lf 3539287) (lf 88521357631641) (lf 88521357631641)) (lf 33539064504349) (lf 120960977551514) (lf 16040911023))) (node (node (node (lf 1679517) (lf 1153060608667254972) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 3539327) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6912860231) (lf 8265145767599913156766)) (node (node (lf 100615985504407) (lf 3244303) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243495) (lf 138550948364346) (lf 4228243495) (lf 4228243495)) (lf 6375989323) (lf 61029808365607)) (node (node (lf 1946378261) (lf 3359035) (lf 1946378261) (lf 1946378261)) (lf 101717107859607) (lf 52232641470535) (lf 62129722662989)) (node (node (lf 11208532131) (lf 3440993) (lf 11208532131) (lf 11208532131)) (lf 1135011022429913260) (lf 68725987057693) (lf 132507192107241))) (node (node (node (lf 5570224147) (lf 140754602934462) (lf 5570224147) (lf 5570224147)) (node (lf 8560081976655523119240) (lf 98967321215016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5436383241) (lf 123710025179345)) (node (node (lf 18143619751945) (lf 3490073) (lf 18143619751945) (lf 18143619751945)) (node (lf 62125695688745) (lf 126458065109076) (lf 62125695688745) (lf 62125695688745)) (lf 8781650092566125297862) (lf 130857387475110)) (node (node (lf 14832378013) (lf 3195205) (lf 14832378013) (lf 14832378013)) (lf 11511308765289750265880) (lf 122060220711062) (lf 16980484301)) (node (node (lf 95119098552483) (lf 3424615) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866551) (lf 123709890928845) (lf 9445818464107210014928))) (node (node (node (lf 46731190542357) (lf 1157564759124345056) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550758563) (lf 1474612) (lf 12550758563) (lf 12550758563)) (lf 13893198019) (lf 6778806339)) (node (node (lf 119307817394313) (lf 3162407) (lf 119307817394313) (lf 119307817394313)) (node (lf 1532087) (lf 131956025983066) (lf 1532087) (lf 1532087)) (lf 131956429430988) (lf 66527500738601)) (node (node (lf 10805829787) (lf 3457359) (lf 10805829787) (lf 10805829787)) (lf 11584834534455803985946) (lf 1794139) (lf 69826438291535)) (node (node (lf 30239724216359) (lf 3441009) (lf 30239724216359) (lf 30239724216359)) (lf 5570617411) (lf 53332690034719) (lf 141303956185305)))) (node (node (node (node (lf 1597603) (lf 1711436586065559612) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652258) (lf 3391869) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 125908377182403) (lf 140202833862871)) (node (node (lf 47830433718291) (lf 3211529) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992677) (lf 136351656640566) (lf 12684992677) (lf 12684992677)) (lf 14832771277) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 3391797) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 138554572243056) (lf 846777897163456660) (lf 846777897163456660)) (lf 1531274456545656852) (lf 1117024664621449384)) (node (node (lf 88521290514584) (lf 3490139) (lf 88521290514584) (lf 88521290514584)) (lf 68723570810925) (lf 53332555817037) (lf 140203773452463))) (node (node (node (lf 647199) (lf 69826438225983) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582280) (lf 102264782405656) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12027736550504854511682) (lf 9371950412022486253726)) (node (node (lf 118209782145171) (lf 3490067) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 1785946) (lf 11879702699) (lf 11879702699)) (lf 7449862223) (lf 13208364209916567371814)) (node (node (lf 4093911069) (lf 3522875) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 1540282755446358086) (lf 68726792429645)) (node (node (lf 1368227) (lf 3162467) (lf 1368227) (lf 1368227)) (lf 34638576148527) (lf 105181121531399715726917660) (lf 141303419363561))) (node (node (node (lf 10403094675) (lf 141304359002353) (lf 10403094675) (lf 10403094675)) (node (lf 1400875) (lf 116559507521576) (lf 1400875) (lf 1400875)) (lf 1477237857751449608) (lf 141302345490593)) (node (node (lf 10330428900450345598984) (lf 3244315) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1369155862660481064) (lf 139652204838996) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 7583965263) (lf 7047274597)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297257) (lf 136904298930391) (lf 132507057823917)) (node (node (lf 125906229436579) (lf 3178861) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833759) (lf 139103322218653) (lf 9445818464106941382832))) (node (node (node (lf 10182981046451145187346) (lf 3187075) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3020251173) (lf 123157382692916) (lf 3020251173) (lf 3020251173)) (lf 1679437) (lf 13060754226330580041762)) (node (node (lf 7969822190145161576596) (lf 3375401) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1532051) (lf 125359358771296) (lf 1532051) (lf 1532051)) (lf 5704933395) (lf 7584161833)) (node (node (lf 10671579287) (lf 3195219) (lf 10671579287) (lf 10671579287)) (lf 11585104751532957843482) (lf 104576584825608357357961290) (lf 13503584176538181550126)) (node (node (lf 56628540137507) (lf 3391859) (lf 56628540137507) (lf 56628540137507)) (lf 13624713411) (lf 69825498701903) (lf 140754200363224)))) (node (node (node (node (lf 145138219417609) (lf 141304224653533) (lf 145138219417609) (lf 145138219417609)) (node (lf 22542605918217) (lf 3506557) (lf 22542605918217) (lf 22542605918217)) (lf 125358554259650) (lf 122610245099727)) (node (node (lf 30238650327059) (lf 3178765) (lf 30238650327059) (lf 30238650327059)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (lf 15906611405) (lf 129757943210148)) (node (node (lf 120409073901723) (lf 3522869) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396149973103861798) (lf 139654889193596) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 121510330671253) (lf 16040681643)) (node (node (lf 1335331) (lf 3342685) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 68725718605909) (lf 62129856946257))) (node (node (node (lf 1695903) (lf 1720444884026638398) (lf 1695903) (lf 1695903)) (node (lf 101716705222823) (lf 119856968712216) (lf 101716705222823) (lf 101716705222823)) (lf 127008023109831) (lf 53332555735073)) (node (node (lf 963870386017198226) (lf 3227925) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11745452199) (lf 1966192) (lf 11745452199) (lf 11745452199)) (lf 14966989007) (lf 131407277777063)) (node (node (lf 6241624093) (lf 3309885) (lf 6241624093) (lf 6241624093)) (lf 66524279136309) (lf 12617996332616565440534) (lf 13429788191944442740780)) (node (node (lf 55528088969251) (lf 3342691) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705567) (lf 123709890977997) (lf 141303419347177))) (node (node (node (lf 1269907) (lf 141304358904033) (lf 1269907) (lf 1269907)) (node (lf 1342104577880981547) (lf 125355600674856) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 50033081278531) (lf 141302345441441)) (node (node (lf 101715631349911) (lf 3178785) (lf 101715631349911) (lf 101715631349911)) (node (lf 97318457409704) (lf 126458199326806) (lf 97318457409704) (lf 97318457409704)) (lf 62128917192781) (lf 62129454243881)) (node (node (lf 4228128799) (lf 3424585) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 123709622493337) (lf 139104127590573)) (node (node (lf 125906229502117) (lf 3342701) (lf 125906229502117) (lf 125906229502117)) (lf 1144019321196232862) (lf 8265136760400524181660) (lf 811091))) (node (node (node (lf 117108525670547) (lf 3260675) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094042157) (lf 136351522422836) (lf 4094042157) (lf 4094042157)) (lf 7315497035) (lf 57731139264549)) (node (node (lf 1269787) (lf 3522857) (lf 1269787) (lf 1269787)) (node (lf 1387141674337476644) (lf 138553498501216) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 6107586627) (lf 128108608659625)) (node (node (lf 14966579351) (lf 3473749) (lf 14966579351) (lf 14966579351)) (lf 12685107355) (lf 104576584825607806998102042) (lf 16175194287)) (node (node (lf 10847144912193109418018) (lf 3539315) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 5704818755) (lf 52232909938719) (lf 1153058409375531192)))) (node (node (node (node (lf 630813) (lf 140754468831420) (lf 630813) (lf 630813)) (node (lf 57728185999397) (lf 3408255) (lf 57728185999397) (lf 57728185999397)) (lf 5302181955) (lf 140202699612319)) (node (node (lf 10256777031044749778962) (lf 3293453) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 7449485359) (lf 125356808634426) (lf 7449485359) (lf 7449485359)) (lf 5436465223) (lf 1892455)) (node (node (lf 981886983818403986) (lf 3473719) (lf 981886983818403986) (lf 981886983818403986)) (lf 1396149973036613654) (lf 118761551593620) (lf 15839346858)) (node (node (lf 2886000675) (lf 3318163) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 53332555767885) (lf 13577312605488510992432))) (node (node (node (lf 1543675923) (lf 141304358756543) (lf 1543675923) (lf 1543675923)) (node (lf 128104447385737) (lf 131951596797976) (lf 128104447385737) (lf 128104447385737)) (lf 126458200178887) (lf 1585320401457250336)) (node (node (lf 13745439023113) (lf 3227927) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452263) (lf 117661971955796) (lf 16040452263) (lf 16040452263)) (lf 16040714443) (lf 130857454854310)) (node (node (lf 12684861595) (lf 3309887) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 122060287959238) (lf 16175177901)) (node (node (lf 55528894308389) (lf 3457381) (lf 55528894308389) (lf 55528894308389)) (lf 11732696719070832476190) (lf 139103053766869) (lf 141303419347121))) (node (node (node (lf 29139004465171) (lf 141303956250849) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234467) (lf 138549740404776) (lf 11611234467) (lf 11611234467)) (lf 120410282221763) (lf 9445746397716005126304)) (node (node (lf 101715631349909) (lf 3391779) (lf 101715631349909) (lf 101715631349909)) (node (lf 1499317) (lf 139652339056726) (lf 1499317) (lf 1499317)) (lf 132506252353741) (lf 66528037642341)) (node (node (lf 6375596059) (lf 3195211) (lf 6375596059) (lf 6375596059)) (lf 1116994424628740248) (lf 1008925627905638552) (lf 62129856897103)) (node (node (lf 1026919682631049378) (lf 3309935) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5033730115) (lf 1826911) (lf 206716307046456))) (node (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315365933) (lf 1490998) (lf 7315365933) (lf 7315365933)) (lf 6241755205) (lf 59930430971973)) (node (node (lf 32437673615379) (lf 3260715) (lf 32437673615379) (lf 32437673615379)) (node (lf 11363464596172608667668) (lf 136354743648356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 51132995625029) (lf 136905372803301)) (node (node (lf 53328528793625) (lf 3408215) (lf 53328528793625) (lf 53328528793625)) (lf 12550758555) (lf 122610245001371) (lf 140203907735759)) (node (node (lf 127005338443943) (lf 3424633) (lf 127005338443943) (lf 127005338443943)) (lf 55531042021443) (lf 69825364418591) (lf 8523833435))))) (node (node (node (node (node (lf 141841429446674) (lf 68726792364093) (lf 141841429446674) (lf 141841429446674)) (node (lf 819750800968704162) (lf 3187075) (lf 819750800968704162) (lf 819750800968704162)) (lf 11953940565911115702338) (lf 140202833862875)) (node (node (lf 954862087519248530) (lf 3547567) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879686309) (lf 125356540198966) (lf 11879686309) (lf 11879686309)) (lf 14832738507) (lf 13134550210374361710628)) (node (node (lf 102815008792731) (lf 3244337) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447573) (lf 138553901154406) (lf 103916265447573) (lf 103916265447573)) (lf 1531274456545771540) (lf 1080992019110461608)) (node (node (lf 123705863954589) (lf 3359067) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 122060489179290) (lf 17114718415))) (node (node (node (lf 1679533) (lf 2089087) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 92369177608216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6912925767) (lf 9371954918371161194654)) (node (node (lf 118208171548823) (lf 3260687) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468967) (lf 139650460008506) (lf 7449468967) (lf 7449468967)) (lf 7449731147) (lf 56631493189671)) (node (node (lf 4093878299) (lf 3391803) (lf 4093878299) (lf 4093878299)) (lf 12819292311) (lf 52232641470487) (lf 62129722662957)) (node (node (lf 11476967587) (lf 3473761) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913244) (lf 68725718556749) (lf 141303419363565))) (node (node (node (lf 5570256915) (lf 1153061708313116862) (lf 5570256915) (lf 5570256915)) (node (lf 8560118005452542083208) (lf 100066832859176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1477237857751449668) (lf 141302345490649)) (node (node (lf 31338296188937) (lf 3522841) (lf 31338296188937) (lf 31338296188937)) (node (lf 62125695672361) (lf 131955623329876) (lf 62125695672361) (lf 62125695672361)) (lf 1712209) (lf 1908841)) (node (node (lf 12684861589) (lf 3227973) (lf 12684861589) (lf 12684861589)) (lf 101717107974313) (lf 123709622509781) (lf 16980484269)) (node (node (lf 99517145063587) (lf 3457383) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866543) (lf 139103322218709) (lf 9445818464107210014896))) (node (node (node (lf 46732801155093) (lf 1157564758855909600) (lf 46732801155093) (lf 46732801155093)) (node (lf 837765199746654370) (lf 116560312827956) (lf 837765199746654370) (lf 837765199746654370)) (lf 14698537163) (lf 6778806307)) (node (node (lf 119309428072601) (lf 3211559) (lf 119309428072601) (lf 119309428072601)) (node (lf 1499299) (lf 136354072559706) (lf 1499299) (lf 1499299)) (lf 5839167571) (lf 7047258153)) (node (node (lf 10805829783) (lf 3178833) (lf 10805829783) (lf 10805829783)) (lf 11585104751533025091626) (lf 52233044189267) (lf 69826438291503)) (node (node (lf 56628003282983) (lf 3457393) (lf 56628003282983) (lf 56628003282983)) (lf 6644359235) (lf 53332690001999) (lf 141303956185273)))) (node (node (node (node (lf 13020446866) (lf 14020088513050138345532) (lf 13020446866) (lf 13020446866)) (node (lf 1384489) (lf 3416479) (lf 1384489) (lf 1384489)) (lf 125908377247941) (lf 123710025162911)) (node (node (lf 30238650343447) (lf 3227913) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218149) (lf 138550679928886) (lf 15906218149) (lf 15906218149)) (lf 15906513101) (lf 130307766132901)) (node (node (lf 120409073885339) (lf 3424565) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499191) (lf 139654083887216) (lf 1499191) (lf 1499191)) (lf 121510599237829) (lf 16040960203)) (node (node (lf 123156108132508) (lf 3539291) (lf 123156108132508) (lf 123156108132508)) (lf 68723570810909) (lf 68725987057755) (lf 9372026984762097385646))) (node (node (node (lf 647215) (lf 1720444884832075870) (lf 647215) (lf 647215)) (node (lf 89464347826477860678565896) (lf 1245208) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 118211393151171) (lf 1843297)) (node (node (lf 118209782210711) (lf 3522835) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 1835104) (lf 11879702695) (lf 11879702695)) (lf 100949364644900102929465414) (lf 13208337187768711561254)) (node (node (lf 6241394717) (lf 3178813) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 1540282755446358038) (lf 68726792429613)) (node (node (lf 1400995) (lf 3195235) (lf 1400995) (lf 1400995)) (lf 34638576148511) (lf 105181121517887267174711324) (lf 132507192074449))) (node (node (node (lf 1220755) (lf 141304359002337) (lf 1220755) (lf 1220755)) (node (lf 32438747504683) (lf 117659019165736) (lf 32438747504683) (lf 32438747504683)) (lf 1477237857751433224) (lf 123709890961617)) (node (node (lf 10330428900450345582600) (lf 3277083) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 97318524526761) (lf 119861129461846) (lf 97318524526761) (lf 97318524526761)) (lf 62128917192783) (lf 57731273498665)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 123709622509721) (lf 139104396091597)) (node (node (lf 99517413531813) (lf 3195245) (lf 99517413531813) (lf 99517413531813)) (lf 860289795624386718) (lf 139103053717709) (lf 9445818463007429755056))) (node (node (node (lf 86321931657363) (lf 3195139) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009387) (lf 125356405981236) (lf 4094009387) (lf 4094009387)) (lf 5436448843) (lf 1876069)) (node (node (lf 7969822186296669536392) (lf 3408169) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 837769598329962642) (lf 126458870415456) (lf 837769598329962642) (lf 837769598329962642)) (lf 6107619411) (lf 8121032745)) (node (node (lf 12819095707) (lf 3375445) (lf 12819095707) (lf 12819095707)) (lf 12819341499) (lf 104576584825608357357961242) (lf 16175194343)) (node (node (lf 56628540203047) (lf 3424627) (lf 56628540203047) (lf 56628540203047)) (lf 13624729795) (lf 69825498701855) (lf 140754200363192)))) (node (node (node (node (lf 1245321) (lf 141304224653501) (lf 1245321) (lf 1245321)) (node (lf 31339370061861) (lf 3539325) (lf 31339370061861) (lf 31339370061861)) (lf 1026937276964839618) (lf 140202699612375)) (node (node (lf 47832446984211) (lf 3195149) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719403) (lf 117660227125306) (lf 3288719403) (lf 3288719403)) (lf 8707854109071898132676) (lf 127558718357668)) (node (node (lf 120409073868947) (lf 3359031) (lf 120409073868947) (lf 120409073868947)) (lf 1396149973103861782) (lf 120960776315076) (lf 15973843146)) (node (node (lf 2617548835) (lf 3162463) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 51133398294557) (lf 62129856946225))) (node (node (node (lf 1695919) (lf 14093884496544365527102) (lf 1695919) (lf 1695919)) (node (lf 128105521160359) (lf 123155503644696) (lf 128105521160359) (lf 128105521160359)) (lf 117661570228418) (lf 1585320401457348688)) (node (node (lf 963870386419851410) (lf 3277077) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819226795) (lf 2031736) (lf 12819226795) (lf 12819226795)) (lf 16040730831) (lf 128108608413863)) (node (node (lf 85837127663781805736280084) (lf 3162431) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772715033) (lf 122610110881991) (lf 16175177957)) (node (node (lf 55528894275619) (lf 3375461) (lf 55528894275619) (lf 55528894275619)) (lf 69823216672815) (lf 139103322218715) (lf 132507057856721))) (node (node (node (lf 1220629) (lf 141304224751857) (lf 1220629) (lf 1220629)) (node (lf 102816082665643) (lf 126455112319016) (lf 102816082665643) (lf 102816082665643)) (lf 1486230763086635074) (lf 9445746397716005191888)) (node (node (lf 119307817394327) (lf 3211553) (lf 119307817394327) (lf 119307817394327)) (node (lf 131953275027628) (lf 131955757547606) (lf 131953275027628) (lf 131953275027628)) (lf 7584096337) (lf 8121032807)) (node (node (lf 6375612447) (lf 3457353) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 136903762026649) (lf 9298240007367613317292)) (node (node (lf 810742502202319010) (lf 3162479) (lf 810742502202319010) (lf 810742502202319010)) (lf 1144019320927797406) (lf 9298167940976811344028) (lf 203417839222866))) (node (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315267629) (lf 138550545711156) (lf 7315267629) (lf 7315267629)) (lf 5436448837) (lf 59930162520133)) (node (node (lf 50029859676187) (lf 3162411) (lf 50029859676187) (lf 50029859676187)) (node (lf 1387141674337476628) (lf 139653010145376) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6107586579) (lf 136905372803303)) (node (node (lf 14966841503) (lf 3490133) (lf 14966841503) (lf 14966841503)) (lf 12819325099) (lf 122610379350219) (lf 140203907735783)) (node (node (lf 96218610196643) (lf 3252619) (lf 96218610196643) (lf 96218610196643)) (lf 6778560579) (lf 69825364451407) (lf 8523849851)))) (node (node (node (node (lf 630829) (lf 140754468700348) (lf 630829) (lf 630829)) (node (lf 57727112224777) (lf 3441023) (lf 57727112224777) (lf 57727112224777)) (lf 5839052867) (lf 140202699579599)) (node (node (lf 10256777044239291965458) (lf 3326221) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 3154468903) (lf 126456320278586) (lf 3154468903) (lf 3154468903)) (lf 6376005711) (lf 61029942616163)) (node (node (lf 981886983952621714) (lf 3506487) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416639143) (lf 120960574849172) (lf 15973564586)) (node (node (lf 6644097059) (lf 3342687) (lf 6644097059) (lf 6644097059)) (lf 139100905971885) (lf 68725987057749) (lf 13577312605488510795824))) (node (node (node (lf 1812111379) (lf 140203773386943) (lf 1812111379) (lf 1812111379)) (node (lf 128105521160329) (lf 136349643374616) (lf 128105521160329) (lf 128105521160329)) (lf 5436399685) (lf 1585320401323032608)) (node (node (lf 31337759301653) (lf 3277079) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040583343) (lf 119860995244116) (lf 16040583343) (lf 16040583343)) (lf 14966972615) (lf 1071984270166769830)) (node (node (lf 14832345243) (lf 3350935) (lf 14832345243) (lf 14832345243)) (lf 66524279119913) (lf 122060287959190) (lf 16980484325)) (node (node (lf 55528894341157) (lf 3539301) (lf 55528894341157) (lf 55528894341157)) (lf 11732696719070564040734) (lf 121510733455517) (lf 141303419314385))) (node (node (node (lf 46731190509587) (lf 9482770506747171700960) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550774955) (lf 139649252048936) (lf 12550774955) (lf 12550774955)) (lf 13758980291) (lf 9445746397715736690848)) (node (node (lf 101715094446217) (lf 3178789) (lf 101715094446217) (lf 101715094446217)) (node (lf 1532085) (lf 123159932829786) (lf 1532085) (lf 1532085)) (lf 123159329751244) (lf 7584161893)) (node (node (lf 4228112407) (lf 3244363) (lf 4228112407) (lf 4228112407)) (lf 1116994424628641944) (lf 1117012018962530456) (lf 62129856897071)) (node (node (lf 1368103) (lf 3342703) (lf 1368103) (lf 1368103)) (lf 5570601027) (lf 53332690034775) (lf 25233924152))) (node (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686315) (lf 116560447045686) (lf 11879686315) (lf 11879686315)) (lf 7315497029) (lf 57731139018789)) (node (node (lf 50031738740763) (lf 3309867) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622757) (lf 138553766936676) (lf 12416622757) (lf 12416622757)) (lf 51132995624981) (lf 132506789388457)) (node (node (lf 53328528777241) (lf 3424599) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844155546) (lf 122060556427466) (lf 140203907735727)) (node (node (lf 127005875314855) (lf 3449251) (lf 127005875314855) (lf 127005875314855)) (lf 5704884293) (lf 105784551419033653416149022) (lf 8523833403))))) (node (node (node (node (node (lf 1335443) (lf 1711436586065690716) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487970) (lf 3219847) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 117111747289283) (lf 123710025195679)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 126456051843126) (lf 12685025453) (lf 12685025453)) (lf 15906480331) (lf 13134568224772871192612)) (node (node (lf 120407194837147) (lf 3309873) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 139653412798566) (lf 101716973625493) (lf 101716973625493)) (lf 1531270608053633044) (lf 1117020816129425576)) (node (node (lf 123705863954585) (lf 3391835) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860077) (lf 1810525) (lf 17114718383))) (node (node (node (lf 13691617436) (lf 69827243663455) (lf 13691617436) (lf 13691617436)) (node (lf 89464347790445215167578120) (lf 98966247473176) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 56630687883331) (lf 9371954918371161129118)) (node (node (lf 118209782161559) (lf 3293455) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449600047) (lf 1736788) (lf 7449600047) (lf 7449600047)) (lf 6375989319) (lf 61029808136231)) (node (node (lf 6241361947) (lf 3440955) (lf 6241361947) (lf 6241361947)) (lf 12282290327) (lf 47834326425623) (lf 68727060930637)) (node (node (lf 1351843) (lf 3490145) (lf 1351843) (lf 1351843)) (lf 1135011022429847708) (lf 68725718556701) (lf 132507192107217))) (node (node (node (lf 10109185061857406386195) (lf 140203706269886) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 8560118009301034123400) (lf 102265856147496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1477224662940811272) (lf 123710025179297)) (node (node (lf 10330428900450345598996) (lf 3162395) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1369121227842879528) (lf 136353669906516) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 53331750412365) (lf 62129454243941)) (node (node (lf 14832345237) (lf 3162439) (lf 14832345237) (lf 14832345237)) (lf 136901614297269) (lf 136903762043093) (lf 139104396091621)) (node (node (lf 125905424130211) (lf 3506535) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866527) (lf 123709890928797) (lf 8892402629997261095088))) (node (node (node (lf 46732801187861) (lf 1157563659344281824) (lf 46732801187861) (lf 46732801187861)) (node (lf 1417261) (lf 117659824472116) (lf 1417261) (lf 1417261)) (lf 14698504387) (lf 6913024067)) (node (node (lf 6789122479188201341064) (lf 3227943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1499283) (lf 138553095848026) (lf 1499283) (lf 1499283)) (lf 6107603027) (lf 8121098345)) (node (node (lf 12819112095) (lf 3211601) (lf 12819112095) (lf 12819112095)) (lf 11585104751533025091610) (lf 52233044189211) (lf 13503521126143398363182)) (node (node (lf 56628540153895) (lf 3482023) (lf 56628540153895) (lf 56628540153895)) (lf 6644392003) (lf 69825498701911) (lf 141303956054201)))) (node (node (node (node (lf 1122313) (lf 14020088513050138345532) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 3441021) (lf 26940786663461) (lf 26940786663461)) (lf 116561924366530) (lf 140202833862863)) (node (node (lf 47830836387863) (lf 3260681) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906349229) (lf 139650191573046) (lf 15906349229) (lf 15906349229)) (lf 14832738501) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 3473717) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772698647) (lf 138555109113976) (lf 31339772698647) (lf 31339772698647)) (lf 121510599237781) (lf 16040960171)) (node (node (lf 123156108132504) (lf 3195229) (lf 123156108132504) (lf 123156108132504)) (lf 11658617006051033448476) (lf 53332555816989) (lf 1974385))) (node (node (node (lf 148439304618014) (lf 1720444884832075838) (lf 148439304618014) (lf 148439304618014)) (node (lf 101716168335525) (lf 116558433779736) (lf 101716168335525) (lf 101716168335525)) (lf 127007486173379) (lf 53332690051153)) (node (node (lf 819742003801809042) (lf 3178773) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819243183) (lf 1867876) (lf 12819243183) (lf 12819243183)) (lf 14027448523) (lf 13208364209916567142438)) (node (node (lf 4093878293) (lf 3195197) (lf 4093878293) (lf 4093878293)) (lf 31339772813353) (lf 1540278906820018198) (lf 13429734148748914294828)) (node (node (lf 1351717) (lf 3228003) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 105181121531399715324264476) (lf 132507192074417))) (node (node (node (lf 10403111059) (lf 141304358969585) (lf 10403111059) (lf 10403111059)) (node (lf 32438747488291) (lf 119858042454056) (lf 32438747488291) (lf 32438747488291)) (lf 1663051) (lf 141302345474265)) (node (node (lf 88520954929301) (lf 3440925) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 123159664394326) (lf 132503030849705) (lf 132503030849705)) (lf 6510223437) (lf 66528037642343)) (node (node (lf 2214846491) (lf 3375433) (lf 2214846491) (lf 2214846491)) (lf 101716973658265) (lf 136903762043033) (lf 139104396091565)) (node (node (lf 125905692598437) (lf 3244397) (lf 125905692598437) (lf 125905692598437)) (lf 1144019321196298414) (lf 139103053717661) (lf 1007715))) (node (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234859) (lf 126455917625396) (lf 7315234859) (lf 7315234859)) (lf 5167996997) (lf 59930430972003)) (node (node (lf 7969822190145161576584) (lf 3424553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482805) (lf 131956428636256) (lf 1482805) (lf 1482805)) (lf 5839151171) (lf 132506789404901)) (node (node (lf 14966579355) (lf 3391829) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 104576584825608357357895706) (lf 17114734831)) (node (node (lf 10846928735012546469922) (lf 3473779) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 111063963566275) (lf 52232909938767) (lf 140754200232120)))) (node (node (node (node (lf 1376393) (lf 141304224522429) (lf 1376393) (lf 1376393)) (node (lf 26940786647049) (lf 3359103) (lf 26940786647049) (lf 26940786647049)) (lf 125358554316997) (lf 122610245099679)) (node (node (lf 47832447049751) (lf 3244301) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (lf 1695823) (lf 129757741613220)) (node (node (lf 837756402579759250) (lf 3408183) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396146674501730326) (lf 990910679573102740) (lf 15973843114)) (node (node (lf 2885984291) (lf 3211615) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 68725718605901) (lf 62129856913489))) (node (node (node (lf 13825851550) (lf 141304358887647) (lf 13825851550) (lf 13825851550)) (node (lf 128104447402121) (lf 125354526933016) (lf 128104447402121) (lf 128104447402121)) (lf 126457663250626) (lf 1585320401457348640)) (node (node (lf 1253401) (lf 3162391) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 2064508) (lf 16040452267) (lf 16040452267)) (lf 13893198023) (lf 131407143297191)) (node (node (lf 10805813403) (lf 3211583) (lf 10805813403) (lf 10805813403)) (lf 66524279136297) (lf 122610110881943) (lf 16980517101)) (node (node (lf 29140078370853) (lf 3391845) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672799) (lf 123709890977949) (lf 132507057856689))) (node (node (node (lf 29138736029715) (lf 141304224751841) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745468587) (lf 131952670539816) (lf 11745468587) (lf 11745468587)) (lf 113813212455107) (lf 8302034753247350751392)) (node (node (lf 119307280507017) (lf 3244321) (lf 119307280507017) (lf 119307280507017)) (node (lf 131953275027624) (lf 136353804124246) (lf 131953275027624) (lf 131953275027624)) (lf 12396716473473078771788) (lf 66527500754985)) (node (node (lf 2080595991) (lf 3490121) (lf 2080595991) (lf 2080595991)) (lf 833265998702641304) (lf 136904298930329) (lf 1957999)) (node (node (lf 1026915284316102818) (lf 3211631) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1597507) (lf 9298167940976811278492) (lf 2039929))) (node (node (node (lf 99516339658901) (lf 3293443) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094009381) (lf 139650057355316) (lf 4094009381) (lf 4094009381)) (lf 6241787981) (lf 59930162520101)) (node (node (lf 32437539397651) (lf 3195179) (lf 32437539397651) (lf 32437539397651)) (node (lf 1387139475112755220) (lf 126459138850916) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 102157552558725185994768402) (lf 132506789404841)) (node (node (lf 8191210140627843104918) (lf 3539285) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819325083) (lf 122610379350171) (lf 132507192058063)) (node (node (lf 127004935774371) (lf 3375481) (lf 127004935774371) (lf 127004935774371)) (lf 46734412128323) (lf 69825364451359) (lf 8389615707)))) (node (node (node (node (lf 147339658756124) (lf 1153060608667254972) (lf 147339658756124) (lf 147339658756124)) (node (lf 31339370061833) (lf 3473791) (lf 31339370061833) (lf 31339370061833)) (lf 6912794691) (lf 140202699579551)) (node (node (lf 100615582834835) (lf 3162383) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243499) (lf 131953878499386) (lf 4228243499) (lf 4228243499)) (lf 7449747535) (lf 61029942616135)) (node (node (lf 1286173) (lf 3522871) (lf 1286173) (lf 1286173)) (lf 12416639127) (lf 990910679573102740) (lf 1941613)) (node (node (lf 6644129827) (lf 3375457) (lf 6644129827) (lf 6644129827)) (lf 139100905971869) (lf 53332555767837) (lf 13577312605488242360368))) (node (node (node (lf 5570207763) (lf 140754603065566) (lf 5570207763) (lf 5570207763)) (node (lf 6789194545579406164104) (lf 138548666662936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7047012421) (lf 123710025212113)) (node (node (lf 18143619768329) (lf 3408153) (lf 18143619768329) (lf 18143619768329)) (node (lf 8781505959783715651750) (lf 123159530176596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16040714439) (lf 127558852591782)) (node (node (lf 10805813397) (lf 3547567) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 118761685827734) (lf 15906676941)) (node (node (lf 10773132750418941878306) (lf 3359079) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 105015911309487) (lf 139103053766861) (lf 141303419314353))) (node (node (node (lf 46732801122323) (lf 1157564759124410608) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452195) (lf 100067638165556) (lf 11745452195) (lf 11745452195)) (lf 14698520779) (lf 9445746396616225063072)) (node (node (lf 119307280490633) (lf 3227941) (lf 119307280490633) (lf 119307280490633)) (node (lf 1482915) (lf 125358956118106) (lf 1482915) (lf 1482915)) (lf 131955422773452) (lf 62129454227497)) (node (node (lf 6375596055) (lf 3260747) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 1117015867454570648) (lf 69826572574799)) (node (node (lf 30239321546787) (lf 3375473) (lf 30239321546787) (lf 30239321546787)) (lf 6644342851) (lf 53332690034767) (lf 206716307046456))) (node (node (node (lf 810733705035423890) (lf 3449251) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11611234469) (lf 117659958689846) (lf 11611234469) (lf 11611234469)) (lf 7315628109) (lf 59930162274341)) (node (node (lf 50031738707987) (lf 3440943) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622741) (lf 139653278580836) (lf 12416622741) (lf 12416622741)) (lf 46734814781461) (lf 136904835899561)) (node (node (lf 1297054836638056472) (lf 3473751) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1548349) (lf 122060556427418) (lf 17114718439)) (node (node (lf 127005338427555) (lf 3473785) (lf 127005338427555) (lf 127005338427555)) (lf 6778626117) (lf 105785658228184424664121374) (lf 8255135803))))))
set_option maxRecDepth 524288 in
private def p2471392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34b63708b5b88021a02435c86b16b534ae212852a9a53019417a49bb88021a044dd85029a4f00bc3b388a71336276a4acca0512b10e961f5848308290e8e1d280210745349640e881b0b9e31e2691c7f5101628244438a171681348602880ae9a3f07f41234d1d891a12243484d1b975e11a2679c43319e53466247840e9a2f02b401b4d15801610c4689c6b91a231afc3bc82049a1f2bac2a58ad09a1b123c20a4d019a02342e37586dd14a534263bc87ca9a0f2b443638ad29a03340457c4d058676340e00880cc9a031b9452b4cd18d961b9452a4b798b822de2485ccd1121533fe2a4853e99fb1db435c4cfb97461f6267cc9f90fb107d60fa824499ef287467acc750fb125564f3895499e71ddc35c4cf18e3e1a42677c1dd0d8533b632580ee99d710643614ce9875e325a673cc0713f133964ba88838fb6220c5004ce38516009a670c1dd0d75337e2e08b4699bb0d4c3f74cdb86a61fb266cc80719af2fec5044cd58a9e1fc2669c76f1765334650688ec999f179c64b8ccd97be14aa665c9fd12f9332650c8978998f2f4c4da4cc5805e0ee449cc8a513b224e2661c1d10dfa1a4a497ca07125d330639b8818997f074437e8cbd8e6a1a4a65dc8b7140a234a63fc49d18fd265650289949153267443dc02f10f622a265cc38506cd32de26a863a996b26fc50c894e996704542c24cb1865a1fba4b7c96f141a2682657c3e9086d32b626a844c99570d1c3f84ca9872e2082479c749004d221644288f2994f1d8c41648ef93fa23ba63cc74d18f1329659a890c99472cd44b84ca18eb2327e33086a8993b19843564c9b8cc21d6436386aa993307f435d4c978bce20c264ac61d19271e2441f4c91905a2fec4cf4c8f98fa22fa612c841184a210a646c49908a9322e15c803690ff21fc4d14c898b1a18da643c6f50fd532161a387ee990717ac640c63b18ff127c416492d925a0e4263eca0d121531ee300853c936f28344db4c798e9e009a475c91511d531de50088c39352230a5ffcb2d0eb22ffa63ac87f13f5231e50288c698e705d41ea4c71906212ac41748a1805e040c45088c9940e2322637c7210d8e2f32636c76f108131ae29584a9105931a63af882c98cf27143564c658c1e318e3c2883e98c310340134c5f89ca141a478c90f0452220644088f098bb184c62dc4650b093166203851498af1d4c0134c559212314e4438a17105931463ba8840989f1f7c626c80b189727e4624ca0d1415311e2a387f0988b151c3f74c438a8e1faa620c6f10fe130fe1898c3d922a242261dc87d138130e62f08830986f176c29e4c358c1614f25f1cbe3045130ce30b85429863307c1794c2f93ee1f72616c76f107d30ae2338584985316c42bf4913910a244a613c54b17b5309630f8c238efa00da610cc1d12dd307e4858c1d90fa306e4fc87dc98332ff43ee4c178fbe27e4506890b05ed30562838c13910625d24ddc9bb13ce25ca608c507181f0bdc606c975181726a44884c0992a2301e506896e980b2fec4a74c0386a21fc2600cb93121d2ffe4178bfd93ee2fee50c8a1697f31aa45e989f697ef2e8c3ef4bf593f627f44f14bf38c2a150a43ac87502052fc62c6880a97df108c3544bed92aa279c4ff48e793ea239a5f5c76d0d752fa61b28923910e248a5f3c88713ee1f7a5f1cbe311e12f9637887ea92af220c4ab4be3910227fc3ef4be18e7a206a5efc97d13fa28724a5c9f5129521be017886f11412f7627685ef085214aa437c86f11ee09425d0c7df11f72e844854875919a21d447d825097b7216c3f54bd9919a276447d4bd7870a0bca5eac32f03ce0bdc356890917a728644df4bd1891e009a5e7c4010d092f363308682979705242eb848509261c6a5e4c8510aae1fba5d7c485175d2f1e2a3853c978b1a5434984910e96009a5e1c6950d2612442074bc1897e2ed25dfc78b177b12fc01b4bbb84c61c725dcc1f70df21afa5dbc76d0e392ed615e80369767213c41f4bb1943223aa5d7c48710312eb61b9857e975709541be4ba9878e0f1401b4ba78ef62e96425883e974726dc5d0ca0d13f12e7e04b809516792e7648d89c593ce27125cdc2f3173306bc34b4b97878e187c4234b95822a15fa5c9c88113752e460488314971f1f445c6c4010a052e2e0f3831297130244032852d0a0a2dfe5bf8978970f124c38a4b858c362e0e30c80369703017c2824b7f910e25b25bec6970d221bfc0ea4b7b910e25e42954b51800a06f45a84b798b7e009a5bbc39b168d2dd61cd8b738732009a5b8c2e916df0bac0064b6d8e2e1c741478b6b890e009a5b4c4250d512d9e424884296cb117c0134b638f0e2d863c2803696bf22845aec01f112b21bc44a4b5b90d200125acc4670e352d5e02f8b5580ce2d4e0028b51803e21a45028892969f0c4c5a6c9f7122b286448a4b4b8db61a0a5a4c9bf0d512d1e3a28743004d2d162328b438c3215f25a0c3af105d2cfe23083ee967b07ac0f68b3b800a00bc4368a0711412ce6450802e966f201c59ac87f141d2cce4f48a1913ed2cc61f58714965f029c29f4b2d8d9e1f6a595c1fd0d7d2ca636d87da964f102c28d4b2580f6146a591cab316431b3c3ec4b1f83a21a5258eca6f0d9e29c258dca7b16330ccc5314b17962e2bec58186c716112c5e58b8af70d9e2be258bc6c90db62c0258ac139004d) (q (ReplayFast.packedGroup 6 0x120c3484a0b941627e276fc057018d3b7639c873b004d3b6e5a3881a913f227c0174ed98c0a210a745c4251d153b5e30588429dab112c22683d908093b4e2d18ed1871a202a767c2a7054a0c4a766c3b71d9717b44184ec980c20e3417a4ec782620bd244dc01f1336226a762c5f11d8713b42954ec18fa61a0275fcc750fb53af62b0853c9d77163455e4dc989aa372471e4eb981220cc418b8d850a613ade4aa844a9d6b31244bd495393fa254c2254e879d0e1e62759c087062d3ac637f87f09d5f1fd44044ead8cc22b02436c86d00093aae13082be912b0b1c00f8895120525164fa89449d530a6414b83129d4f015417a4943940e250a4bec9fd12fa14b2752c04b02720212751c1a503b53a8624f87a09d3f1d5c35d4a17942e1e6a74ec7f70b1a201a74dc091145d282e5068a0b10113a663bf88469d2f1d5c35c493983d619a435543bb8eb61d740178939077536e62f08db89d2b18544234e9383ba08fa748c1790c753a2e74586a89b8f1bfc3f649bf9b8e26fa747c46307dd3a362768abc9d171f4c2974e898f363a1e4048e8598922782479c74b11e5251e50289469d071dfc5614e81875e0d9a73fcb4114f539f62dd881d1cf715fc2be828f1cf304ec73bcbaf004d0f460b88175178d0f3e1e88031079d39d636a84250fb235ec2984e2f941e268c2d18e2f101539ce1db8e718bf620c2737cdc9168139b62e785cd004d39a62e485cb004d398624d852a9caf008c01283a09ca3123426e49bb8cc226ea6b8c7011ac93096730884f184a39a4157877d109e20fc3058e611cae39446b849eb93d61f52735c43d0c6939a673080370c3e334a733c1c70d25399629a86c199161b02731c77d078a2102730c61d174d397e5498a971cbb139c5c64e5b8796210a72cc2870741395e3e287cb0e9a137272ac3c9006d394e2a385189ca31ed426e848b1031393e1e5861f108539260dd8e491b5539360b885429c9704ec2c1489f940a227a724cc0105e5331e3548cc70d01360e3ea8d830a55391e433883e93ab28144ea4979805e026445289d91179221e44389789c8b386c2954e438d8e10042228c090a053906424883e9c7f213c3f54e3d8fea355271dc7f5100d38e636386809c6f1c8420088071c6b328c281497193fa25c243ec7f510f938ce4248dec8a5314a422549b993fa26e2460c9fd118138ae7158a1e97ab06ec5ea4da98cc21b346d44dcb8fea1c846508dcb100d38c64fe89529c5f04ac31b4e2d92320c5248fc93f123d2fe63308bf89c5727143544e2980a6045a713c009086202bc2a14b5b8cc21c845ad4e258eae1c5a711c4010a1538860dd82f69b731fec6dc4e1f884a387629586a91c3727144bf4be797ce26fa5fecbfd105937766ee853c9c331c844038a0f13fa27ec70bc6db0fb133d667a8a0e9c2b07dc35d4e1398961f6a708c6f10d75383e2768d2a9c1b287c3cf89e593ce2792705c4251c1313542224e078dce38163ec8e0399ce140a605c1d10de61a524bac97518160bd2700c759084a37fe666882c9bfb361418a4dfb8de61a42188c3110d5d37e618a8b9f0625228e451802e9bef02446fac4250a5d37ce5fc87d89be311bc22a4def8dde1a426f6c77f107d37863738de11b3137ae3a38d589bd3212c6164de787c211526f2c02f114a276446c817e9bc71d5c3e44de190fe1f824d3c9a9134d377e62588109bbb021c18a4ddb88ce2d641bd85849bb31a4435883ee9baf1dbc4334dd58e3e1a4a6e9c3710e3537463fc83851015373e664899e983b3074505487d90fa282c4034bb18faa08a45d889e89b9b1d644164b3796521c8459b4dcb97a628226e4c799142f285c6e3ca1913bd37163c687149b8701ec0784dc199ae202a6dfc80719ae20b26decb370fb536ee3ac86cf1b7333dc4164db7989226826dac34d01dd36ce38f881a9b630ea44204d6d883235b26d6c0551b5936be0538cfe9b5b0fc428d4dab83762f326d4c1bb0d09369e2a78cdc910f221c4fb87d89b4b083c3cd4da38e3e1a026d0cbd312d9367e3738d9910fe1f626cec06505ed366e0f386aa9b33135431a4c3b83ce1f543558c3b13d5365e1898d95943a24664fe89189b2728744e1c9fd138536465108c130a05308661085049b1f1cdc40d4d8d80aa14226c5c0a701dd36262128d8789aa14ac4bc8887133e18d26c2c981135224726c1c97b141a27aa5bfc4e5084a10042958b7f0a0521fe43f89fa9b030dfc4054d7f92f2221c4cf86369afb1dfc4204d79868235e26bdccc913ed35e637687de9aef02442964883910626026b9c887010e35ca6bac96d0122221c6b9c9790a5935a66b482f49ae31cdc3e44d6f89ca140a6b6c7570d5135ae1a58d1e9ad333244844d678eae20fa6b2c3510fd9358e27285049ac333ec3414d5f97461a0a599c7d516661f7a6aec2010d85356e2da881c9ab3212c40d4d57909620626aac5e710592cd659a89b89aa713543cc4d5189aa1e826a7c6c90fb135362c3851c9a970ffc3404d4989de21aa6a3c859103135162c38d4387e214726a0c71f104134fe2cf8d3d89d213ac5a94b4d969a0c5269dc6f510aa1fb2436ca0710d92d7e5af802e9a7302442974b49884a13543cc89df14322d2269bc06105e9317e0328c5e9127224c00f4d358bb6196a699c33f0fb92cde59b89fa9a631394697c0650a09) (ReplayFast.packedGroup 6 0x286c4b88f8d1f5f16245c64f8d95e629440dd8f8c9f2f210c7a68f971cbf2a645498aa515362a5c54a85891f5e301c72f4f659eca04027d7ca9315322a5c2738f530b1225ec4d08a1b0a5614b431a8637106220b424d8151054e22644668fad0ada26244b88e5e9f5b0544020812102013eae1a687ec9f2f3ea47cb8a629f531ff43ff8ae89f2f3e5c5534fa78942115437283ff08e61a227cbcf97155d3e961d88f669f4714ac29684a1087a18d44cf8bfb10623c6c7d0c3b112f13e7e45d88a29f2f2aac7cb8a489f3b0b941034f9b9e363e664c38a1a9f2f3d345548f6b15593e364db8c0718fa261c33186651f1a0cb43f686c51f1310047c44f958e3e20627c6c2f705e6019c02f837f070221c440e88970b0e3e027b5c4e70b123e344bd89a10a5a18d431b81511ed60cbc19d8cbb0ada26247c9c971171932ee0a880f901fe05fc65d80989ed706ec2738f930cc619945c6896d12ee24fc489856d0ad60bcc07c80ff08da3daa7c9c1bb09ce23fc4b187d51312304c489856d0ad6358c17980f908da01941c08f9182fe3e3e43c88d89f1b16242738f8a92bf05fc22a895f11b13e2e6038b8c9f131a24281871f1f0f161c40c4f85980e31f44c382f705e6198c332806700be0e0443588931f07166c7c0c4030a053dfe22a895d90e225727bec661130d3dee5358f7994d217745334f77957e2af42ee8aba9eeb19847b885dd1ee71dfc5764f718efe2b4a7b7c8d502fd3d8e3318f629edb28d47b38a329e6f3d345888aff15ea29745528adb1e6e2b2c5748a77037613b43ec87ff0b120cf44fc8e05180e31f44c2898708060fec28282f30ada199401e81231ed70e045a94f6991a605fa7b3c4e70b1218d431b8c7f113223640bf8121025215b4282897113113d964648b389ec30cf45328a6b14da29a4371858909ce1f646dc89f913ee2804603898519922fec4d3856d106203f41d88f609ec7199459d4f6194ca29ac5348a670b12139c29585050c6e15b429684a9025200f405c8b39116201a27afc95b08a93d76276852c9eb718dc641859b16bd3d66524833d14c53d5e7ab8337067a297a7abca43066629127aacf211ea71ff43fd8a969ea31ff47904f4d9e9a3d3c56e85f1159d3d3e2f085e715993d3657a8adb0bba2ba27a5c2570e313d2628d83e90a7d3d1e578858d15c93d1630e8f438c3e00da7a0ca490dbe2aca79fc4d3099a2d7a79ec0910a613cee79d8a45068228a279dc339066e289279cc341002208b279bcaff0dc6297279ac8f3004e103434b4f3383fe1b0a798ca8b15423c6c5884f2f84c63b7438b4f2d9dba1c52795c03509723ca638e828304c93c9e25e84b907dd3c965158f1b1451138625984e09e433c845484f23875e29ea790cf1b14f53c7e0b781169e3b27347844f1b875e20c278cc4d50022112a78bc6210982189c01881730f1a1ac429f4f1589821e34312c0310c51188631280330c413c4e3d587b30e293c463fc87f5154902c60b980b09e1f1f442968f0d9b0a0c5a785c30b05be075a784c40b08ce147438a82830b061cfc58a4f0795d6163456f4f05950a279c52f4eff946602445404e49801606b4234871c994328342eb85149433102c0064a0d8a36051c28a49cd8b722732503c7f70ff22a5a502c27d0e2d27f61f5840713dd27d63fc8dd1100e1c8453649f38e161aea4f8c3850ff21c844f38ca5101127be38a82830ea927b638b89eb8d2e26b60d289ac93d31ba43ed49e783762f5a4ecc6c714a927362ba85bd0506009a4d9c46708be15d420885149363102c4d7c46707dd0a0e38a82830e3926b613f81d4935706e45e649a98d9a39224cdc6c7194124f61558efe803f24f400f4005927a0012017c99b005d21de4cd88769123266c448489993b2226243cc9d910f121ce4ec887292bf27644af488f93b2223a455c9f5115521c64fa8870924327d449048df93ea237a45dc9f5117522ce4fa88b2911b27d4446466b940e19aa27bca0709ed263e50389cc9317281c4c7495b940e256a47bca0711ed22c650388b0919f28144674935940a24d247aca0511e9238e50288e2916f281445b48ff93fa23fa4c3ca0d13d5068650681a0930b28344c34925941a249246dca1911b524fe50c8984808f24fc023492b927e24aa462c93f118904d64d48134913b26a444e49819352262a4b5c9a9130112b64f384ac8fab27cc3ea496393e21f5247fc9ed0fa9236e4f487d491a327bc3ea466b935a19aa467c9ab0cd522b64d9866a915726bc33548a7936219aa27bc96b09ed12b64b184ac855323fc15441a191b6068209ac8d1026922964678134808f22b4023489d9156011a017c8a7005d2266452802e803f227400f4897912e007a43cc899003d001643c800490ef21dc002487390e60012438c8710009372e3638dca87771d641dd4cc78cc2331a4ddc6cb13753c0e3ee8af096b71b445ad4ce98ffa33a26d5c6cd1b552d063fe8b409e031fd44174ea384fe3a8a434c6610cce19a400281c110d2281446e4eff84fa0b5277ec4650af93bee232871a9df310cc3614ef78f8a12d43e64ef5887a1e62779c4650f021c52778c06d029527ee50e89fd13f6353a777c46509853bb61988b909417282c3ee4eeb983238f2486c9fd12193ba64fe89fb0fb93b9e2768ccc9dcb073c3494ee393b61d9a770c73f0e2a))) (q (q (ReplayFast.packedGroup 6 0x174a75bc00b03462f0a6c3c6fb1d6e29945358a691fae29c427285891b0d3f8e6e78d989d6f1bc437d8eb7157a2b8c5708fe189ca38027d1cbdf10593ade37886fb09da3adc5778e0115d93ade27686fb1d6e34ac4bd896b180e288441687591f462b147efc0650b1214127d1c96b199228844cf8831105a0ecc1d887591ece2b1275bc4ed0de21bec5618b010b1236644d189a112e2332c4c285050a0615b42b5806500be03f47d1469f89321a7c75b8ab69fbb3c6c1d7832f1fb7079c6cb4eb79e9a3adc57a8adb15d213b47ec873d0d26206440d828b1cd93f6637d86f1161a2c1c212852b1992267c6cc8f878e7a3e1a7ebc6f1084a29ba75bcaad1e9a2aa47d48eb715553f56081806b1166232a7e9c3af06293ade75b8a489fa3286c4164fcf897e10d275bc4ed1d6e2acc3a386fb0d223f3c643850d10313f3e37d87470d220fc455884250db214ac4bf896b12aa2884222882d098a1d5c3e14eb789da3adc50e8a1f1442332c4f289a70a5614b420c86eb09aa10842128d990c762ac42c7858b02a23f043ab879f05860b145af4eb7906220b479187570eb22ac43788fc10fda10641a6852b145a25fc37584d500223ada7e6cab11f971d645594fc18de21ae234fc49914c62ae45548a491e9a1a7c7e08a1d1f7f31d47df4fc988160fba7e0cfa91f82261463e866d156a2aac27c8aad1f8f0cf441883b1076620b43e987dd13ee280466489a70a5614b41f286a109523dd445181b111551a7e7d48fc714b2293c2768d83130e10644fc8a1b0fb220b4362869f0eae1ae452a4fc79f523f044c38fc589da2aaa7e0c9f91f7d3eee25884dc89331264557495d85861e7a24cc62106be12644ae8aa914c63d347d48fbb1f822aaa7e1c3b307622d7a7e0c4ed11b627dc7e08b111f7a29727e0c4ed130e286c46d89f7105a1d5c7e08a591a9e1f646c18a550d8a106435c4fc189da236c4fb8fbf956a3ef619e87dc9f772ab47a68fa915722aac52487d309f206ec55a833d0fba27e44fb8a0118fa26146648bfb134e14ac2968f75106125767a6895d15513ee605c863692bb25745554fb78dea1fb27d9c7ef069a28b24aec95d15593ec643888f904a13e9e5168f978aaa3e361a687ee92bb25745314e5f81fe2d4a4aeca491f52397c7c684ed1f6206ec7cb86650cc613b450e8a1b1372332c4c2852b0ada15ac07f895d1f4d3e362768f8d1f63261c50d8f9790622ae27c6c587156e2ae43328663037613b464b8a1d1436243466589250a5a20741bf82f905e60d9c01d832f067603f443688b90131397e0dd84ed09f23ea472f88db12c6261c6c1899f121225ac4c08a1b0a5a3dd455c4f7b9166225a7bac15d076220b42548899113e22d446c8f7b0ada18dc07c8f749ef7163c2c5889307020be4179803b067601aa72fcab70cca198c0dd84ed09f23ea472f8c7d130a3dec2b680f901fe0d8417c82f3067601ac43588ae9ef7161c0dd881d06fe0bcc196833b0fde15545164f7586c205fc19d82f29e0701042b94e5f8cc213b47d4897b1342286c295852d02ba397c31a849b15720ec4416802f1b323b8a72fc4ed12f614b42958fa90b1e106450d89a108422ae433286630cc20ec441687571562057435c86f51566226459c84d511b221b431d808b02fd12667cb83a91cbe126454c8a93148e2a6c54b8aa30b12139c7818aa10dc63dae2008e049e072a5c54c8a950bba2a4c2c48e410efe2dfc54e449989323ddc7bf8f7519763dec7818add159a13947b94f0389ce3c0c2ee8ad71ed629327baccbb1ee93dfe5758ad10bba2b7a7bacf7f15b22b345678e4109ce16247ba8b8d91b625b45c64f7f955a17745554499893232ee3ff8aaa8933126465d8ac115f6294c5758a6d15a22b7c7b0c33d09ca16243ee89f913ee28046038cc91f653a0e7b88634997732ec5258abd1576299456384ed067a1f744fc89871d0620fa65dccbb15ae29345668a67159e0cf40dd84e71ec132ee2728f031976290c5398a690dc61f644fc8c071f5d32ee2728cbb1ee7293c5728f6b83760cf47b0c7dd1f0a27e265dc4e50b123dac52c8f6111b6258c4cf89f712d6260431b87dd1a6614b42b6833319753d867b58f73107d3c0e5288af114d60cf43ee89f9130e3c0c41f44999ec22b0457e8aeb14da2b4456f8e410b1213947c68c07130a261c28285030ad60f9c02f846f1f6214ac664899f0c6a12647bf4fb18b12140c237850500be0f9c2508f7e9f1b13942c4897b134214ac31a8f8d11b625b47b84f8d8b1218d424d83e51ee225b449f856d0ad603fc2368f7f9f1a19a47bf4f8d8efe2bda7b8c43d0a053d867b08aa69d0719847414f619ec22b645668acf1c82139c2c48b8d12da236c3308f709ec32aac5568a630b1213947b58a5b1c823dcc4b18c131ec13dce330877f14a93d862728b8c9e6f140417c4f038cc23dca72fcf4d1cbe3ea47c68f37106228744b88c751e063ec47db8fb909da3ebc5258f61158d3ee656b8f6114993ede57d8f6114a53ec65278ae51ec33d843ee4f0394a22bc47b08f029cbf3d3472f4f8d954e3ea47a68f8d15a22b6c5668acf1062139c7d84f8d9f522aac2728f8d15d62bfc2c488311f6b2874510897119963ece4d385031cd614aa7c6c4e51f1a29dc53588311f6316247c98a1c9f1b3e344188af51ed629727c6c4e5143a) (ReplayFast.packedGroup 6 0x249427b882b20420e0c823c2f502460d9a810c75715b231f452d8b0f067a2b2481082f7208e2a3418a83131d9e00ec0ee81e716722c144588b5d0d8601ac20c80bb2091411e3ab8ad915920b941739047001a2c1423387590e2a1cd458550218eae296c587833d035e408454683131d9e07740f3821316722c145ae86c308324126267844aa08b004411544f794b62c3c19e87dd13f227dc5fd8ad916822a345649013147e20bc1d88b3914b62c3c63e833d0ac6411417b805705ca0b9c00683d708ce3f2443684f70862261c3348b04a08b2d0454681af20430b94173800d0816119c7e486950d2e10c439a870893e7179c56c85eb0bda176c52d8b0f067a1f744fc8c7d205e27dc48a89ff110226dc57e81bb0dc640d41c190450eae20ac8108b05208e2a341898ecf03ba00bc4f989db0f1e1d9a823d01305ca0b9c51f800d002210c4677ccef045141163718ad913ee2fec4ff888113ca20bc5a083b1151a2ce444f8b5d1202404c81d82c91e7228fa7fdc6950d22068c7fd5043919223dc1288369007a040a81ec735207941063a08696a07f0044226503d8dde1a4a81dc72309a61e62810c1bb0cc236ac3b29020a07305fc31c5037867a2ad281ac1bb0dc62e865d082f2a06706ec3444fe986463fa455b502d96161d6458245ad803e264c2d64fe99fd22a9a450c2a1114139ee40e8e7b10313f5601e8fd49fd30d7c725c5bb10321cf47254e7d991a0d9a725c5bb103a20641478e7d1c9605140138baf0b06012c78f4e4b851e16ec28e84910822009c1f58e4a86470c8c5314fa98cd22cea7b9c5911f010c8e1918aac991b24ac511432386462ae22e9c37f17c1126639e869686470c8c24c8fa91492174c19e8c8d0bc217b42f58abd15ce3dcc56f87dd13f227dc5008c0718fa2fec4d38fe91672228c44f88d3205a40bc8188d2f0a0614140338b5d08ea4032818c59f0b362d72817c33d1fe940b655e833d09d213ac43881b105ee0bcc033806509fa0e040bf8b5d1fd7133c31e4c8d94920cf455387dd13ee28045fd89a7105a32347b98adf1fd62b9a7b9c33d0fba27e463e89b70fae06ec3718f73204b0bdc27fc7d309fe1a12646c83107620ecc7b68f668ba72adc7d485d3203232327f4c3b11fd620ba7c9c1b1036e34f2646caab1f5220b43ab883107620ecc6468ac709ce16247b68f67134625c428184011fd22bea103c53f0a7a10c421686270062081a646cfa9105a1d5c41883b107660d7c55384e70b1232347b690250a9e3fa451b4f6d8b12139c19d80651a5e25b44bb893f122615b41b082f4991b06ec646854f1b663db47c989a29b670cec6074c8d8fde0cb46078fb31ea9303e0328c0f1a5d174e51089a71436261450e897106be36cc5638ae509ce16242f088ff1a5e15b42b580f901fe03f42278c8d15f63fa439e881b10321c6c0a48281056e174c132848f034a1a5a646c3e70cca21b400288d512c205fc31c846d191936ce80c8db3155540ae2c38d98a05313a4275886aa04f166c8004db39442269c50e89711b662a9c27385891a5e40942a78635146e13547f286fb147540963f58fb320473ebc7ee8a7aa03f366451d4faf955e1bc45584db3943a25c46d9832d06761fbc2a78a2f1f0b139c7d74db38376287448682f306fe3e143728db29f0b286c55387d31f0936ce50e89b91b661a0a191caad0646298a803c4f510e10c8e55c9007093229241918aaf067a1b8c3ed89f9203e2ada810c685167211f45ae501f83760cf463e82f306fe407640d881d0b9e2d1a80dc731003e274a191caaf20321b9419150198bc22aaa191cfa920322adc55a8fa9156206ec29085471886321c3f78ab309aa0c8c4a88a1b106220b41d983b11e461d7c7d9894b8022228c225844d12960f661ec842a86470cb42a38c7d05ee0154729851b0b9a104400583e91e9214ec0b98f170c4e1b0c01a83230409406655b8ab50cc21a6c0dd85470fde0cb480a88ed143620c44168ca70d3e0ecc1d88f230eb23ecc0088737113e08b440c89011cda099c1645017837640564db8c7d0d0a36b417b50138a924046053853ca01f13cc4c3500d82fe18f2805c1e503c22cea804c5490a292ff65fe87daa00f3d8455b50058b164002801cf590fb9400626786349fff0fc47fec6950d223fee14681d49ff3347426e4ff78fb22ad26c3cd870a313fd61c081b705e53fce116822b032a07ca7f8c6350b163b527b0c73d1ec23fbe73688189f6b13d427980fd16753e9626a8ab29ec31d4c40d828b05021a5c38b871b081612ec68d4d878a2a015434582f506fe208a34fcfcd1059126624c869f1b0e2ada741c4e51f69361e7a68d871d062c4457a8a5d15b62b2c5748f6114ed3a0e6c38f4d1f523a0c55d8ad7149a2b345338acf09ce162419e87dd13f227dc5008c07130a2fec4d385050ada20c403280fd1f493a0e6c38f4d1f523a0c7f24fed92de140a5bdcb7b13ed3a0e3628fef1d063fb45784fef8d8a2b947f6c7d913ee2fec7f64e838d8a3fb42768a1d144225c46658c75134e14ac3ec8ac70b123a0a7f6c82d1fd71d5c7f4c73d0e2a3f9e40c8fd990362ebc7eb4d879e9a361c57a8adb159613947ec8fe49b0f3d347d48d8715762b3456785891fca1bec3788ad515a632463ac8c911b31361e7a68fa91b0e3f9639e881910361a442478fd78292)) (q (ReplayFast.packedGroup 6 0x19c17c50c18a9e404285fd02105ea017c08150bd80ce42ee17c8505216306c484c4b8189d62e02856c35f06463c4485690b1155942e64e288d0a16f10848594c6b8bf231aa85ac4a90a5542ce2fc8ccd194d42c6524859d1ba228245fd8a0f21560cec7918a2d216206ec4b889b920ed42c68458fab15523f2c71e505fa0be3c8a856ca4907620ecc2b190ad15e20cf43ee833d070a27e46248c7d124a3744404902f05e6408417a847f0362017c44988c711ea040c857c25106d142b681b90ab8b3a374450989a714122fec507890d12e20ec41d9838505e640847fa82f50362017c854c3f720ab17ac82a43f7913e0fdc59c43238646298a853ca710eb229ba852c81d10361d4c5bc50a3913e2ce481890a321323082851c06300b20fde44983f710d9428646d909f8cca198c436509d8bce412a191c3231559419625587fd09ca17ec46d86650cc64192191c323156d426e8188d2f213313a4275886ca12f010404e46339222230c609890f12aa2e4c0328011080241dc6828633089942561f88694a1273f042188bc2a123079c831cd97105d3fa60d482649f430ecc7d04c37922e286c18a8831010e30da66fc7dd13f231f47fa90211402269c4fb8bfb0ffa06c4839906307660ec44158f5a86473fa419189f319be2ae2847c73d0d2542362728ada92eb25d46b1508b8a9e3e32844c10306cd421e1728f4185ce003266fccdf1e82421c7ac8a58a10f3d0466f9036a10b42042a190838c2600da840c433006d41fe45188bb0132017c82bc4010a0d3d6e82b817f1eb541f63ee89f918fa0bdc0328ff5204228044d389f717f627fc440882f106217b42f5907d113e2ce4469889320623faa83ec29b054a1bb4112507b86ca41e61258716a0ef100437285030fa62f3a83ac29b054a0892453c9870a0e0f7c4534f898fba27e46038f88a0e71f744fb8bfb106217ac2f6882f13f231f48108925180e06c48398925180e06dc0d881bb0b3640c47c9889b1672261c3b282a1114e0f7c1b282f10a0d41ce82d906509d2140c833c3df130d41964398871119a228c08182a106d5418e3ee89f918fa40844fb8bfb180e20b441785ed0bd60ec47c4c89f11462ce4449903107ee416c4384f4199be158c5248f411f12176c2f685eb156a417441590650fba27e463e9021124a206c40c837f0b0e0d9c1b2905b114141763ee89f918fa3fd48108a01134e301c41783b1113e228c59c88d3112640c41fb905b10e206c417b80651fd705fc7f5505b89d6017c61043f789d20fdc2814f9f862a3b3c7cf809a9f133d0441883b307622ad43ee89f9140231f44d390211fea3d6c82b817f00ca3e2483182f4a0af234c46a889f2062415663f86349f13019417b81b120ad3d0650e8d7398ea1f7455a4cdf9492337c196832f067635ca6d9c9a11b3135ce53d8a2d20ba1fb455480170d8a179c2728db3134628744168fcb037610047a08587103a206438f8b470d1205140a089b51ae6039a7a0cb7f1b322ac437a8ab29b67139436289b912e2332c29584251f5e06ec7c44cdf949236cc82a8f410bb620ac82d9067124e337c40e837f06ce41c6079857ea0b70d7c40d88190b820e841408e249e83292482a905b168e17047a0906f8e7a2aba7a0c81d06fe0bcc4878b930e3e1cdc7a0906d88021a22833c90d05e6418e1bf8cdf1039416e3ab835f103620641bf85870b820bcc1d089091222099c1438bfb1826269c790883107660ec482d8a2d20ba0d3455487ed1ade10047e5505b8c6e18d40be84c51e7e1f245595055a0aa06dc0d881bb20b6176c83281bb035e41865578fcb0d25416e1af8f21155e3f2c3f6834d145a1cf482bc81b10320dfc2c390569f972abc7d786fb1f95415e03282f51222304c4d38d2f0a1618dc31a902902fa11d44495055a0aa0ecc2f69062a0ab41542ed85eb0bce416a82ac1bb155e1cf40dd8aaf035e418481186929b67292482b85db0bda17ac2f3906720aa36ca835c0651c4536ce41783b1168239fc554889920ba22f473d80650b0e0bdc6d9891109d6230c04e90698022032282aca1d121a4152833d0570bce17ac2f685db149206ec0d881b720ce20bc1d88e7f155e2aa44518b39206239ec5bc875310360dfc82e806505ea24446098d2f09d213ac43850679492415c2f385eb0bda176c82dca1d121a408450d8925036e06c42b1905b07622ce473d8cdf10360dfc82182f4a0b7416c832ccdf1cf5416e50e890d2042286c49289190ac6206c1bf82f506ce017c0328103119622ec04d8315155228b482d8a7aa0af29244168a1d121a3fd482b9055076620b4831c1bb155e1cf450d8925143a246440d906106fe29ec1b381570629415e5249057076220b450e890d20423c8c831905585e60dfc82a5063943e27940dd8aaf20c21c7c3a38ab31e7e08663cc82190f39418650e890d103620641bf858705ea3a0c032905f95524176516905b8a9e3eca82bc563105a287450d8925121a408482a837f05ea0d9c02f80650206233446388d302fe415a82cc73d1031415e51089a710f2166c31b5055903a337c40d50538f361e641618f3ea0a31bec3f6504f968e413612d8716a0971394296504981222892810c38300ce0bd24f9c7fd157113de3768ac914b62c3c4f985e70bd617b42ed833d0fba27e463e902f13ee24544ff89551102) (ReplayFast.packedGroup 6 0x3ba62f090550c6a2ce45ae886d08da13cc2b54c1f95ca307460f8ee921cd42ae1c290ab22122af42ce8dd11412248c5fd8365105e20c463882a10bda4322884c58d0bc2441e6e88cd7106142ae8558aa6a20b115400f8960a207055c0208102a1ff30746e840bf817e2ae233dd0ff1672132421084470a56112c33d83dd080944060ae81530195111e2648421088d43fe0b085e5167143f633086cd0d0943ee0ac90d8a1f300f41b490ad853e094205fc0bf15592fa61c28dd1101211fc5f485a9024e04c41b382f5121a249a647c3851ba2202423f890b0b5204b40988ec9191e03322d4c5a9132321e44c8490b836e3fd413a890b0459088e60f82f4817f42b419180bf0446292286ac5550fdd21d67ab833f21aa28921f1c2f5121e25542224223870a0d7c7888aa710ea0cb4197833d0676088c4188a1d14362434665892506ce0d946248563070a0d7c7888dd11da620242d0826f156a1fbc1f18c808447179c1118c810fdd088e5458223147921d68238874a1e743cc823c385208d21d62b1838521f2283c504890d12462fec1798ff505ea0d9c1b2882f106206c401e82a10bda21d287cc56321e70e146e888090b422fa48798831143a286c486892505e60d9c1b288930362436447a802904a10f8e4498879112e231c45a90e100d6040c17c8157036214c429683e310e1411e7698a0f141224344919046a1ef3b4c6528ec8a1eb17ac2f6838521e6283c504890d12462fec17a836706ca20bc02b88a0a1e717ac2f683851ba220242d08be916ba226c59c89d121e620bc50e8a1b121a249486c8366a1e70e14150876106ca1cbc493890d13cd3dee7bd806a817f02fc52450018b424002878c19704d60942337c5490cdd43be298852b0086026286ac5db0bce404c52640bfa15a0d7c1918f11017e4354553833b1f4f3e9c79150e9966a202286dc03b09e214b2494cb5d12522ce2868c89921a222d4000806aa1ab0c8c1af8f11215a40dc05f5071836e0be282fc8d5167205fc264863a8cdf029c67f82e505ce14541f4800c8447176c2f3901315ad02fe3378563017e088c784c385121a0bd476482f303623fd41d883b320be2824509892317f6269c78483b107660e142d090e8a0bf0e144868ec913ce3fd417983b10766374440485a121b2224c44d889f13a217ac82f83691256288c416875f0e5d417e4868ec90b42224c47a863183620942111c90d070a0bd42b182231426269c31885a3025218dc2f3905e9903151c2aa8a308c63088c50989a714122fec491890d1fea0ec41d98631125317ac82a8c7f0b42238e7c8863a8c630e1448682f303620bd47fa90d084470e1448682f303623fd41d883b31ba23b4c2d090d911262d7447a88d502fe227c2f5825106d224a449589a71446320205fc563124e268c5078a1d21d6243c48489111726220446190711ba216841c288091da6158c318882d19920e14404871f1ba216842c38ed30ac643b463f8ca709521d7c31d90d5105a1d5c1d883af07660e1447181b70e5a09d486d8aa90a6202fc111822d03ba1b1435d8ab0a1b73f2c62148e39126226c44b88c711c6241c4e882c90e5e06ec86d8aa90a6214ac04580bf09de040c111887103360da286dc5471886145436283f1044a436c34250ed87620ecc44c8b39119a43b286ac757092e329c3af8ac3158a1bd43e187151dbf120426e463187620ebc1d985eb0bce18c444c8b39119a22f45ae826f06d2040c84b8edea0e3158c875890f110224245078dd10b42161c1c288091da6287449383b10766435483890d3105a43b66e885a1070a202476983b316ba06dc137872d04ea0da408180450002000c46d866b0d3a1a8c11250eb941e439a337c66f1ae735cc50750e9a0aa43468218b388cdf374476985870b4219bc4868e31199631d47fa8879116a0e1417a805516ba0ec41d987dd158e2ce42f585190a3a0fc426490d100ae0044872841b088d4346563806b147a00fc01d85490a5a2b5a784d0d921a119be2b190e71226280c4878881121228744938385101237442d085871da60ebc3ee8ac7151641c441687570cde1cb457d8f09210d19be50e882d0eae249c38f83b1075e0ecc2b18879119a1c5c1258369020619bc02288daa0e30ec41d983850bb617ac59c8b5d04de41c41b450e7924e37442d08ed307620ecc1c282f31fea43640d890d1913643441b450df87620ecc86f50e585e63fd4871c1b116a5438627880410a59437e3ee89f918fa3fd45ae8b390bd6434a86ec40b0a29436e0ce81f28cdf2d7444d887911ca240c59c89d1119a329c3af810305921cbc00081bb0cde07cc11250d99fea0bd443c803d21af233408150d3943a268c46a90d3167140be60f902ea1ab28744d188cd118e226446985eb21a731fc0bf863aa15b42b455c50c582a618da856c32306be3c4485690c51559434647e8250a19f283c504890d11fe248c1b38365033e094400c81b70206433602f82f8a17f0e148648c71143a286c4868c49124a40847fa8dd106ce169485f90cb918e224a864c3851132227c46690c91ba220242d285a711262fa67fa826f17d22422864ca0f1412243449190bf06cd431e8608aa8a18b16746e88a0917f620c42f585ed105e0e14491836505420d9c507890d12e2158c5c0889916722334081806705f214140cb9098a187)))) (q (q (q (ReplayFast.packedGroup 6 0x445649285db0ffa16ec2bf80f306d60d9c1bf88210542176c2dd857d0afe17ac2f68b3911ee09442338b470326444e085800ca14740bc19f87dd13f231f44ff89550bc22aac19f8d370bce428c55451118f1e2192851c5db0b7615fc1d785eb14f63f0c7f5c0b70dda0044267844b089a10641f885430a3a02ac09c807e9dc716ec28c857f00aa04e443ad11105e921762f385eb0bda176c45280bf10ea296c42e8a3f15b20cf47de878f202627dc5468915075e2d047678313005e079c77148759fd6161c2f385eb0bda17842ed87fd10ea3d345278a332026152419e8fbd150214644fc89f7075e2d0402a8c7d122a3e7c18a831305ee3b3c00080030086079c0dd8b390cd6261a43ac5872146176c2bf80f30bce1ff443a8a4d144a1f74809854913f2291428c89251d0201e4888c37f221f2d1c41050a3867a3ef44fc8c7d1d8e249481785db0b0e15fc07985e70bd617b427c87fd214620bc1b582a1167222c447b8251000206c403582f6a21b404c7914feb8bce17ac2f685e10bb61ff47f58f4d149e28cc809833d1f7a2a044fc89f7075e443c5a04feb8bce176c7f58a5b147e2b6419e8fbd202615244fb8a8d122a0ebc6ee4feb8bb616ec2bf857d01e6179c2f585ed0bb61ff47f58875149a28943ee90130a9227e44fb8a01148a146428a8925122a269c5a08ecf1d0201e4241889906fe0e0c1c0802711b220843a7900d14ad3fae7de89f91402269c492902f0bd617b43fe910d105e0d9c1b5838305423fac59c510d8bce428e2ed9085875e41ce53d8a2d1ecf404c55446318c620da2452c8a515593d6e2c390b091430bd41b3836500be056c4504f31a20e3cc423b8b5c9be30ec41d98c07220e22645ae89990bfa1394453c3fd0a05229645290191492421455387fd10623db48398ae50b3e166c45348bf92b6139c7b389a3134225c447f89850a0615ac1ef8df0914b229445f8a491eb6428c55350b18e7a2082851c59f0b362ad4453c06506761ff441883b1076634cc81789f9180e31f417b81bb0362428c44d8ca71f26229a7adcf5b154d3b1e1c18ec6a0bb05fc79f863a9eb7167c7ad8ab49f7f24444d38cb69eb71ff441883b1076640bc7ad48bf917e292266fd031167122fe66f88bf154d3cc641591070f3211fc5ae4cdf954e2ad42f58563205e40c48838cde914b1ff41af88a51f7e3c6c7988a4514fa42c482e4fbf8bda17ac2f38fbf14b2292c5228f570fba0ebc5a0905b13f227dc6038c7d122a3e7c1898ecf00ca34bc59c82f7032a42627dfc5eb0bda158c3fe8fbf067622fc5638a7d1a6640bc1d78b4113f227dc63e8925122a34dc18a83131d9e02240ef8b39119223dc081910c917f158c55a85eb0bda428c1d888be9f7f179c2f585ed0ffa3efc5638a7d067a0ebc5a087dd13f227dc887cc7d122a3e7c18a83131d9e0004001803b0086079c59c82f7130e06ec3354fbf8ac62ad47918cde914b3efc4528a4921632a9c839c7fd10620ec41d990731569425e0d882f6a0e71ff469990a31402269c82a48a5949222945534d37870634da452c563114a22fc55a506991ee23240dd81b104a2426484d836b12da040c46d80030cd522fe032833b0ffa34cc4fc8c7d20e60bda452c065067617ac88388a512e2243469790b105ed22962f585ed0762228c45d80650676179c18688bf070605f481088a51222425c46180c6917f176c2f685eb0762428c2f38ad71346019419d90a9117e019419d80b71d7a021c83450a98ffa301c63e8b811fea0bdc0d890a8a147019419d8d33205e27e46038c7d05ee06c48514fbf94923efc842caa720ba2ad283ec0a706560b941738203001a42142188c32a0f341e41b4505d8ffa20c41d883b3205e44447adcfbd1402269c7ad4fbf954e3efc2b18ab519bf0cf43fe8cdf20f93efe7df910f0bce444451e905d15ad444619e87dd11f6408282ec0670706176c00b905d014e150c08f82e505ce02140738179114a03cc2c283ed0019443e4d1910f156a40be19e902ea01b3cfc806505d865a20ac2f585ed0ffa417455a510f876217ac2f691071fd7227c5ae88d31fd54436128836aa2170e1c404826f06c925763b0895ca20f0ecc1d88b38a1f331fc254844aa1571cb44d540bf817e298a7d3c07302953ce641883b10766202c403863520aa0e1c23c8b5e983f1bb479c4b4f8dae079c4afcb4f0fb511465078a09127e15b42b580ff094a3d8c47f40bf817e2ae2191c4510ad502fe5248c1f017e0d7c1918f11065e0cf419d895f21f22b745418af1146a3e5c8558abf1062164c7d350f986be3c448848a8115ca28cc88590ab1d76441a7d3ccd71ba1257e5568c1f067602fc191895f1f4e43e2885ca811f2e28ca87cd037183d081e053832b05ca0b9c103800c92bf0d7c7888ebb1ba2283c5048a13127e2fec4d38aab0bc220b455385e112e20ecc27388ff0ad615b425283e701f2140c31b863508ea257a855d08b1e993aee2ce8eba983f292460f8aac9ed3249487c4c1f817e0d7c1918f11183e44245554c1f983e244c50a8dd11ae71634555467b912e251433d4c1fa156307c1d883b3070a0bcc7fa82f5036235cc2c685e11ba22824509893f17f6269c8858dd11426269c5048bfb1e13415431b889f02523da26b9c3af150243ac7cb8f091465307e60f858d1ae63742885d0f700ae) (ReplayFast.packedGroup 6 0x2154559894309f21ff41af8aab145a1784418882d1e420ea43ab834d040e26345544943817e0d8442a894315561784559833b143a24347fa8d370dd644aa640c17b16bd250e4a187fd203220c24a1c33b10aa13e43fe83b307622aac55985e1105a1d5c3af8759220e2ac44a180110dd6320426a890f122222044aa89a708963fc420c81bb19dd320637580110eb22ac43ab85e1067634dc7fa8b5d1e7e40144d18e31207e112c1ff84191f961ae218ec7e5063a1aea2d6c5ad156d21d601e836a8b5b320c1b087fd017e21542dd8875105e287450f8a211372243448c89e5134e2acc37585ad145a155428c851500aa320453d832f06260bdc17a820f06fe35043cd4c8187e215541a687f1227e450c17c837f10421c7c3459033155d16b6375856309f20cec69b8ff51902151c55485e709aa36642d6879899030cec2dd851900aa0bdc17a81bb06fe42c455748758b7602fc1b088550ffa1d5c82990df190228744868a2d14f61554197851900aa01e443a4c818b7620c464b85db190215f42bf85190a2a120c1f5911500f201bc58a904f0019437e2dd835f156644d43ac8555069a2ac428c87f1222e1bc403c806f13663c7c2c150538eae16ec05f836110aa1ff41af80b706762acc37591350eb229ec558801109aa414c50e89191c620c4c86f844aa0a720c464b85db22722aa2641c361017e44dc50e8a1f121a279489d8ab706760cb41d983a906be21542dd8f23145a2acc37585550a320154641907122860be41bf838310421c7c8295143842a450626a879ea0e30e048384c838eae320a89dc0bf06c244dc50f89e5143a38c44868ab707620ecc42a85bb1e462acc89d8a2d0aaa0d3428c85150fe2015489fc2f505ee0dfc0dd88210d162aba89dc5bb0dd63fd41af80b71a6e3cfc89a90530e3e20841bf82f500aa3fac28e51358b761d5c89a513787521ff41af913b226e176c2f3882b227b1ff45168f671cfd44de89b8ab7105a1d5c42a8f2115660d34641c75919062ac289dc7fd06be02dc89b85db0bce2adc55485bb2273394c88a857ea26f44dc2dd8ab6a26f20b43ab8ab71e4244d688b82e705ca003479584670b0605bc88a8e530c512296452857ca2671cd43484361817e0d844008860a1ff167487f51318d2e44be4d6871a9f27167c0338d629eb73e4c7ad8d2e9f273e4c27d84d30c69446628585070b363e4a7dfc4d5223112b62c78fbe88a72d744498b3910d61d7c22984aca25b18dc31a815102fe134c7c7512b867613e451089a7143a38c4486801109aa401481f8635112e0fc42c389450a3a3b54894c0551c41449e26a8d99025a18ea2d6c47f0b590d861b08ab51492287463a8fbc86c30d8455651258022341404ec0cb00ae0272891c78122431e0c01b511d85ca00327dfc0f90ad911c62b684710ae50d861b08ab4931b13b44c68fbea0bb11542b94fbf8ffa20c41d983b1105a1d7c44c88d902fe13b4883895b11623c6c82e8fbf003a0e040db82f900d6000c07f90db08aa25ec4c28572931b047c2c7838301f22d1c2b68717131a092c4958368a0bb13b41d983b11132236488387fd20ba2d744d189a10b16332c4c2856d0a5a03fc7d04c838b7641f488b82e705ca320c00651198dd640fa88bc5bb222344742be4361817e0d8443050df83ba33aa851c011089140e688a858286c30d845244f758dce1f62641cf2b08ce18a4452c16f0b050d8605f911106c113de79f9038840f15241034361817e229427b8f7506c2320c555833d0ffa20c41d883b31f7a27e45008c7518fa269c88b90df0b16421631b90551bc9320e3fe8831067a0ec41d98f1b1f7a27e44fb8a0118ea31f466489a7222e437c641889911b2428a641ca7b105a125c2548c8302fe234c45b90ef1552185c88c4361867a1ff441883b11a6640bc4fc89ff140231f44c28955134e34dc8889085155644848838b5d0b1618d4236856b0ade0d847da81b105e54486416911f8dda004487c50858ffa3c6c4188a7b1a6628044d3833d13f231f469b89ff12aa40bc41690850c2e184c88c910716ba1bb4267903f08f618d288cc757194e446439b8715223b0b9c172911b88ce003288ccb0105ce0b940068431006e434e10186c2a10b16ec6998a01134e27dc66489f918fa0cf43fe8831105a2aa484284a9190614c405c82f505ee0dfc0dd88210e6e42c457c50858b7634cc19e89f918fa34dc4ff8955205e02dc8838b5d0abe1bb426785151fd70fc481f4fc7811621b4277898707ca14aa7bac33d0ffa13dc41888a509f23fac869908515561f7427689f913ee28044c38c7d130a33244d38fc70a5614b40dd8f74a1a70cf43fe8831105a34cc81789f913fe280463e8955134e34dc55586ed002243e48028fc29fd70cf42dd857f21a634cc4fc8c7d1dc61ff478d883114f602dc699833d13f231f469b89ff12aa40bc4168feb0abd445609c804b00fd3fae3fe86ed00223fac87c8fc2a1a70cf43fe883107620ecc41687dd205e27e44ff8a0118ea31f44aa89a70dda445c86f90d3222a133c4698635113e11ec2548444a22f1ff441883b107660e0c7638f0905e944565ae90a382fe133c31d44f789ee2ad242ec1390a3913de2f088a509f21ff442e8a5b09ee2b9a42eca4910ba0cfc3ee89f90bc222943fe902f214620bc88a8aaa87b3004422583d90899)) (q (ReplayFast.packedGroup 6 0x14ac83fcd41088941f6269847d0f3141ce2738502a0d302fc55c494d883a253282fc6391671414e2a48518a09f0a6411550478b76146205fc0bf15593f560cf82509a5316942d38fc30dd63f72229c1bb219a427a18ec89b11fa0e1418e441b870a1ff4484891317f628544168dd110121d7c2d285a70e523f0a1b0c5190a2a01bc1728a18840f0ec41d98385067618e47648bd705ea441c2d488970362015c26588710836114a05fca49040e0e141b087fd017e34a48848aa70b3a3744504892317f60d9c4188c71105e056c7744f0994122fec4178ee99412248c1b282a106ce283c486802f11322ce447e88cd219e13ac84c81030362430a715c40f0d2d36b66528dd09a530e143fe83b307622a9c791859d1ba2283c5048a1312e224345fd89a7190628b482a910721763c242ed85e7218d320e19d8d288cf70f7c2814631994a0bd218ecbd721f618c205fc207070a20041b087fd017e13e4431831d0bb617842f685e70cf6320c6d6904721e6283c504890d12460bd47ea83669b5b0cbc8394c838ffa0cec87b85e121e919ee7918aab1552404c51691390676161c2de8dd1141e24344f38bd7155e06bc37d8bc4863b0e143fe831d0cf644244188a1d143624346248a2d1ba215542c390f30a320cb402a82f903761fc4629c6fb155d19ee1c287fd07660ec47918a2d0aaa0d343f886c50df61bd45578ab103761984223889f1906283c4dc890d0d0a36b417c44478ec6108c7158ca6863b1ff419d831d221220c450d8c4921e50c763fe833b21ee0e141d983b1063a2aac2c68ee91ba10c7619d84f9070a1ff42b1831d088e20b450e8a1b121a312417a8dd100aa161c729867b1551111e3fe833b21ee13e41c28c530fe2151c5548447141e284c4868ccb134e0bd47fa900100ae3f0c87284a9129b13bc295444780220cec1c287fd10121c7c33d890f12122434440895512462fec876894d088e1b941f88691155d19ee6e885a10ffa0e14404801107620ecc19d90f721d63fd431c8e31199619ea629c3850dea3f2c55889a90e5a1d8c3958fc2863b0e143f387e5063a0bd45eb89e700aa06bc55785190b7a2f1218ec7fd1212314c3ab85631e461ff44878909122622044918bfb142a43b4653831d15614036000803d20e209427f8c2150f3d3f7616287290f353db636287f09eb7163479bcdd11b6e18d2774ca0f1412284c486893f17f6269c17a8bd71fea015c0d88ee89d231d84128889b11f936d64e8872e9a8333244a74129803204a4090863105f133be6f2863a99070e146e88ed3101216843968892929b1ff44938a0f21ce243c484888112aa43e48764207840e292210fc0ed01de04fc0c6420786c202fc103821f156d242e272852a89ef13543ac8798843f215410f8ab3154e2aac2f0858909ee22fe51085ad934e366227bc5890bc21ff4418882d07660ec47b6875f117e2ce210fc5ad129a2acc50e8919154e28b410f85db0bce2aa4860854f0a7a3c8c53d8087065e0c5210fca21134e287c4f28a1d199638c4486890b09ee0cb41978a7b190613543758d990f3e1e642c3821f042a1c7c410844d06fe3cda641ca2d0ebe1d8400b84d51b3218ec2cf81791bca05448258aa9014e153c07744f79442269c50f89e51436249450e8ccb123224343fe8ff5204213dc26a86eb1b3218ec3cf87990b0e40c4161871f20be20840a7837f06cd13de516875f0ec213dc00b84d50c7605e40a8904b062a2aa453d898d814e153c6da490b87660ec448584d50dd636643cf859f058a2632485c75f11322364485498da062417a27bcb39113240c446c84f6929b2acc4a685db0bda17ac2f387fd154e28b455490c10a9e3c8c73f8a7b0a7a1d841978087113e2ce461b831511a631f448e8ff52042269c818900c929b1ff41af8f1b106220b479083a907660ec43af8759154e28b4558889f11460d3483e88d311762aa4272890b134625c466588ff209643bc04c83e5000241fc455490b89aa18ec893817e8b5b0cec55985ad143a287c5108971121a27944d38ff51a6e2a9c03282f70362426c48585ed0bd62ce43b082c309aa1bac3cf490b80ca0cec486897105ee44640dd8aaf05ea0dfc7ad45ad8676158c3fe85ad1062325c4178c710bda1d843ac894d121a38c47fa8d37154e227c4498f3f0dd6242a4a6c7fd124e2a9c43d8b3900221354375894d131a243c4aa903f08960fcc215498d80ca0cec8108ff520d20bda4a1c715102615f22d6c3b307622a9c26a86eb0b5a17ac415910712861bac26a80650676268c4f1879f058a40c431e817d21522d744a8890a8b5b1bac26a801106761ff4416875f220e16b44a1c90d1c6218e4485c3fd207d16b637584d51346278c6cc9031058a242c3d042078b5a081c55b4639867634dc7fa8b5c840f0d8405f8943040e13e442a8a1d121a2acc51089a7143e279448c87fd155628b42f08555131a3c8c53d832f062a0c4c7ee8ff503ba2ac400b84d50dd618e40dd820f1f5e3a7c3cf4639810e0bdc179805500760e0c074806b02f222d431c858b10f126362aa85e1138624341a687f10d8a33bc00b84d50f3e1e644c6871f00aa350464182f89a831b140dd820f1f5e1abc2128419165e2aa2677c555069a1fc47e581bb002e13544c6805500f20be45a38c8386fe40ac410498d9d2203c2103c0bf06c2) (ReplayFast.packedGroup 6 0x42be26887989d230e143fe833d13d227e44fb8c4918fa24945fd8dd11012442417991451d8e1c9c0d890af06ca3a4441750af9d8e0e143fe8893063a23d42b390ae9fb73f6c0675071a206412a7d0c4e512fa287450d8ccb189214ac210916892fb106c27283af0ffa20b43ac875f20e245a402f8a0f1f4225f2817c3850ffa2c2419e8fbda06a3ef481789f9189231f46e888091d8e45b623f8db5913636d27edc7fd206e2acc7ed8ab513d227dc5fd8831105a1d7c7fa83850ffa27a44fc8c491ba2202476387271f8545a63fe8dd12212457a838d107070a1ff483882f9036206ec8af8dd1141e25c447f850907be19aa8afc5a70b4a3f0a8a5c5970b323f0a894ca09127e15aa83cc5a50639408e4958a149fb70e143fe89091226248c5fd8a15106220b46e8880922121d5c3af871f0e4e3f0c09390789c5b03fc07c806a819f033c5244ddd9826258a658c8570b8a147c32f86590966122426f499989ca292a067c99920d2408c55b85db06be215c067854b1962361e8b58aa8996316d444ec819103a174e72b828f074204ec0a085810cb612bc26f40cf9566215c2ed87fd06be45a48b58cb10ba6243c4848911172624fc5fd914515562aa471685f50bee2abc59c86df12b6033c55384e71bba428446d8003113a03fc3308455010e2ac42b885410866161c32a88190e86137a067c8570b8a3f1c5e38d87019e1962716c85717ca0d7c2ed916922d632c42e9890917f6451448888c318261ff43168aab15522ac42fa85f70eb2226473f88d91f1a3ecc6c38aa709ce0194682915f0a09361e42b85c51f8e2f1c32c8049027e01fa2e9d16b10ae2aac2fa85f70ba6361c55384e70ffa2abc0dd86df22960bdc45c8b39220e019402f809b228a3ecc50e8e2d14f5361e55791291f8d174e42b8d87154e2f943fe8ab10eb2174c7d98f2314f63f6c73f4d879552215c6c38c42a2d717c455551698b6a196440c881d02820a3c1d051679ca6146c2e1916587d21042706c7fd1672441c7065163a1422ce28b0c5b10a31457e0968180a2bb139482bc06520ad22a645485fca2b30dfc1795023933241a455b87fd1566408c2ab85510a9628b45538aa90676019427286eb22b62874418882d22b21d7c55791070802453c8a5515b80221394032833b12e2230448688ff0a0e032417b8d371fea0ff41ef808b21c5456641687570eb22ac439e8fc10e2a45461f684b70869408e42b87fd06be408c55781bb22a23ecc7908a7b143a0cbc48682f306fe455e76d85cb103945465599023155e06ec42b87fd06be0cec8a88a1d121a0bcc17b837f00ca4074553515186761b7c0dd8857105a00448a88aa700ca100417b890f172622048198795045945462e2901d1032395c5a381410cb2197c25984dea047215c33691510ffa408c3f5515190ae19b48a88a1d121a1fac3f7832d1f66361c2e98aa69b0f17146c351559386454e665913ea2a31ff44168fcb0fd530462008c10a29f30342834999933229228a6c60d0c1200da4ccd06913322ada8a5c1bb1fea408417b8b5d00be377484f9149972623428a2c7fd0762450e3b0882e98af1d4462b512592ae2442877c1510301430e09f865e9f8f171428c489d89ce017c07f889c9e63171440e4ee38ae615ac07f80f90b222d4a6f8c3832185377620187232065174e2e98c82933340dc7988ab31f8e2ad42ed87fd0c5a1ba44f489f913fe27dc6038c7d124a279448a8bfb1fea37c4638882f145a1d847718aa90a9a377455390211332057c18a9065a02229ea4ccc899167226642fe84e716ba0ff42c885029bbb404c6ee8a7a9dc7176c3fe85fb0be22ce455585b51dc62a9c272902111422d741bf83fd2162141c557805f20c937c62ed8f23145a37c4554905f8a9a40426f8ca2d18fa176c31685f11be22aac5538ee38aa63b8a7e3cab3206e2ad43fe862d0dd227a44fc89ff13ee280463e89e512aa2fec4618ff51a6e3f1c638882f0ec214a4554905f22862a9a7e3c6e90ffa00448928fc69e6340dc3fe862d06be2acc55a89e91e6227dc6648bfb10623c6c4168f2107660ec43ab87590ebe2ac444c88bd228a10648778aa9228f10c484351458d861ae410182010e161cf438b89ad04ca1a5c0128281166242c42e2840e9e631ff44f489f913fe27dc500888112aa33245fd88c310623c6c41683b307621d7c8838899117a2364798514380ca34140aa889911b2060282fc0110bb6151429d853d0832021c22580cb09a2055482f512598fe129c22545299a6e00447fa87fd0bf617e47e3882f0ec2226459c88d90c720604268852901953f1e4158fc309a21e6423e903e9e6331f4374833d002234dc31c818109a2032c892844b1f8e149c0d88987033a08a26f8c5f10bf231f48108f311be144fe212913b8d521f4c29551378dea1fc2706c7610586383289ad1092256224c2d08727100d44ae2d183891015320626a8d99200218ec2d18c80a23310144a28896a22f268c7179001112544261c390fb8e5220226d2cc9b0e4236945e650f785360a941154ff3913e228c48088e721ee3fca87cc279101143de1648275070e202287ac22b045209c41644e0d9c1a20ba879c66903c21aaa876c51521d70fac873c4830821437e2bf90cfa22a1472834d06914c543362008acaa18f107429550a9884a111284dc4d5084a))) (q (q (ReplayFast.packedGroup 6 0x248c5fd8bd71fea0d941b391450362056c43742158ffa45c45f441358ffa17d46388cd717d1016e5598207070a18b4415805b0aae15442a58135067628bc0949169220e1bac5078a11141225c448689e512462fec6948fdd042a42ec3939174826b0e1404e812922e60ec41d9838520422f5c17a8ff50362017c8af916919460fda094c5f9094e127451886eb0022320c892844a813b1ff45178abb0be21bac0088c8f141e284450488c1121a38c44f28bfb0a51016e1038ab300b60e1410d8a0f121a28245fd892314222794509821907621ff431682150e4e1ca404e821d0bea441c7e188f700ce04a407c8134843b18b410c821b141e28444f28a0912462fec10a87290e4e243419d882b0bb608842fc821d1fe108865168f2320222aa204ec5db013908561c2890d12e220ac3fe822118fe441c694821d09ce089c3758e891fba08546f88b5c844f11d4281421d87660ec443d899d070a24344158d29220e25c43fe85fd09ca23fc10e83851a521bac7ee90bc843b00748b7421990560ec41c287fd0436283c5088a09121a27944918bfb20422f5c17a8ff50362017c10e822704321c9c7e185f50639089e4b883b107661ff463f83f6843b24347fa90210b2641e210dc5db1ba202762c385931e464444555405b9566081c04e882b070a1ff410d81bb0dbe1c844048e89141e284450482c5137224344f28bfb0d0640cc17c822118fe11d48838b5d00b6427a10dc33b1056176c5168aa7043a28245fd913d0be22aac2d8821a843b2a9c6e8858704372abc1b08f22813b081c41583b1075e0ecc55985db070a1ff431689f1154e086c5078a09121a2fec5eb82f500aa458455585f50be2441c44f889911a622f489e86391d921c9c0c0821d1182027210ec21d042e3a2210dcaa70762176c1c287fd0c5a374440491090b0e1c9c10d811f1d8e04c409681271212244449188c306d2089c2fc910711ee09440c9819f11b6149428c8515018e28b40378a19155d089e5548e53178e0124886807e843716a42fa8fc2840f0e143fe82070aae15442a5821b044e20c450e8a1b121a332c62489251ba22024884836506ce1c9c0938879119a0c8c19d8a2f1462164c8384323870a049c44d88fd112e2f5c17a81b1007a094401490d910e2164c2b490c71575089e113833b145e3e845184227870a089c5078a09121a2fec5538c8312fa28c2113c7fd070a202439391091ba227c43c882271ba2164c64642278ffa28bc44b8fc30dd600444a2875f099620b46028ed484370e143fe8a3b158a2b5419d8c8300ca13948ad8011121e242448888db141e28744408cc9182620c478d882d0a56141c1d983b10d4212a421f8ff2840f0e143fe8ab3040e20c450e8a1b12e224344e18c49124a3744404910906ca0d9c38f87270e42049c43c889b16ba224c10d88cd11fa089c2c983230836094481480290ec20a7447f81030006017c46786d30d5e383421e8506883724340d8819f05f213f447f4323805600b48068102844f049c44989c30ffa18b419185a90da61d64879841a843724341c282f517ae06c40d7812711de21e444d88b511fa094401482c3053a43642c98e2d04361b14822421b8d262aba103cab30436089c3fe8a0917f620b43af8385141e24344dc83b107662ce410381bb0dbe1c842298682840f086c3fe8a0917f620b43ac8323040d089e3fe8a0917f620b43af8759040e0cec1d883af07660e141918721141e26e436f81bb0d06198c3e99033121a0be4504893f124628444f28b39044e22c44ad84511c5a11ec82e422793721b7c0dd86830cca40cc48682f911de2ce4451909f11ce016c0f990d1058a1e8422182268437081c19683b1070a1ff46e8880922121c9c390821b0b32452c44d88930ebe23f44168f6d0646287450d89c3124a43cc1288369083703fc2b4886b0cce23fa10dc7fd070a202439087272212374410383b10766086c2d3915f083621e444d88cd11fa1ff43af882d143e279450d8925143a270c1968f6d064643cc12883690206017c17c8211042a1abc24d879e84370cb43fe862d0b5204c40938f6d06461d644168a1d143624344e1892505f243cc1b4821b10dd0c8e196832284370854108821b065a1ff43af882d143a287c4e189e50f3e126c35783239f5e1fc2103c3b107660e143fe8207141e28244868923127e2fec5eb82f51fea20b40d8875f167223dc1288369024600f45ae904310da165c7da8322840f1ff41c288090e4e374488483b10c5a1e447e1887911361d7c45a88fd105a287450d8a1f121a24945eb82f5063a06c47b48593040e01aa646c3851ba21ff440491090f221c9c1d8915f08361d7c18e8c8d10591e461d883b30ffa3b1c093890f121222044918bfb06d220b43af87950f2221bc0d8819b044922ae0678e911fb5093e78484e5070a1ff46e888092212169c2d2872110f2225c5ae88cd1672451450e8a1b199623fc492836506ce093c0819103000614bc21288aaa2eb019c7e15173994a45a28b8c5f70bea0e143fe8dd12212159c2cb859906ce2d744958b391446451273ec3850ffa42fc86c8e7d228943261c287fd12462fec1b3914518e2056c8644ff19f8637c410d8ff0a17b441c85e8fc2a2df232400d84750a12017c8218103033e0da2110c79904421e72817c7210f313a468178e911569) (ReplayFast.packedGroup 6 0x460648f8316a2f3139c8bc50c58bd243128bfc0970a590e3e43c8931071d45f621b8542a2f7186c2be51358ff244d28bcc065103d45de46d89f6973b2e741894ecb8ffa0ecc765419f867e067a8bac84d107d45ce099812f1ac545c63af85eb105945be0da9098a2d30dc413241298bf204a28afc5dd1b31456e1c28a0aa29f135431e5149876a3b3c417513d84c21c5a886cc49221a201a892c50105ed443660389870cea140a86cc17d0c79434637181bb1abf357c3ed50c982ea05bc1be50c78c1e2e9a85fc08702f2039a85ec40109aa2d047378a1d0e4a26e44e188ff0d0a24e485dd02911ba06fa6f1c66103ce0c4c48b891b136e22044aa89c50d0208ac22686ab0e3e0b042628de2a14302940c650798cc619944354633837618cc17b5071848a092415682d4a0cb10045e782f70fa6453a6c7c37f1b1d41862a7905d86aa1fba821cd21006610da81ac65b0fc6195a806c6b91fe71afc3c182049fe3258c4b58d389ad313940328d691aed3f6e07880ed02ca06326c4c4e51b113ef63ab8fa18e6e1c527cacd99134626846658c490a561f444034f6d88060fec5a94f6991b628225c4c4e517113c260c681631cfa15fa77ac78321a53ba63c08f289dab12e42c14e9182da0f32744c787108139f60b4818c9c5b151428c4e0d8e821cfc0134dff83ce199c18b809510e137c621280111a7235042254def884e10a459d4dd5873a0e7c0134bd1903620641ce839f17a1338e40d88190d2605246714da587320e6c6d24dcb923e1f526d2ce6d004e124440c4d299c9616ec40e881907320e6c68dc491004d32c62738fde991f04342c14c8d89da23fa608c5e51e79303636386611b56079c4da8bd3122a1aac18b831302ba0eea602c79917ea1f6a5f4c1d10d2527864db89e096a324341794a23a2c216c488a857f1366160a4bec5c510322074147897d004e12344dfc6550cbe05a40c5497d8282051465849458802139c8a4868091f706d45a848cf87161cb440448ab8cca261a437c7f50e4219843638759119e20bc416816110de22ac3548cc71b9627044e1847b136e31244f18bcd10121e640998277112631fc44f48cf8eb21b1c33087f50e42287450d8a1f1372270c62489e5179a1a0464d8da5100e20243cd827708f60a5c099889491571d6436386610fea1c84455882d143a287c4dc89e51dea1a02455c8ab0eb21b1c33087f50e42278c4f089df137231245fd8bcd0d02201c404882f04ee0ffc099886f11832d7433548ab8eb21b1c33087f50e421e643cd84d1087a1a044da8b9317f628444178807101221bc335813304e62d72437c7590d8e1c841518299193626fc3cd481f870a164c3c8c2f5181a141233dc16b015d19ae253863982c22ce2294c31505460c5a292c4ef083a14ba27fc1fd06960912229c05705e910fe2fa8ca688370cf481a431d863a0e14103878f0ffa40dc7de8ab486c314fc25e8cae864712fc657431d840e41a410d8ab7063a0dfc191843f0aae152c5168aa900ca320c27289111826141c1f88401155e1d1c37d869086470c7420d836106fe216c6438f2315623ecc3f5833b0df62abc7ca89a8863b0c8c21f85570a9628b4554833b00ca139418e8aaf08a306ec608431d90b60c7221fc85b190e3c8c5588fb30fd60cec03286fb155e06ec20082f7180243f220dc551154d0fde2068dee86c31714553432390b2349455342218be22b4210dc20720d2086c55a8221156e0cf41bf9035155e21641af8747064616d40a483a105020a2c820871b0e2e12ec1f58d1a86471d1c6a34221867a088481a8323156d088655b87fd0f1e0ebc1d8838106460cf40dd86e30fb627e44ff89f7136e31f444082f700be13fc850898711ca240c332866104410c8e5578859063b1d1c40d424f89ce15b210dc21b1569089e024807e8437081c834821b154e0cf481a820720d22adc42c85c510321d1c557421b86fe2a9c10d8ab6844307cc16482248437216480e421990b216d439b881e840f016c524419f80ca34cc09ac8fb05e904a63af84211bfd033e0cc81c0813b13942968d7b0fb9016e06790690c5a22ac1038ab300b604d42ab85510a960e143fe809d067628bc51881290bf617c4127409d870a1ff404e8129033e283c504890d12462fec6418367105e28c40ad85f11dd1067e1c28dd10442164c2d285a71212320c51885fb1cf904d609a832d04320e143fe819f03761b7c3908809141e26e4836419f826a0cb410c83850ffa086c5078a0912e2248c5fd836506ce45144178c7102b61d647748b390ace139c47f819f0cf619aa10dc135065e0cb419d82190bb60e143fe8dd1221245c42d285a710f22d7444988cd043617ec2fc84e516721d848a28a1d1436270c47f892506ca0d9c20d829d0206000c46786d3043b1094357421b945a41945544219870a1ff4316821b143645144178c71043206ec36f87211012283c50489b9121a248c34182f906ca0d9c0cf866302b600f459d421b870a1ff462489251ba22024884917106ce1c9c09385a884333f2c3f84135826a0e143fe821b043204d41108909043908866e885932191087609a8dd10b4e1ff44f885a5070a202438f859317ae06bc73e87fd02b60d9c4958a2320c220ba10dc7fd005600b42fa90be842b06bc6ea4135870a1ff43168135042a08665078a09121a)) (q (ReplayFast.packedGroup 6 0x442e3fc910a817f209405f445788ae49c2868c33d21a135a61988d689ea30d7c7a84e7f8ffa39fa3a4c7f922550fde3a483f6a2131fe488444ad8ffe12b2795c4c11e554c0e3fc9302a1571b3485552498ef2492221fc7fb087d3c6e3fe8f1a9d031ff474053298efe1b0a993c5451f8d3f561378fd49fd30acc7f452d3896e4b4a8b4c1ad22d148960d292248cf7013c33d532589721c72991c1d50d2d23164628976a6430ebc189531f8bce1094222913b129d4c762118b38a63717842c68634a633301c6b7531780ae0bda967d261259d4c5666d855aa627001c03f48f1802223c46ce4cdf8eba337a988c9ad0e2d4c3e2ce8c1d1c754c365ae8638a2b71fe48ad51998ff20e148cc530b80ca0cc417a53098dfe4602983c5eb194d4c1603d855ea6070e1440451818aaa0d543f849c9a3022722947c661251d4c060d5820aa5ff3cfc3d052fd80aa0c2a97dc2630e2d3b0660389b71d814be663e82f2981b1c8460652f788523042760cec10a054bd620092f38b3a4a2a978c665032a1a0a977c00b08694bb63b28f0105464b62975c47d126123ae18b88eb04514ba6004807ea5cf364c41952e59b8220ba971c59d1c754b862aa9136a5bf179c272859d0a563ad471d42fb98fa0bea96ec4031c094b6e23f84790c794b6633086aa83af068c0eb52d78e4a224a96ac091143a332c82552d387da10da968d2810a554b3e3b0879e9b0b179c5c88d851e794b3638f8b98a597024474552c989da17c469552c78b32165c5ae49fd881627f2962c007022d4b0e41892c182ba14b295fc4e51c094af62d3880a914f169445352bb869a1fc27cecf9d06554ae637887eca56f1bd467e52b58ec20ed478050b5895642d2635ccc917f631aa959c7651e014ac650e8a1b12e2312493b850299e30fc467852af99464702956c59320e54aae24e84ab0f314aa6233857ca54f1bcc59552a58dc2100494e52a384f2406a950c17b0c6d4a7e426881ca53b1f645d186849a8f1cdc6a3529b871a30c28d6d1ad0fb14a66037855ea5171c849458680a52f270c3545295938a287c71e4e1f89ca387a949c6d11aa5278626a84010f3227843405291999234aa947c59d251b10044dd86810fa24a2e5c98a11100d4a2619789a8a50f26dc4bd528589da3e648f6528383560812940c41919f949fe1da8761106549f66648bfb23621d7c93dc7d1105949e621a86b8a4ef0fc46788806a4eb01ec28c527387da1c520f7c02f11d207ba938c73f08121c5425f83eea4df0b6c53d523b8de648ea936c70124d70d2c3f650e79662439a934c1471a320024040526784c61c6a932c6c50d261cd4931c6e71601498614c9142a4bf1be4601525d900e202c3938389112544ee5e98cc92275496e4c08a20a4b3185c088857ea4af151c28a525589260524013500789e6401a929d24f0b9639a463c92518732206a7b2c5730ad605640938f64a49f207440c839b18f149362738b32a4972d1c1cf881ca4931bdc923c1fb0d7549163958d4a926b0e141c583b9126a224a921d0010c6a18dc264812b16bd49060b980aea47f16c4716523d85c20b7c00682db05ba3ca424383eb07da1ae43618205181648ee37b87549dab3b542bf44d389a6166c9105239a46e0c4c18a81e7012228e291bcb8b15a5482e0de920aa46b052409e837c981b0cbc606523389221042918c4110a3948be3fd85f1105948b62418468a2d30a048b4522b8276045a914c2810e35489e63a8b20a44b09fc132522386662e8231cc49d0c7148862f38634a43f213440c48fb88060fec47d41b38cc2486c0d9921d243d26ae29784a70a5906ce5e689ab0365487e8058b39044a09d45ae521d83ca41d43554d358a5a34d4063521b837206ce0d98b52a43306d417b52178122031a673cce70a0d11460328450a42b1c045ed4dad9b5a2f5a909c783227948462ed8530a41f212c420520d802240fc8e88448a4170e2c61847a78f4e196a904c75719c1481e212920589da480e2ee852aa403185c29e51ff8d9a10948fec401214547ee2fb8830a3f3079466251f78bf2329a8f9c4ed23e547d61fa86630d0947ce2f8852ca3e3222400951ef8aa221443f751ed8ff617c441851eb9096210a8f4c4ed0bba14b28f3c59d1add13fe37c84fea3cb1b8c3ec51e38cd221c28f0c57d23bf130438a51dd8f0a186442351db82a6055441851d9908e1eac42151d7814e153463d51d584ca1c728e9c4eb130d24164738904a3a3126c26b51cf87e62d4a8e6c0912095472e2ed8cd29a6b05e469a51c98b0e19528e3c593238b1fdc40551c390aa321a8e0c4e70b2614128dfc85b190d46f62a4851aa3771bdc35d51b991be07028dbc4a70d5146d6130871ca3670af41ea50e3836e438a8d8c5f9084214aa8d7c17901d146b66bd8d2aa357059405a51a98df21fc28d3c83118e222a28d2c5b10a39468e2ee8d76a3431c041ab519f8fde1fac37f83569aeb139c69885f11ae918ce0328632a33b079c8cdc4251d7141960dd86e520c946663188808a32f426459c5195840a1b0a8c9c4a50ae546461db831502be20c28c7c72b206611ec40350fb871643ea046c3b7011a0c528c6c7dd231735ec297467d92c61f544c38c13122627e428382f70cfa1f7a8c4c5bb0a3924c61c888791261461e3308d82a30b16944035183914216a287fc33321fd) (ReplayFast.packedGroup 6 0x33c64f289550f3233c422254778a9249d2a3ac54928e201ec28c848f1cda3754a39c1cd061524ee4458012877b0584955802f12760ef2a38c07b237951be37986ba9cbf03e472f546d85720812a35c84b0e990806100944f8c3a51ac41b8f4305ce080c172944ea8d7080430e861f0efe0ca672a884084030b9ca358201108e4e84a1382e528a25092100c3c9079620e41009081001a515c19486c2a8d732549c58842a8d30e14981902306cd483e3be920ea8cf0f2c01b54658a36283403f54639e8a51860fc832aa8bb1914a2e545f86925152a2ec6410a29516e3079174a85f4ef428c942f00fd516637087e0a8af00dc2169424a8ab0f2ca29c0a3065546ee3ba91ba903f0194548881f156d5146218800ca84f02b4a13544fa8960032a26c6f30d7d512e21886c2a89305cc8915447898205d45da54458156150aa21c7770ef200daa20c7cb0f860a24169543f91be225aa1ec4672769080610080370f123be2a1dc141031550e64338842a3a311248e8844ca86f0dfc1855435848e091414282d4a8671e144235431804e103428a542f804604fc26f8656a85b312474e4c77868200443f08c7701912f8e1a0801117c550ae2588434a853154c9de8518a84f1e243c58036a84b3d142a154238786211a9d2c607274950860d581a70485507e170941d85be00326b4cb891b3a35a42ce859f0b3606f4498541b89ca360a8c5c4e523161f62a0cc5930ae1505e3df87b30521346e7299257028a346aa0ac57f0afa04345b254138a8e14ea94fc5c5253d50464268ed6a81f28b4a06c33914f51d36692874d2817206c40c85cd1ba93fb62c484011fda4d3aa04c3c92741501e3748c04a80b1cfc3788fc10d764e9c0d4871ca58f207440c874d8e9a37527e7c6bb1f9e1afa8a5c7ff13f227dc6248bfb228a4b1c8a5875f0bea20b28a5c3b322121ffc8a5889f24b94b1e4fb8bfb228a27e462491090ffe20c463885f7113e2ce4963925ca807097c01b54018c46211a9ffc4350d854ff63c58840a7f71ef432c53f996ea20829fbc81d10320e6c62b53f590964fd469283991cd94fd6425924ea4a7216492953f3905e31c469353f186f24ec29f7c77127db1dcc01b53eb8ee200da5f8c563140e2fc29f4d3e914a61b5c57b53e98d921b8c52a53e795fa1b8c52d53e584f60e3a9f1c4e522ee1f729f0c4e909d62cf29efc6c9037a2f3413d82f2a7bb198436486809b170d246c553db8e6e1c629ecc5bd0b72009a9ebc07b27ab050c28c53d38c3600da9e8c915062d4f3e54181e715d94f3632c865d0916137a9e5c149074d4f26147828d06154f1e5a387168f4f1e943d3526583a24992742ce850f314f1625d93c38b0a2fcc2be93c1827a4cea9dfc53d243b0124057492d884613242254885865e079c366866103761a144da89bd17a62454442891325b21ab41898317243a089417982f709520574139812f113e24b261ac54b18694ef62e185c7004d4eee4198d939b264b62973c75925ce326a9dcc5b90b054ede9db8b130fee2ba29dbc7f50ff62b9a9d7c2dd275d357e36d8d5ea75f4ebc54853b58e361c5415b8264a7671dbc79653b1856a09929d7d24b275632ea9d6ca9f0ffe2b8a9d5c5bf0b823b6e6ea8edaa497492c40c527b938a287c4e3896b0eb2179c93d8d2aa753079c36c86aca74f12dc1f68468a74b117c01385b701ef041c2bf405d8df21aea023cb5d10da017407b8046a7470ba400653a18f16211a9cfc6c90b12139c7b5533b82d64cea9cec6590f72195a9cdc6611a594e6609f818aa72f0af415a8716a72b05d49c653938dde1aea9c8c5931c754e3e370840108894e360b6857ea7170f2c72a538983ce07ac0df538789a20ffc22253858ef620fa9c1c41926514e061258290a6ff12e438a537d815200329bdca0f12e235ba9bcc71f098a1f0a9bbc59d26eb179c5bf5373895e3b7a9b8ca1b168137f61d78dfca6df0ebc18d536d89ca38da9b5c4df0ca936fe3fa8dbea6d341a4530536790de29c29b2c27d05a54d8e27284e714ce1854534536183ee09129afc54b0a754d4e2009352a6bb2fec49f8831105a15ac15384a51a4d4d6e232935988ce10d29abc40126ab10949a9c6cb198d4d4627289baa69f177431a534d95622ab45598aaf154e2aa4330859d0e4213949a5cf69100d4d2654f8a9b148e2a746068a78a68f2a6c0dd8a469e0b3c14522534582e20f329a1c5850afa04f408b53418042176299fca9f0e422a6a99ec7f915214cee0278116a65f210c997883e9c131b742008e08a673198499c4e398cc238e299cc6a90d9a1b1c52b4ebb9d762afc2c98adc96ab13a40da8b54a66f12fc38a5335874a16142be813d091e1762744c3c91d114cce30e8c62a0ff139436384250802135483f8d2a9a6b1394048806506622e4448b891d180e230c4b585050b0e34d2998c2af048d4cbe0b88bc0a65b214441f532b857600da97ac0ad0a794a3e390876f15a94a3675d88069dc71ffc771421b85de086a7b8c7d31ee10c76177831ca4e31b2c938405b841a016a849c6cb251d18ce19d8632903f139c40f4207904a081a05fc2ef017d175637890928ba3174401185d492531fd44944ee389ce3b8a10dc825043524d61c68934863b083418e52718cc24a324f0c6dd13c1016e412805aa2571b7497a46338dca18ca103c2ef040d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56e608b940309821602aa9cac12aa62b22adbd5b508be53c438b82572af156d638a82b70e35439e54d8b411509105687384150e0556cead9875915123c6c54f55b3953a3c6c54355b1a9b62ff2ad7c7871e9556b63c395aba9e20032ad4cbfb19d1569e018878d2afd5696018878cab47204440587f9267d568654f8dd114e1567e3c3959d84ae1c5aacdc111001956663909302882b3bcc20a90eb0822558438a93b90f0605bc01b55979d323bcc6be861b106e4ca438b82b3006d10567798d0d082a0e94012871b114a500c9da55958f1607ec36155938c0214eaac8c85f0cb6058c0c5558f95622abc55b958d90de2acaaaad30314d5554e562886f1585439e87395532ae2555401184832b17160c4528e28ab133754a945587a1d62292ac2c38506d1560e29f958180920032a9ac3af169d53c6a018716a1cf54d487354ed84b61c6a873d0e72ae2555401180250906104cab085832ae6229478f800727de1c641328519006a0b3ca7894ecaaff041c0889574aafb1f64abdc9f717f6355655c8aa9155a536c6aa5579804e55de039800caaeb55b401355738afa559c2c15571a1d61c1c3b68714aadf08f48ec556da09a0032873c76f21cd55ae56c8d2b160955a61d78a7caacf05bca71556595460ebc54651ab81e20b848d580ecaac7151463d5561a1d61044247857caabf06ec53a55538b763432841d0832825076616e81d8aa3b1bec208423d847a5474aa9555d8b0a04f42ec551d87d61c6c9cb8b3106f216140ba951caab72a141998a6caab3097438d55578fea2adaaaac6fd0821554e5b8823c83b30ba40ec555195b229d45468eed147d3bbe30c87851ddd553e12e954d8ede1c5aa8cc6150a75533e9cb825d0e2e1c6c232878c847b533c9cb95190479466e8348a9914f2291c5528a61153a2a5451581e70bce466aa8cc00b2a325492aa5c175006d5406a808adaaa4715d438a84c10f19408e2868d18847b08f484383ce847b548c9cb868f299e123c2c3954b2a4a08f437d86ff1c5616ec9ec941f07520e8c16b82910496298c5488ab70ff254cc8118dd0aa9715d441e8714aa9316c468c54a9954237445394efb86160b84040423da99e549477d93970b0e5524289850d0b76552c843823d2a99313662687d898b7316c01b423d87521b141e693452952059c074823d01d555369cb94cf0b0e0ea4362801729520d649a280ecaa97533ca92941eaa933464a675547866e2d3a77dd397299e549468c850d27b214f40b880511df60032a92c00908ce5492aa2d0691549550e2db8026aa832b242728ad8aa7f2a4c565820714c954f615e883eaa7742a457655399c521612a9bcce51add548ea67952302ea15d4a8995372a3a2cc2a9bd4cf2a6b123c2085523aa46533a77dc25b1df600daa94d0691521408e8118364a9532adc54887f92a66202ca948c49295229caa99c38514c554c67ac8ab4aa5f2a345828b0f169e296aa96c91918ea1f6c52c8b0317162a2aa91c48f082e43ac20885bd0b0a0024a91552b83fa1b0aa94c7d913f231244058ab6aa4b54942c255278fb22b1c6b78ad6aa4b04f4a91c16d022d54863908aaeaa3f2e54954800caa3b130401b551b8e320de42c1551982ea3cac01b4efd9dfa00daa8ad5092a2a103a873d0e70e29545e875857caa2b00949da5513857a1c52a88cb1129ee1f6aa87c5430a76153c33d550da9a65352a85c4e3098553565508b1129aa2962a84c48307d6103aa83ca9d0eb22a7aa82caa31626296c02d8a74a46f29fc91b8a4caa070a440135501952a081c53354ffa9862a546bb8a2aa9fb00d41e654fb90c21f2438154f9a68e2982a79c54529e553de547833314ed53d6a718518998f109466354f38a7a14ec01b80ab085a0032a78c6430c8a1f22a77c3e9086953b6a7587c90fc62182a75c48909b9465637c9194a9d32c6c55a54e7884a506aa72c13b2675538e02594ca874f008c01283a6a9c326e434054cfa99e4e549cb8036a33b2c0452b8a891476467456a54df8a6a10d2a6ed40f0fb5536e78887fd15455366418882f29761d64a5e54d795422a4c0cf8a2aa9ab016c53954d39eae1f6aa68c17502da1602a67c4650e2a511c2be54cda0d22a8aa65c139022d477e25c91dea99306ac3614ce799ce1f62a63c0ed01de04fc04254c5958a139456a53cfa79e2942a61ca9509ca2a4aa55d4ab158152ce5888b13159652cc57a54c195fa2c1452d8a8d110a29d2a5fcb1315b2179c57954ada95a2b42a5ecaed0bce2b4a606ca5d15fe2c1c53b8c0d151d52ee5868ad50bce2bbaa5cc59d1b1152de2128b00a96b2b6c57a91e7159552ce2ce8e04a9632b5c2f38af0a95f33dc41854ad8bce2baaa55c59d15d552a648b89f90fb22a2c51e8eed15ad529e40394a5954e528e2ce8aaca9430b7488a549f88ee16a2a4ec71f100d526e013845f1e590f5615c83d4a93305ac02780b4a92f16f47295495960a164c5704957884a1394222895712c5524e0788eb1002d2f9e3648be725b152461d583ad1671523e16f82e914ee0e1455240cb82be032aa46c7211ac12d565e78b810a162d54281548b873a1d3c40d42238a3a015411154898b764162a43c7c90f860aac13e86fd05a552166b7850309ce2b32a41c05501e152060fb944ca8ff1ae436186f3040951f60548542a8f71bcca3cc1c71785) (ReplayFast.packedGroup 6 0x38ac011958a98132a8c54c8a9d15262a7c6048a94ab773b645615549961616745774ed9ab762c122a0c8511db110562a084150b76346220acab52a9210542a08d19047a3a643bf89ccab133c444054415956a1054aa4c5410b0e1b14a0f87d913f2312455b90239e22574220acab5047a150481184151a3257249ec85130b0e1a3c36295490dfa2adc3ec89ff138a27e462495892b9a4cf699e95d1ab72202aae6c2db06160b84ae85549847a5524aed55c9aa323a5425f8436ab130dfc1408e252b11571e5828ad91616382c57955b9aa662a42ac4c80b0f9e1fe454e8b6915295526aa485409d7f283c7ac8ebea1372b2495f8ad8911f2a9c95f8aa88f5f18042be4541956a150420a86f30dde223c3d786c51042426c2068dd52b65426ea8495e50e2a1d5c55c87d913ee2fec434ce7f1521150620a888f0f5e08f436295890dfa56e42068ab515722a4440c882110ca426c8f084370a8237549158869156148aea7487db13ee57345fd857f0bb63d42434c7d91baa4784106837f13f227fc4fb8c7d138a2fecadb85db0afe48ac09d80372bc600e40138257065a099c9e387571552298c5b4886905e556de3fe869eab132064410870910b23c4c2419588ab672ae4ad6ca912b2f081c53155158aa649d2a81c4bd086d2fb65f6903ea9d74e6432c54e5953e081c538404f809e0032a59caa31532167454953eda11a52ca98fd4b1162142368468aca9e6b56cc41647af8f5e1054a7291e1111e4c7c3478f348f5f1054a7291e1081a223c98f868f2a1a53ac377950d114a1b1443095910eae1ebc9f6857f0bb6185ca8a53ed8222540c00682df07453cd679a94eb27da2184ac84f35a3c24fb438b94f11e6a15fcacb85192b6e00daacbc6450c86564279ad1131e6a095c01b5591a90e1c5aa8acd55143a332c4e18c750fb22c0c89f8ad6aa1b181c2bf957f02c61eac3d6865aa9cb4c7ca8495150e2a1c6c3b888a528054c7e3628415111e421c98f86f31de6565c20684df283e5434a8289f717f654a4ac885db29c9540eabf81070e26540aacbd509114a571a98fc88f210e565c20a868f07e21b1438495b9081a478498f95e7086e5724314941f2b5a013402880372bb233fc0c755ad85da00dc0d681ab29e20ac414895ad004e1524af0c0790a31572621b931f2bce15fca7185192b92152433d8542ab93507c55a95e12b91579e46e84df2b22507caf3804d006e146432395d8abcf0bb401b81ad035653c415882912b5a009cad3c0792851564642f95910aa6195298fc033213645ecad3857f283e176c98f95c9a9d257228f0c46523c154d619b9534abcb0b94a8a55e383f20cac027911cabc31f644fb8bfb157252f4a5d87591aa94c7e5788b0316222c2456b84d50eb24c7aaefd5a729c55766ada857b0296009c12b82cd0521564642f857f0cb604dcac855d59d8e16a22a0c6010a8a1502adcd509081e545438a871b2b6a008c00395b900661e32ae6c13b1c5157263f089f717f62adca72cf1129c9565ea0f83a2a9cb3c8455c45418afe53942a0517b8066569c30b857ea137237430395a70afd237623286030af9224655395c9156d223e20a917b10420dfc40c921f1aae1a3c11e83f10d8a158c5a288910bb6186c30a883729de53c438a87172b2e120c125893d050245a46ea80271fd20a4c006811f00720b9c207870909f20834ad680b711ba1f445598ab529d21f844ff8955111e01ac09a95cd14cd223e4ff895513f2249445788b5118e223c00995d906d232b61b281590205237646e8b0116122b5469594e91105237646e8af11606426c56b48dda9d21f844ff895521522aa43f089ff12aa27dc66495cd0a5a14ac09a809700d622bc210889e91232d1420a917b10420dfc90f8d570d1e19b411e83f10d8a15fc74c857d01e604ec241933b004e3754133959f05020a1c01b93c702221d5c0068193210e06ac3848437041a2fccad680b7156a53a455987e1155227fc4aa88911532382c54e489193f227fc63e892512aa27148548b192b9a0bcc0e088dd11c223d444890ad00261f3c6568b6915d957365358e0b14dd56b600a835b047d56165698d77147155be51d8a89296e34e213ac79f04ea1e62856c369215a0d9a965c7cf16d1302626a842523ce302422252178ff256128bdd5ad0c3615fc083917b0906009c133823d2ade55fc3ab816b02c63a6401986c50ac6210ca0f90872a1213e421b84df17e6219c31686570aa62adc55a87d913f227fc4fb8a01189231f44e28cc91186485c54e8a9514f24b2c5155217a81e1fe4a998a0b10162acc39385a91d8e04c40968a6714be485c513556f8c3655baad6c4152b9a1034aea86050afe2d14ad695dd806e042cacf8026ab5b56b401b55d5abaa08f4aedc8672bad57666568a98a1532a0c53f84d52151575e42188410f0e2e12aeac4150ede57345a294f10dfa1a3c11e86c523b23a542ed9087001a00e417080372b3e2adc79a811f156a534c4fc89f7189231f46648aa915223d643fc95331416202c23f8a631492253487255d386b2039aae8d41d06b142a68548a86ab9f2b0c6958abaab9b2d14ae355cb80ca339aae4caad23ce2aa2ae3d5092b8b56d401b54d7a9ae2982ae1d43f037d570667381311c0956fe01b8f33001904d609a87daab7b43acab954ffa9fe29e2addc59d15d9)) (q (ReplayFast.packedGroup 6 0x4c7c6cc43a5911e43ac1d296072ab24f621d2c88f2c0e123c1d2488fab8a0dccb03848f0b0e0fc43629509081e00241f48585027a32d499d81171866223a2d6c53b0a9a389a20ac48f082d03aeb03848f01d6105420b43a586e64cd42db8027074a556220ac373047a583c20a8b670b591056b079155082a0fac07583732c0e123c11e85ad0a8255722d6d607091e0dcc0759155082a0facb0785ad0012161409e9610ac373c8c55c55d3802e574ab07d155082a0fac1b985852c0e03ac1f4858707e21b14b07888f911e2ad2b07c13d2676150aad1c4d5157d5476a5d83e2a2ab03acb03848f2a120dcc2c2813d196b556401342d79496079c53e40eb86e6581c2478587047a0fc4362850d0b7a144c9ec85bb0b624554a8e884323b2211c3f287572b8a4594a09960f05ae00241f585850e0a4cec08b816301d62d6400a828104fa09fc185823f03ba568c56c8b0515fa55f465a95c6ab472abc558866125b227044db8c490d02568c40195d0ac3357cc2c2551d86e6581ca8e85bd2c1e343400483eb0b0a584608b80332b25583eb0393d92bdb2dc412e8b58aa3b455437d90eb06e6581c2479165282654742d885bb27b21b1459895590eae355450e89c315522ac4557957d8cc22da2abdcad916d22c12a1cc76f166145568aa960706e608f4abd85b10b7650e2abdc23d22aa0dcc8ec5155ac0e14341b9848f22aa55ec8b2853aaaf74554b0393d90a1a0dcc2058d0d2ab24b4c29d5155ac0e16ecae285b127b2144c2c386c52bda1c1c1f58b3116b255643ab828104fe55f416d830b065a0d3c8aa931f2af653728aad1552c2155f6b07957d263d420e08a800c9e131bc420b45ad8df6105a1b9d0831e12184c30a85ad06e6581c2ba848f082e1bc4ac95083ac0e16b47848575091e57148b29082ac2f295c5858af9153e29c451d81bb067636b2ae2c40b2bd93c26b038f090c3618642ba95c4aa4f4f6430d86190aea56bc01b4f09ac0e123ca9385bb1e12105aa93d607091e3c2420b95272c0e4f64af68f0906e6176c2c38b3116b21d5c12e96159572355450d8a211892269ca6d8aad2c2636645855613955e573640395b18e422acaa93d6070aea56d4b044f0986e616b4b0385750de23c242d686f106e6581c2ba95cc86e716b4b038575091e08f437d9165082e0dcca9390838c2e56d48414373909e0dcaa93d6070b5a1bec24784170b6216ec9ec951d0dea176c3628b3116b21d5c12e8d55143a332c4e18aa9227e2ac29f6c2b705661b0a84dc153248516b6af6800b2c0e15d424783f10d8a2cc45ac91df2b6a1d5cb04960b006e186c2d6909b276a008414085d927da105c4328be0a7db3c4c40d509b8c36176c2c3825d16f24fb484d87f5105a28744b88c752a4d426e84d8b0e8b5b57b4b0385752b6a477c01b861b2c122cc43ab8b590bb6161c362851327b216ec12e828104fe584cb0782db06162ae419694db1e4256c45108af10b5a2c22b09d5ed2c0e15d4ada91df006e186c2dd8b5927b209fc140825d2c16144c59887570bb6161c362876d2c1e0c2c196961105b64552b08cb0f2b622c4a8aacf1115723c84ad88a1d1606455456b560f956e3c448118a0f141231d45fd87d9105a2c42b06c55524e94fee2a893faac17184c30b8036ac13180caf74c239506167453e43738c32186c611884083b30dcc0ec8290a61b4984139930ca7f74fec32b5607abda0fac8f0560594ca06ec5254b739042101c5b95603ab2a1c2ab00c1f9057d57fe2728d2aabfb29ecafdc3371491478645291e12b8957e64278e62abef1f4469555f58f1a1bc487555f386f61c6aaf8c399104157b668682e92bd957be3038036abdb2dbc68655eb865e004404888eaabd312f426086c2abcf08c415f555faabe296aaa4d549158955c637b9570abcb4bb45af55e38226181c2c0549b8ede526aaefd2670019573630195938e2a56d43c64d0d882a3432ac5cfe90e2d189601a8624a5e755cc28c517b90de2a6a78acaff16262c1c5868acb15ea198478892f29e133c5438a441585ae105433686ff002e45ecae685bb2912208420687e30fca215c6ea8519028a01340138f09001a01fc07782e5209a021c55c8757152239fc50e891914f64dbc7d7919b83ce29228bdc41505ae57348bd941f2335365e1038a7114de290c5138a5f03ce1d6419a83af1b2e2d028cdc6fb0b621bfc5319545040e2a428bdd41f2b9a103420a86ff0de21bec16b91e1086e421c8cd85471ca645ecac9853f10c634848cec0d10fdd466e843919d0aaa15448cd519da10e478436285192bbe15fc2ed804d05da06b438b8757156e3c44a808ab91e422874acb9155153937161038ab8882756d48f08dc485af105420982d70de2343687584110046123cac54413882a212472588191036123c6868b79051638aa16bc23d082a104c16b919ca6934d2453055db837636b28ced0eb08225584247861b0c3255cc01b85190f0e1f8c42043e3a33a29c216bc41508261bfc37d868f047a507c1d183e327b20b5c84394ed05da014c2c2861b0c32567c01b42d78aea211c3c3871305ae0a421f1c41508261bec37f823d0a82507c1f886c52bb6572428c8a91156e2acc1f18ab0abb71f8caeb55d98f0e00da1f1d53300aa2ab48438a631552292453d842509aa0cbc1f144138826573668c95090d1e) (ReplayFast.packedGroup 6 0x8ec11c93b516f2117c8588819004e0dfc4328145028204ec915851d19ee3f34a5487fd001a535c04f80e6a95320b42ed857ea4572de49d2922b15214b36b1380cb0e7a1a5c8fc91df259952760e98b7921614b3639e92cd2b5a5116145873d0396375422f93b4a59b208485285b510c948fe19690f31e75477e065873d23bd47e606596270e8e477c8fc869703a6072c5bc93b52162117c6ea51f98196589c3a386972c0e2064852828b16f1032e0658ab8a3ef169c2d28892a34b1c7c39487270d2e2d740e381cf023e2d949da518388ce58649548ba18b0a04f470640cb956a2e8416d80caa1e701dc18544cb8cce1aa2065cba12c4a536c06596270d8a158c38481d120821a5c38f8e0d13da132c3ec89f717f63f3473f44cb95462a7454f8a7915261d647ba89f913fe27dc62489e5138a2fec66492e30f3220bc41692b509960edc18888a897431b145d087d89c4b4c0c5314ba1ac4e58940658ba11c4a27dc5fd908708ce586470690f30afa45b609e8584a1e7176cadb502d98fa312498192cd17ad3896a6d96270d8a2a8c3ec8a9f153a1d644fc89f718922fec41685db05ca0b9c00692a92c32161ca4e4ba1819658943628ba129b61f6479189f717f620bc853902d043727e46248c75070a4c0c38f821a862310941888e8a974358945484b99ac464f6486740cbac4a589c39a80cb17322c4c55286fd0e6a589c53b83850d2e2c4452e8a77067a1b140d78ba097331a5c0e98b988197589c06587350d2e074cb128b9983964ed45a7c467124d27b603e961092d3042c2bf492785c20032065d62529b61cd437e878f2c4e1b140658b0f1542249c83444d790f625a426b492794e62a841c28a59160619b418e821b121a270c4938b4f15ae10945cc89ed14e62a841c2882f0d5e286c1088c49124a0be4a54910b1d5e37fe098916c973324345cc8bd6969f475c51e833b19060bd456380552349249e52c8a8b065e54b210dc927143a0d94417824b1c49032eb12873522aa1bf4b1386c529b6158c065821b20d218b45a787d913f227dc6248c7d124a2fec6ff8b0514aa29bc1c28dd126060c7419e8ff508fe55ec4188c711d8e460a6ffc7d913ee2fec4fc892518920c342b18dff14b6290c52683851ba247dc87987570e2e092c75f83691056441c0938e751192440a879c42513fe2714abd8b690d5e0ec41d9904f8cd207ba6ffc7d913da37fa75fc38506c937feabd831d14c52d3ea6d94d313ee2fecb16421b95462a745238a61152a0cf43ed89ff13ee27145fd891504360c344f6833d0fb627dc5fd91f7199227fc4e284251d163c045fe86af02be47e210dd1f7084a298419e8a79169e46449d483b5114619a46ff40cba9b6158c2908ebf160a2a8c52d8a75299a086c19e862d2a5e1f6c8eb89f7140228fc5fd88c3002220bc4188c710eca22a48ed80ca9d7f158c8798ebf14aa29bc54e8385067a41a43ed862d23ae27e451c8c4918fa067c6e893031fea11fcaea4ebfa1e61484a6d85631d7e41a4316860123ae48fc82787570e2a119c96994450a8602b4ad5523f948628941c2833f026a067c02a923f1495413eb1787db13ee2fec827882eac5f0cf41a08a26a09f0ec41d9831d144e0d0400887e117fa27fc4fb88a912aa2fecb174ebf93da2984523833d0fb627dc5fd89ff12aa220418694db17fa20bc2ed96311532413c515901329663afa827c5eb02c20cf43ed89ff110200448278cc4ac63058429085630c5a475c5158011209e22a4b17cc7f0846112a827c1e5209d43cea6d94d313ee2fecb1690f3153958b64f6882f1682291418e8a5ea1e73d5ca6989f918fa27dc48a89ff138a291c5308a7903ce2d3c18b83b521e627b63ab89eca1e72ff435590f30d5e19ac333886d00762e6417b44d78892112c23a84d6ac5717ec41a56278d1603aa75fcebf2045589616e82e323be1d04b128ab50d8a2ae438f94e92c4e1f6c4fb8bfb2c52176ca0a5629aaae1a7ab13c5872a862ae43ed89f9189238ec5828b0b15e61d6426a8c04ac4b1cd48ef5623a7b215fab10c6192709587e1bb84610b09581e37e87ab2621577e65481d316f1477eb0395df23be564cb0ec46716e1577e11e96070d2e586417595df2c3a117c232826303921c5ca0a80270f1a4e5c91a561d847a0034b0cc46707de1c54b0ac4bf2b25336666c882eac234f6428e560fa3ae28b222dc57f0afa043422d802686e726b41b981d4ac0f1bf411e82dd0d2e26b45ac960705d20752b03c1c916dd57162728df4aaf727dc5fd89ff138a20bc78087cf2af544f63b9913caae30ed444f55438b66550aaaec113006d4d062a1931f814a1582982d2d30a85455623287710e29426e2c393d9101618dc133909a9a1b0e2c4054cb58a2a4c1428e4cb38eca227a5b3c89f12020b221d2c02526810966659800c84ab161408a825904aa0034216888e86e70a2c1be423d81d60dcc11e8e9901d60e94b03848f1e121bc41b98b6708224594a0985b10b761bd42c38b310eae5854a5d94bf1e22355450d8c492a42201a5b3c0eb074a1bc487583732c310e960758373047a3a641d2488f806e044c2c243a5ac0e0e942dd848f111e105a1d2c0eb06e6581c24785870d8a223c8b283a51a1a00241f58585027a4cec08b8c33166255c43ab84170b62355450e8a2118ea269c3ec8b0915e2))) (q (q (ReplayFast.packedGroup 6 0x169c1c49588ac23136cb08547da8fa0032b24c5a10e5638eaaf2c4010cc258fc2ce90930e5a59246598a0f141226e44b889c312465792b24c4010cc2287450d89b912e2270c49295e5979e140c3fa90bb032a065c96c882b09560dac0ad90d681ef03dc55a4b55880219842f585ed2c7e167484995e50e5a283c4dc897116a957963fa8661119e4af4449889f0eca56744e08a1b25b256ae151882eab3b10044db8c0716a934f6285850300ce34f21c9c73b072532ce3fa85eb0bda1d24b128893196620baa97c2eb2b5542ae0c394e299f71cb41c38eae838733ecb2940f78bb6027c36280f70e3e1ecc3da873b1dba42aca978afd1582070c3ec8aeb13f2312497150ab81ee1ce476e873b0f6a1ecc38f964929b6176c04f963b041a1b14855952fa7b2588c2be94fb8272532e875851ca157047c2ed841703861f644fc89b7189242acb29939b900e4c0ca5950ab8fb227e44db89f717f627fc4e28c49215653ec7578807070e532c576939b157d532e2f585ed0b3a1684af28ac28387550c32d81370afd03de07b809f155d03de0e1823d2c92536c2ed963b041a1e3c3628b6501ee2c145648661254a1f644fc89f7136e594c13c90ab05de06d44e788db205211fc4e58730a1572b245828661254a1f644fc89b72ca609e44ff89c5124a301c2008aa30f1e158c8558af30bd617b486b8f832b82406a86bc4eb217606540cb92d910561d941b583651132049486b50ab95922c1433092a504f21e3c2b1862d21565964013847f023e406a5b2d3d92c4615f422f8b150a3903de36280f70fb1064e0c4802681ef59240e1943d29b6176cb1d820d0d8a27e44ff89f7189227145fd959d01ee532c2c394b316ca27dc5fd89ff138a27e4624800d037e05340c985eb0e9216742d08ac314ca4bb444f821b919e224a0c9c9f91892158c5768abf0326233ca97821aa997202c71d827b299503dea1e823d0bb642acaa1802712d2176c07b800cacc7236cb30c66115612d962bf857d02162d92b2ec59d154d03de07b81bfa2aa2fe20c9c9b715da2afc00686612af610040c98d2d179e1cb40df90bb11c25936ae0889aa9f727e46248a93153252cc54e909329f6202aaced64903865436a1e941ea5fb06bc97e543d801650f2a7dc72b13f2301c54984010a1604bc9f24d6d88022a9a67ac00d17f300dc3b994f08387027c55781c3156d0c1623383ef1ada3cb20e1c09f0bb659240e18cf5047a58ec3628bf90afe0c14b2e804b0a39532ea7d880a860b15f416880252996073465a87570e261474a3887d905220c1400a89ff047e2714ace4bf9813e176cb2481c319ea099ca6d963b0d8a161c5fc87d913f227fc4fb8c49138a2fecac494fb9c761caca8685eb0bda53ec6e883892bca29baa86ca991ba229aaa7dca612c9a2a726c0c33314d52fe636287d913f23124170858705a2008411e86c51b020b6c23383ef22aa3cb420c843b0eae51c45588bf929b933d601285b118524aa4a8694e32461070e01096490bb633d41d281c3297e15fc2be933b2609070e04f86c52c761f644fb8bfb13f231241d292a905a20094a6d81c329f600320e1c2d1209a070c3ab837f101652cc5a09087184553ee2bf857d022211949f794fa9b033604ad552cda052272a67accf52c9258ec96685db2cc2014c2bf56618bb6597695482d1074656ae00681c38386096c14852cd8bb64aa4966941cab3b077496c8ab0a59b15fc46e8111006e4fbcace4cf584ce5924b1d820d0f1e1b142c392cd139e33d4b2e49cf960a2b2453a866108024a943ec8e05036a27e44ff84eb09d221c48148c071d8225544e788890a161cc403295aaacbf004c226565d8b0e408a966c6c519ea4b32b2dc46705054b362b186c52c760834b2494db04ce18b41779659039a0b446c0829104ae45549665659960a2b24551866108024a943ec92bf1c0a27e44ff8925138a42ec0ca819725b220ac255876506d6056c45452cd806e053455887d9154e27fc4e289f717f64bb44fc8c071c761cac966952f18e159262ed809f0d8a592438f873b2c721f644fc89b718925954b2bd65315f9595638f8e3b0b0e5052b29cb0527362b22b28c1410cb5593eb238b6eac9b3b4caf2564b84c62dbab24c5db16e2591e2339155227a223ab22c10d0b0953ee26e94fa84b3499c12c5641a5525902b21d543282959065ca93a2ab57004c23c844ca157136cad5439387260b4412e81cd05212cd6855872d166958fe395922b166b2cd4971563d936e24948558b5d1672056c1b3563b813e1c1ab1cd3d9282958de9ec825d0e2d532e2bf92a904721474abf94caac6b41a454d563389361aa2b18d069153158b66ea8820ac4b1d247e1507585561c6214cd0751e020a641518224ac231ce411e95aaac1f07943b292d8ac0f11fc34055d5ac1e29eaad5c73908be16cc24a557b989226dc39593dd08f638eaa97c66113f226dc91589f717f627fc4e292ed1892301c41581610d52129c966c7f5259a22a2a96cb792829535e2da8d46a99b117c24a52bd871a4af2a54d1db0c75527636283f11b4603aaa22d2e30b3a38bc79c93e510154b362fd8b3916ba45ce2d39173101548ae201872b0d0147e60b191df826e062a04fc09f157108e603a851c81975114a4e409f956a589c065873d0d2e47e4b0c91df0d8a4b340e881c7039e) (ReplayFast.packedGroup 6 0x492a04fc09f01d61c0aa1bc2832c714e3e02a9436a7034f249ec52db9aee2a3a966c86f15dd4afe26286569327007c4c985aaa5470ccc18a51d78e4e168471d516f97f658a286bcac510de2b2284dcad510de2b62844c7c91dbe1c62813c8872bfd03ae0758ab8a04b0aac3e44f4b8f6a594463c4d4780aa358a18cc91f063134fe2dd8cc085f70bec4fc4cf79dba1dcc7a54305936e31f48128986838706d4ace8d3f130d03de445965e81d72ad407b80eb013e070c1828aae8cd72de42ba9558860b2ac436283050e6e08f43358821103214743de87ab028a533401382810e2d22c63fe8a908cd71984400878f0d8a19ac45887d10ffa2a4c3ec8401254a27e4ae08e05136e4b6c69648b18cd61b141828737047a33dc8138aa70e6e58b44584cf78d8a0c146a3466b8d8a0c1439b87d913f227dc4db8c0717f6332484487d10cd6573c67b87732c1519ae3359089155a1f44362866110021e3c7c18b8f1a5a2f3c2cf92a2a1131cdc416875719ed409e22f84950f7a206267bc71706e22082335c73710b258445ba8822860b1cdc2c38b790b7615d43ec89f913ee301c5fd9559211233dc55841c381ee03acb1d809f155e2ac43628305038620043c7866129ae1f644fc8a01136e269c84d87d10ffa2ab4b208a93080234b495290270cd5426e0e196410e6e15f422f962d154e22c63ec89f717f620c4653866113f220043c78a91220e22c44c791d714d6100484d41c395621f644fb8bfb13f2301c2c381c319ee42263fe8b8f152533de2da8b7904ce161c400878f1062329c5489107155a2a9c458898f19ed03de07b8ab485e31ff4330882f143a286c4dc897113862494342850b0a064b6401f84e921ae065443982f100ce2334844509b936e261c8b7868481ef027c075963b155e176c07b83058e6e08f42dd857f0afa208495488190a3a117c3d58b152afe0e64a7140f78d8a1cdc11e80f7060a535ca5e43058d8a1f644ff89c513f2301c4db88010f1e1984a6b83050fa2209c556957d157610049528d2d1f0619aeae092a2860b535c36283050fb219844fb8bfb13fe27142ed873710021e3c2be92cd08be20bc35492d92afa58b455382a314ce2b3c952866b037a22c44c7909a860b535c3628587060a179c55f8401257d03de2ed873701ee16ec2bf857d0a2a147422f85492c5a445207bcab10bb61f644fc8c07136e20043c78661038603dc3e887fd152610049528b8f1a5a570496dc47f254503de2ed86610fb227fc4e289f9136e27dc5fd85210ac603dc966882f0d524b640b082a3154e129c4548401254a34b40ca8279167242648188e04a59b1f6433089f9136e20043c784ab0eca2ab42f68aa7254a34b413c889910f62ce481888b513a633da8ebc7d913f226dc33092a51a5a09e484dd03119ed0c163ec85db0cc2070c4ff89c513ee2fec2c38305105e1aa496c81610546129c5538401254a38140ca9196860b2de416886610e6e158c41584ab0eca0c142f68b7904ce161c400878f113221ec59c88b513a62a9c67bc6610fb227fc4fc89b71402269c4aa8c0708024a946968e050a161cc427590990036133c96d81b5089a030c03443058fb227e44928a99157e22a4952815b035e0d9c1b5837f2701070e39b96472a5a0e64168952e81ef16d442c8e7a81d72ad404f8aaf0d8a33dc07594db01ee1b143ec8ab1156e3c8416d8ca714c6593454840eb8d8a33dc55b91d705ba070c07b809f0d8a1fd441687570fb227e44ff8a0118ea27144d3909b01d64b3455887f5105a20c462482e9054e19846538305119e1fd45569117113e057473a8aa8860b0bac18252cd8fea20b43ab909b05d20bac0068467255246d4b05509ba7b21cecb1b430594d6003484d8467191e0c128ebc1c301ee027c2d880eb0d8a14542a285530fb227dc6648ab105c628b45548a7b139f109479e40eb81d643ac6478edc8387070c55a49cb83f200da0e1c0f7013e58ec106878f0d8a51149c789cb03862bf45608a9b14da0e143ec819f13f227dc51b8c4917f633246e88f1b2bfe52ac54291d715a1070ea6d938f0cc2562456481c314ea4a9413c87d9036a273c4fc847f130e4b3439855898cc2536c2239589152629943ec964d870a27e44fb8c4918fa2494abd8bfb1ba233ec41891071f8623dc098812705f206d485655898cc2536c22392a50fb227e44fb89b7189255ec5fd8d2d10621cb4b29958914c14e3e57b8ac3160a29bc3fa87d913f227fc4fb89b7180e31244aa8bfb119e4af44168831054e274444989d50ece12a424f938e93a349143e988a693971b144e58afd15821fd43ec89f913ee31245fd8cc9105a1d5c17495ff15a20bac006846705061c5438e82612c1659524e5c20d0f1e1b1433096591592070c53a8401254a06f40da89cf08fe1cc44e589d120525932b2cc6c50fb227e44fb8aa7136e55ec62487f50cc24a94696827914c6594e95e81b52c4b224c81488daa88b2adc04f8aaf15620b74a6d82ef01ee1b1433084472ca61f644fc89f7140231d4624957b17f6269c4189445157e2a4c67d9624a88b20c4abd8c49136e1984696872d288a562454c565385ba536c07b86c52c22594c013811f19ee19842238831154e19843ec89f9136e55ec696872d1f862a42b29ccf704ce536c330844710622a4455387d913f23124abd95899f86)) (q (ReplayFast.packedGroup 6 0xe4cb4c96270e7a5a6c34b8b7903a242c41d0813b0afd5a9e386921e97b32f640815661acc22abab52c45f0e29581e23d9606aa3312fc25d83ef00192d96706870d0b6e2d921c9c07107261c22a71c64f18f50e4e1c98ab6a34b550c9d2857c96cb041c2c04393813e4694b4c96272d36550c954807116ca237421b95190afa15fc22f93a529c6137c01381370276195c2ae95d90d8a211cb4496a50d1a0e4ab52c7d913f23124b4496a38e3e27b2a8cd54325521ebc2a19519274a0144006854d05ca02ba5b2d62716ca1c229e2c4bf27895726843954fa5520e945d0534197421d04820931d84fe2d628d2c09f2d32589c038870916ca1b1410696a30f0e1e14b4d931d087626bc8d2954f210e2a328d2d627013e1e143c380710e122d94b4d931d087626bc36287d913f231243ab91a5006e4d0434b81d1038e0034088857f0b0e57429a0c71f1c1a1c3440381070b0e16028d2d1a5029a00da98ec09f006e4c145d08437268257225d0c46725522e84a1e4b65ad362d928d2c7cf0ff22ab454e8a9f0fb213544ff89e5138a1e7c3cc86a90d560a5c8d2931caa9f2c1456c842516162bcc26a8ac90fb2462c4ff89f7012e024404a8955138a3324ae3844b2a9e0fcc00985e5167a2224356866910d55a8e04f80711c8d5776a7895dd00195a862de93d91c1a410413f8716ad3f1194141569d9c1a5a22b4dc1cf20815a660388702ad2f11944f75691935617fab41c7251ac209c43cd55bb96022bdc54e95bb0e421fe4403564ba98a261a5c3c45f170d5646a718516a8d31fe4a3449eb892615f2038c09f13d65a0c03889eb013e1dbc39a96472c961c5a9c6cb97006d27ae04f96910c0a01c44f591e18ede1cd48f0938d2b2127ae04f969100e21bf4b1387b30f56186c30c87170e2a53c4233892713d55a560b194e2ad27074c9ec8cb4ad23027c8ec80712c4e5a3404f568fa46e293419b8a7ead1b1dbc39a96889d7f1fe475f568b8afe14740b694e2ad134e5cb43c717244a1a5a3a7cb790e9e4942b41cb85227a1ecc7315297a52e283a8b6c4652cea45b45a2543788ca50dab40c83d2cfb0ad49ed8575198159e63be8840a5130e14944567789e217a459e56759dba4552038c0711569589633087f90b3a202c50789b924562824491897108022f3c849850b0e5a0d9c1b28123032e5892b39c3a9108959be4c384ef09e22e7c59e85e91ce9593e19e89e6abef2cf435655e795ee2b04aff8ad0aa4f2a7454a94c31a55545e561957d1575529601980350ef60f34422549b8c2a59ecb1091d90efa505e9828036a7670f2442053058c2a05c40b693050b090e4e1a7830a80e3027c1c987b300e2398c3b78b85107d01c61c987370e3e01c436287d9156e33d64fc8c4913db389454847bdaa2e1c1e67a857e8727027c1c987bd0c36181430c91e10ede1c1c26e87c90f7f0b3c01b47bd813e30b41c9c9ed047a01c404f876f10961ef41c983a30e0e4ecc30c861b107606fca938efd299a00dc00687bf004e01cc28e47bf8f7e505c12b95e6a7670e4c3de89ed047a027c3b7949b255215fca6693b2a937027c4258ab70d8a01c41c985870fb227e4624933ca82f095ca0b53b3aafe33d6a71851c872727b404f839327b250541758efd168a186c67a538d985a186426e51e180464eca4f6c09f0ede27b438391e1185a186430d8037059e1f2484484dd04ae008ca4d51e1813e1dbc4f68605107d27b69c68071013e1b1442588530fb227e44fb8c49199227b48ec85db0c2a2aa4aa794a523c1553e58295ff1591478655895f72ba13bf623391e093db027c41d938d1096214c77e939713d9546e5eb8a629dfb1dbc1d28efd27621c5a9c6c09f0ede4e3442083c52ce94e363b7938d0e2e0984b39538d878e20ec0df964e9dfb06b438b49eda3b24e3477e4393aa9e027a038c09f0ede01c41c987b31dba1cec39c855905ba43ac208871d001659f21c9c071047a1c1c1c98559804227b21c9c23d013e0e4c012845f0b72546cb2c4393804e0b441c9876f0ab2595e1408b6c8ab30734826829104ae0b8488d8f2880e31b1404f96792cde1dbcb3b87b32cf61f644fb8cc913f231244db873b1dba1c7c383855905ba5a1cb2b968106fe0b7c038967b1552210441f93b10bb6186cb4480872d06063c0a5857b0e395a0e1a7968301d95a2673a904b158501c6038911b2ae55a1e39d87b30ede210441f96210c3615d438e940327615a161a780f12d0708ec1855675878e59d2b40c81110121fe4a59567f8c6e2ab2b3ed3b1108159ee30a883eacef59dc04f876f05ba59ec0118021287a249c0df861b2afe15fab3dc09f29361dbc8268b4f0e29546e11e876f004e117ca66951b0f7a2102b3bc09f2cee59e642580eaacef59bc1d282dd2a1959d6b108036ace747749e991d8ace3028400653b388be4eca9f8c83b27e21612b37c09f0ede1814b36c853107d59ae2728aa8acd327144f2875d25b20a5c3cd467f8e46224c90c82f7205219fc283566780be23eab32c7231a795966ab9851caca31984b285655968e1704b29cb77103959465e688fb0d0159362728fd0ac77298419f8a2aac6f16fc5ba881aac230acc0d4820a9fa31ff47e895898ffa261aa97c5bf1031535e1458287047d511603c9160a7571d1449e82cd278e1c6c25d878c9df7073477d40eba756) (ReplayFast.packedGroup 6 0x2ab4553859d1ba2283c5098971121a332c4e189a709aa18f40bc8a49190628b400b86c522a61f943f180f100aa358c17a832f14fd454e41f8757260a29ea7d8d5c918113a4e9a09086998f42cc78a83931812298c54886ff1b8930261c98c092392331a66fc9191dd9331e55b8aaf2b8e0e4c6048cdf21661c1478a8aa915221fe43908661198e1b147128a0f1422270c47f966909de13c4abe8a0f137231bc3628a0912461d5c41f88470fca0ea47498ebf036a06f47d84e93941e26e463781af142227944e18e310e42198453584d51aa2109422582c10d5a003c7494cdf872630248598cdf16162bf45898ad90cc210944cd89c124f626dc579949d2305337e60490b307261b1466395cd15f22bfc56894ad2dae2bac71e927b22a62872663c5b12306561c3de4c09ada64334b69839321661b142b18c0916162bf45648ad919be18b4b684c09955e5b4c1c98f1521661b149a687212dc62a54549840118124cb466356e3adc62a9a9a6cad5158a5b949a6932d8eae4cb2b73caa909ca1fe439086611ed23892b72c661153e2b54a6287f9217255f2b71c7211c4a283c4dc8b5aa69b2a7c3fc934cadc315fc2be92d32a1d5b7e19789f0adbb539458656db96162bf456c89932db32c2c3ac8b12adaf2be43ac8afea6f74dec58656d58b0a0a0c02981172b4b00ccad256d3a1665b3655b96b995664dec557528989261d52922c72125113c561c98f15248a589cb6696b9248a589c78a93d92d9f074c82056cd9e2a4914b1385592166589c70690bcad731454b4587e3108549169228f1507260d4485996b921d6558411e857d080e1d5428993c8ad730e4c8e48559283e58964d784610875439e8738afe80eb01d400655e59086530e41f8e8925fb1e14a3351838b62154428a4f15a3060e4c78a962729865af4428883f0f0a4bf218cc1e70631530e78a954f283d4c16554842509ca3624b5c85e50cce14bc5cf86aea5fb10ec4d7941e895f1954240c4af0902137a70dca952986291c53c8a2b084a079c69c8e1b0d5d47fe1a9855700ee0624a4951839e2a42ccb139183283d42f634b96190396249a78ad1ff1e2a2b249228393041a2bf433090b316164334589875929b62a8c17786c505b65af454690bd15e53c568ff90cd1e2a2aba866c3932d761f8c5dac843107e4c149998bb49e2b0e4c9228351041a42cc8bd8f1123fe1b142b196bd2d76153c16d92fd10de433478a52fd8cc20bbc5868ac52a922a245778a3b080249c41d7963f2bca5894396883106fe0e2450e8a2125fa224c4b88919134e40a4285863703d602e418d51ffa1660e4c362856323fe18b4b668b0b15fa2b2456c96cf2da3214441f875713255b3e57e90b3161618b4362856316261d644c9c4e5080255f466389c10e4a1c8c4c956cd955e47fc1c990b30d8a198492283512b9a15044288bc9107e1d5c3c3878528ce58f455396c98e4210046638aa8ac7b2a7c56a94c5296e28ec54487f91a72592c4bd55cda6f6571e8598ab2ab03117c2d9857c9d0b3a14403517ba2f62a929fdcab326f721bc55c51ffa1661b148ff8afd1592337e5798ad909ca19845858401084a135483f95c71c8617942f48951129e26dc5e98bcf0d0255f413c8cdea3ff42cc36291ff15262a6c2008c08a69b5524200937b2b9949168598704a3ff1fe49a6517ba2f62a7a859cab10726334c55c8ab70726334c85993fb23921c04548801720d20b6c8d58aa9149210947918a2d14f60cd46c28aaca35701ec1a98555235547262a396baa02b40544e050b387261bec8598aae863334e404883350632260a859c3932b025af466994db2c7a2a44553866110b6334c362840115521394859924511fe255c2ab8a0f098a472481150b38cc2216c38086c5084a139485996cb2d9247fc52456cb8aae3e32b1eca9107261c04ac096bd05b61b14554866110b6334ca6d8425154e5b2caf5963d148a3fc4512563d880228b46f18a7aabd7155c66e52458cc21c043628425248a100427290b32d92236c8ff896d18be290a922ca4b14fa0b5c53296052bd628ba8ffc4e50802198436291ff12a2253c4db8c0717a6332492286811ade55f4b078d2b0b4e2014415963cad93289c51281bb11b626d45e752fd8802236c4da896d179e4bf428356c583460032ac0d6c52b025b22b65c4e5154d5b26b648aac999f109466756c9954e4ddc554499993322932b63c42316bd56061c986fb19a61c04b5d87e92a520b7c16d958125a616142be813d074a3b749da56bbad7614f2acecb350cc258fc5aa959d179e111c4d089c1143626e431b960f106238bc31981531bc9560616f93350a86543c4d793c10afe560422f83a50bb205247854cb399663ce2b62cc530725378e00883af066a378a4c9cc07132635bab61ca0f1d5d5a5600480aea7f716c4614855127f65a5428c56c18a5e5afe4c3897aaad355a454949939326141ab5ec54b18f65aee29d92d327815ae646889c516d133966728d62ad6f16ec73d552f8ea254ba4c9c13113255ad685c93a8a9c71ebca7193c18afa4f042c256b393861abab58d2a92b3615fab33c0672ccd0e4e1c98ab4ad5f395442356ad83a61a5ab55caa714c6367451647078b761c1aa7ec03329f91186019800908c2045c2c2439380e20e4c38456a985e6298ab4cd0b10afe0a2c09d80268727)))) (q (q (q (ReplayFast.packedGroup 6 0xdc7f8c177142b0144059492b925654cc3fc836701e63fc2495c7f9125628549abd4a32ba13fc63fc857f0b0e5744507897114c62aa46988a2c97b31fe42bf85850b0e1c34ae88693141e06bc486951a92af2adc5578ab117b2255c9bc8ff117b2152c9ba4ff19fe22aba8bdc9191d0223fc1b291031faa07b49b74ff1954e255c5ec8ff1153a4cfc8bd8a9510a220fc3ab93569fe32ac44ab8bd91fe2530c42896b8a987255cb5c8bd929861502a5ec3470fd93fc64ab8bd926f22a9c4ab8bd904323fc42ab87f306a65b9c5594ff18cc21fe4b1e886f0d8e3fc441f87572d914fee42887eaa6f321449fd537584321faa966cad314de295485c8a3892af2f6442d821912ae152c3f5512b82ca062a4abca9115622abc5ec8aa704322aa442d87f909ca19844ab50b989ca114619d84508633109418c4ff1a11a2b6c5208a8f084a3fc24abd0b912ad435e1988a2c97b32adc5578aad15622a443308aa717b21fe48958ab297b3334c5ec50c1ad9a2ac26d0caf315d62bb49668af4998f44ac3e98e369967435c5604bd995622ab455b8da1198e4dd46598aa70b3a2f62659c3472dc12cd6791859d155e29ec5248661166a1b340f3963f0626245c48e89191892269c50e87491965331e5568ab726f2331c10c8aa70fe216742a790c0a6f32ac455b8cc7154e1674557866120b1331e5589375198e0b6cb70495789ca19844688b9308021b2cabe89570d021d5c9bc4081809604e4040537595622ab466396bb198e153c2c3937521832abc8608a62a6eb2abc55b83a5154e4da6849871f2a194d361388bcca19b489438d50599572536c82c8ab697b3158c5488aa7065a41a41a58aaf0cc22f62860caa7156e3c44ae88a0f12e241ae8358a2ca0b35744507966b11fd2f6655c94db156e3c8c8119533141e282448688ff17f6248c2758ecb105e0d941b38a632a361d94878902117b141063308b8c9b432ac45568cc7954e2adc55c8aa926ee2aba5ced06915250e4e36c8a5284330e4c5ce82191c9616ec3f185190afe145409c8b47047908665ce839304323684663884920b1331e1c98da104322e7442490a52c4e331a6d0c393173a086442490411b4216d46ad921f051e0e8409d91529b432e741c982191c82212442182bd0eae2004362856321821c04866934d079a05b48a98587156236845578aa7297a390e7218aa89b432b545628af9080255f46d08d6e9c87139421284d51c854d361c98b9d1092210c1e58e41057a2d82860d0c10e09454e4248e4110321c342c050c1973a37a410c504184322e741c98e7b909203aa10cc393173a086473d8f4b90ae16d482c4e7b973a0e4c3f48218998f2de414590408fd31bfca9486fb2c4e1cf485e45d3a14a54bc6ea421987262e74663821910ae16d46ad88191e96174a10cce7b198e2e741c9821921821c04b7096bb0b0e2de43f487e30a9e535c55950c1998e54a210cce7b07261b1410c8701156242fc8608a9b15fe2b045758ad1150a1ff41d79152a1833ec455c50bf953e2c345808ac515f21ff4330934c843308645584e7b87262e749b48393217e0d2c9ba8cc7173a533486096bb0fc639ec2c38b7929af2abc55c8ab1154e2ab400a87590cc210044f0871f1036535c0ee8c9b1382301c2858a6300ca28b2a66caaf26ea2ac43628fb115b642345658af5084a13547218587222152f64c98acea83729b41038afea6eb0e4c85f870115654da642b85b51cf54d3656a94bb296e506a85fcab104320e4c8608cc72d7a42fcb1a532d9bba140a85fd06926d22a4c5238a991df718cc5154219973a0e4c38288551df608642da8f4b10313bee1c98b9d0e0a215466396351982161caa29069152a2a4c9ba8a98998f2e741c986c526820b6c9968cc706a23bec78a8a9d15862c1c57b8aed150e2b4c3fe94bd075e100426a84e5192e287451089711c62332c4d38507089a561484e863b00aa003c85f4f15841a3c52996c2db07262e746048a9f16022be466386611df64cb29a0c8570b6a356c40c8dd5090e27aa78ad34105de03ac42b8f1515362bfca568ac115a21ff47f04f1595721d649a68a951e2a2a629a6c7590cc21ff473f8a1d1386545c35589b908022f3c3408279032a42ec47f534198122a7c57c866126593bee1c98351173a5b84b5d85bf0b822de42a78dd51df54cb66048b0d0ffa2b14b258ad512f657fca5d885701d54c163fe915389ca333a859d4cd2c593ec63ac8aa9155a3c5693d957c9a6b117c2be4cc787262e74604870499072ae45578aa914f629247e68f230bce079c9dd4c0990aa522c5bc92c6973b2ac455b83931812331c6418f152c4e2e7437f8a631c361f8c4218a911a6a292270dc5150a364f64026904103920bb269ad68b0b0e4f6482081af1b5a0cbc53d4c839812589c7494b9d8726302466390cd0dfe3c543628c830a8221441d4883f0eae3ec469a8a5b15b229d45468425065e079c5ce86ae9a6b42cc1c98c09198e3c546418fb1072643342a08851107e0af43ab86ff2c4e1b143c28d35006e386c0b38557279934d637f854110a220fc3c28a63057a0ea41e68b6502ce1a5c9e681af135a155c38d845f09be196c2c38aa722a629345228d351449454e6d6832f067628a27d8c8512bc9320e55b90b3072630246638fb11e2a1bfc5598a6315220e143fc90cd0726) (ReplayFast.packedGroup 6 0x454c83456e79fa24554427861b0c322adc01b877d2cfb59f490756e58b0e330274dc6fb1d35454e3809152adc7002400582eca2ab2a44553966b22a95b8638087c4a2ab455455656d589de109c6c1469d8f421a743ce56d380ce167c28256d180ce1412b66c725037a2f3292ed10924b90c4636a8310a9b32094a6c52858ff64a124bec85712f92f8e3768be2ad9318b405f56b98e8a5562abec6cb2af951d61a79474a833139ca0c4d1ba2f6346a7b0d4891ec159ee3bf967b1afa325441f861f2d71522e42c948b1cd24b1ab5ec77f10a220fc302860f108205d4b5ccc8b0d8600dc15a871d272e121c9d341b38d9a06ca33fc7250cfd228625588a09ad30cc46b4535d8ff64d724c9c6dd1325011e84c8046acd31fe41b5525d8ff249726aac8251aa93fb62728fecac9b0084b2148f1867623c293ec5f924f90c76412831c92fb15444be4e6f8ffa39bab1fc6c72cd116b621885acabeb12ecafa4c778dda31da9e8c1e727a14bb636492ec9be31b646f8405b85de016a0f4c66903d12d963038b64a2db18648b6560f8d9a583a91fd23f1ead51ee005947a98731fec61c548d8db65232a0cc7f728314e1e36e9386ab0f002c806534f8b124d3a9e1c61527853f967b08fe4a88b154ca224cf7804233daa92d525255132e63fc8cb89a370a3c68d54df8d921f7a84bc33d212d536e1019080a2eb18148ba54ad8b7614529a0c2ef29d14bf625e94dea4d3144c9345255904a536a916c3eb245945ee1479254a2ef2d744498b3903d221aa8aac59d0ff23da46e850bf89ca34bc31a863d0bd205fa7e8c217156925d6033859f12e907a63ae81e90d55326e3ad8b38976b19844cdd1771a9d227639a915485e300f4856421d9ed2574210bca91043a2ed410c917b113a326cae38fd105b65b845bc90bf155a561cb0d8aa72dc2161c5588aaf0eb239fc51089a7143e279450e89c31c6226e413385630cc21b1c4cd840109aa2f3c6cc8423089a1e7c2f6821705e142fe8bd8ab299372a445588c9b22f6087410c889d176a561c559963d155e2a9c55686610eb2278438f90872552119ca1e85c12da9070e3ac866113c21c8c39286c70ffa20bc50e8a1b1372070c5e74c9ba2f6087410c889d176a3f44ac38ab32c7a2abcb7090690b0e2de4106826715621ff43ac86610d8e39fc50e89b912e2270c47f8c9b154e10045e78681032a1c8c69e90ba913b215c2da934111393f468bd821d176a561c10c963d217e2ac497e87591f622b04a5684e51c022a6c3e78fd09f631b2c7d8563d8e7a1a44a6bd4d70d2557965568aa90bce5932ae3c73d01961a4aac3cbb51571553eac28a86a5fb2b4c6838fb115a118ce57c8a71147618cc52b517b843a08648a9c855198231e62da8c789d37215474d4c798b7e17045bc8c7910360a1c721c7cd1dee13725dac21d1092579410e8219109245ec5da8e4110860af41e6816d22a6161c2df85c10b6a2d1c6718ab3154e2ac45578e43155945ee6f4821c9d3754bc3a38ce292af3a6c55d421d843a5af410e89570432553c5e1917b25f9545e29e87350d26014497ec1a7001949ae36c86d114ad45ee029805118ba45f2888c43717e535262788d48843b087455b50cdab0e58f2495c5572985087688882db152208644ab892b22224334ae38ab115662aa453d8ab91f9a2d0450e89c32a2e292436981e70439433610c8851297a4332888ca9125fa0864495917b24d6298c55c820706961fc43f6864f22214aee2ab92baa2f749ac97e8a911e22158ca998ab115662a9c5548a7b14c62ae47e684e51e4639fc6918a1d1436169c2d28c49124a43ec9818893118e23d48bd52fd9256255c2a08851107e0af497e90cca3bf196c8ef8580a19b08644288541107e0af41e68b650d221a4ca8490cca4d724ac4ab821910b649ac936963d8e6a573634886932b935424897526b843249aaa61c3550fe549ae42d87ed0fd6155cac3835692572adc558892b2b9249ac5498a9929662a545528a9f0bce3622935caad0432255c495926b2b92218ca5e94c3154d572693589572b8f0864a93c7350d221a4ca8481d303964ed2935c92b0432549c83495c710c649ac495952712ae086455394c31559571e49589570432571aa93ca9929662a5455290230bce283c6659526ab8f2a4483495878e6a1a443499509039e071c9da492b92ae572449553159f56156a495c92b15213e3e71f884f262924ae5538cd312563e3c556551783a2545a7c7c0b7155216743fc8ab314f610946c484d50da217942f495871346283c31e88070e9244240bf87271f1d561e27289711996270c47f8d630a5e199c334803b173e21b4357875d167124ae55682191256156c6018cd3154e2acc5548a2d14f6292427284d50da237c2495ca91154e255c10c892b016e334c5568aa90ff21674ae88a0f12e2284c4d38a1123ce0fc43488e0d023e2acc6cc842509aa1b442f285e90c7a33c43ae8de492572a9c4958956aa37072c5e1551797d22f0c3a08ba0aa1b1a44a6bd509299b56d486654c39e2241662ce8aa914f62ae427292b119d138d65538aad1e22167482c87350fa61a441f88e34a12b06bc84a4e359c6a57429bad4fd108d24ae49583a9108e4dd4a6191dd2bb1530e10c81070222553c706800d26f3069c34953758752211c2bf8585090a176425d81430f0e)) (q (ReplayFast.packedGroup 6 0x3ec412c916f16e14fc61588246a2df20046d093f10e3e563495485db15722004971916f1411577e24884169f632adc335d65505d20bac00684670cd62d1c4098c8e8cd73bf43358dda84b32a9c55695df08ae0bac1748ab915621fd42ce8fb104b22acc3ac800d08ce1b4426a84131d0a176438f810d18ba564aaefcfb1156d104e20995df0b053ec612c873d16ea3ec441045798af25562318c631101537766ee8d2e9c7b2bfcb6b8e3c9ad313946bb897b18fa35a2aefc10d1c19555e4278d70aa47555c41654cfacce00da659ccb315854fc623384132c3256d4a919334912300840e98bc488af22443eb82dd0439096639f845f2b6a564c209952308ae09628a0c73d2bbe426e34b823d0d2522464488aa89f632de412e9559299e15e62bc837c9c3f1b448a0489195622ab43eb821d1f62224470f8aa7156e426c272866d1572179c3fa8fcd1f9654bc82c83f112f6479c295896d0d42236a70fc7570e7a1c5438b950904ba098c5be4891954e3ec43eb821d112228745568e1f156e38f455c909b9d362ea430c87852d3e119441f8bbb27e21c7274dd64b23ba5bfa70fcaad1d36426c5598ab90bce20b43e786d11c3d31e663c924e91232a9c7d887d7043a25c466589c32e0a5c1c52486d315663a6cb808890ae0f1b1455686d12bfe2acc2f38ab91c7e213cb75855aae0b2ab426584252bfe3a2c35785e5173e5c0e1718a7a8997109c2654f19884a3c62b80c3f12a5f1bec89954b9878e210a852c3f12265426e42490a52a5e2dd27d8caaf156252e4559909b1f622ae2b7ec4251c11426e84d87d7043a2124b2ad6552c6f58dc40c509ba9725bf484d8ab6adff59f401b56fda9721f5c10e95532deb59f4b40c0372c970bacb25567d85d2599e018861b16de223e233888eac971e1c13093a32c8b119c38e55538c3247742328785168616141d2928926ef0de438c509b9b422ae4aa98aaf15624ddc84d558d874a4a22a5cc7d7043a52e43a7c8550e9e493aa5ccab7155252e455c8aa7155e2ab49bb8ab0aa4f599c17954b98fae0874a51d5f9109e58849e98cd2a6f71194b229674a4ef426c5684cb399662b2a2e9ca9114c649dc2e9937b1561174e42b85d2a6f70b6ca5187e9042e4dec5538aa90c0a2adcb0d85db2b6e286c4928c49143a332c48c910b0cd2199c53d8ab329720254435887124ba16942d38896a9731f4c29986a526dd528e9bd82170bb61fa4adb8a1d1996270ca5195ff1551528e55d96f51589518637f8be8a6f7085c3028ab8a4ef2ac45318aa92bca49da9b1c7f90ffa2c4a982d58d155d4b6e589937b15fd49de55382170c0a176c16d8ab909ca29ec7cdc7fd1f3541662ce8c07189249dc8f3421d843a2ad27f0c1d105be39ea7c7c73d0196571cb1386969e2b2de42bf4e7b84920914156820a99072de40e68249048a0b7c166820a98a715d45bc88132b5d1fa637d9526843b2ac4548821d1fc21fa453187d30f9e2aa416d961b155a333c55c47e98fd2298c73d82170bb62aa45538aad156e52e455947e98fd2298c6048aa705b6198455786fb0f9e2ab482c8ab68fd34b6c10b421d95622a447f09093155a3f845538c5314c63e3c10e87e92b8d087678a8fe1042e2a9c10e8c530bb62abc98286c719053c567f08aa7043a314c5318f8f1e2a0d4410b86250fd2074416f820b04820b541448be89e2b3f8410b8aa7043a314c5318f8f0bb64c143688f14a60b2c343fe869f2c96286a7c7cc53042e176c7c74c5398a621240758a6298a7085c2ed8c52a1270b6c5314c5398a62ada7cccdb71b31087610b821d1f3230245314f9994c60b6c2ed8ab7155213943fc8ab91f323d427c7d61b18a62b6457993051625314e3fc94e71551087610b86190c36213c10e80372d0241fa10ec2170c36186410e93632126314c7c75363806e43361e4907ea127213c55b8aad0ede21041e682af056a422438f9092a0df1fe4a518806843b29ac9b18a750ff2167410e4fe193e62ad27e8c34928c138d63be884b2cf927ce7e885db05de38d430289f30f9e41bc54a8a9d15262a943308a9b219a3f8454f56f98cc21f4c3e796fd15a141beb7c85b510ae2064558866120dd5bf67008af8adf32ac42ed8605154e180c17786612df22ae4adb8207155e287437f8ccb2dfa57fc56c56fdab6e286c62482ef1c4a1c7c34896fbaa12564ab7cd0cd155d5bde5ef95fe93e727cc55854c38e02530a4f9c9f315215bd63ac96f293e73f4471a86050bb62a9c55489f329cd5bce3688b68adc310946c14f87859e5b8271acfd11f0e38d455856f18fa61f3c5898e011615433637d90cc9c6b2a4471a8aa8addb1cf48479153a44a1c5a71ad6ed1c6a1f3c3e985db22a55bbe37f963ca2a72ae47008ab29c6b5bb433082ef1c6a3a6c8a996349c6b0bbc834870105de2abc71a8ab6addb186c30c96ed1092198401b8aaf0e7a1e1c9cb8840addb2a9c2ed8a9115522adc55687d30f9e0bbc2ce95d11e6e283c4b88ccb1ee214aa96dc61b0c32198496d56e78f9659e672887c4abcb198455752db806e2abcb74907e9f0f3e1c5585155a5b6290283fc84f2cf13e1e54896e7154e3e1c55c8ab30eb257927c3cfd12dce2a9c8aa85db15522adc5568ab3109241fc7c38d88a0ff41fc55756eb86aa371ab73d6e715215ba639a9396adcf4554b7382ef156e) (ReplayFast.packedGroup 6 0x104c5ad82cf0062115c42d8701125600549368bab23660f547c38243051a590a5d5c41316b6115c42d87010fd62eac0868edd08ae216c3b98f8697573bdc2bf954322f62eaa77bc2cf0e02216c7c387cd056e19345d6837c96b7115c209885b0e0224ac00a926d23f200dc26c8b5b2a860b4477b828d2602090a8fcc457082647e439d91a4a3f3115c209885b0e021fac8fc82d1234947e622b811310b61f34326857ea3bf002c7fe49f38826115c4f986070c0600dc39a913c96b7196c8fc857e93e7115c209948310b654bc39a95092c8e346420784db0caa155c8ef441388ae1f5c20985d393e6174a209c4572982176c3168563082616d45ad84570826550ca6085b70aea529e12e8e0d0e354a1e2ab905d0e0a1faa209d4c10bb6104c22b959d0ac618b45adccb3294e578c5838adb211a2c3457f8d2b250e2d6aaf1ccb32c5249dc3fa8a1d09ca23fcb7c8ab0ab774b3457b559d90ae5952209c2e916de104a5b5d4cf16d61a42ab8c025090e2df2a8cc7f519b149de93b8ad2a983115c9b495710ac618b465994a705d25464a608b94aa33003423392a90b66105c4f789af2a3210ea982d305156155c622b96410b6e550c70695ec96df119c5b754cf8d2a0a3434854c18b0e5302a53cb0515fa1b2ca5354c199662aa455c8ab3155e1fd49b654a7adb62c12a41cb71111f00c4019888ea7770d54758536990ae16d46ad963707362dd42468baf0cb61954af185570315115e22b81c30c2a085c174964b299e4d9e8ee837718b927d64fa95a099ef29bc53b8a7526ce29b263cc06505f1302601180210ea92cd615d871c939729d45468a3f0fd30cc46ce4537859e07e412341c38a6e085c2ed81c308ae272c6048cf718f21fa459a52719b2a3c8259ac01715722ac459a854f06a649547908a21134e28744b88ab7155a2a9c2ce8aaf2cfe10040bc94830a152cd65539255156e2a445568a7b145a292419a8b3498f333dc0e189cb1812115c29b82170bb61c04973835115722a9c00a8fe124aa3c8450e89b905be39ec0e681af18f22ac45569369155d31e65828afd0cc231e267bc2db139714dc10b85db139633dc93852e78e021382938cab9156e49545568f2114363124b2e902299ef115c29b82170c2e184c0e1885519822de42ba8cf7006d272e22b8537042e070ca9486170c261c041a589cb0fe145be233960b0ee646d25aac7cd0f860ac4169453785ba2ae40e1874f08ae14dc5aa835f05c645bc5568aa70fea16745588a49155e298c36581bb2b3945be5648afd080253025aacab905ba2d52791d50f0b0931e63658bce96ab0b8c79181c315622a9c22b870109c231e45568ab70b3a2d5450e8971155e41ac53150bda0d62aba5aac7f514f62abc5318ecd0d9649c48358b550e5a25c44188ca72ae2445a63cc85518f142ce42a926c9e47115c29b81c28f6314ec29e92d322dd14dea9787352a1244f4af9960b0b0909663d8824683872ae40e1853721662ab412c82170bb65a1450e8a1f144226e44f289a715662ac43ac92db15223c8c55792e70d8e40ec33084d51c3e36645e78275052e167c1078894a1672ae4559853704b2085c2ed9685038649ac50f89e52a522ac43ac90b32776589ca4e871f217942ce12c81c3042e176c29b968515621d649358457143e2794a9486130a6a527438f82df2df642caa4ec79909aa2ab29ddc7eb2b8e218a96dd56915820b5c9734e6f86a63352641ca7b13c33f4c54844e186aa33520e1c53704b2085c2ed845709c2320c00a8e6f13c2138422b8259042e176c29b8c83002a39bc6598da110c658a450e8a1b1372312455781c305be0d443f787ed0a6a4b6cadd8b04a5b71984a4e90b3935e249a737c8630dfe42ec6e38ab9065a2adc92a9629143a286c4868c492ba2298ca598bd7042a529a641c8630a9e5bac66e8da12c8a278696d8b0689c32ab412c82170bb614dc73789e12dde005427093bb05be03ac1a887e3190639ec0d78ab9155e2ac436590b3136a2fecb42cf51152142ce3308bcd0d0a1c7c1f890b2a1771bfc1a88fe093c32ab412c96ef042e083429b85db2776300c55c8aa715622acc36282ef0eb22abc3308a9114f63d447918f9b13c228749738725137207ac85d8bcea777591455c41c3955e2acc55881c3152139be12c821709c214dc2ed84570a9e0d5466a905d1d620834b8082ef05be39bc5838acb15ea2c3457f86612776268c4dc8e31293a382420c853f135e59c29ddc4d51b3218ec2c3817927762d1c40a80772d094eee11e90b29cdf2ab43628a91154e2ac45598a7b1f9a2abc7a88f23080213549dd8e6f0cc228740f587251f3626e485d8684ae032ae4556964595222a9c5588ab3155e070e5318f23038514de29b82592e0914deb80886308ae096410b86170c260d2c01b81f92c8a14dc3f7570184b25c04b82c2db2a515c0622b8259042e185c309834b2e02272e29b89cb2c8b0cac17282e707a60ad415e964500195c061a5845704b25c0410b85db0fe22abc55c8ab315222ac43fe86c50eb219844168a1d1372270ca4e86a9083226bc8435701842e184c16d873d2c7a564cb1382e50aea1a5c5be828b216149ae9358b010dd62952b7fc34b1b8d1a660e78698adaf1a44410840916e9599e2e08b7918ae3b928b7c67b0b09096612c8aa69f6314ec969857c84b3))) (q (q (ReplayFast.packedGroup 6 0x392c55b86050bb639543df8ab115662a445168aad15524f4e53d8aaf0d8e19843908c80a3c357644204b83a3c23a245c1884323ba4f4a5c1ce8907962e0c5b0883e97070f2c5c151e1a3c2528e74d87b1107e18645d451e1abae08e4a5182190f7e20f48f054a38fd61fb4a4dc55506ad47868f085550fd61c14b1396a10a2947867258a63156e0d5c3f687052c4e5a8428e968900aa1c7c5488a2d149229ec19a91988473395411c95d69cab18548e44239a9fa0b7c21d82391362249a11cc2392a4a507a11cc2df0c3620f41e682b5139a57244d7823900191efeb10876f19a6186c3028e550e021efcb734e55a9461dbc4208cd30c36588472a8cd30c0a47843b7884129365884a6082b5055e422439d93d92b9214542aa8ab12bca520aae4d0eb0e3954b62aa905ca937526c62154c19766210430d83cca9072ac45168aa91492272453d4d299a5252b2a10c6ff217650841764c81884a2d2479e875d0eb625ec6658c49134644246405415939210943e98d389e331b4c78c49c9884a079c19a809113924ea2923c783248d4fae3c09696a74710d43e0537b97863ff40ea8025081d4da642b87eaa66b2a7c3758a46a28324ac1f687c088b7076422d823c9e67119c9a14417882e2a9a784c7830e3911862c2857d027a118220ac1d904aa105430d83c71d31316e0058037086a1e2c799441584aa105430c9680882b09540ec930118b6450420a81d90de23c2462d81d904aa4c0401b825503b21e240068b3f1c824cd262dc1d904aa4c0408a8c5aa6030f149d05141a60200dc8a081d8a60309540ec800d1f2a4b7e5e093a1006d3e563c4842f0d713c2612a8dc1ad7a07625b7c7f51b8220b23a7c7211f2910568a0803684ab0ba40ec8255082a1bd4335874f0eda33f420c8b6f0c0e185c175800d08ce1c5438f8ab9154e2adc55692df15512dbe5b780368cd712f426086b8882b19ac20a445b89223c2220ac2e903b2116c20a86f126d24c0401b82eb001a119c452958d0e2a08f435889aea6d3076422d82552bde4c063c182610f6b587438e441588b609540ec930110c610541758f8b0c2e1ed27c5c62928a21f0220ad30108b609540ec84150c521f041759450882b0954175800d08ce22942c386170bb62a9c20a8419155213942958aaf1f1625ea20ac467135e105445253538fea2ae2980c1d908b609545b795eea5cb155c9dd4b6f8f0609845b7871c99a30ac415686ba8c87190c32487ea856f0acc15b86ba88b707648a081d904aa12f426086b9006a0b8c8ca425583b2116c6688254a3f329b45688a851dda28da85ccadb14ee2a3c7768a409e472be451d845114ad334623287812d3e550c2be425588b6076412a876d2c862f2612e873b0e2d09561748254975b003423389ee84ab116c9b481d904aa590c66882eb1e4600343a08467006e1e0c4f7445b85d22eb422d81d90dea4dec85c4bad975a07645e4914188ca1e045dd4bc988b62eb4175961f00192eb6174914103b21bc45d6845b179204541bc800d255256345ac514188b642e60ec8bc119a3044c5e44bc18f82322c5e086ba97932dbc2c24bad88b60ba417583770afe17045e4800c88b7116c17581d90dea2eb43bb86b9085e4e8a5d6c2e903b20bac7918edd001a04346154b3f885e2cfa22dc1d908b62eb466890b92b1a3bcc0ec8bad2172116c668958d1e4542e60ec8bad0af233465ca857f05c60ba4a28950e975b2eb422d81d92c823bcc2bc958c975b116c5d68cd12b1a0764791d4831bb7484c01b4cd185d60764a4192a9086a4484adf46338c662bba5d6cbad0af316fc5ba8b790b822d1c12e8578975b54b45d6874510412f265a38dda8f831afc99586b888b7076422d82e305d20bac006945108ce3c8a22dc1d90de2116c43187c1006a15040ec86f117ca156cb758fab25051f0622d886305d61ed60ec86f10fda2f942ad83532dd63eac3da800b1ffa10243e047b5886a1ed45e1492b897612dc35c45418d7612fc35f445b83b21bc422d91410a811f0620794ef2b0d1ed6b6286be8a831cf484795c90d21116e0ec86f128f6599c5ca800d08b61d4cb6b421786a62f220ecc45703b2181410b854110a220fc3d8c7851751174e21291868827216c380892a85771d5c5ad4255804a16cca0a41d988ae0aec3008217082618042a5853d26be216c3f587ef1f624b4c37d87012a86161412a82e30f62034c32e87b50f820762209c4570576180410b935f25a6161408a854b1f62550c12a9369082632cc20c82e9001a2d6438e871f0eae174c9828b0726a62bfa2e9cb0526a62bf2209c60126be152c7d892d30825105e5548a7b239a28b2209c5b7294e550a15dc4570fae0aec2e9439399a20e4c57b42bb8576104c3b984169f0f0dfc4f9c7f51062335c7574417857600d421d841313e6098438b8739082e0bac17489af00190aee22b84132c123e1c20982bb217247e41698289140947e622b91f909b200da8fcc4572c12216c3e4964d1db942e622b960929053e1ea4193ea9def2b645648afd14ea296c85c8a3e96b71fd497242bb8826115c42d8701125600545ad86030c0e00dc1678ef706a21fcc123864305761f2a77bc41308ae216c380892b16b6180c3038037002a27cc16786070c061c0442d87eb0c861f2c3e6932b04860ba4146c28d03b52eaeaa1845a96b7) (ReplayFast.packedGroup 6 0xa94195897900a600341a4815d0e2a1c744d8871f04960dac11c516d8daa1f644ff895521522aa4021c6d50fb227dc66489ff138a25542128e75129a34ac222913b0086025c3e9849f2bed42a68548a88a02b592c5c24f1f839a090a78ec01701cd0856712821517ad07260e486929d27315c013882105161a4a5d6c8951aa12e8e6a78ba327b927b65378385160927366d2881c822f045c30a8e99139a54945d689ed1e3a1bbcb46850d2a2d27b608b967b175a45b442986151bd23a644e695250efe02c4ab08e930b0e16f49ec85b91dba137438b904d04fa00343e382e10d8a1bdca98880315f62c3c52c8aa12bb629ca401c7d913f2312455b89ed2ba2298c3fc8803268e30c2749d68b1d312eb608b89cd0c2a3a4c78e85b117593c7674c8b450afe5a2c0b6929917813a4e08b86151d322734a9295611d2616c4ab18c290a8a05c4ac849cd8efe1854980943727191a1e57e8a7521a2296a08bc1170b6218146148b4525523a640b6843519164ca208bc77f022e1a1c78e85bd2d422eb4b3a94ef13993c765ec86871d3254943bf8b452d1610d44e6d2990d711a1e3bf86190c3627343438f1d086a56fc94c804d0a39045e3bf8bd9022e3a6441f95252ac23a4c8b6843526521ae464582b90dee1ecc0b683cb0e2e588c12d82049d273a64b458bad8efe20fc05885bb10cd045e3bf8bd90162186430d8b85139a2eb49248c5b022e3a4a62dc77f18b6119c21a932919160acc6be87b30e2d316e7848f13056a35f25d6c6190c36316c3bf89cd170a2f640589375086a40540048467175a160c0118f1ea6eb580c3e05015886a0fa480a94aca693503c3ee53318dba2bea94cc68b047949163c58e468a2f2134b5b4117802e00248a086b90d7655cc2c183e90406145c08b9499196a0d642af813701cd47264258d3e8d0f186430d8c5b0d0e102c749511baaaa2a62866cb0b1b3e2bca816cab728d22a4280ad2fd07d20fb4ab991889f4b4a6428a4f4188162dc274dc4dd0f8d1a1e302861b0c3202c4a6786950f825a4c0ea8b85177e0c960fd946e84732a6ca7c8686816302c434d82390c2a2f1ca09843308624cbc424884f17b21dfc74c941f07a20c946458bc100ba2adc5598a9114f63ebc52496df14c508e605882390efe2f647a086190c363a6c01b94ef27da3f04ae44f418efe3a643c49525086a4ca435c94c90572465274dcbd901621dfc30c861b139a316c28e9573009a446a749c6190c364e8a743caad155e1b746a94e5587da1ae23c4c78926e9386e4278fb69be31dd45d9423981620b943bf82e705c600342338f2905063a2486693d9109227f4b2c40c583fa50d2058c0b10c2a031417191c8816308e44248ab70162031417382e5047237c441b8f1d001937c60628c811d26337e20590868163031411c8c8101621f9c66f8837136627349794cdf8472212406283470696213c93587e719be32044288df12ac227f495487570b0e585c5488aad1f4a2abc3fc95331d0d37c606282e728c902c606282e50472212442780b10c3220dc21d8df113fa3d026f8c9af1e812e661e48846816308e442780c51902337c05887f11be20b6c5cc4df1aac214349544b99818a320466f8b990042589484340b18e0a02c410c4cdf84720314640884f0aaa0d343f887050432186430d883b106e26cc01b92f303f20b349ec4c8187863a6a058c6190c3620ec01b81f906560b9c05840c5818a2f6674d83cd175125464dc8c6e879b18643c29436831b063409f93d4836319849d481bb2029031606291c9079a031410c85550fe20d5411c8851109e21245928a63156e0cb45ec926b15622acc5488aad155229ec5249533084a135470d83f1088a25444a78c4918fa2f4c9e8913505e60bd49d4803b0362199c4354bd9a6922acc5588a7b155e491452443cd818a47241e64b498dbe4a2a1e6c23910922adc06282190472213c428801515662a445568a7b09aa2d245578c8121760f34531884721ae47743c38bd9266200da640ca7b155228b45588a4929061f4c6f84b498472213c5598ab10da22a4453d8aa910a22ab45168015018a1984390948319022d242f485e50eae1d7444f8847226a0ea48168a0f19be298a1e6c3cd02da588c0e787410d250f36a7e83cd1916395415787e70486073cb1193d929e94cc608381111c1a4de4176532b85c20b7ca7e843b136200328f0c03726564fc2816c21906a23954018943505be082a72ad4fd079a322c99840c58472213c42488510bb6186430d8837018a15545928ab715662ab45318a9109aa3cdc2c385150a324bcc1f5806f00f243ac72a800c859b095c16682be9cab3834a784b8380de146a592c55524ea01ec1a993810aaa0d4c592823d0fe1031611c86150bb6213c4248851170600545588ab3152228b45568aa9156e29ec36884d5084a3cf44bd897f199625544d18f19088a112c31d8a4907e2031485d902d14c52e0e5588ab3152228b45568aa927a62ada3dfd0eb0b0508e65c194a304723a241a587ed170a086211cc7bf1c9608e472a8843107e08643ab87870fd60f342a8816d0b0a15fc55b85bd0a1a2dac5588ab315222ab455786c70ff254cc26a8e878e423a1a72ac6190c3647843028b832a5a186c0c78e4b04720e8c00a883d079a395415a82af139a1c5c38e94211c1a15ec026814a9cab)) (q (ReplayFast.packedGroup 6 0x9f45ac89268473010c11c876f037e1ef42de93d91dba1c1c826803508ca3ca21e6c0430472045c05880710ede06fc24e83cd1d2a54944018437093e05c45f948038ede2d1423285bd27b24f0c76e84b12199127e0df876f1d2a127c01b43cd80861dbc0df83cd108d106e954857d0afe117c0838edd2afd0f36021876f022e02c40388239093a106c36a83cd006606fc6f4816d079615fc21c8b1b0b0e200a20dc0430ede045c0588071047212741e68033037e37a45378a9d13da2bdc20d8a55087205b4423449d8e6a22747fc86930e2e1f1c91282cf13590f361e680430472127436a87d913f231243838b450b0e4cf2383c0430472045c0588071006e1dbc0df8847093f549415795612d1616f42dc8edd1d3512761e680b1037e010c11c811714de2a7457b86e10fb227e46248dd12606161c38f92a92ac2127a230c73522a61a4a21cc5852c463b7c39d82d10f8d0f360df80431bd22ada11cc1bf0ede0f345d48846808706fc08b80b11f4a45b4947821900865aec16f84390472127423080332392161c9ec850d1c8e1d5ca6786d50fb200cc4ff89e51dde1fe45598e19155d12760df811704320b7c21c8ab688c306fc08b821905be10e4058803710ce4cca21cc5bb2d621c1a021c11722da02c4021926b162e1b549324043a2da02c40df928f022e08647d2843908c200dc16d814d104a08e42b189b300860fc4b498694808719b43ec89ff12aa27e462490a9093a2b545778a9f296e010c3a487f9088a18bc267880b100e0e1c6da449d8fb227fc4aa89f7122a27944fc8c49179a127426a9135088a1094211889f0eba0eac3cc968f133b1c7c5f4449d8fb227e462491090ff227fc4aa8925159e54ec021849d09a217fc4cb899d132a2d7443d925d0712049c1d58366979b2a647058a9493671f644ff895513ee33244e289f913662b545778a9f296e2be454487f9193a1984b3781e703d6261c4968c111a9247c24d9c7d91402269c4ff89c512aa27944fc8c4909f226cc3fc8bcd09aa44d49958ad10e421e64b1f875b113d4cae26a8425088a0fc465a85871b3238642f28a85113e1d740f686ae979b44243fc8acf15d610943908e19270e20241c485a893671f644ff89c512aa27944fc89b705de2a6454a89b3267e2a6c53c84250bca3544b1f8bcd193a228c13888df2711118605881bf22da4a3c08b821926562c1458586d5164227fc23087571c8d4cae2dd95c72552558465a528f85ba45b28e4d2a90afe10dc0b58bf29ddf2a6454f84d50f321c7c99f86910d2632bc20581a728f92f9e26a82751c3e19845f3903b0d520a5cb634cf1959e55f45754461938a2bcc56c8b0b084a55f426a8cf115f910e60df8117168a119423085b90872138c7775189960229bc54e8b0513da2a1c37387f924460ccc50581af0e3e1c843498af6a2db45b48c481bf022e02c443391c90f0a4cac94788432a4a05c421b8c32a51f045c0df916d23922ac436a87d913fe27144fc8c4926561d5c10c934715221fe471295d10e3e161c954857d0afe117c0838111004e00340e48aaf2afa4a3a9a3d16d23122ada995cfa516c2472210acc4918fa08528e4d16d231202c40df8e46a313045c0df82190b7615fc2be870708be041cb588027168e20840e4837f21d60b9458d822314c545b68b687852de945b605881bf2c72391c2dd87452be1405644f91349f4b02c408b81bf2c9608643c380311c8e1c1e2dd8707255255842069699211d33d633396d493671b5454c8a95153e109426a8d9f088a161c1f88cb4837f02c40df8ab4936343ac2088719091226ca0dfc6150bb608e40df8fa507e22aa4021926e8aeb077464e4239822e2ac20dfcfa507e2186430282390ede045c05880710aea472430a843b0c36176c80a89b115622adc36a87d919ea1c7c0df800d1552010c1738a7a93633bf44d8871f15621b543ec89f919ea26dc9ee8afc9f4b186430282390ede045c05880710aea472430a861b196a5a047d245758b7a4f642dc85751dba1374866c71904fa1f1a7d2cab10daa1f6421d89af156e33d438f849f837e127c00649b385561f1a24fcfa50a3908e60588ab50c0a176c11c8587155a367c55942398c0a1854058849f196a08e480a86190c3602c430a860510ce00dc08b87871d1227f4420932b056a43ac9198718893f181411c81170bb6405455886d50fb227e462489b3093e161c8668aad1b3e56824d9c0b10472185430281170c32186c4338ab10bb60fc48b68e89006d127e05886150c0a127c2af8514893f045c30a86190c3608e480a8ab12cb2117caec86d50fb210ec4d7851d156e01bc03c8cf5004e1c7cab642398b7608e4a448819103a2d1c09d81450b0643ac8c442398b7618140588615022e176c80a8239196a0fc424f8b1715622aa43ec89ff12aa010c16d90a8893f4a64ae34239a02a20dc41d85bb0c0a186430a85db022e02c411c845f093e157ca569047136642c494c81451d25127e05881170bb6185430c861b0c0a20ec41b90150472117c2338ab1093e0fc4875873d29e20034173916c893f46240378079168e55d211cc5bb25e6157c2dd957323120fc4558843b22da2aa4172830d0daa1f644fb8cc913fe27144aa89f9124a26dc05b85bb2ae646241f8858301e6109473a8d2b088a44ec04387d10fa613c424f86ad03ba) (ReplayFast.packedGroup 6 0x55f271ac1d701262e545584c1183ae024ca338846972b519c74c4b8583ae2d0c0218b950efe08645c2873d1f1e423c3488b1b035e0fc43ee89f9180e31f45538d6f0b0e42c41bf96a8970b075c6f48b950efe2c5c5a18fa50eae29ec3ec89f9180e13944fb8cc913fe27144f28a03155a316c5488ab315622abc5c2893909964b640f68b9f0cc23e0c59c9683008d2e565a1809303ae3e945ca82192dda075c6f48b170fb227fc4aa8aad156630445584b959686024c5ca873d2dda4a64b434b9583ae2e545a19525075229ec0eb8de915662abc36d87d913ee245471a941f163538d618981dd27fd2e560eb88469687075c0218b952dea1e142328b430b0a0e940868b87004d2e5604981d71c6a1e142bccba9006e223c174800d0af22e5271ac1d7012638d4423883f006e11945a1858510264dda78ac33327c52e6644b889310e22e6404a85289ddf040c1b44edf974e519a5c2c429170938d61e3884699f307b496c4c53835e426a5dfd2a703fa2e94a2f8bbe974b07f4a374b99913e21ac04a89aa970b17944854887930e33e23c5c40119cd18661fe8b5e8c2b0ae458485178dc22be215cc6e72661087655f840115d5024e0eb80430126076420a93a10f160ad45d98e41107e08744d993970e3a1bc43f1958d090e1d5429e857f00424cea10ec1d70062010c04981d90f1610549d082b90c2a00d44434093956a145c3c3821d03ae2aa474a96e9107e18645588e3513f231240eb964b01261e1c28b821d15523a547d2883f0c320864157803515222adc837871f2a2625a676f87c68c3326cc3d993968a2f075c3c38e470127075c5d28ab303ae592c5d2851704322e1458b8c531f4a024c30c89688127075c3c38e95056a0ea410c8b85173200c401a94f1278e1c7c08f82df15622ab458d87db13f227dc48a89ff13ca26dc1498a7b155e298c18a95471c725b34b288403112a024c97f4c53843a2aa230cc787108e20fc15a8619272d25a60188f330019145e0eb8ba50f0e010c9d089b305720ad436187170d8a106439e8ab30fb227fc4aa8aa7155a0f367048aae843b010c2908c53079a592c10e43cd98a6010c4b481d72c96086428b8aa7079a2ac455b8aad0af627e460390a523cd145e629964b12d23e945588ab70a2e13943ec89f9155a16745578a910ff2443271acd4f155d0f364b481d70799358e5e281cf004d316e2f4917e98a725a429081d7248a00c401a8c5b136525a60eb89692c9608645c281d7174a2acc021852112d23e94b25821d03ae2e9458b87d913fe25545588aad18235bf45574ba58efa2e925c2c031006a1e1c39e8ee12b3e50f4aee8f14969f1e1c5cc49698a4200c401a81d727424c043c582b9110e185600486150d8518669e3881312d118561f6934283af2e1430a8aa9169e010c2ed964b0f0e075c0ec861920fe3e9454887f90d3613945568ab30b3a304420c890b12f644347d79059155d30467e08bd9a6da2aba5a7c1d70086076430c8d7d10922ada58ec6f9248d186602181d90f0e186430a82b9056a4ca49ac871c910f10d49944203910e242a0ebc0430c2a592c14985db03ae08741018fa5156215ec5488ab70ff22ab42ce8aa913f227dc5008c751822301c66489a71c5e10a47778d628af71b543ec42039c6a592c30a804303ae08743c3861b0c32080c3628b170e7a571c84794f12b3e50f458e81af16f2003485882e706fe2c6c61842039f4a592c30a804303ae08742ed8aa9204e2ac20ebc1d7156a15ec20c92490f0e18542ed8fa518221f643ee86c52bf61aec1018a7a8af7186c30c861518b633f20ebc0430c2a186c30c85db03ae219c6be82b917824ca436284191fee304455341d7956a1e1c0eb87d90d8a491c15b86bb20061c740ff8b4e83af3e9455989f7199218542ed81d705724ca420c8bd883af18546be8aa918a628044d389f7199227e463e87872c960a4c30d86190bb6412c48584192652434caca82b3278e1c5c38e811f00421cf440a84670af6075cadf923f009a0b84556814b02f218ec5488a7b1492298c04b8ff51e7d3e960218aa69ddf412c31b815101723792705c6d50dc22bda608c9f719922f664858aa8979b568c5624b458daa498a4f6caed157e57fc56749b3806200d496f47bb8f760aac38b480382163e9a3ded3e90fb51c1e16796008a2f1b24557449fa7ba2ac224ec7210cc24a5c4034475806611949a143cd8f0e391a0dfcb0514de456c54e4163809a003208bcb0b14e20e1454f411193da2a72058c47b08ea18d2038ce571041010e0588ab5037e010c038876f2cd901c60df80430b624aa4614811700e2058c16e8219022216c40df857d08be4aa45a28c29093a1e1c1e6449d8b622d1401b43cdabba3834085941c82c701c40df80430b624aa4614811702c608641e68111a34a04443a081c900190f3602185b1168a576402181bf0b6215f40b18c29022e086428b8b4508be4aa455b83cd0daa1f644fc8c492d4657721e6d6af2311058e0df80430b622d14614964b2ab901c602185b1037e4aa461480710222003416f81bf008616c45a2857d08be137c614807102c6195c2a98239a552558486f4071837e010c2d88bd90f79010e0df81170162010c3b78071079a127411c8735113a44cc4488ee128725774b11449d8066106c2de93d90b723b7482684dd0f8e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x14fa5c1c5551705323657493b719193e9e39192d69f4b20743a28e68929f253c66492068847068c7e7441f883e108c59d4f959d762b9c579858915913e3e41d94629e670ccc370924c9daf215c74ac81b10320e647344e5ba2f6502a723c6f90fd92cd67f48b349c6705cc3114df3943a20c2311c623008618a204fc043013d37066f48dc10a0937a627384e51599370675d858915cd345e93b8ada816b002405a4ce1867e4c5a640c819091a197a631c07d06a615549eb80f0985b215c40d881917e717246ea4b9586aa46a2482c53d014a00da0cac195052e09c40f88905058d2d36378854127fd281639e963d140a12fc358878d25a656d2502c7150e2e0fb496995090de61a5ca0f89ac940706b47248717090e1c724f5cf2119ae408a4d5c60b10a230d4997935e932b29e49818a5e8c9f06ac2a086bb0f061c3445280368c3713b48d14605906e20e40bb45d580861c740d68f29276200d4018940088c314ec29f861d0c3e014400680370f0e39221d2c7850efe10da120ce0d0d2e074c0e593b5090a009a054d31d2879024e0a981510629011e565840115fd010e02180931b822ad404986050152318c0548047012618146168ab283af1cec50287c4808f02a402340fb83a61a4a023c043012618146f696f501f609040238e8903ad090604986051dae0e94a0b40fb812618142308843006e024c2da91752d4e5342054c09310a62acc054846501f6024c1208497008618b4412856319c22aa45488aa70c362ac459089f913ee312466487b3132a175230dc0fb1de61c7c37387d90c3627e46248e248483024c30294e281f711943c280930c0a2eecb2185852cb6420a054c09310a62acc054864f012618144268c8104822adc5548a911562010c5538b2113ee33244fc8c4901261fe431688250ac60b6ca998a63257a03ea327c0930c0a2d3c1208d170c9d03ee62491090ff2139407d87b284833a641e48b948153024c4298de9156629ec02180930c0a2134b7a8219008e193c9e08467010e2adc5488ab10d9e02a401b87871d2a0ea464582af2a8e29241208b4d165909061968b1b281e090405081c5001902a60498605014a05ac05494dd0afe00344fc85871892374416f8a628c9f024c3028c7b17e6193c9548436808f2adc0238a7a81f7265447a88c7124a261c333866910d642b488190e101f65a42023caa915222a9c55884e50ff21b3c59089f913ee280c6248987122a332488487b30bb2199c334886b012a462c02389ab13d537a604988531566024cb7a8ce10c0a3a64a9295810086103c3bf8f7513f231246f4871f0e425a245574de99522024c3028e992a4a507c7124ce18126213455b4c118de62fa24f5c6a529220c6a4a1c1cf1789075e0eb8036913b503ca6f47898586227a30dc0930c0a0b6c3c445ffa55639843cc45d5abfe1754ae245d98e4e46122eac15f0bfd15e6670831288c3024c3029175057a210a1d2d53d1dad075e30d8e5a822b1df49d940938086075c049811503b210542308e990efe54941d285d9172a3a449a285790baa507c2bf853d035e161c2a78ab7152229ec53190d71b590e9608a81d7008607643bf883f1d3237c42308415012622747489345128615fc29e83a50fc61aea4a1c043022a024c0eb81d908c237c444e8578874b0e94ac6958a913b2e542328ef313d64faa2bcc043022a075c0ec877f082a3a64a9280930af210d499486b90df24a0a2ecc04303b21bc47ca85410af22f0c17396c48af3010c20a878903b1158637c8d6488eb0fb421a4461808604540ec81d71c65045655a846103ae15842bc8115278a11d208ac5790ac2075c08a8785113a391a1bcc6ef0d7104562bc856108c2010c3c2846518ba4774aa98bbb021a04541bc800d1dba2d622bcc56108c2075c2bc82e3278a250a2bcc56108c2075c9b393c529fa3a522b0c56103ae024c23080370af259f46f98bb48ac3075c0498461006e15e4b3e80431d321dfc5ca83a92a4a05c40b3816d1c8e14f42c2857f0ac2117c2ec8147283e3044ae981dd237515e60eb809308c200dc2bc8f331bd237cea928171222137a60eb80930af23ccc10c80432c7a075c0218461012600dc6f48c33263e14ea6f4cf3303ae37a458b84611d2a1d5c20c8ab12bca37ca799c1d7012611842bc8de9006e010c74c877f2cf62e54a928171272a2fcc2df88130832103ca0f968916361f744ff8b8592aa2a9c1e6caad079a2aca230c46115692d0e6038c7d2a4e140a230cb4303ae2e14230878508eb20fc23a88669c6b2a9c8378a9088eb11943c284750b0a042c7964dd78206065c1b4446183ae024c6eb84608f6744248fb925c88c31ecc0218b851686075c5548aa708c208645588bb507522adc5568a910ff229ec87f954714c629245f490590e6a27e4591446196862e143d9809303ae1dfc41f88670dde11823d9c1d701261ecc6ebcb8528ce2ed64238dd710851ece0218b8516861ecc5da4cf98eba33e25dacaa915622a9c2728ab7155e2a443fc8bb48f672e145a1809303ae3a643bf883f2a4a219c3d9843519f9304658d87dd13ee24541898a7a8f671dfc37b87b3086a1c5c99481a9835208125c2cb850f0a075c4a1c465128620fa5c2caa903ae2d0c0218093170a2e5410c963d03ae37a40498b85172a2c5c3ec89ff138a304471a8aaf0eae) (ReplayFast.packedGroup 6 0x1b943fa832d0eee2ab48c58c030dea201c38f8cfd0eda49cca0f518b904a44443fa8a0918922fec64b882522221fd45548a7b0a8e30da12cd019157108de8c58e1b0eee08dc12c8aaca3472c4c2f08ae69e7338bc31a8e3b101611e413d8f39071d08de11b8aa923171bd4689513788022aba69dc2db1e4108de37a8379180608dc67e8419155e2a9c48584010ab34c644bd42378eee2ab489b85471c3608dc12ccaa90bce2ae211bcd3b1c362adc55c86f51806386c89b87ed25c2151c16d8015046e0bbc3fa918b0c6e18d42ac8a1b1892202c403812b08f229ec12c835f27c9462e3fa899f17f6156616e8f20846f0bbc3bb91371c3634ec97085470ab20b6c11b5189a3e62aaa11bcab9155a2aac5548f4d09da2adc5168a7b046e35da2acd1370dea1ddc8c4876d05c250742a3800b0d721aec1f4842f0ab2462c31182dd2a71462e01882db0409462689b85470dea1db472ace55125649e2601c2db180546165558aad22ff163455b5175959e2b642c68acc98071bd46018d1399fa320e218941e9807320c1a88d3b156e1ddc5568c830dea300c68985552cb9454e6118a8c9a2729ec16e877719062ab437a8d7106a2555c00a8259945a2ae45548a910bce02446748a1d1232332c9b78f3d03ba106412c86bc9907161c3bb915319062adc55680431ae5320e2c38c8322ea1bd428a82df1a26507a8bac7770b0e320c8a98ab7155a2ae42a385550fea28b453d8a4915520cd404885e705ba3c84548916d943a24647e94d1387d2344a8a9c855258d3456718903e9907161c3bb86e50086213c6608f948dcb1bd43728d15283d1b9616e86e4846f332c50e82368dcb1b94b358aa68dcb1ddc37a86e506a634ec55c8aa9155a495488885e7192e287466592d08dcb1ddc1bc86f50ab6470c6418aa925022a9c88886e51e222ae489ac5e7192e42365ef890a9d1b17c448547778dea216ca5e8d650eee002c68983ed0eda1aec10282b70e39350684680431bd11b9651f8a5b151a2b2456c8afd1a22004469c86e51a8211223bbc6f510b6359461392b7086a50ac01a87769bd33a346f48abaa223586c5484ec9a382141c688c40115f91dde3bb944086f30de40e5903c86f30b6c49391110dea0de47648d109d1b37a4746511187d254ba87fcab721bf164c55350a5ac360c4a684ccd11a1134466888378a00321a450e891926de2a427a4c60d0a9614f2462c8c501993b266b887a517d1320e3f5885b155930f63808c02939b0d84657803324391a668cc8a90887317144e64237941e26243fa8f1b0b1a13b42b6856b0fea38ec4058473024a4f92038c4390bb62f1c04382372046161c7298055190630f40384237846e283a21cc7f50a8e1a6402a85190b0e27aa024c5470092146428d848f082200241f48f49015e05cc29d40498a8e10e42ed9413178e0124a32807f07d2008c2084439809a2adc21c890d141e24444d38909122a2fec63e8ab9222a151c3f8832d14c61fd453d8c3714f60ed43fa8aaf119e29ec5569191214a2e0e921880a887301342a387f1065a310c02a8b83222a218c00a8ab914c62adc5168a7b155e2ab43fa921905ee0bd476481af04ee429480089a31342267c6248bfb1c7620b439586770eae225c47f8439200e2aaa21cc2e918ba10e4175916f001940060268ab7200218dc449817b21be0ed492150df8a8e1fc40268ab70fea0cb44188a1d12320c541898087011207745e3853f20f221ac12184bd11fe0b3c27980372153185c55550a58b0e163492b87bf8f7e2aaa5c1cab90d3349547908a1d121a2adc038ca6305ea0e14548404d8a8e42a4424885700e213846018b830d3242942e685bb0a8e437c335862702e614fc21884110a360134a3250df8a8e504c5e3843100a21044a3250cd8bc23662852c69900e213842a387f10696300c92b8e53204e0fa483fc4110046013403f50278a7e14ec0b990268d3301c48548699081a102c83f8e53211e073c0e39578a0ff39b44098ee49ff3071c8474b838a8e01c43f8834b09c22e0c34c83611ff2394c81cd04d24393fe673681cf211d1a6603890a924ae39b44098698970701c4270854718061fc41a580a0846f246464140a18a8e4292038d0a910ae21242a386ff0fca1be47fc947500e2029c8098daf06c212f450694ad1cfa189c4c683d1046e0caa038c0a11cda495c729807900de009c2488407001a0ba403840a19092215c2a38b830a7e14ec05080a500422d1c81c823d295940e60108b470c4e12e4b5c90389707009496991651706495c4099559004a459492b881325a640e6b7194ed00193fe637c90a910ae21247fc85472072495ca56881320fe2f1c29f8f1725a61c5283fd03924ae39b437c85471fee42a43f281cd05b6005416f8a0d10923fe4690803104164eac11f50398df21bfc1b0907f05b61be41b086ff20fe02ac81c941322ca008c2e6807f1ca540e62a386ff21d640e437c836120fe02b485487e510ae21247fc8f170c4e00d486685190b9a204c5988410a19b02ac00a807f0046008420882d50016076c193823ea073411c2dd903886c3151c1b050a98a8e310c3f7952d0dfe1be41a8834b214b3fdc83f836186c22f1a83fc547204e41360198173195e504a813d21d015e146400490038b9a10427fcc70110aa310a7fbc51b28ca01240048bc72a06)) (q (ReplayFast.packedGroup 6 0x508655c941d882a2aaca0cc5e11559505e2f08dbea82b15449e2851921ba55daa00c5ed2029370666589711bd227b46e095cea7e32b2c55f8abd179a4c6a957d2af2721473e27391c10a06229c0318059239d4fae3b283b1105d4f965588e991571403e333900ea3c350d401891e0a7af05940a542bf806e07fca018783057d4f4e21893d18a7618247afc53f1ebe14ea9e2d3bd2861318670686930d22074c63053c380fa171c28c53c1806e0814af453b38cd61f029d5c77f194a4ca28eac0350f0247529d0caff15d6178456f539595b62dbc56c538d940e20228a0cbcd0c6939360ba8e4c9dd300dc8a08ee8867329045478adb15960ce4048809c999b13b466645178fb20ae428b5389820e160a39cc73909b61f0a33fc1330cfd4e1e0fe86f717d54e065658a5d148229dc19d8d9ca6f301940dd832f1b3a300483253778aae46fa9bacac70b262b929b3d14d0a853bce883962b1671317662e84650c2615f409e87811de60a0cb3a8b4725114d663fe87ff15b6010c56653479462293455d845115a14d1660c8f1aa68755cca508582a67f2ac436b8a48a4874cec92150c3a18626fa0d1c1a30409400603d8fc78aa63f1a7c5c4e726952f7e8f68bdf23e533362f88ccd23d93dee0da800124320bcc0978f7a9dcf1ff43ff8e9f957236560218aaa994b3fa438e4bb9956e2a9c87f84e722524e425d5c6e10fb1085692296ff104a1bfc0fe92a7174a150420c875705c60b9c1729087042a51441f483ed0f4a2aa4a678bab155648bc2f88ee697572eac409954310c52eae2be88a50c8a3e2a12ad3d92cb1085684382e50dfe1a4c34881cf07d64ed203fc6ff1d620d44531832d248a29ec9dd93fb26d201fc55c8ab70fea2ee455482551522444410a8c3684ab4da455b8a6327f62ae451682eb05d209540068aab17560fa455386910d2a1c7c0d79391194a36725dcceb106a21bfc9fd8ab926d22adc3fa924500fe4eec516832d14f602445dc82eb05d240040068fcd1d3e0fa411786949773298c54889e1042a245a03fceb106a2298c37f93fb15724da455b87f514f64eec516832d00fe2ee47e68aa9012240044f08d9510d1400655c82551f462aaa5dcd35f0a7e18346904bab8816519212ac2e905d6003412a85b121b901fe53d87f51002209417791a90df22ee41aa87eb0d7e1ae4516886303ba1d5c99f8317200224641758a1d001a20b42ed853b155248bc555825517564584010807ea67f021c29f809115514cee41682a710613a5637a86f9040d388e26a858d1d09319663280369b473a5462b85cb07362072609ca8f245e29fa488c73d10321a442478ce2921f215c8ab837f265e2444609890f1726019427c88570802388c6d185870a0e1b1436e8cc1298a4cc62a59368a65f4c2c53d4da38802388c2c3850710321f4c6d1532babca23fa98fd4fd10821304421531d823a063c0a553198922145298bc5150a32124458a530184ba39b27f6c4d51fd937366e68ad2a5ff16244b7cd9912de3972975c39717c14b8634690f2a5bf1c8474e4c318f9e30c4341929d05ee04bc13d92eaa5b302c428152d7811621b2968c01109ad129e6538763094e1aba898c73d22614b1e4268fa4866f27dc48a81e7066e27fc4e283130623332418852b785120b527d2cfa51d293d962b88473100d379e27685f11eca379c29552978e865a92740c36b1d0209b41284c0f8b12139c6074b9f97ba1b3c2768d2b084a37d42f98b9e9f4b2ddc7d24ed78dfe1cf476b963c9c8b39143574fa3a3e617c47d14e0189da1fec2f88e00a52b268c4b88cb09e1b079c19780911e1a505265ec6fb19794a3e42c92818b8a33026abc7471aad49e6010825d278d49ce93987ee846f0d4411b52738fe21c044314fa98a36123c7294b9f812a2e7c35786ad0eba3ea2932c55321b9498e751893d047d462e565859d16253426b73918b28811de66848cd10ef259e27afc53902e61f024a4c58909ce369c2b0878f1a021a6c290926315fe28dc52984d50ff617840088d99134626847188985207e112c2b583fd07e612842158f5f1291498e2c484e71b4e100493185031482301c2f08db2a4c716242738d0b080213542818973180e25544d0903f219a2972372c237068e1b92850c54706a6318c03d80ed214203c27f9cff31f8149768a392a6a49b195432e81430315377e6ef87d8a48b0d2c75849d3a2f605244e95229a2f6052434b89d3891e0fac91480268e5f102c28e917b0d2d128e6248c070fee139c8e388070a0609ec097847d003e274c60384e70a0611f4200872e80071fdc001803d2832093c2518454a3ef179c2ee8a8f00862a028f3c2e105be0b74006840b048243728eec54724ae14641b089cd243a185c29d494f929e3c628e4c7f50eb21b448dd85e70fa638028e1d299230546ee94a8b6896a32d44b614f3d8aa24582601c777155a300c2ed8df11e79462e26e802505a53cf68c58ab89807462c55c8f3d0086213c601967b1599300e37a837918063cf48dd8775109e3a7438f87c519a635f43358cd12a9546ee4278043141e25c45548c43155e2aac72e8aa69e7b3cf411b835314593cf68c58237068e300c37a8ab914f6010c427877501223cf455591e90c6a25ec2628c490f861c7c74e4f3d9346332c9408f3ca34b00842eb518b85ba08dc1a88347104a) (ReplayFast.packedGroup 6 0x1554a7188551b4e1fbc2e985db178e14ec06885190a3617348b2551b90aa172437a94e30e0234fc9d48aa90e9a0282813c53b0a7e409c0b9921d0a354ea63e984ed149e28cc54089c915c135b6ab48aca938f29346958a548ba7538c55785c90dea2ac42e487010ba6309440089c714c6292453d81e7065e429454888851a4a35b24e3ca630b921b143808441923627144408917136e19845248a7b03ce4ea40dd832f0452110487e45d3a9c62abc55485c90dea2ac453d85c90e0234fca8d8d25138e109433093a9149e291c27687ff0ba5271e7e289c712d634aaa8dc5c90dea538c42a8aa7155e2ac45549517adca2dfa69fc5c90dea215469f81d8aa271984a415511a63e540ea7691418ede53c2692c855228234929a3d34714cd172639b85c8a9eb28b45318451154d483e907943923d553c64208175107d53b601b86230efa2eca78eca2d08a22922721c17510812d5678e855a8f9b2b4c2f88ae08443088456f464da6562ac22e4c8551032206c0a487eb0b92009c14387cd0c9a390a2e4c855029200942e485cd09162d5412c8d710741538e37d885512214dae9e6802302864daa43fcf7510fe32daa6ed33b12f153463348986a99f100451750f3869e43ca727d3331d12393c01b4f7994ce3de42f3804314ed37f604883351bfa35da247c48f1c5536262ee8d88a0e30d440e88c1104920a2483852e1a5c23832838c1d120e15316005951aa983496c2b554b7a99a24ac91652eb83a2304462b881521e5359637f8d649faf20647eb881a873b52dc1ce839f18ae4baaa5bc84d29454bae734921e97a34bac39e924b17c22f440a48240a947206c40e87531cd152863a980faa873183ca1c4ff39ffa3fcc9bd842f29dd52261a98557188151f626086229fc31bfc00a8fe09c571cf45f088190292009c14592291c55519638d94cd135a2dd412c90b0a8c71bc4b1e908f0e7a0b745ba86911042542412c912ea8a71be4270448f8e8620645d7848f226150e630880369a2b34544d14b6b8de22daaa1bc4bd02e600daa10c34928a54e562a88bdaa3bf1a4434994cd135a44a691684bb0e2d3f3e1748f8b9e823ff26e5c5410d7e3f3ca7791de9ae74e944524cd790ae5b2a4fdd4cd0d2d19fe69989f918fa301c032833f0cfe067a44ec85710311dc6894880687f31b1c3ad96330f310e56330866503e105b643683f916b9037639b8ab701ba1dbc55c40dd8ede1db439b8edd0e6a1c343b98771006e0e544fd816702ea05b43d487a50f461d5c38f83a90fea2ac41e782e904160b742c2828d01ba1fb44178cd9143a161c63a814b0f4e3e547a38aaf00f2227206ec0dd0fd6090c1ab85570aaa03842e8814a84870d5400a824281bb1fd41ac835b19b2090c2c380dd029532366e5831293f727ec1e08a9093f72adc55c83c11e221d5c38f83a913f62d6e4178cd71c4927ee1e08f1102ce05d40b687570e3e0ea466c8587029653443d3807d1d750e560b381750f4a1e8c3ab871f07520dfc8bd94d10f4e4edc1ca83c1074652f45ad880916262c3c57e8b0513f620ba5adca0f141231d45fd882f15fe2c446a78b06872b0dfc1d483951ae64edc1d48c8d1f2a2d6a6b9d3b716262b9c5798afd160a178441a86611436261c27684e715b2310c5644395a76e0dfc1d483cf072a35cc4048a0f141231d45fd882f15fe2c4458386c92a2135ce9db8b1315ce2c3c5798afd160a178458d86c917f92d6e5ad8aff160e2ba456586611f1532361d483d11e9a2ab455b8d7316b620449ca8aff160e283c3308c8ca52b1c5c25d871a9df31e0477c44878e2e1c7424384689dff12dc38e452f8a5614bc2ee8efea2832dd442a85cd249d44de019803507a53f8e7f19206a033198427387fb11fd2fce8a08abe92ef492c5f9915684b30b745318aad082a17444bb885515562acc20a85870ba225dc553825910922ae480c9294937734bc5164259954e26ec20a85d112ee212442a858706aa153c75891a904b2105489b8ab8a7fb268c6cc513795561fec45f869ea1672c044b78af6917f28744b888bf1cba2be2830caa9155a2acc6c48ab09b8f1d6491749bb954e105455584150b0e25dc2e8885510922ab47a689bb1342363e6cc8ab293772aa44c28c07082a161c4bb85d1109237a47a6881305ba35bc1f88ab90ff615ac227955905d22df489b4977954e10542c385d105ba50844dd89772166363c5c4caa914c629ec5c48a2c9b1f2a9c20a85870ba20b74a1089bb12ee1c041aa8e4715522ac45bf8911155d25de553906121662ab45318aab14f628b465889771226363c98549bb9376371c1a58a7a9b8f2ab420a8aa72842371c5578aab25fe2aca4ddcaa7284210542e8858727fa26ec8308de920c250dca319439080252144b68c0719922684a328d2b15c2457c58054659b322b52a1ccad115f2362457b543795da2b3c5bf943715d526ee9fe8aa7284210542e882dd0b0e2ab4a1c89bb14c5518e37f891093770c344dd932f89ce2aaa4ddcd2f12ee244c997837f10361c7ca1e8b0113762f8457c543d9a5e301c6d95439946a28ec5198d99134625c472e8a37286f1bfc7f253fd882a391c1aa8aa728420b742c38aab1566298c5569295945a4a546cc4f43992a2ea464a884327fa3d0a6e7cabd157e2aec6f4915f1b9e34aaa10c5db284220fca18c7b11085))) (q (q (ReplayFast.packedGroup 6 0x124c38a96150929405e330832f0d9a405a863c6cd03ce23b448b89c1143608948c8960f094e2d9a7f7d01d07322ddc7f750a1810e47ca1cfc39f1e1500ae014802b0ecd41d62aa85bb208e01e48874bbb8efe35f4b5e8ded036253c41e293c10c4612e45dd50578de23eac7f9cbe52dd61bc42aa8cdb1d6f3fcc75b8dca9b870d4c2a79275214219446e1503f8a9e451c5974ff982ea2f027efc54f2776076476f8c5d163a00da7ebc04d1fad3f6e03d8fda9fb3151c61e4fd790c6310a7e2d0e90d1113fe37c834b09fd23ae4758a7a9e2f2a0c8fb8a7e972b15545ca4edf8a9e02949004d1f8df20d2c172801509ff13fc68f828503b508ce35d82330f95122e16f848a9d670d2c8d44e2388621ae270ec14505160c241d04de386aa391a3a9d3f71cda1d4c92849a593c6279448c8eb31349368e42b8da2934b25cc4d285050c7a01548d74db78df638fa6d4c60b107d35b6424967a8c330b0c30c903e9a7f1bfca3c4d259a5e140ca678a368317062c68ec167279930961918bb1945a298c19d8a4895bf289c5208a05840e28aa0c5d3cd26d6062a4a2c661128927263f591a10fdd187630e9384938f283c55b89bb940e57424dac5050a0601941f894cf2d3a28da4becdb7238d255e4b88f95103f26ec55344098fee388a191caa7145a298c40f8aaa815f0bac050873d05fa1bc405781d90812123c42487e310ae125439e92d322620c8c38a44958a7614fc0b98f1726fe189a204c0af05fa028416e8bd110921f8c50282db048314ec29f82e1248102be17e86f10e7a02842a38f61109202bc92b8ff7141a0b7412040af8de2102c1b08051001a0b940d680af0e361c5c01895f485fb1cf41759331211e102424a85470fe20bf40d3816316e2411c8ef44958e7a1a44847963d2a120b7489744098e7a1a44847840b08120facb1e82dd28c90bae02686ff2662138424a82eb002a172439e908f0d2210241f594648b930b6c85d42eb8dfe0bac2e448eba1ae298a442c6ff09c2005485d4855835e423a175c6ff05d63fe400645d394722b845768fdf14dd125602685d305d61254a3d800c892b174c16e804d0dfe4cc412c800b28c61cf42048d1d2ae212522e9c6ff0b930134b1e448b85b60b84a28900c85af2adc7889357154d0b4e15a90d308ea3c220d8cd7d0efe37b40ba8623263e3cac25e8d5c82af25f4050c0a102ae21540d882d3190a151c55342d390aa02840d8908b02ae172437a8aa70a8e3f120d8c157036234fc2e486f50e021b14a71885505ae494c9278d25157e2b0455e8ac31576177433084251c3a1d5c39b8fd7004a2ebc24587c920ea0b4a16bca9102ae2a9c69f8aab0b921bd455894e303621ffc554885501420b5c08a85d3228253b45d385db1a561d364b58aaf0cc2258a2e9d0c728ce483a16bc5c90e02221442a928120d102863a682d7155234fc555874d0b921c0400b80a105ae46ac2e985db10aa17c42ee8ab9155a2ecc2e287a310311d360ab8aa685af549c050c2d70b921bd442a80a102ae1d3456142d7814221543a682d6910b21543a642d781420b740ab81b11a7e172438094e315822af45258a7d145e2a4c16b8661066a1ffc4e48c8d157630946b640a182ae06c469f85c90dea1c0436288850142349455e8a4b158629f45178a652c0a0b5c330833b002208a447588ed12ae31f44c38c250ff64e02050c1571a7e172437a94e3138e2b0c05085d30f9a26d458349c7910a055c0d88d3f0b921c043628661138e2af45258a2f14ca2a4cb0282d7067600443ff8bb0938f172437a94e3014222143308701290522160ab85c90dea1c04a718a6d14a62bdc5608a85146e02847868ad08883415c51240d581aa0caa0abc85502ae30944e38441263e26d4a4595028883055c2e48855022a110476f91d88883055c42a81150882309427c81b10b921bd438094e30bb650e42ad8c85110a4d1a4e3c15709f2494c4e3444182ae30942e4844124a60b7417185d30bb647645d383c729d911060ab84f910aa11044da96cb0e6e34fc42a8a4f9036395c7eb49c79a7e215466087370ede3f6438a49b5a396174a220c157184a215410b82db2a21055e69f8aab02ae0b6c55c89b510aa055c220840105ba172437a87010d8a292453d8ab11522378c51649b582ae110416e8d3f0b921bd442a8da715622ae455486611ea617c4a734441a9c62aba0abd4e3155e17243808a49036213e442a844102ae422ca7a4157888206c469f85c90dea1c04a718855136a055c55c49b595be2b345278ae114d2100422881bb146643f4b6589b51e9a4a420abc5c90dea110418681b11a7e1c04a718855265e494c9278f4d0b0e2abc200850312da25cc6648b93138e36a45bf8157016e4b326d4cad31b52299a0abc7fb0802140c4b6893f049e33245fd91b123e643840ab94dca65f172437a84410e02538c42a8aa90be22214b6596352a2e2ac2442d5bb2a2e2aba220c5c90dea2ac42e487010d8a538c4008aaf149229ec531840103ce0cbc22090a5110906c669f932f03622a9aa98cae109ce2b0aa8dcadf09ce2b02540ca4f09ce292a0d8c1b11502151c42a85c90dea3e5c6428fc59fee1fbc18f8360950334fc291cfc5155106c669f85c90e02005c37a86c529c6546c2aa9527155246ac27685d315be293c5348a8115c2148c19781b0aa4f) (ReplayFast.packedGroup 6 0x2ad421b81bf0c4a080c5898af3297e2c14b6c833995b25bc493d96f284071d043cb82551c1a4f642bf810b001a0b9407980430e3e080c54e8b0714de2a1c1d7946884071d043cb82551c1a4f642bf810b001a0b9407980430e7a04dc12f871f03ea061453b911128d107d65528a9923922a520dfc547292e47741729582830b1d640c28a1b143e31244f29293223506164168b410bb615fc89c810b223a3c5a09bc73d00861e5c12f87411c1a1cd438f9543162a04dc1018339288a23745598d811ae600dc149818514e62c3c5888aa116062b5c51e93030eb210943688a0f1412332c4e18bfb24fa132c3578b691d163bcc0ce92d6830b1d04aa183390e7a3604706879704aa0614006810b00e630a48b086470746200a0c2c7412a860ce446e8d73006e360439a873d1c1a1e5c58a813704065114559809f00861c7c0d3801505ca06141ad81f4830b5414172825f2a023d5c37387d9037e282c4fc948f18921d640c28995066e291a6b9d5431ae536063a087970672285e12a941e86731cd419c8ab28af729c49818a0f18ea15ea19ccb1506722ad23d7d1450586285a19cc203008604dc39e879704be383408f87af153a2b0c5828b0715a63dd44fc89f718922fec8ec83388f5f010c12f87af1aef010c55c47af96ca1ebc55b4b65a44e283a3d7c7590d9e047c38f88090f5e2a4c3ec85d913fe27dc6dd89e517f61e643cd930d105d1ebe38f88070eb21b3c88487af08ee1e6491389e28f5f1d64367811f0e3e2d7459089ff13ee27945fd8799228a1a364168639105d0ce68a285d922122d7c7e18e7084071d04aa18e0d0f5e1804101857f08ce444a12fd3631e222a8a101c1370e82550c46e82e50c0215fc005917d0cf615347d84185840e297c521953514dd04de39e873500862c543a095430c5a1e5c2b18e0d023e1cfc38f82030672097c232870d030a00dc14981ff0d1a148430086c30afe137c16f83250d76106409b86572a0a1b142a68f1105ca5354a9f96dd1eae534c50589f913fe27dca478c4918fa27944aa8bfb122a17644ca9191140a2d947e98a4714c2019463b4b6581122d945238a610022367422483f321c52d969a292ab115128165028a268d1b00dc0ff8b64830b097c2328b150e82550c0218e0d0e7e1cf439a81850c0e137c6bb425f84061cf439a8043162a1d04aa187971c1a1ebc12f868d0e3a3fa45b286030b0204dc36184b11aef217c32d4b6580164ffa346c78116ca00da12fc25f1e110ce610187412a86383446e8339271230aa19cc7412a862374101800b274a1c3401b81ff067214542a293fe86734a6432742038e82550c3cb8e0d0406237412a800d021601cc2c1851d1c5a4e9494c93a284ab119c205825484071cd40218b150e82550c3cb8e0d0672003495484672c12176c3008583166a1e0c09d8d7708321a3416d8ba50d765354a9f86c5040654026bbc9af25321af2346c79708ce3c240218e0d08320fa46bb8c0b0d1a2c445508ac715ae2a2c8468f1a8d1b0adc346923f15522d345534d778f2e5b8a5bdcd81161d0ce63a0954311ba3834085857f0c0e00dc58a86010b061c34004873d0e6a1e5c39f871f16f61b1491d843521a647dc55a80430c02176c08587db13f227dc6248bfb19920b84a82953f1e22454c4ca84e5101235dc1bf833903123bc219ccf25067147de39a80430f2e0b847ab94d496f7042caa1857f0c0e18042ed8b7a9b0329cc5888aa11b022a2a8a9ca6715b629fc54a8d81875e0e144f94b7b806e010c17387c1064a0b8420c94d52a7e54047ab8b4d89ca2dec3ee4b158e82550c7068b15000e0024085857f11ba5054300860703b21bc49d14b158e82550c58a800d2552119cb04941503b21bc415b8f08962b2c5416f8b4c962b1d04aa1873f162a3cf40ec86f10c9d30ae01b94031e112d363a095431c1a160c2bf88dd274a1c342ed8601006e0b945a681d9288a30ac79e4b4d801607fc5a64c2b80aa1d04aa188dd0f2e010c39e87350e3e020c8c194ef1f822ae453192551e6a44444758a1d0d322464aa847978f2e47dc20a47979c1a04343a087972a86477a3cbc735008630ac2ed871f240247dc3cb8b0915e22c4456392e30b3a3e623cbd1f724021cf439a82dd1856383455387970086176c38f920f05c653dc3fa88311436312471d92e31b02454a907c10d0e3e477c2c385db0086483a3cbc7351c1a0b7461585db00864804086871f07521e5c1bf837d0e220b8c2c185871636483e3ee89f9189238ec5868d9f15e91e5e39a82dd1856176c39e8043240247dc553871f249e283c5048a1318ea2fec4d3920f14e229dc53587f50b3a1f643cb882ca49f3abc4089241a3162ab2907c7351c1a0b74615873d240247dc08f871f0bb649047578a0914262fec4d3920ea483010c3ee82e329ed483e69987f526763dd457795490c6e41548ed8de48f2f1e5c31a51f79c1a04343a091f6a4031cf455b51f7a7b2477eb0e8582985738340868c2b16e147662728c6a9c07139470187dca3971bb452b44fb8fa61f4440384fb0d0146be14193aaa3575204a3f44a389ce128a8d0c0a7069a005c17382db298d128e2518504a283196432f860f09bd44c603c85bd0a31370e00b91ab1b86369a897c0a706c143f62aa87f0a1c343ac87050e98b1a505a870c9fd24661c5224ac5d7090a)) (q (ReplayFast.packedGroup 6 0xa544318d6524d62ac419c94d91566287c3ac89e529390ce62a38c4305db1a2c50642958aa24f0a101d1ed1551042e39e8073276e1cd438f82db22222ae455b810b21be2aaa0e1c3511fc2155c75841bf946a1784519413796162c4c56c8b051c022b9a088d4951585042e7e68cd880e71d040218797026e01cc088810b142e070a085c7410f2e01cc0888a170de2042c021873d0e6a04dc43190570ab61faa088c07305b604420c2d4b3022f41bc5534111a4022ad40218ab90f2e2a44021873d0e6a04dc3cb825f02222acc021873d026e1e5c12f8f75075e27e44fb8c4917f6451478d8c7128022ab2088ca8915063dd44fc89f718922fec8b891451d964052085d41f08ce2e84218960b01834fb4784407380861cf439a87970e8204440608255210e01cc08b8b0f2a0a061453a4073822203043a0879704aa421c9ec81370086383437882030c9e0bb408580732c461464a4b84cb0c51045e06087410f2e095484381370e3e045c5418a9914d62bc4199915a822f1cf406087410f2e095484380430e6a04dc12f8e0d023e1c7c08b80b7226215240df820d052a179458d83388bcb2c44a588b7a86731f748ad89f714ee299cad48a5e852b2a7c5508aa514c229e454a83330dce3dd42f38dc9141627fc6cf8761071627940fac5a1175906fe12f94d520d25514a808f57153e291c99a85e71b9227a443f875f0ec227dc6f28bfb23b5045e02180c10e821e5c12a90870e7a1cd409b825f1c1a047c38f81172a8a535483494e51e7629845238a7913d2282c4fc89f7071631245fd88071d9a45c495a85a116bd045e3a080c127b2044439f873d2476193c3a08797018209549ec8111026e383419c800d021601ccb1185190abe4bf492c87c08183045c55a80430e7a1cd43cb80c12a0a1c7c39a873d00861e5c09b81bf02221bc40fa80c1052a097c2f494b315262984515880700ca283c4b885e50a1517a60218137018241a22f2c2e51ffd0a56a8285e5052a41a453c45e5954a2b2c5208a5d14ee0cec0329198852b41a4a9f8a05296629849718065141e25c4486850b212a1fa2060c71f0e7a1e5c09b80430e6a04440df81f50e821bc4101825f1c1a047c58e8037020e15ec2ad947b0c2e2e842c2857f17860034843870d0b0e050c0d7805100ba05dc0ee83a901822b2453a8a8d147e272c1988c3e8183201c507890d0bca03045658a410fd229da060c8071426269c504892314222794507891906260c6c0608a27145628ec14a8a2e81830cc4060914f14e1179653c8a5f145229f41c28c788af7218c5f241f5953229ac5798a35157e01948cc832d06760cc46208a51150649742ad41bf808604dc3cb81bf2c6206fc08b80430e6a1e5ca6a81bf02221cf439a81370f2e1d0437881f504062f0401b82b719a23c2415f846726f5080e2328781194a15020facab300863b7caa295052a02097c2f390692a7e52cc82c8db2837f045c08880430e7a1cd409b879704be1d0439f871f247607d41018b1315e62c3c5648fdf06aa51ec3f894bf15b22c7419c8037037e5594b7184cb1062161c74144cb9c1a041c9c4857f0e1a4bf47e0433988ca4752101c73f0e821cf491d820d016e010c39a81370f2e097c2b18e0d023e1c7c9cd8a0f142625c448689a704062c345888aa515ea462c5658fdf15b652d45c083f109aa366434a90bf0c7a17a42f281af11a6235c6f28bd7118e24841a18103075651a2101c73d008604dc39a820315e2218c6f142038e3e1cf43cb804304be04dc39a939b1426269c5048bfb016e383408f8203158e2a4c5628fdf15762f3476591450bce49f467742038e3e1cf43cb804304be04dc39a939b1426269c50489231422279405b8e0d023e080c5848aa1052b167426a8d990c7a17b42f58de50ec20ec43ce82951d7d080e2ce871f0e7a1e5c021825f026e1cd49cd80b71fbe2acc50989a714122fec3cb8e0d023e13546cc92210c7a17b42f58a95228a37920fac04314e229dc53a8a7314d629947ef92e30b3a3de47cc411780861cf439a81370e3e045c5388a7714ea29ac532820325c5045e39e8117156d06fe953841903fa497456c9135075250820c2cb1304be559454683330fba27dc5fd8915105e0c4c3ab81dd28dd045e021873d026e045c38f879704be080c9cd41178e6a2aca088c0430e7a1cd409b87971c1a1c7c0c281bf02222c2c58081172a921b546ef41118e3e07d45618b051db204443738dde83eb2adc12f871f2b722d9440441bf8086097c0df8ab700860ce45528a9d14c22a643ac86cf03ea28acb1d8d33180a2ff44fc862f10f907d602191310a9207d219cc043067229dc5358a6f164236ec4fc89f70bd631245fd914528010ce69818203941e31d47ba41bf96162c042bd8a9e830b010c39e8735026e1e5c12f87410e3e06145858b0d16122a7c53881c3260602fc12a8a090dfe3f5c5fd94bb210e3cd20c2c73d026e38340c281bf03b22ad20dfc043226215542a48b0f16222c0c57891c915ad06160c280430e7a04dc3cb874103b22b1c5878b1115422c0c5788a730eb216741c28b6f1a46176c5458ba1210d061639e8735026e1e5c3a08e0d0e3e4f6412a81bf156a0614b059138830b2ac40218ab90086097c101818503e9080e3ac8af3297e0ce20dfc7410f2e09549ec80430e7a1cd409b8e0d006a) (ReplayFast.packedGroup 6 0x4fec02a82e911d64edc09b8ab90d320bb40e184ed14cd0f2e1e582e301c601cc39e87350e3e2acc5568aa9155613b42ee82c3134626846658c492ad6163430843cb80e61cf439a8ab3155a2aa455584ed0bba0b8466589a3058745fc8af4295945a186c55442098da244fa0e1caa922d61a7c50e8ccb05c1020e39e8ab70e6a3834039808302d208240e182e30e7a0f2c9db80e30e821c7c161862f0baa0a52161d50109ee17c45348207152d0a5600385510b8e38b4161866f282650bc09f84b1052917560b4873500e6020c171873d07964edc071871f0bb613deadc8339143631249c64339905a56dca8341c38e6a1cf4706808302d208241e580730e3e218c7cb8339038649ac5598aa91f9a372455642c38a8e283434587f084131cf455b80e314c62a9c39a926b002e0f2c0b4873d00e6020c9db8e0d0e3e082427b8aab0b264e445078a111412332c4f28bfb0baa081c55982c305c6291a161c7590585175651c834d0aae06244c680ef21422b4a161c30d0f360b0c558843f040e33644168161198913de38f8073079601949578aaa84134edc7ca8807141e28444b889e5041201948e084f715c508269db8f95100e284c4d38209037d13de57084f715b906fe51a81bf203d08267ca93b7023e08244318f8c887b01548e042099566284c4d38a0917f6283c665854f29b23d344f6882d054e37341049055218a37921e5c0831571082650989a72cfd070e0e18ad882d3020c55c873d01061c7c39a807301c602d40b48ab722222acc5588aab0eb243a45568e0d0b8e1d04174941482d34edc55c8fcd1562298c5248a7b065e424205ad26b156602d455c8ab7276e3f3455590ff19b102d69db80b5156e2ae45588aab0eb22a9c5248a7b21fe4e440f38e85141e10f4b5940b5956e298c9db8ab915621d645558aa7149229ec1f190ff27221b4c1da81e7065e36fc9a58e85141e19a4333863912e22464436850900760c5a041c20901061cf403980b502d2038c706811f0e6a1c7c1e583e39556139c55343cb9f2a0f2c55b8aad15662ac400b8aab14c62a9c5248a7b1d3a1fdc19781e709aa283c9a589a50d3a25c43348667058a229c5c08b5287972adc7ca8aad1556298c74e8ca3103d0e967a2853a8413020c39e8073016a05a4071873524d60e942a78ab1154e08243f183cb184a2dc41f18d2128ad0f8e39e80731f2a383438f82e9172e0f1c0828ffd0eae1c3c1f88ab706fa0dfc4088a0f12e2270c2818a4914f61f4c6cd43cb80e61cfc01a87871c924dec7fe96e307d646d2104c073016a05a439a80e3074a153c04183570e820b6439e871f26661fb435082e904120c7c1e287871d550c7e7a282e7a97200da041c31f0e7a01cc05a81690ba2038c70683a51c9e153c3f382e305ce0e8c04143a582d202d4039873d0e6a200a18fc73d00e602d40b487351006393c39e8073016a05a42e880e31c1a0b8c17283a305ce003418f8ffd0fca4684041c083263a00c41e580ad1f390c7e34583e90fe20c7c29f41699c1a05a41f1854707490f8e1f18169016a038c3a082e305ca0b9c006840b1ffa1f8c2ea87850e1a10ec7e445d58baa2104231938a87c705a470683a585ca28341738a1885db29a48cc8a9683872c2c5828ae714b62bcc4a78a3e82d301cc706873f02d2151c5068361081601440068461035a4e9c1d2871c82d32aa439e8e0d00e6038c05a81690386155403c80170e3e0bb429780f1010e52643f28fcf07460f8c0a58a0f0b0e2adc308ca072b7220321f1cccb155a47a455542ed9c1a038c0e1855500f24f520e1caa91562298c5168a491e1a29ea0b4c0b501c601cc706873d0e6a1c7c19c801724d6070c42188410bb61d5c3c2947d1c6605a4176852f07c618445678409159918469d4861115c210245764611884a44ec72289df1aa64f3a297c0790aaa03a2176cb0515ce2a3452d8ad9084a079c2768e4485c334acaa741c38386383419c80b501c601cc39e871f156e0b84adc8aa9271a4ea429742e197521e1441f84b906ea1c720e1ce0d0aaa0bb43f540b581c6383439f873510a218a408580b523de171c2a8835703124502085ce890796319205ac6470c5221440398e0d0e7e1cd498f810b0312155c00b936b2282182ca1c8611107a051c15a871d01d202d4234410b81c618a41d48851233e152c17040e38e82383408582db05be038c0e182170c5226ac1d482e10c5f171ca0a42e1904a350418c411799962aa46958ab081c70b7416d810b0e82383408b8351217607447f08eb11aca1bfc44280e301ae037c18593090d2a04eca8485d502831e1c3c28605006d045e16f82e1001a0b7416d80731c1a1cf438f811700fa102c28d851d0aaa151c2c38ab715524ea4317411780e61cf439a8117002e0504401caa91f2a2a9c5558aad0bba41820a0c3531c1a01dc2a78cd501e2050497041178e7a01cc16e87350e3e2acc93581168d432acc36281179f2a2aac5588a91156e28b45538aad14923b9c273811709aa1024008934b141e1a844a94797945a292419a8a7a8c8f214431483c7078a3192317ca07100e14be5078ccb155a2aa455884250a5d18a64288843108217a63c3943886332ac45548a2d14920c6453d45e58a062a9a265ca07100d0a5632b87e70cb5042e16e810b00e6383439e873505b62ae49db871f2222)))) (q (q (q (ReplayFast.packedGroup 6 0x44610b885103165b2c0888be516f6191c3148083263e4e5c2f4418b842e04444288be516f6191c3148ba1010653f49cb9439031521163ae8c9a8bd350e44228036842f085c2f482170222214442182bd19a62d84422c0331a39085e4288da9042d148eb4a8436842f148c42881110fde0d446428217155e2114b5e8ab0908b1a6ca894523ad7a2ac45318aaf10a204449fd8cbb2d7a30b40218a070e024a1c422860b0a462a443308ee714f628b44b1896b1bee2aa2422c84529fa062a503caaf10a204443f7832d27f632ecb5e8c2d00861c141ab8a07008621446168aab02221fbc27384ed1552182c61a853b294a0344657851b154d281e330870501422adc5038a9111b624244f38a48985b210441f83c528710ca6a2d94f10651264e06d8c8082235af43238a91104a152c2a88d410aae010c3168111159a2aec5188ad326b232ec53f8c2d14ce0cc48bc806515b230544c98d0e982b19842008c1512c530b62a581110c8e32ec548935915a6155c51885511576010c5668629075220946a088510c5a359c56c80a1073a30b456a8d0f1a0e1c7c4a24d6794fe2a449ac8ad30b2641046878d65149a004436c833503ce48dc6468917123619a460388811d0a08a4138822a997721445d0411190a22e8408849938aa221444c94111822229ea4c9ced7091d04460888ab0891f2f442474111884a152c41285511a82155c0888d391459044631481110a9615444128d410aae0ea44288983123e28b477683191aca298a088caaf0a9615442ab899310a2044433088251a8232ec6b34111904a35040218ac314721004088897b1acf334c2ed82e09327264c55841119586301ca428c5f0b0e04449258a6e9327010c2a585570aa220946a0864715223aac428862d0cc23b4417085db1ace261c50387ff107e2af43ab89929acf21442a585510aae20946a08ed105c2176c4e08d672af93b463308cbb92f6191c54888250a9615446a080431976261a755d3ad16023aac33096be9d5755bc56a4e8b87d23ff2742c593239d28ce5198065157901664dc89710d02141c02c90789d071be464c452d89da17cc047852c8947164c2514e718c1a4bd2152c6ad054a1aa218fc84f2bf2187418f40498e023f6497380489cb706ec80b90c69c9313b44c34e338b323b42599c4ed1665319e633891a9c07214c7319439107d03be0c380ee8d83510c3604ddf8b86394a0b5c5fb2585013ea1c8844800f013c0b58006809f013c0b581189b9b1514219853a82db224c7d381bd0d1103de6538763236d007600e847f08ee05b481980f69b93100437087d3253a34b40dd81bd036a40a4444889308fe11e4285844d00ca004a6e3c6f3013d312e3ec8c4b257936262a68b2e9b030ccc8c84d7f8ec62fba6b9c5530a3d34fe33c91249a4705744184cf9909206c6b3d81b099df1be495d8cd985ca0b6c00a84fe99ab155c9b44cbd8aa246fa652cb951b85328e16f807498d3154492b93c3137e12244a94c658aaa4ba217ec2fd1b9530fe378963c987b17e46344c2988321aba5f3c54f23412f6e2c48d88975b06bc65e4ba1821618a25bdc6fb17b52c962c68b2496cb213c9364b258bba35fc9034b21a03a396c9254b15a2c2460c2d895bc96170d2c93940718a8e02849738c3d11d601c2584cdc720322872581d4cd21352bc62aa913120ea16eca56904725e62d1c70e823d211e43aa54bcb2503b11a9635283169507137c01984b329d529ce0da89a51155172e3b78cc10b9639a4b2b9156947b1f443e7960725b928ee6648bfb18b61f447664a358de2543484d4a1989aa354c3d092ab0536227a50bc6dd0e4a06e48364a0589ce381a4f5c45d0071277e0318c2088fb1f744fc8c490b4a380c23e8e3a939b55ec9768b5e939717b48ed8636936317b495044a3980e128a4d5c05f05ed26963e887d306092656426810b1d1250e4421416da13e1a0c34081b502d9255e2a9851921ba01ba4a9c4df0962182429d494f8bb614ea469c84910812316462850491431b245f34885a042228243ecf1113d50616400818488c3010c23042e18a420b821fcc66107f120f60058ee890231dcc4d847d78086586228bc7d70a2d20363eb831c90070c3485247bb8efe46ba39fc00b1a7d1b963fe93ea8d430ac43dd469d8d8e5b3231cc76d1e59184611b86e4821f1b1c67c41098efe1c52006c109001902ae087800c810b02ac006406d80da0032037c06f0019014e029800c80a30144006404b8096003201cc0390019002600480848237002408d41198012046208ec009023902ce00480b2800f001c08c45d5a1fe2aaa2c8c4e70b220ff470244f7806a00c43118b4e80ff01cc39e87350e3e04dc03f808309ee2c145738ac915b22c4cb6c85f12dee48ba27bcab315722ac43ac8aab155243fc2f88dbe81071cd439e807301c6020c09b807f10061bfc9fd88510c8e155cb7f83cb91d60c8a176caab0fee2ada0e1cae715e6177456c407f8e7a01fc55b41bf837e290203fc0830dfe138438f873d00e6038c09b807f154e298c5558aad09ce3a744ab8a0e80ff020c2a5873500fd04de04186ff01c601cc706873f0e6a04dc27085471fee4914205836103863f5c2e38e2d139a487430694128387410c230413781064c2404186ff01c601cc3a08e0d0e7a1cd438f83cb0b8e15443178519248a) (ReplayFast.packedGroup 6 0x139c41686eb080a1d643af8941128e0f62327c56d0ad604941ed911909aa32c416d8a43003e004437589610896128422a41bf837e28bc5e68ac514964fc43758d14837f20049db84e70a0625b44b98c0712e22fec4aa89a1141e06fc405880704f6193c52e8fbf1619193e4d885e12485115e2a58aac8837152c2a3854f08363aec20a8a9108ae2d44834456188b6421c21889ae88373aec22b85870ac21be458e8cf32c1600dc3b6841a8ac3200475d85612482115c58d95491d7610545488c23075e115c37c87f50b0e2c74b05857f0afa5b8c232845f00a600dca3d864f2afe52ac3ab872116b5158622b823710c615825a8d41f0916119c218845b07dd2d2e3b687169637497466c4a07871643e417949bf8daa46b24b5c5470de23fda4a2c6510a351cbe397830a85371e643d082710536225246fc5dd0bce3a7a20ecee70dce1f644fc8c7d189213e46e8930321f61c7c3908727155e1074098859905f2314c555441d955e3b9c3ec89f7199227fc4aa89f9124a31f4449889711ea22cc46f896b05e22514277841d110d25ae5578ee70fb227e463e82f505f20cf40d781c121360664555896389da221a178c06b00020bc24a2cee7067e114c179886b035e066484d8b331555107620e83df0a4a02ec224493d8ff61d7c2fa8bfc90a349d471690dd16360b94037472f8e5e507a184c64b0612315c03e87e58a3a1946205941e86131f943288697061220823f2c51d0ca31034b16464b8b9e39b462b81d3283e191e20586968c5317747dc91e88bd31c945a544c78b1a3432246c5df0b16131c31a42e7804a1d4499142d9907e21041e28f4485630ea474c4227a8720b9a0e4d069082a2a4205ac0090a9602d40e482b10c82170c2e38bc72826089c8b2851a8563495c15883e91c5a002405a907e8563002405a8e2d24ae43ac0e488570a9604449af853f042218243068023004200dc90e87550822002c0ed82b11ebe4302158c0150fca0b640fc823f24c60ac438c41c98012152c0e4935f0a7e183424680ed243a377a246c1c926be183430480370a96310c3f7834b05b33bd43824211a5d24c4cac141c98a961fbc621821103920d2c8a387048423152c8b341c98a9600240e4926922ca008c24489be8393152c3f78c43016a00247fb86f906ad02d6004854b016a310c3f78c69190a0d442e18705190603b62a5935f0a7e1834069d21d2d2a104428d40b58a96002405a935f0a7e18343208e2d05b6487205ac857022243042a580b527a6507a05ac54b001202d4a2e851b0a2a0b6c8c185c3274e152c9de81110fca00549df80330062320c3828437039a002c105823f0f1a4adc49e8718816b0024088916507d200942e184891c5a01d405a86090c1a10dc16d86f905b20b741e782be816b152c9e18bc7225640d2004c54b001233741a980b524ea51c403d86510c82170ca499165282502d60048e6f0d8a152c66e8353022202d433693bb291247fc00b82dd05b62ae406980ed0396074c3479671004e11741f784191f9621a450e89c315621abc8cd8a7a81db002405a9489022201fc34b941f2a122cc41f495b526be18243c640b580120b740048e6f0d8a152c66e88571566044412f80b503b232cc0768b1315fe2c1c5748721128903b605a854b0012337442b958e816b044455c80091cde1be400b903f0222152c66e885704be2a44362835315662abc5248a7b156e2a9c3908401039226e44b8891901da1a047e987d30169072655b8a0f143a201c78d85870baa176c63d92a905be0142076caa7080226e44b8891920da1a0410887d326de02d60438c7b01da17546c64009801202d40e48857250e12341ea8a630b5b3a5454843d590ae3e920e4c009022202d40e486f92181072608895b3022202d40048705207e152c00b8ab3156e12340e487ef01a6029453d8aaf1492298c39081bb065e2d445b8912306fe0ba421885ad232a1b0c300864b27da0f54078837d0272001a0e4c1c9091b044455c41c9801202d43828ab70fea40fc2a58b7105d210c429d853f0bb6180430693c101a2448c9f692130e3a1c7cae4844f237a2ee455540b5a6622adc088854b00124cc43f892bb1566138405a81c906be05a460641c9ab1e05a69e98b70816b0cb45598a912222097ca8280b51c4a1c84a0d40b5941e31244868f05186e2ae2004c54b02224eec00493310fd64aec05a93d127a610cc0b4848d0b0e19049de853d014a59c401b81c903fe1c7c1748e1122221d5c55c9519156d1236998854b0fe24f4c1968e5300aa01e403793c503921c7c1748a630d322ada0b4c0090a964eec95d80b527a64dec0d38bc281d305141be40b58a964cc408895b3016a18047d885b103b102d67e780b50e3e5732004c54b2776005c00488570fca034c04380a70de219b45318111157229ec3628fcd1f5e29240f3832f062e17a448d85db138a30a49af40d399da14f2004c6f10a964eec00b81110fde5b2c0698c7b0a7a14fc30492d3195e10dc005848d0012062406d91bd01d22df4aac95b281d31c7c62b80b480135b2c378811101d2197c0a38009277a56cc0b49558891b137c246802516f9034e2a587ef01a618a42ed93cd0cba12c49af46298222152c9dd86f12d96021c3f782171b460cb453d8ab90bd358a450e8919062e466c5584217822256ca0c5c599112d)) (q (ReplayFast.packedGroup 6 0x183e62487f9070a0b5c1f2878f10164c0c23f90fb124a31f42b191c70b324dd456588791136225c45a88fd00b6114c17982f9067e0bc2229cc490ff20e144058599260611fc4928d291bbd0f9662487f9070a2004021880b07ca175220ed0f11d7d0f963078ab318921fe41c2860f101631f40218add1ba21074763930308fe2f5c13c889b11fa24941f2829f8ff20e141b39217053e43c21f2c7f91892183c9818c7d00862b746e8841d17ae09e41c2880b1d8e11fc27c862d0b5215a44c381991cbe0e1463e8c4900862b743078dd1083a1fe49818bd704f2202c763892508fe21e445a889b11fa0bd427c82f108a60f9447080cf0dd21f744ff895507ba428a1f2cc490c1e4c0c63e804315ba374420e8bd704f21fe41c2880b1d8e11fc44d88e1019e0f94872441d8ff20e1440585872606200419f8ab30baa28b43908553155e214420e8aa89bbf34644c34dd185ae2ad26c6c5871c5a4dd26b3c7211581183e62487f9070a4c0c38f8add10a624943b787170496183cb3983648c1f0e143fc892515ba214c62493030e3e0b5c55a876f1016010c6b388010baa161c30794391d1248b46c64db18cc22b426d1d2ef040934a62b49007032e485a56ec04318921fe41c288011a522b7422b880a9b1b4d041114d678e32092c6d883649a5331241c2835f17e22ab268cc279287e033a687c70127292046408823d18920e146878ae9238e2b2a687c811189220040888d189023010c11e8ab8882719ac7fc42d7847a31243fc838510022ae46bb880b0222461211ec41305ae08f42a88c7d18922acc98187210e3e2abc408832d1d62081a408c2ef17ae06bc34986ff2b2d104e16b823d08261fcc5574413847a0b5c65e8ab110b6154463e87f9070a19844c384131492279c19d832f1f6629ea209c85b0aa20bbc380841324da310c4758aa905ea13b402a916115551fce2a88b7a847b2ab43f9823d05ae0e143368c490ff2202c981847f1da61e3c4928db522160ebca97840b210e29ea11ecaaf18920e141af8bf11556312498187f9070a202c2c3871f0fe60b5c63e835f1dfa343c17c80550a3a394c11e841121d62044ab08023004a32bc9dc88a509824b1413295c89a1f3124981871f0ff20e1440585871dfa233c23f8ed306be2fc449281b50cee226c43c88fd119a42b4079857f0bb6343c53d82e50072040c01483b304a23afa687c3af1f363afc0228d0e9a3b0cc48b68f1a8fe731243f995991565343e8788c238052040a3f9cc4910024c0c38f87f9070a202c16b835f155a2abc054845685af34740ec882518fa3124603838510020bbc1af82d7154e308cacc8ab30dea216c69487f3065a0bd44f380651492343c5164d298a96155c554915d1459308e0ec869b18920d7c5578faf26061c7c6114d1d989220042ea8dd09a333e546e84d158fe214641968ea698a7015462982f89a1f104c55987211c49033e33b80ce87bb0f748334d0d8b32313a683c7d913f2301c5c08e052da63db24a1d3d90b7a250a676c5130a1a251266ec6f7013d133626685df0c6933661c190ac9977135464d4cb3980e312495e87d12da532be45286230af9326e3ec8bf50f413256039909a9903199446d4c7b8a32146c4e984108d7f1cf45f08499103248a468c4625980e599476045018a020bd225dd65310310336095812f0199074e037851a8197002c25d40a9a13602a484380cb0086069c0b190470a36218c11e87ea8197151c065909b299a119405484350aaa2a4422f80430c4a31ec55c820714c6074c0e586be98f7071c0e786bf804e444cb114625a136533423280a90086189491287170f1a1bc495c86bf283e08bc1ab40cb8aaa0054548909b299a117c23280a90086218c3f387e30b76032cb4c8e931042189484381a722d2008438b81d50eae47840ee8ab911d644443fe906314f52b9e554916b082d21be6c3882c8443088451b8a85239a2b423e6cd1704421f342f8886f15cd2d264378721292a38ea284ce3b0ee2282449f856d0e4238ec5048bfb141e25c4416883126761d7c0ac8b3912b6142423783fb08a914265a48509007a427a634cda1274231a42f091a310de2b8212fd3b7082a097a634cae30bc22bba631c797186b44445248a7b15623f348484c2da44a00d49164c29a11e1cf44d6869122521c6a4a8d2df12a2283a5b9c5190a2a01e45a38b729847535c1ec4c0d80f625124c6d03f225e26348088a0d1cf92f96068836081a7151ca09853f02e6034a5e0c8571ec2123a25dc7170e3612ec2344bb99a52076259dc3511d61023e047808b16752e8628183f107b115662ac890a96c339047fc88d287932b6455d8e3715a10c8672088d310920f240ba87ed006e0c8425e86bc96b712f472041718d7210cc29e884702e22f0256fca811092390446994f1192a3992540c8490fd5292e4b68cc923e5264e37582c50e5235424a0c55110ae1fbc2e284391e62055c28f899316e9193e200936d09ca16942d3864f141e26e402c8a171125193e27287b32212227c02c8fc30bf637ca22bd17f1555106e1a9855518c63f6a202c54b26be14fc306969487b31bc434841bf9556153c0df82db05c62b7a0dfcab30a8e153c2a5841b08ae06fc40093b70a422ae426a85e12636268c4d0899f12e238c4624898517f6202c40392df04f61c9c32784f31502) (ReplayFast.packedGroup 6 0x2c7435d81f702e208dc5ca83a31f2a0d5470d8ab303863b8435c93a702121c7c55488251a8210643fb8807141e332c9018aac838720946a080431f2a1dfc35c8419038613f43bf86b90832010c10e8abf157a2b042ee874e843b20946a0877f0d721064021821d1efe10046b7897312aa0f3210ec52b0ab2332c9fe821c83873e5456c81c3159234442ac44fd959a1fdc1e4423780862aac3bf8e83046e29ea229cc49130a15ac2278e9d0e3e042211bca2d0df21dfc1d18b1d1d061aec0fb817103ba1ae420c811100862ab455484570bba186c2298ccb14c6268c11b8d8e88a7177475c43a38d722d6c5b041718efe1ae4088804315be388c7a290811d3205c45cb8e9102ce0f442a78a91283e17447ca88eb156e1fe40b1953314c6271c1d1814b0c622a9c4b889b509ce28ca20ec5a51f010f9642c85ca844f214c7018e630ef6089a1c2c03f1835003600680268687005c20d43318aaa263218ec0651a090bf639a8b4a85f3423ca50873d0d22533424195091cda58b20d1c1a30e7a1a4484782dd2b8e52da0d1c73d211e30a44d6871716b21e0c17e908703450bc61408e68853f10c4361853b289214fa14dce8b2b0d09be93082c684ab1e6c2ff87888473119c77e95592a85086e3488693081a071c0e7862f004d07060e381cf282903d6138829b058e24044ac889f08aa03d42f1856e8317176c11c40bd88ce229441e406b884a0244198891519920c5c69c8525139e4bdcb3b405b87da1e941f48dd880af23cc3a595a6808b2fb46bc403f87ca2ae462487f900ae083401f92bd0089015e6e88c490ff20e144058c7d05de3d6405f805b00d500fe6e88c490ff20e1416b880b0b0e4c0c38f803f124a31f410680450b46049c7638599242e0cfc9a08aab032e28b45538aad0aa619bc55480bd03162aba022cc4926061fe41c2880b08fe00fc13c892510f23464466898703820ecc02b80450002375a0e0cc490ff20e14405803f124a3afc65c81970ad20112081d4db0d75011601f8c49260609e43fc8385101611fc44d88fd10f2233449290ad008a040c01481590839062e6299160817b09e449287f90cee42b44c388fd09e213bc43b406b9d8e1fe401f8c49070a202c981847f1a32261c13c862d18fa0bd427e80570b51016e01f8c49260609e43fc8385101611fc02d8c7d2c9e0cf47638db480af00fc624930304f21fe41c2880b08fe114c0c5403f98fa0e1417c805b18921fe4981880b08fe04c402b866d1b6a31f41c282f918921fe4405813126060bcc1f282d7124a09bc885836902b200f40e0859318f2040c4658921007e2c441d7806a807f31f41c282f918921fe44058131124a4c0c1378369007a442c0ac81c10b26040c4648c79007e1c7c05e82f307ca0bbc1998f59043613e43fc880104aa2ae42ea95d5270e441c55490b71561095627c85871002308c7ca421b866629ea0e0cc7d070a312498180570e3e02f417982ef1ba20ccc7ac8a7b154e033e37e8cdf0d2101ae18e8342807f015c63e838505f231243fc880b02624c0c179805b05ae24941af84fd007e033c133826f22160da40ac85690206232c459806b067e0cc45638ae51516095484340cf8cda37fa02bcc7d070a0be462487f9101604c417982d700ae13f401f80cf00d60cfc55a40cf98921fe41c2880b260611fc1f28925115e22d44638879119e09bc8858aff06d20ecc2b4810280af31f41c282f918921fe44058131260611fc17982d7130e033c19f805715f641e410d40cf8ff2261c624930318fa0e1417c880b026211fc05e82f300b60f9416b892505de033c57d8aff1b6a556c137910b1eb24e1c1b48af7007a19a4333887310ee233445a88fd17ae471c03540cf98921fe41c2880b02624c0c23f8925119e22ac43c889b119a22d447e82f1215a164c42840bd9566016e1f282d7124a31f462487f9070a4c0c40590fb08fe070427c860f0ac6166402d82f305f201545ae8879113622d447e82f1067e02f45888f471b1a2b5c2768129220e2f7a02dc60f124a31241c283e50f1e1fe487d880b260611fc2cc889b11fa0a7c2b488e1130e033c02d8ab88c1f070427c8c490ff20e141f2880b260611fc87d8c7d05de183c574820d067a41a4763862d0b512ba63078ae918924c0c39087f9070a202c87d89251959183e1af82ef18920b5c1f2878f26061c7c39087f9070a202c2c381c109f211fc87d892518fa2b9457d94d51dfa371c34981af05e60be40988879113622d447e82f10662421c54541c198920b5c69483e50f1e2b1c3d988f5118e1fe495e8b110c1e0e144059303124a31f402d81c105f213f402f8851130e2f5c1b34d298c1e31241f2878f26061c843fc90fb070a202c4928ae91a522b2c02d8cad8382049c90b829f032e46e447c41c198924c0c39087f9070a202c23f90fb124a21e444d8d19119a238447e898703820a7c0228cac9a532ba462493030e421fe41c2880b08fe43ec4928c7d257a1ecc44d88c711ea238414f885105ea0cf40e08001195b065c656485198921fe495e838510164c0c49284fd00be261c081815910a12ba662487f9070a0f944058587260611fc38f90fb124a31f417782f305f20cfc09888791136233445a88fd05e213f402f898710a22f5c57494f718473bf48434bd787620ecc7ea8eee90a33afc65c8c231fa9))) (q (q (ReplayFast.packedGroup 6 0x3ac553837f14c601944878cef1762292417a8c010c5d055e42b89770b5a00545318a2d02222ae454887fd10ae455c72b81571c560f8c5538aaf00ca11444878a4909fe305455845ad82222ae442b80a10aae57ac0048cd7156641743f7832d178216b432c8aab1b2e29ec5248a63155206ec27685f122ae0f541bf911105e624245fd891511b620d44f087610ebe025c04a8f628cb3215c2ab95eb014216d4ace8d5b113a395c5a381890cb2197c30184de9783215c2ab905d178116b642b811101423354af58ab9250e29b41ea85ac9767198461d4abda1b641e227fc2e509fd1f5e0ec834b1c8e4e1c6778862848f1d840f19062848b0d2c1728247048a0b6c0ed4241990609023bacabd1715016e64c92a700b6421a24acb7108161bc42a3849500e61f5a0d4c2b3035112ce08887751be230a425946c1909e1bd43ba8c871af22ecc30e861f0a6a1b026bcc84f18a12f7e2a3811100861c7c6bc87850f0e00dc7a28bdf2826495c7fb92d317020b7c16e93b49af31c7c08880431af238bc70d4e2582221d5c0218d7917024a247128e2f890a1c52712c1110eae010c70dd0e11ad5380e20c8c9e9bff37fc8708bdf16c537fe08880431ad6495c012848525121c54ada87851e8a00dc0528bc69bef30a44234df3a042224a6efc2e90de23e2a6ecc6f10efe3a644d98fc11c223b849d3871505061c74a0293b12846081269ac0830d25031637c884f069650240fe8eb3018a005406b8e8310720caa5c3cb871a6902a603980a8861f5b044e0830f1939375e4fc89f7201e24546fc4cf199e22bb26e8d3a7266e10da216c42d1d1d371e853922e85f70bec3ed4c17941a3b72065c5cd1cda16ec12d80ca850b0cf437181bb182d091e1228285048d0cee19d862e8f5f1d843d74db183760cbc17989a918fa1cb48634d9795724edc1ea8f529b270b6c6e14d8d8ebe2ce26bcd0e124ad0d8692b83611ca535ae2a39257141a175a69ccd93105d34161da914298f33aa444a496b87da31e224ac6f105ba2dc486e840b092a051c8de896a86f31cfc682801506f2038ca304d298dfe05c409b8d099e821a42198c54f248a005c1988be69a0b074437f835120e20b6c73d4cdf8de20b8cb1e42099386332c1044cdb8de233466f684131af932b67a08ff698f310b4ac94a8b9ec22a2a629c3ef16e130a601a80310c45108e211869298470cd45c54c1b8bb616047a64c0d8122332c8c44361a0720d825f6c55110b632125efd04d06c12f668b280d28967213c5d98d09096651025ebc55518192c465888454978743243134bb980f639b440b834e8a5b14b444f4bad909a2c825c0c02523492c0e0398b0296c31dfc794434f869e51ca5adc0750a312d3601a80312745295e40995e1168d150601a92830a81072e34881cb0816249a4eccd6b19a20312375c623006e54f442146df8dd62922366c6cd0dbe2762366ca570d9a2c02588c95b16712bee03d834f03a21cba57cc6d915a51bae3758ab295d3074492f835118161444397494580f615244a24ae580fa5ab40134ae39c3a1a5a570c079029509b61b5826d06cd2b7e56c854515e52b5e0db838b24452b3609985a8911f2dc44478467114a4f6412e9559051e432206cc0d901a2146a563c27f16b2421a55fc5730ade401c2c78896894316342508ab0957b405c48b44a189da024430d84a11f4625ec3308759189226142ea478993461e22250c4ed250a261c47f83b712f6268450d861b0f110f864c28c491f2a201c405856d0ad61ca4393812507c2128488249ed95723d3434f8a1d199637a45548a21134e2accae789ed157a16248af4abd9a562b82550c873119929a653384ed14d12a2e7f286ff091d292e7568ac293c736c456948f1975a23c2477cd97152123169b68af6907f09c45b3412b83ce004419a897111de270c114822b127209c47424063866a278c5078a1d1fba202c5a0883f0256018c46245ff8eae17fa51ccaf901422bf2519c401179e1a0413c95c2936b2acc9358ab10eb237a45548aab149217c40f384251c8926365698ae1147202447d147cd9a2e17c43e68ae292c32ab446f8aa892432874470c9c31996273cabe8a3691972884464c9a71b1d06160c2880682171b843768a52809f1dbc744810b009d08d69de8e2c8463507c16d86c31c464a0c11a8231061522d638e84b9090d22be5508a95169a2a4a43ccef9224121de003853e895724945a08f1b075e3f4c8a4919109563e7c017804111fa3a02428d6710a7920fe40585d9071d1e2699d8e2f21091d3e00593b48e970d941b58125220519de2738589184114262c984e70fea1c84284466f8dce354a1bcc35318821bc466d948906f241c46058be903a24bac16e80df2a124f240e193ab10c518be03290648c1f210441f93971e89045608a8f448bff216c03f952f0f86136491687148bab1fdc2c68e9d101615ac2b6827b08e604946da45d183b2154442b8bb88ad33324825809517f6476499d916287a72aec2c48ace85a744dc1e982bd05a5098e3628691162d02ae131825d0156041422e80268ab32e0404a8a4a8a572f6455b4525a74e27ba27ec6b92d2e11d44f743cd92c211521d1c5d5046f548471d421d90de105443441f79d460a3438b41718df21dfc1d18043156e05c455541c38d2a0fa45e141718df2010c088877f1d06) (ReplayFast.packedGroup 6 0x410215bc93f049d06ae19781aa83672aa40d9823781e22ac20d9caad029e010c555920717b6128c4bd41ab99ea19848c381bb130e23443ea88db265a10a4476897b13822e4c489896d0806316c4d596d3036503c61f0814f00862aac3fb8aad01e21bd445f40f1846e03c4062814f0efe0adc0d586ba87c308dc07880c5029e010c378877f19b6376441d82b6846f05c40a740f1829e05c40a786c100862aac3fb8aad046e053c3bf80c501e2388c35c92fd096503c606280f10fe2122c1ab42b79bee11ca078c0f1029e0adc6bc8ab2856f2ab43c7814f00862aac3fb8237029e03c4062804302e21dfc74c86b90d7619ac1f08e231e8a0adc45a43e19bee368a0d5c1ab28d903c60a7817107c2053c078883b10720314259c9b308e74a0c35d43e1829e03c4427804315561fdc55682378de222fa078c14f1bda378c0a780f10dea38fc2a784b281e32ab4062814f00862aac3fb80f11e863fcc45f40f182ea53f4b3d8622818b053c1f08237018a15ec74182e3046e0f84062814f207e25841a6804315561fdc556859d08e6005c27c8c2909ce283c5048a1312e224fc4d385050ad618dc02a844f02f203c43dd943716a915ee81f834d106e51f47d586b328a903161f0814f0efe0f840a7857b2716324c0a783e1155a167442780c50ba2284c4d38237029e213c5598aad07c240fc4b0859d1b3115ee423814e846f0f840a7857b289e053c1f0857b05b606fc02188c9284608da464d427228e150a2e8c04315561fdc6ec96128af70b6c556859d029e174427c83e1029e15ec55986f50ab638fa2bdcaad0b3a284c4d384a592c236621f0c4f9094a15ec1f0855a8ba3010c17189ba87c312944b0814f00862aac556859d09f2271c1f085d11192579c4bd8c4912a117462ce897d1b310f864e384a512c2053c0218aab0fee139c556859d09f220044fa8ab31b32268c4d08ccb1b82312494683e104f6242c2e894d115a527d63c788c9155d271e0a7804315561fdc2738aad0b3a410455849518086471455548c9869a2acc42790508af715ec17182db2b7117564858f71269d15ee0a7804315562ab42ce84a512c217542bd91c68bab0b8c0a7884f190a010c27c880116ca3e3461245d395662abc4a88ab0894b174c252814f00862aac2738aad0b3a20042ea48bf8b3a2acc6638aae8bab13e416d82e314c6271c4b88d24846f2ec411b45d3829e153c053834d09f2422c5f38f8f20211296198814f09f2200417184a500860b6c61243e781060f9a252c0830dfe0b8c1f3d50d1a6908de27c8801064506fe81f8b1a829f06fc0a78ab909f2200411b8aab03b210543088a9120d208543eb4237837e1e3c5568ab9100213e412f859d0ac6139c2f0823706be174c5fd893f105a4cec765856b0ada129407f8b3911b60f9c9ae866910d9174e0a78aad0b3a2824239c2db137508de0a781c985c62a420accbfb127e20c4416933b0ad615b40ac84a5198906fe0a78aad037e258411b84730ba60b8c0e445d3837e258411b84f91572200412f869e8af72324509447389f207642398aaa839313e40df823703b237a40e48aad1002097c2ce8a9120d21bfc95842378af62ab455c86f1037e25842ce8ab31f3208da2bdc4f9029e06fc4008863262a1faa239c8011a2e167423990b316fe38f20dfc1bf03930b6c0a741bf955a167427c88bf037e284c4d381c90baa2ae20dfc14f100206fc2e98863211506fe45f814f155a167451a81bf0af60b8c4fa8a908af720042bd4a3589f21054548807313e922fe0a78aad1002167445f8a351636174e5568ab909f2076455585e109ce200412f859d156636644d189711922174a51ac14f100213e412f8ab9155a167481f8ab30a9e3f7c5a493bb2742324457b48bf957213e450989a7117e40fc559854f1fbe4eec6348d98917f284c4d38ab909f22c6c0ec85d595564334559414f89f2053c2ea889d955601ce03981d88bab2ab42ce8ab9113a286c62485e109ce261451089a7029e19b42ea489d955a2ae42f084e7029e20042ce889d117e140c1f8952f2c522ae245fcaad029e2274273859d117e243e38f8ba0917f2ae42f0880109f2097c41884e70b3a3a745048a13127e269c2b68159117d048e01e8123020122fe34d8ab90bc2139c6cc935c913b2ae42f084e7100213e412f859d12da25c449f8a0f110b221471d45d59b321752442c71f0ad6113c270c82d0eae1c52239c59d117d053e5578aad0b3a13e4400825f198e2ab455c84f9029e2aac20a91111002097c239883112c221a42ce889d1412248c507890d1522076453d8ab30dea1844adc906914c6221427090d6829f11cc55c880109f2097c2ce84e70bc22abc72e896d180e25c449f89a1141e15b431b8e3b1016053c13d924288e7167450d8c49113a11cc555489d900213e412f880b03b21054adc86112c2511ce40084f904be167455c8a1b1892202c71d827b1442269c4c28a1d12e2139c2f0856b0ada11cc0928e5d1b3236d242bc64d143920d6330838b14f6292419781bb130e431a32cd2d51e3518be2728721143a286c4dc8971199631243408507157a1eca039c41500e628d22e8c4e7180e31244c288a70a06202c1f9812f112e224c4388959000516b609f819087ab430c2448a8282af2adc1ea8ab70b5a215c51681571e9617447258d5b155e)) (q (ReplayFast.packedGroup 6 0x97c55c8a49145a29ec5588fcd15660044095806282cb4444101415980ba200427c80830222097c55c885b0eee076455584e70b2605645bd86fb0a9652f495885ff0439056602e815905b6020c088805d0eee152c27c81d91556139c42d95eb1ae20b740eb41598106017442d8c8502b2088426c8037029a01740418777022213e40ec8aab0b26139c400825f05ba059450d910d155d059604181112222200427c825f157231c4434805d01061ddc0888ab902ca1d94558416582ca1e3c43d89dd0ece01740418777022213e40ec8aab09ce200412f932a82cb01740418777022213e40ec8aab1002097c55c8a0f143a4e448e3827b05ba2a448888ab1155e21a41c48c710e561d945af41598442056402e80830eee044442d8c8509f2076455595eb1ae22ae40b281b30e3e03120acc05d01061ddc088885b190a1fac27c81d92bd6200412f8ab90eae1eb40b2821d02b228720b2c2330c1a19740b2853c846700dc304924c844300c401a805d01061ddc42d95eb0442152c64282330bb64d7c291853c8467020c088805d157208cc16e9684846713e40ec8aab09ce2004041811104be215a110c05d05b6020c088805d0eee216c27c81d91556164caf58ab9155e1004a42896d19922b9a0accaab0b26139c041811102b22ae20ebd111063106ce2c984e72722283c0acc9711996140c2008220829f0fb438e40c58e2e4d943e4405d82b22abc53180c503660174041885b24da053c55584e71e3903160d9808310b613e406241b38106044455c84f90366075c20a95ac83af2aac2c984e70366053c0ac880109f2020c088825f1572075c2c984e714da38dc53841d789f2200479183a31c6e283c51b89711a5d06ce0a7801500ba056404181111572200427f958e829f01740ac880109f2020c088825f1572155cb65885b156600240a787d71d662aac93b85931c0223120a7c08300ba5b2c42d811115720b8cad640c583b2105437a91bf0a961db45f58cfd03ae3fa49ad8bb680bb13e404181111572017442d80c51392152c0d98aab03b21bd47db876d19fa0d5c0eb82332a86190c954942a818b020c02e885b0f1e298c0ac880109f2044412f8ab90aae4ddca6181d915622abc555866109ce164c41a8f69101501765318159100213e4041811115722acc02e85570012053c20a8aab07460314504835517f646a43e69628829f020c0ac8a6300ba00242ab880109f2044412f8ab91522053c4088355143646a479081d90f990176041811109f22acc55c88eb046e076420a8a912222204448b8a1b05c20c4c5a0805d040d0b865428a290e42019434c4237900213e4041811115722aac1d18593141e25c485e405d8eae077402e422f90b627220acc22f02b208dc041854b16f6002419188eb0dfe0c7c5558593100213e4088825f157201fc17086931522408c88881af1b5a312461b8a5e845f020c11b854b09f20c8c758873f0dfe4f4c9e8822f0d6e21e49be8f48864708dc041854b16f600240ac832306ae3102191c2370106152c5bd800902b2044455c88ef05c3152c5bd811100fe2dc44b58404846f056418f8aab0b26139c40084f90106044412f8ab907c208dc1918b7b0aae0f9c2f882e112f6332c6248985143a22121f3c32301062dec2ab84f902b20c7c55583e1046e299c53f8a4d15a628c40f38af911e10c8e0ac831f15560f841918aa887c3020c0888ab925ca06ca191c159063e13e411b8ab31556020c08883e115710566041811102b21bc419186fb063e2aac55c83e715650c8e0ac86ff0df60c7c04184f9100200245d882e3064505660ac8a630106309c088854b248a2ae410ac2070391056604192bb061a0c7c555811115720564b7f885b156608541f3caa907c338045584159863e2ec45318aab0b26139c40084f90106044412f8ab907c228b455485f11a6205644b643e189f220041af8322863f13e403942378de23ada117c6f128de3f0411781c28367298c5168593155235d453d414f9b8a2a42078c1f70e2a4adc12440c595522abc2f885091491020e18f8ab30366053c1f085db155a0c7c11b80f1018a010c55587f709f222fc04182dd07ce507c20185430a76153c3f18d211c9a210a201d2d307d227ea1f0c23705ba2ab418f814f00862aac2ce8d990fee139c4d189a112e231244c28503100e584c2b583f10e3e113c4fd43cb909e4c7c72194ec863f0c7c0a78237109e334c3b7884102ea53b416f82dd1e550c7e0a782372aae213c07880c500862aac6d38cd30ede1e5c7a2884107525ba42018a4915621fdc27381e72bca323211bca6307c206cc062814f008613e440082371b6e0c7c2a783ca846f08dc1f081b3029e010c5558aad085202dc2a78ab32776100c239832f149111ce3fb84e70b3a11cc76984c7100e1764524871f16ba135446a84b30a0614141f883f316ae1a5c33489ad2d6a1c5c20c8787074912ce0f3896d180e24544d08b8b062e18f40ae817e88e71fdc273859d141e28444b888ff13ca199c3348a49114e264c5ab8504885308dc1f080c5029e010c5558aad11d611cc2148a0e88e713e43fb84e70b3a3b4c4038ab3145a207c38f872709aa1b446ee8c0f12e606bc68c89551fd61a5a214c14f00862aac2738aad0b3a13e44b8881e8807031453d43e1829e010c5558aad046e2abc3fb84e70b3a) (ReplayFast.packedGroup 6 0x1f744fb891517f645244fc8c7d1892261c50392bd062e0c540cc8a3108fa4634460809c83331f7450088c313f231f403287e918420324109819886f3283c504891917f620c485c41c7838e1bcc9b0436f9402269c095905519890d5677e8b70866331d40958788864709d45ae431f908e1c5c1ba87170e2a5a240d692d3081601442a142338b2e08ca183cc470a8e3fdc28d83070d290c664248bba81834d0c06042e18a32145403c840d1d250b5e380918084bf1fd44d18a0f143a3ce2060c4672552147479583e9018200da11bc3c7078a00dc3bd8737174e12e438c836f103508ce3fb8989141e3d920ccc5a70b4a31f4603850705ee0bd469f8199071646e444b4221a1de31da10dc341208908563c38f4483c3212454541d7805e241a0d9c077178904ae50089a713ee2fec4e5404981ea0164553808305de200402485550a8e00544b0812b15721fd40d98aab03ae2a4483482d70e02286c7908d5506961d5c29b82e5210e119c79441d78256020c55c87f51562016455380490a8e2aa421289610aaa28b40eb89cf2e05075e5168ab105de260c665891f143a329c41682e314f623ac8c88eb919ea1a8c59e84f11b0506ce0958ab90fea020c02c8aa70092151c55489610aaa28b45588aad09da481c59284a1199e42dc4bd8ccb02f60b5c50e933b198904ae02c8aa70092151c554808312c2155407a8ab1155a0bbc021884f15561fdc90381b312f62abc56e86fb15221fb41718d2906ad012607a8059154e0124524812b00862aac3fb884f0fde0cb46db8aaf1562334c3b785db10820ea40d98e4f0eea29ea0d9cab10cc2010c5558aa909da5b82095c04901062ae405f8a912e0601ae0418ab1157202fc54887f5149203d43c78059154e0bbc0958aaf1b620e2c035412b8df63f3a035c32f1cb5012607a8059154e2ac40418aad05de20043808e3f23022ae45858a2d11d61fd453d80490b0e16842d1836112c22aa4212806b139e3ae46c28909199607b41db8d15143a0e2c6538b5e8093016455380f50e0238fc041812b155620045858ab1009206cc4a18514809329ec5568059154e1c048c08a2d15721fd417788eb155e012433086cb12c22aa48dd842500d61d946c28a09133e0edc4678b8283670164553808301ea2ae4177840b036625845b8887c8367102c55c8b7100e104ae02c8aa70106200407a87011c7e2c2c53d8ab90fea46045168aad05de16342f084a110fa2aa4656804881eb2ac40418aad10022acc0958ab900862aac22b87f703662abc2e992df0cc21c84363928b0376284450489e5127e13542048d5107fe0fd43ae875b01e906ce0418ab110022acc0958ab900862aac5568457042a06cc02c8aa705de07840eb83311fed07860f08aac842b01645538aad0a8e07820d9c80101062ab40958ab90086115c5558ab3156206cc0f0c9611fc62aa20d9ca7b03c204ac55c808303ae06ca0f0c32d065e3ac452441d780b22a9c09bc40d0816010c09b8dd108c106ce02c8aa700862aac3fb8801155a115c17785150a3635ac5c0805509262df4318816985d256e2095cab3100201645538ab101062ab4412958f10c647245548c430dfe02fc24a8a90810720040888ab900c61544041812b2b1e491410a412b81062ac403185510fe6216c9368aaf1f6629241c980110256154442d87ef065a06ec33096cb0fe6044455c87f505de288c1718aab15220b5c4f388ed138224241148d7f2c1e248c46d81e11f6a32e2095c12b10b649b452485511f6600443f7832d0fe62abc0dd86610f1e044455c872d05c62a4416b83b1076623b44e0822d1afe2d9a095c85b24da29242a887ef065a1fcc5578dab137a244c4f381c88107044455c8ab100c615443fa8a7b0256292419780830f1e1fcc5578db10716396a041ca7b025629241978ab103ce044455c80630aa21fd417788012b1e3f34103906315220ea4041813705d22dc486e840b0b8e4ef434b825d06e61c5cad2811882b32c9c5b8412b80c615440888ab910024854ac786ff026e086a041cf412305018e02c8aa680bb24ac23a405980ba13e404180590a96018c55581d924be2d42031c063155e164c2738159100213e4041811104be38dc55940598256018c02e84f9010605a402c855706a61fc436281b303b246a453d880109f2020c088825f082a2a448888aa915722abc2728721149210049b681290f5e169c2d281d7070e224c44f8e730bf618ba0ebc9f31f8a17ec0dc8b5e83672aa455585930106044440084f904be14aa02cc16901060444031880109f2097c02c8aab1bd2164c29583c880b329ec27c8415152205a4041811100c6200412f8ab9155e28b455487210cb21b7420084e50252176c0d9821d143a286c02c8c490f6506ce0318aaf0dba1c8455484f9082a2a440ec81591002020c088825f15721d5c3b081b30c9e29220d9c6f9170e13f20b4c1591565018e02e812b00c61bc427c880102b20de404194890f2e044412f8ab90366152c0398aab09ce164c0b4911114f630dc6038c49121e4e420d9caa909f222742728083022204ac02e80630de2200427c825f1572158c2c985f125620b747aa406380ba13e40ac83790106044455c81d924d62aac0318ab3001226d45438e0114fd04ae16d805c80c713e40ec8aab0b26139c400805d02b20de417780830222))))) (q (q (q (q (ReplayFast.packedGroup 6 0x155c078862102ee050c09f851c81e32adc42087e30d721d9a035c00706f62dc404480dd04c20b8c090803700d60fa4078894111a614dc5a386210a3a059c09f8ff081e32dc403583e9000e0984090803706f60b7404482e901ba097417181830a3a14542a885550876285497485ad02ee008c3108d79108205c4078875483072dc403583e9000e0984090803706f60b7404482e901ba097417193bd092603a40138555028610ec50a81770c4235e44208171251203c63f1829a80d7001c1308121006e1c4438f837b06e22dc416e808905d2037412e82e31f920fbc203802701e22adc8708183277a14340a1806b142a27240bb884f0c4101ae53d82d7040a005c361852f02e6211c0358a62830708440c18ae084232aac50a8211139208bc28c884f027e08fe3108176842315442888961029605e434c8a1303ef269c6448aac81e32dc400387111f9209741f78407004e0fc41308121006e1c7c1bd82dd01120ba406e8aab05c629ec40080a11282234c7f7853718362ae431087fb02ce285400a8177027e14643f387e301e2561ca8e8aaf0d661a7c50e89b919961a0471c87d32b09059e2aa8b72824304845b882dd000e09740b383e9085e1474736877482cf0484003871116e20b7404480dd04ba0b8c7e483ef080e059c40090e1042207dc42788408423154442d9429139107de55c8aab0e3e18842618699098a284c4d3818da6362ab20b3cab702ae028446986212a150486003871106f62dc416e808905d20374555826104ba0b8c02a8167100202844a088d31fde14dc39e8b470e860b5460d8621157207dc03c950b0ff629ec20c83e9085e005428a96110d3e1f9c50e823f19961acc762812082cf001c3888b7105ba022406e82e3156e059c4fe8f2718a6211c2178ab900fe4c120b3cab70e3e2aac796814700f204fc0c68167155106361f78511139208bc42787b90c42130a0b3c419097a12c442386fb15723b1475a86988243299c5698ad1149a278c5ea40e98a2a32842498e2e81bb098412e888f27b200dc1bd8ed4800f1ed400380dd01120b745b8871d07d614542aa92e9222a03a2003c0dd155602242c392350a26059c0138717051e2d1c76e8e0d06fa2adc2eb82dd000e4454088871d0a4a33fc55c84c714c5037609080dd02cf124c242871881bb0224090923501b9048628e8f412b9103760138b71278e2f244fe851d0a3615442eb408986ee0b7436982e316e20dd4044854707a21b7438e83eb07da118c92b8a0d0a36504c29f82111752189c320919c81132dc41ba836d05ba1b4c55583a901ba25047f786cd1e9a2ae43fd8831143626140b380890b0e204c0c6871a811325043668ab905c61fec4188a1b130a287448c890d07ae29ec1af910f2162052c570805511d62ab40448a6305ea0bdc13b818d0e3a1d5c0908aa8831b113c35b856a82cf059c0c68555031d022608f814b15c201544758aad23f20c54531858b05ea486417b8277112e21c404a8089146103765b8837505ba1b4c55583a905c62adc3fb87710e3a1c6c3ab86dd0e3e0374019816702ea0f1c55c837910de286c62495190b0e145420384df0df61a623b8cab716e20dd416e86d315560ea422e83eb08c62ea455c83790a2a32845068587089e2aac3fb84c714ce29a42f894c123d9131e22787f7010632f45b58aaf15662aa439084ed0be21dc21bcc2e315722adc3fb835f0aa215544b083790d321c7c55687170b1a298c3ab8aa9098e04823bacab70ecf0124531473f8a8e3ea237dc5510cad1b765b191b28da7223c02182e32366477c9ec965b16e11b364248fee8d832e5468f41218bc213b43fd922f144226042b5856d134e3e8c31b863502423eb423690ca8d6f13b455446b3956e02843668a3915ee1b4c52946a3890a328234cce9d15591a567d18aa88cff363c55643d395aa2b3c5688abb07a625ba33cc589155919ae2f08c908cbb37a4ae7465980c62ada327c51518ca1472104ca1d04122aa2324c0a11565190e7438ab28c4b1f744fb8bfb036a06ec5248625270e4444317cc39157118964fb966313ee2fec27984f510da2ae4311c5e1187220b45588763220e2a42148c39904ba0a42214c4290a310a46168829084f31b843e887cf2da63e0c6968401254a2e3c13c95cb037640c480d888b09aa597a2ffc7350e2e1c549b9948685cf3b8437e82e6895731c425580011f3d08b6374822c8ba31f4c33c8ce68af720841bf82228a6f3fbc40985368aaf208429bd3010e2d08de3b7884b046e2102015c5ed005620b2295cf3f11c510ce3c084331df21ae40ee86c512bd148e20086610d923dd426a92a5174627e44ff81bb037a06d44aa8625089a19fc818893a858f09d41634509876a4aca27ec03b10d912ce62d8dbd1416168c13b8b9889431304ad28626892b1dfca6481ad1dfe280a23ac7dd13f231f490581bb1126338483c948c88e71d644fb8bfb13fe27149658759187a10945b4904f0d5d118644f91f109ad013e429804e88532dcc03740ab859e1c7c3e286490f8d02367e9808d01122cf2006c26104ba02ac01b845908c60032201cc5916b50fd633080f713990f9e8a6905e87c350e443343c9a5e20c4a1e2c87311b10ec68f58ba727150e8e4fb8cc913fe279485a92ab1cc23012109c097062a058404e40698a0e570403441998fea) (ReplayFast.packedGroup 6 0x1cf47a6821d143a332c06d84191d8a0f4a06dd5df07dd01ae39e82e9000e01ac1308b7101b32124050841505c6034406984310111034e5558ab928322aac3fd869f143a2a9c55587fb09ce1932068cab915563d34052808908320f4c7628b8512fd02965558ab90ff627b2035c007082a2aac4248ab90ff60b8c53d873d168e2ddc17480a1090e2f0c38e844f07da01ac1be80f3020a543c01b8de91e9a0a4c2b98989130a332c47f8a1b156608744188aaf0ebe0edc5538aa9155a2ce484e8095213d01ae20a8aab15721fec171806b006239344f68089a32a1ae2035caab15721fec64586c313da012e29d85430a9e3482003cb71014a02241bd806b0e360fac003923510b9001e052837b00d61c6c1f5845d089e037416e80f301a2193c555804b000e1d5c2c385d70d9a2ae47a687fb0ade496c41640d1814a0dec035871b07d60b742a8851b00aa04fc974406b814a0dec02580070eae022438f806b246a124c5a380d3156e161c06881111e7a2ae46c38dbe81a70224052837b00d648d416e8b4709261c7c02580070eae0154974851301a2460c06940d1956e161c4b085d71b7e35da035c2dd014a01ac28e851502723192035c71f014a0b74174840708160fa4146806b168e3b74013828901b2146402a92e901b60b7455b80a501e6012c00387570232044455c8aa901a2223c46e80370f064c1208ccab70eae2584431804315561dfc3fb8699141e28244e1893f19e216342b6804914d1036e16e92e90096001c3ab80890fde1fac82e80db0e0a1e043c184df006e197c44789610231036616e80a505d2012c003875701120b8c2a8855512c2036408c888f28fa547a08ccab7155604640b786991086282455c8bfb2a45036600a8ab70fce1f8c1248a632b0e03d2035c0070e1a1c7c052837b00961d5c0448c8f00d60414555855116c64fbc55c8f4d0ff620b450f89e50c850296174800701120b8c5b882dd014a1c3c386837d051e45ec5bb80d9080e102c013875503b605145db87730f4a1ea43d1851904161fb4121949a81b3147428a814518c902960448b7105d202940a181670a3614740ac85510aaa03620acc1591fdd059e2038167004d036606e8aab156e1fdc025896105c6285416e80070eae02242c3850d0bae2e045be845d2b6a314c20c84bf08761dfc55c80d902f220b450e8a211996269c7628637159d050e1748089000e2dc406e8aab014a0b741eb804b0eae0b8c02a92e90aaa04fc0b98ab712c2050c3fb817704ba1c4c013846b080e314c28a8b7d0832161c0c1876f0efe2acc0248a6d14de1b1c24e418388321d5c55c8a7b09da2adc3fb9523143a286c6df8b6f199623fc4c2827b155e14cc2b68665012a04945a9417786fa1c6c5e583eb0a29037606e8b5882e73fbc5b98159902e39b412e837c8287012c554413f8096001c3ab823901a72aa4068caab128204449db8ab90be231540ab82dd05c629ec5318083172a377c5248aaf065e3882052c089000e2dc4025875705c629ec0528145028e01e409f837d06aa208450a82610e262aac55b87f701a60fc4205851101a2044455c8143006e05dc2ed882d143a2aa46068a2c8287130425a865681a32adc555875701b204243b780d10b1a3c1c8ba8aed15de1c849aa40d9956e258455587f70eae29ec55c862102ee4fbc01b8781105a26344908d1681a70224003804b18a6283425f8551087600dc3bf823e814b02240038b71014a0fac38992350a39029616e80a50d9a04243ba40a580960b8c0448007014a155450a85510e36037455583712b6a1d5c55c86211e9a034c410814b156e05e4a9181f71441034e286814318a605dc5de40a58112001c5b8871b01ba2aacada802100961d5c28c81590b0e39b49de8143156e25843fb80a501a22ae4310817727de00dc3c0882d11963682068cab715561d5c0848b630ede18143f586c51566034c0688a0e814b2adc555804b000e1d5c171808701660294084876f1566034c50780d10d8a460468040d3aa421a62068c9c319e203445088a1313ca269c06984d5205d034e8af8ad081a34b7c55740a58eae2ae455b87f70d29012e00382e301a2012c5b88547141a0084011840b07d60fa406995b50a7e14ec898807928520e9405284c10c4d012e5b882e901a20364013873f0096001c3ab840708ba0b7492b8c53085a2df4ada93b925d239b49de8419086200dc5558ab7014a1fdc5e385db042a2ae4250882d25ce28741c989c3155e327c558404b80961174af940d981a2151c06c851502cf2dc41f5955881b302242a380d102420e6412e802505c62dc4aac8b5913a60fb42eb853f0a76101406c86410fdd048612e837d16e255645ac83ed10ed03462a3800701120484387870d1a360b745b8837d00d6009c5a38edd1c1a2adc068816718a6146c21891151bfe012467b41678a8e0fa405a853b0aee2e02068c5470a2a394c1f49115016a14fc29d80d1042a218c3f7406b804248d498b400785c60ba4003825d04c203745558b7100d6151c078871f0242009c506840b07d214fc29d80d302e601e48298e6d229a0fc455b90e125ce1a649e08ab1141e2abc1c9866129c10486249931881e31c54598845d141a009a035c00706f60dc45b882dd01120374130825d05c601ac38a8b3108ba0fb42318027006e28342a88555142a)) (q (ReplayFast.packedGroup 6 0x2adc4318059030a415c6b340bd81da237c0218ab9000e2a440048f511442269c50e8ccb12e2030406880eb0a42010c30882df283e119c09e8147163a02f42c38b79102e2fcc6a3834e828f14848068541083232bc485858717e504f6233845b135e2cfc3588caf05062de2068c043157203b446f800715220b6c7a88a1d1996148406080ed11be105a060c13d01a2010c55c8007028603b446f8a9105b60b7c7a8941f1442269c559902b08ce229406040d1828603b455582db14f604f40a38ae90de2068c55982c301a2268a0a3c2db14f62aac003814301da2a440a38b2110922ae467480d11439051e16d8a7b000e2a4455587ff028603b455b858d2c26283c068cccb01a1050e16d8ca4827f151c14f941e827b02846018ab682730024026854724e504de01f8a1a817b001c05e4119800e33e2088c043155600245568a491562298c5548049240e2adc4bf80a1109225545598f971e3228b2082c009000e293a06dca6300922adc4248e4e8107028455b8059154e2ac404182db01b503b60048aac81b7036c622884f0012041453d40db81061484004834714f60374082408394c602840248ab68013055c02c8aa7000e2a440888ab90aa2002465e885b1a1e1fac3f7832d01062fb41a98a7b2222036c05a8919143a3d442ed82191b0d02d60038a9114f648e47e990491551020e0048157197a0462004c551000e2a440ab87f902222ae4004808301da02d4922930914f644444758aa9186e08f453140b5810602d455440ed8aa2055c400811124be2cec05a8d168107055c40081111572154400480831676497cac74083801215440888ab902ae001c54880ed01061b048d48b9514f644441968137172a154451140ed801215440888ab902ae001c5489245261229ec88888eb01da04de55591ed143a286c48c823d1722289a076c5b103823252004cab301da002455540ed826e15440888ab9000e2a448e1820714c64f0c6304009826e15440888ab902722aa4004813d0f2e03b209ec55102ae39c416d8a6300921bc49e894db10f2384209cca490cda001c54885f109da565c5eb8a2d1c0237f47d78cab14f504de0888ab9000e2a4405a8aa91492565c6c98a2d026e17c42768dfd24dd04de2a88007162a2aaa041c157100204440418cf68233020c53140ed81da152c05a800902324f0c9e282db18c25b3c3788ced06c10466003821681db055c2a58cbd10b6020c06d8a7b190a298a06dc85b188a309c3628d0f0fe632f40038a9102ae1fe40888ab90a960c341d78c3701b631242c385c32046370c076841915622abc5168a490cc2079c6338c22820b0c340038a91020a04643cb4105800e2a4455c830d020a04666e19068820b0c341b08587145a1e3c0038a91075e1ff45568a490db2079c611801120c6246c48e87650ec622044d38229045626c441f40dd861a2aa403fc1110086001c2a380d900fe013406e8361170204140529289028e144c2eb8ff7090a0b7c9da41058a8e1bfc09b830681bb01349848dfe81b7151c28c925717ca0d8203fc0070a8e036c03f8137141a146c34b81a723ce5b8c0b140db8a8e03643828a81188e37fc05282ff06ad0366088800719a6213c3b783cb266617fc42085471e8a0ad415795c9182e4222069c4231b962d3410240d18c3628b2052c5470e7e2f6428d4033a0ae0d5c95c40078066001c0ab404b8de2384477081a9274e1c72019c033156e001e02c8007154d00ce00384151556012c0698ab90ff60b8c06882e90066028405280db1042096406c8a21134e028433f40db80662dc45ba845d1ba5036634f882d24261d5c5b882052895034e42482d90f62085442140a58bb6034c0528ab881a7001ca0e40d1800e10540448aaa8097001c20a8aab0096022633c8aa68097034400384151bd200cc0508aab05c6012c12c882109762dd44248ab90ff6034c10e869f0eae022438a40d39442269c33f40898df21fec227845d08b215ac4c28a1b043a10d474b404b8066001c20a804b011221245588fe702110226003841515562ae43fd82e314f601ac02580d11bd200cc1748aa715522ab45588a490ab2484c069897b14363a3410e84190eae0222069c7fb136e301c4c289871ade5b4c2b583f107be11bc1ec90e320ee2aba035c2dd14c5012e0688007082a00cc16e82e314c60284035884910360dfc02540d1800e10542ed8f4d014b3904424943080970284035884900962a9a035c69b0149012e0508de915162acc5578a7b171202dc5548aad149206ac0f3832f13521e4478789750e4a2d0c4d0912c80672d1c03584bb027a1cf45bb80a105c60344387837d057a1ec406980d90066130425f804a81b31c345b88007020a1e32069c007082a2aac0688b4700d612ec09e8b770e1e0df43d88ab907521c345b8873d01423d3406d83d308323332068c06b000e028420a80d301a202944208e4106ea4c945d440d181a62dc417182e916ee001c03584bb04b22d1c09e80d90e7a028420a86c307da1c74130837511a60342069cb7105c60ba45bb800700d612ec12c8b47027a036416c944b01a503660d4946d06f9034e05080070e7a1054069406b85d21cf40038b7101ba01ac01a80d881bb2dc4003841510921cf4050870d01ba034c082c43101b503761718007082a02844248b710e1a1d5c5558ab90ff6) (ReplayFast.packedGroup 6 0x16455b8009023102be02e80090ab63acc0048059156e001c67c807081531be4595405d800a298c02d8ab3000e2a4405a805d015e016c0768009015254b405e8ab910c62bc45558f4f01d656da05ec05d015254b4057805b109203d455b40a9800e2a4405a805d01da02a40218aab017a5bfc55484ed0ffe1d3490340a9816a0174057805b000a00240038a91157201fc3fe80d9155616ec054818b01a103660038a9115721ff402d80ed0bc2034205ec0ed0012001c54880431556212455b89610b1a00fc6d940af972a005405740b580ba029400a8ab1015f0d2c02d86f913b102965ca8ab08143001c5488043155621247ad8ab680bb0174002811100e1017602e8071800e2a44004800520d1017602e86f10086002400384f70efe12540d88b6110921f8c87580e880bb0024021800709ee1dfc24a86b900ba2d8202dc0a50dea016c4278cd080b7001c5488005001241a40508ab700b22a9c05286f5000a01c4360805b24d901c655c800701422adc03880050012001c548896114c604dc7a840a5814201fe55b80050ecd01ce27380ed0b12001c5488a7b0ffe4cac4c489a30ad615b431a8ab3099a11b407e8aaf0cc2234499689c507f6043c5884005800e2a4405e807303b22aac3ff80ed00fe16242738083000a005403980bd03b20b6c32c800715222aac3ff8009015e42ec24788491e9a02d2041cab120822aba03fcaa700e7001405e8073014201fc02680af0e0a0b6c05282ff188d01fe039807f000a0284590884905b6020a068c75904120ce2041c00715222ae43fe8015017a002453d90bb2222536450e8ab315621d6404188e11551020e004896080ff001c54880731642212455c87fd0142001405e82db18c501ce03f807301060b6c06c4083956e010c55580bd15622aa4004896101da16347f18ab280e701fc03980bd1572045c6b28d712b1d01fe039800715222adc3fc80bd0a8e3114642832d06a201fc0418c35157101ce55b8005017a0024039886301a204f409c8082827b2aa40038a91156e1fe40398ab9017a00244b08863000a005408b85c9027a28744e18ccb0e0200545588a2d155e273c21286cb14f615d4122413d800e34ea08bcab70012258405e800715221fe400282db016903ae50e8ccb01c7481c55440b59572001c88887970169034655c800715221fe405e8009065a0d441a380832222258405ad271016901ce05e80ed0012010c555884f00e60d1c03f8ab31552258416184ed022e268a039c84f017a002403980d1000e1fc40718705039a0714181851b0a3243ac94493b481c7010c00380e30d1e5334351851481a306bc4278043155602f43f180d101c6072a068cab70ba603b2039cab701da010c555858d109e001c54887f9017a002403985470fc6258469a9613141e284c66589a71b322aa47078b0080e7213c0218005017a002400380730b5a01f416d807f283e285408d814113fa03a2039c72f01a10016004800706a60014039841b21fa155403d8bd721aa212400b823b01a30c2c1d38c7a8183212432c4073800e2a44002804315561ffc05e80ed0012196405088491566369c545924b1bd2161c03980c111be3dfc4f18b8c8183001432c88492496161c0048da700862a2c05e80a115662aac0768ab11fc60f4a039cac31eee373a002c00517ae19640028bd7154e001c54880ed017a2ae40028bd700e6028455987fd1556178419c8a21134e051a002c00715222ae43fe8009017a03b40608a971556178416d8a7b1e42287450d8a1f1442332c4e1898513ca269c07580a1156604f40688e6f0d8a04fc7cd84f309ea139ca8d9531179a1d640878939088e09d481d8fb5000a0f340ab413f828e292a09ed52d17725832068caab1bd20342075c0ed157202f454b8aab0bc20d4c0048ab724e601642a785550cb9034600480ed157217840038a910ffa2acc19c83d3143a332cae795e70b122c2485940c185b6030455b80591b862a9a060c007222202f40688a9115721ff400480ed01420d0c55994d903b228845558f4d134e051c06040d1817a39bc041870481834b6c56140bd817a03040688757027a1be407586f106a640fc09f93c7004201dc1cf413f8352512ca0f40eb817a0304068813d0df202bc0758143027e212405e80c101a204f405780eb0df2050c5a88aab01da001c5488ab90bc22a9c2c48d99133e2fec78d926e827b1d5c711941e81a302f400380d10279055e55f858b0add04f605e80a1027a2aca075c547009a03aa0a1c649017904f606080bd01da001c548813d0286369ca29903f109229ec55c8b411442269c5a88aab154e16248664143818202f40508015027a03b40038a9102860d4437c8b1b02e22c7453d8ab9286a507c5a081dd086220f450e8a211232269c553936f010e150c61985db1556051e2c48d988287030405e813d01da2d44555813f10922ae42f08aa725fe2aba09fc0c116a22aac076967b12922a9a09ec0c1017a01342a3814301d704fc16d90270d6a122a05ec0bd15520b6c07586f9002e2adc02c8009027a106c553413d8cb2151c12040eb956e01642458351188e2a9a060caa9017b030432c8007017a034637882f8817b028455980bd155603040768aaf1fda2a9a05ec2db0182010c30880d115662ae40038a910ffa002407688df0a423d4450d8c49017a))) (q (q (ReplayFast.packedGroup 6 0x1b847b5406b80d600a2054c04f155900a6014800d006500a63c7800d009e00a45588043155a115c5488ab715561f644fc8c4913762fc455b83870086013c5568457001a2abc02c876f155627e44fb8c491d3a1c7c39581090e2e113c937830d01521f4c16f80a1283e388c218944b0dee4fb410240a9930a32042b889870cc6397a014c043155a115c55b8aaf00b200a43648c4d24de56e2014caaf0d92198402c8043155620944438059155e19843648a91014214845568457156e13cc27a830d0d9231346a78389070e27e44ff89f71892271448a8e9d0e56224c5ae88b713aa21ac0f58939193a12a43b4949100523b3c18d940d013502864b18aa8809f0014006876f00862aac02788531b520f9402c80a918a22ac455a8aaf14f62aa436480a08153089c0548853009e1dbca7e80af156102d63318665173102be0218ded02ea50e464582b526523c241f6848681531dbc006804f10a6172c6d48043155601c453d86d515522abc02c80a18cc213b459984250141029647a886b21e247d2050c987061d020e002940f156901ce4fc869b1bae278c4c3400d801a214c3b787350e2a01cc021948709b248b404196e9006e0f1cb464083801a214c636400d810601cc130876f0e6a1c5400683c7006e118c5b8400d810601cc3b7873525f61c5400680a122661a5c37e82dd06e502863b787350e2a010c91684b92865020e3b787350e2a010c03980a10dde1b14038808315561f644fb8cc9155a038c55840a18e6a1a4c616913281071dbc0398083108e0dd43b78083108e5ba439a871500e6489434b903d063e5422041c7350ede183c42580710e2a01cc0218aab0bb63d1413086a1089e1e3c9b987c70d8a1f644fc8a01189226144d38ab700b219b403f8c4d099615bc556827b024a18d42678db480ff163455640738e6a5532038c0051569018e4fb8cc91eb901763e786ab0d5224e40f68dee80b700146be83e11d310166176804326a62ada026c261077e1c1a025c00515723f345588ab5156e3c0450e8c75164501265df80338dc22aba004ca631a6628b2003c00510be0f52002c05b156603b426a80491552012c516805914f6024400288eb001225845318033041a001c5488d1d1572010c55580a1009a47a44bd897f1306332c98f8c7d13ca247c4d186eb062e3664a7885870eae207440c837f0e3e354c3ce86d1032a0bca025c0491552016c559800514c600cc02c8a7b01da001c548805d157233a450d803f156e012c5538af1014a3804555404b80b229ec07680491552001c548800900ba2ae46748a21134e016c559800514c6286c26a89610c76449c4928a1d1996444405b804b09ca134c62d81291f2237941c0824d06c901760218aab00922aa40198005001201344248de32a5a5bac0828ab1154e0224557871f26a10136076804900b62acc26a800912c20014531800715222adc22b8f368097001c7738a90806701c4026804900b2016c00280ed00862aac559804b00ba1bc40198dcb10923fec55b840b0b1a034c38f942d1342457c554405d8096001c548805b000a012402c8ab314f6298c5248aaf065e27c418c8ab680972ac4002869b0eea016453d869b000e2a440218aab0ffe012400488011092012c98f86b30dd653c43ab8aa914922abc2768bb2809b01740268ab080bb018c55b80710092016418c404d80e2010c555804900b2016c076869b00fe012c5548aa711be01ca025c04300120782024c0050012001c5488049009641a2024c04d00920bac32c404b809a0124025869b015d01360038a910092012c34d81d915561ffc0048aa707c60224041404b9562012c0388049018259ea025c049000a001c02c8a7b01da2a4437c817100962adc175945311d62abc5538a63145a1004032804d12da24248358507261648642cd9029070237ca026c05914f62ae40038a9117f6245473f92091005012e031804980b600240248ab100961be40b88fd680970124558805b15660014531805914f6001c5488a49065e01c4021804d156e27c45578faf1bb21dfc30f804b2765013603880491ada2ac2024c00514c6148402c8a7b0012001c548869b01ba012455b804d20d1016605480ed09f201640ec8aab0b12001c54887ff00ba001455880b50cd6036c55c4059800a298c02e903f145a017400280a909f240fc0df869b00b2158455584e71f5e53d4524405981a2017402c8aab210e317421887c1015a30ca02cc009000a016c054805d207e06fc068863300b22adc07684e70b1202f4a1e87570bc20c8455c40d18152016455b800709f230fa05ec0ed0b12139c0028bb109f2016c0038a91145a207c52486df00ca303ca1e897309aa1e440db85df0bc627944aa879f07061862054caa701522ac402e8547210e10c414f83270a7d02d602d8ab28153016c55980b501521a6c3688aa700ba02f40218aab00b603b42a3804d248a2adc5ef8e25081102f61a580a70a9e40447c787ee816b02a41a5805d02722a9a054c0050012001c54890690d36017400280da80bb017455380a915622aa402e80a903b22aac076805b17b62aca057caa700b22adc42481d900122a2a054c05d154e0174004805b000a001c02c8ab7015e0d3405a8ab900e21be40fe8eb31d06337c27f80d701520cac20c84bf086a0ea4209952515563d3466683d2816b) (ReplayFast.packedGroup 6 0x3bca06ec68701b9055637e8d6282a71bb410d414f8682340a022c6ed0089050e5d291aa81fb4534a79409f8692027a07dc74101f5039e4268328814f003455c40a3a7ce0372024cf5901f9010e9d7805880330cb40028f59001e298c19f8a2d00322ae404f8aa903fa010ca1081750782421c0249387156501261d48f7513ee2fec8f695251555010e0028f59001e298c19f8a2d00322ae4196833f145a027c00c938715663dd44fc89f71992072455481fd06be00fc55b82d30656421c043912323e61b0c55584190b6a4844954401980920b8c54887d913f200fc4ca8ab6801f3d64002832d14c60cfc5568a2d001e2ac40fe801915663dd44fb8bfb1992027c554896101462ae40218aab27064812051c09f155207f405380870146448c6758530814f07f419582e3075204e4548409f814e0562027cf751b3e21fc4fc89f71402168c2d08c4917f6269c87d933b23b624a200cc0051eb2053c007ca630daa0cfc51680050fb227e44fb898517f6003c00c809f02862aa40538daf0a860b8c54880e71dce113c0278aab07c602242b5414380322ab436a87d913ee33244ff89c5240e44fc0a18aab0ec635da0a1c01914c62ab436a87d913ee33245fd89ff138a0cfc002830d084a39d49038d2b15561f443e984f100860a9455c8d2312f1027e00c800f14c61b543ec89f717f627e434d800525a6027c25e843b05c6039e5488ee7007e2adc0738ab910960452073cfbd1059027e00c800f14c61b543ec89f717f60cfc5168f59000a027c55b83b115721cdc0738a911dce1382073caad0daa1f644fb8bfb0e6e28044d38cc9061a0d7c93380e70c6a18dc26481431556547c5bc8ac70521050e36a8db918721d940a98cc481cf2ab42c3951f1556481c7b38088813f00640078a63155a1b543ec89f717f627e419f8801007e0164548800d15720cc42c3964108ad006653186d50fb227e4624869b067e28b400285db12c2404c053854325a6039c00c8059156e0b8cae840198d36176c5318961000a0cfc51680a71eb2150c9698419001e2ab436a87d913fe27141d88ab90bc22aac39b809f0b0a15f45bc85bf05a23eec3e3875727de327c0898b03155d003e5318aad0daa1f6450089a713fe25544f289f90d360cfc5168f59041a001455984d502ce029c00785db2026150c553841925a63824222844b07fa004c444888b111a263c46b80e70c7a05540bf8a19003232cc39940e78b0e0224058c57d1555003e0028a63067e28b45598167014e2ab426a86d50fb228044d389ff12aa1a6c7ac832d196e36640bc858701621064969844b001e362c07385490a6a3a940448581155502c65318aad15661b543ec8a01134e32dc7ac820d067e27fc4f289551b3204b4058815302ce27dc5fd869b145a00146d7808915560b8c0218142816313540bf88d511ae2234009892d089a3794058875d0645059e55686d50fb228044d389f7199227fc4e28aa912c239d489f9127196e1d743ad81511bc9050e0a18ab882b307f419590870862512ca23854282af1614555414fa70e2ac20a3c0a720be36248a68fd1056a0af40a79086828756dca83883282731ff4418404f809e2a448b78b70809f1804b05877302721cdc309804f055a0acc38c8b4b0285013e300960b0ee604e439b8613009e4a5c38b86c30556027c74d413986be013cb0587730c26180402181470e7604e42338b350e3a1b0c155809f02ad00a603e80288273010c300960b0ee6184ca0f906902720b3c0abc0e92dcd051e300804f2c161dcc30987150e2e4fb41558143813e25a2002c00529d104fe0028ebc827b00144574139800a337209bc00504c504a60028614824b001415c4119800a2ed204fc005013d045e0028cb48223001481b4105800a0d72080c00510bd03f60028a5881eb001443240ed800a0d6a075c00506b103a6002886081bb001458740db800a219a06cc0050abd035e002855c81a7001438440d1800a1c0a060c0050e1502a60028b16809f013c038406b8a2a0fc49ee404f800a013c29a85392c161dcc3008617001a01ac9248431002e030405492970e6e104489e94ad173a421c1ac9069043e2a645308a471df62a6a060c77305fa0acc9c940a9ac160a4c30085db001a2dc4085906900b255145518a9914c2291c54d94f9210e1f6419e8a7913f227fc4fb8a0118ea2ff456b89b718924a6c4aa8bfb122a269c88b918f2322227c88f892880d70014309960b0ee61804006809f25a63e84ada871d1ca20aac43087ca809f0014b0587730c02184c006941f08ce10c47d0871d013e0aac43096e6805348cc28e400d800a00a40068ab480531cdc6ac884b198200a411b876f02920e8414093c680531cdc425876f1036492c7178dd4801b0034021878f00b200a40548aaf156e115c035804f15620b8c00286c90cc2010c555882514f64d046278dbd0fb60e341c5872b13f227fc4fb8893112e261c4e2891513aa401c0f58939193a12a47678768809f0014035804f00521dbc06085db12c2508c74c8a7b26820ea42198ba88183001403580430152115c55b800d155e00a41af80591556030427a86e1175631344fc89f7140231d41c6838b130a50b448a89a705c6445c38f863714f64d04463810901260404227856e8183010c0548457156e0034557805915562eac22989f8817b)) (q (ReplayFast.packedGroup 6 0x51ac09487e113fe271400a8e6d0e8a032c287807505b6063c181902705fe10641f684310e2a03443ab8e7b15624ce4557420f85b600a42e281f700e2018c16e91110fba27dc5fd862f1559063e03880630052192ca3581290b8a1f8450089a70b0e2acc2528aac822f17742f08ada8053083c08b82db0051045e107929f28ee045c85888210e3e1cdc094807100c6083c94f94770fc227e44db89f7199236541f8818f06b2127c568920715ed063e858882124660fa487582dd0f7500a694f8d95221e01f4858802905ba0c2428e83e906965094018818f023a052a107c2db21622084590873701ea443c03e93270e3e008408f802300e2018c17783550a32147491886530c8a43ac0a580b105ba03cc1f881290fc227dc48a8bfb13fe27944fc8985136e4444559811d00620994ae4875721ce304c3cd87990d120f2418982710d02083cae187cf0fa611b423b857082cf12240b3435b987247b4567435995d62e8c5764029904200a488743579baa0e5c3a8840d15c614721aac00b283d0d4e2a282df08050d46a38854921d610441f495af07490d36084877f1ca90d2e33d93d71a41018e16d8062867b4fbc9ed430981b21462031c07101060cf4800947512c20b74184834b06922ae4554834100c636521a5c34b01060cf4a3a900112c20b7405b8309155e2ae45548aad14f60d0454886e11b2a51ac04b809513f2280477380a109da2acc4c289a7213e12b47b78cb68697020c19e947520020b741848071069320948888961068f2abc1a1ca910dc21ff4a57434180e22eac557433dabfa01c219ac6610eb62fba199c16125810cc61979115043e0874241945c865f146428e8645090602c2195c7fb0bc22ff217dc6910d2e1b140d782fa8653009c7368519028a2082193c5db01620874192c1f7221e42c4a7d43239032207414780b11cf208720b7c21f016205bc7144219821a0c6c797821886432cf4451936f1176026a18dc1ab0e2907b61da876503da34e218cc03f26e10c3e15281a7276a087c058816f18550c1e2cf859b12610bb613087870e2d0bae49c82eb0cce21c2175c9390d561aa40f6841e858f153416342d79a0a1a32155c54d229a0aac42842adab6a00dc0ed80b0836f06dc11782ac805b00b42fe42d58ec23632169cd051d9a20b43af8de4854b1e0415242cb85961c52167c71517920b2e0d38026858f453448242c389aa0b1c70f42bd97f647647398b3885731a04344866504ee570a036c10d05d2052c03681ab043d0ade26a82b51eea326c3b08e1913f2168c2d08c49112a09cc40442b59eea2fd433742af9caa0a0c0e080b0855b070412242ab8a9a4f4a0ebc5ed0bd620a4415879f04ea49840eb823c854b06dc38a429f821a087a131c59501f2098c281429b838a02c2072c2190439035632d86552876039406a429788620fba0e0c1c10396009a115c011066a08aa0e7c69705c6073c73688211c3a1472149d3f7103607845ba4291862e1fa404d428d88161a42144c6f31dc909be2c3850284bf178412f4263856e25b20d8d0a9036200da12cc0b12ace087a126d007112d091e37391ca815f1dfc426945b015e35f20f7c4d5196e159431e4115909604541d8415f8a8a14ec5b890dd07da08bc9de4111812a21b2073c9f70cce33245e98b9e81331b843c5401994c6003c0028f59067e28b4073800f14c60cfc5168099000a2c6408880191562091c36a878f0c5a1f644ff89f712aa27145fd8cc9001a2ae40af87d10fa603dc15284610bf6348c73a415f8daa34ac6fa91b102be07bc3e784610eca56ac35741ef8d5a0a940f7800112f10266531833f145a00645588005001e0264123c419084a3624554409994c60cfc5168f59000a003c04c80e7828e2aa204cc32d14c6003c0028b191eb2044419f8019156202641498ab30d9e1f644ff89f7138a332412389bf1bea176c0af8b4f08e62ae204ccab30d9e28b41f38aa90fb227e44ff89f713ca25544e28bfb1992091c4df8df5049a00dc04c85f917ba3a7a04cc15f124a28b404c88890026112c0738b690d5e1f3c33481dd03de517c151882f15710936043815f124a125c04c88890026112c22483f101ce2da464f86af0f9e19a455781dd03de0cac14b82a30f3620bc38f8ab90f0a0b8cb4440e782be176c3ab87590eba1e4c55c83bd12f2508c07380412059026604388b7113e02643ae82a500821abc3e781dd053a0a8c195836b105e2a441e18ab8848f1f4c27686a91b2a1d6455c424583b2090e0db80b084833b9c46d423f95522a9c2728886816b1f4c05a41838bba060a11ec26f059508ee218896a8473139c7644143864a050a11bc6091b9908be01094a68453158c315411b8ac6046a08ec5630239089e2b18468843f160c555421d8afe2aaa10dd59b155508668418aaa842f444c55542118b722aaa104c5bd155508162e08aaa820f041c555410d821a2aaa089c113155507de2dd8aaa83c316fc55541db8c0e2aaa0ecc603155507363008aaa839716dc55541c58b6a2aaa0e0c5b3155506fe2d88aaa836f119455541b18c262aaa0d5c4671555069e22f8aaa8347200402c8ed2832b200402c880a8317200402c8b36830b1fec6f341838b12175200ec47b003905de199914882eb0ed412341738f9e281a001c593000505c601a877882cf254c27141598ffa) (ReplayFast.packedGroup 6 0x1044ca928f0082171400485450a2a00d459783e9210d00d600485c50a8a010401a90dd210d00d6014804100124c9c2a28e7127320b8c05285c50a2a059c32b85db229a01c4094802915721fec00c87db17fa27dc3ab8bfb2b920ce41598021a896421a004c071004201042e2800924ca421a004c231006a2ae4014800913ee2fec01085c51162064439e90b10eae1c5438b915105023fa43618165067220ac07c4035808200842e282311ec205f40d59086804300842a985c500523f1c28a8079006a2d1c88783a10502082a01ac5c50042154c28a90eb1f8e10e452b8b73026d0086118812900521f644fb8bfb0082171403180211cae023c28e923104b2002c87595c916620a0c7f493b104ca205401a803109be08a406a408f80aa023a010c23100c604a43ec89f717f6171480e910f0046008404780550a3a146491886530016052c08e803104ca572412cc757157206469178aa8811f2ae41188aa900c604a43ec89f7199227e44588ec5011e1094558408f99922fec0148041210e0f5c55484ed1d8a17c491791f318d6261c557841914c64cec3ab8665050a023ca958a2480c71714014819104ae0e845a382811032082c28e945d00c5095e0a2813b0f7e14720c8c5c5203a05f48758325032105f612c80b10c8a146207cc17d067e03e2118c2e3008103e607c91ed0ff62ffc569416594ee371c533404180e21714020921f0e3e4a7c0578b470e7a05145588aaf1a862e8a08dc7ff1521010694780710082154c2e280290236414c8048079221e2d1c0b28e5707420a0410592650e364a5411384df039a195c855821c841743ac38d418f839a061208dcab90b8a01042a9818f023600a42e290b11cae1cf49328553000a3f1c194806f04b61c5c101c757183221a20c7cab9025200a400287db13ee24545fd89f90082154c05b85c502ca44444588f21105e176c0c291ed0bee29fc2558a94830b43b405841658b8a154c1748428826f499c037411b8a2a0b84206868b27f1010694780710b8a063c02093270a8a145408d90b10e7a43742068145004e0a0438d9295044d046e28a802902360514974841116e2395a08dc515104248cc1f490268083063c2e2804121622ae41bf873d005200143ee89f717f627e4492816516ea046c20682471bf604da0b2c7fb222221a48f6875720f62a5208dc0050fba27dc6648bfb13f2261408d40418052063c0208ab9025200143ee89f719922fec4fc898502ca046e5ba8b7704062acc08d8aa908d60d7c3fd84ed245e05ac3ab82a705aa0ba44ad818513d61c52020c129005200143ee89f719922fec4fc898518fa063c2e28801221e407455c82032222047c31684f900822acc28c8653029603cc55487fb09da48bc2f8816b0ada0b54238898b0b5d010608f800500aa0ba4abb83d714c62acc17a82f704ee2aa43fd84ed245e17c48f9888702d60b54557866510da2d740208470831f00a400285c50fba27dc5fd820b21621cf40c78ab911623c8443485db0eae087438b813b05020e82105c029000a1f744fb8bfb0b8a082c0c78ab911623c842ed821d0162083e88a94ca841700a400287dd13ee2fec2e2881d221e082c55c88b1064e3c82105c29f021a43ac0c8d45d0439063e2e28b7506622ebc6d290cf043d02962e29327039a018e88a821c80530b6c0388063005237542e68357014a063ca35812928ee40043f08a01134e27dc664891513fe27944fc89851b2a02dc235839715222aa45598aad12c229ec276920509aa12b465b8093084237947c88ecf04e9063e0148dd50b9a01c4052947706ae0e5c0318aaf15722a4477386e10fc227dc5fd818f12c234ea0c7c0291baa1734a8a80a585b602920beca3123da290208dc7e113ee332449e8adb084217bc76140f9961a47b456a40d194f62ab43ee8d7b052902960148dd50e86063c08d946b1b2a17341ab839706fe01c403181290fc227dc5008cc9134e02941d48aad155e28b45598a7b15223b9c06883ad05be100c07c8ab10cc2221c0c8817d03dd064626a87e113fe27144f289f9136e11ac0c888a1108a1e549a68b5c81f303e4084419188d6326c3cf87250eae2d7442388450a6a2ac43dd80f988ba249a052c1290fc227dc48a89ff13ca27e449289b71b2a11ac53d8ab3155e2ab45488ee709aa0c4c1b2836703360a7407f80f9014a224c7d382690f41063e5d6811b823600a41cb8071031e2ae4888934913ee2fec61c8aac831f00a46ea8397222217341ab8071034e02c42ed83471571046e014811b251e37542e68357072e01c4031812906a644443f089f717f6080c55c411b9baa17341cb81a704b2173428e832f0922502a068c29514f502ce5fb868880eb48bc41685e1159d00a603880630052192c107946b0252171473687450b9a01d41a887e11402269c0fb858715662aa48af8aac80eb0b6c03a806300521714038864b041e51ac09487e11402269c4ff89c513ca173c0c880151cda1d140658b2103ee161c16e941f023602cc556818f01a208c4018814d0c3e082c12b8f1f020a2acc185827f15621c5c3ab8a7b099a2abc330810f113e366c48082c284af2094160827d0e2e1d5c41c89ff13ca2acc70f93e4846334845b1945704ae4f1a0c7d41f0efe10c49e38257046102ce06c80b30a360504598407580e2018c014864b041e)))) (q (q (q (ReplayFast.packedGroup 6 0x18f402880530bb605e40a0831e80df1d1c03c4063805200845318009001e2ab43ee8a01134e27dc48a89ff12aa27e463e8c751b2a002c34d806f15661cf43bf80a10e2e018c290820104962a4453d96e3014a023c52480b91d520eac76781e3055102e626a86e706fe0e0c41085871b3e133431e85e312963792052c6f305121a4c73681af22b22082037c84b0e8e01ba047cc7d124a2e6c206808e81431dfc38b8109069a45443799329135a06a43239086812b12dca3f408f9b2a1ffc3bf81090e2e089c12584b905620d9203cc84b1aae37ac30e8e6d0b9a0a2c14384dd0c8e1f2421b877d1e8a00dc72691ea80df0fdc3778ce280c749e4736806280c34fd4531806300c2034c7e740638e7a20841bf8b75081a147402a82fa80c31cf46ca8e6d0b9a0974117969b252a102c11340239bf64c42010c0090052298c55c8021152202fc7738aad001e002c3ee89f717f6008c2f08f21105a1d5c5d28fcd0e8e033a011c0211522002455c802914c6003c3ee89f918fa02fc00581f700461d1c37e882106fe018a010c00900161d4c07a806115621d1c5568ab90052003c36a802106561d5c174855716ea1034173406390aa0bca010c0090041018600586ef0e8e3422011c009001603d47b0400b80e22abc01180290012003c03c800b14c6365427c806315222ab45588ee70d9219843ed80a113f227fc5008115136e31f4492900f130e27144d38ab327be07bc04a833500de07a47bd817b00c101be8038e5f11f2336444b4063804600a4004800f00f2002c5318d9509f22a445568ab114f63b9c36486610fb627e44ff89f7140226dc63e900f130e271448a89a727be0034559810f03de025419a809300c2228c7bd900680472abc005877f00520024007807914c6365401182010fba27e44fb8c7d130a33245488aa9155a258477384ed240a22ac4c384190cc61eeca95844f149215cc2b58ff50b16397a011c00b001a00a4004800f00f2298c6ca96e300de1f4c27a84ed09e6008c0b1806315222aa45598a7b0db62ca404789f913fe27dc5008a2d09aa26dc63e8955122a269c69b809503de02940de85e8814b224c43581b524321a1405c80c307e214a418a844b0a3a23042c38e6a80df00a403c800b2dc6003434d8009001e298c6ca882500de008c01c816302521f6c4fc89f7140226dc63e8915134e2ab40478a91156629ec51682411a6e41e484f8fa713ae0ad4767876b091a13346a2816c811f46f4801905280df00a403c800b001a00240078d950fba27e44fb8a01130a33244d38aad15222aa44b08ab31dce090464091e9095a198c0378cb680471dfc6ca81ad29924f1c38e8023096e089a03cc071155e002c9fa81290052002400787db13f226dc0478a01134e27fc4e2807914c636545568ab31562135433083350d3a029404a8a2d05c629ec08780d116ba2ce42f1817b196d03462c790d8814b15247f782e914ae10a473685cf102e0974090820b175210b40e9406189ea19844519177200e018490c408f85c601e400593f50efe2dc45cb84311c46512c06081fb1e8a0e942a48e2680f301c4004800b27ea04a41af802914c63654400800f0fb627e44fb8a01136e31f466489a7011e2ab40528aaf15522acc61891e9129a32dc89381b500f102960048960812b1c8c6a5408f80520024007800b27ea04a43ed8a01134e27dc66489f91b2a2abc5548aad12c22acc27691e9129a32dc89388ab00f30b8c037c1511552034453d80b7012a0f140bf406380122ab2010c1f71fde03d439b882100822dd2005cab900e2018c3fd806f001600a40048801001e5064556807914c62abc54883410dc25b244fc89f714020cac4db8c7d17f6269c3ab900500420ce43118ab10f1e18944c7866127be1cc46b0402183fa008203cc00f28321fec60c8f2080c701c40148009001e002c03787dd13ee2fec0fb806300f2176c0d88aaf15223b9c1a386e120d22ff41d481f90eae0b3401083390e6e208412b83a080f301c40148005001607dc03185db00de01e45429345153501e6014806f001607dc03185db22220d0a037cab900e200a4004800f1fde03d439b806f0ff61f744fb8bfb011e20b43ab855700f22dd2047c009283201ba03ac53b08622dc2037c00b005200240fb8063215206c40fb8fef04c203d419e8737034e4fe2031c185043a02c42a4820e80172ae4038800b0e6e01bc3fd8063001200a40078a630fba27e44fb8a0118fa2fec4d3807506b62abc153882b155a401431282f305ee0dfc09788210b0e39b482a812b04ce2d7a037c1f700c6002c004802919821cdc410825707423964140828b0416147428a80d901be03845b687ab049254a2031c063157201c40fb87fb001200a40078c1900ea1d5c29b406380160024014873710422dd41cd80710082003c3ee89f71992023c57a8adb022e481c2768b070eda0b8c31c92fb00c64554875806f0a39023e00787dd13ee2fec02087fb00ea1d5c03ccb7100c7117438a4041834e087c01ac21902264fba005c00900522ae407a800b03ee39b42e7901d050201c43fd800f183201d43ab93c6801700d400480f5157200a480e88191cae0a3c5a38257028a04ec3fd851d21d6104460d800b07d201c40948ab9001e1f74a578bfd13ee44443ab8bfb2b920ce48698264806b002407a8fee8013) (ReplayFast.packedGroup 6 0x23c3c18781006e06c408980a582ae01e60d58b7080e71b6c3ec89ff13ca40ec50089a713ee2fec4fc8c7d180e26dc4b08aa9105a49fc6b48a3b1f2630c40de852a80c729ec030800100122a9c5598aaf0db61f6450089a713ee24545fd89f9180e03d455c875700e6298c031800f00f1018e0048aa71e362a4404787fb0b12018c65882d30c6d023e93c808f040a12ea03cc7610ebe1d5c36d85ed104e20ac16a802f14e623a484c807880e7000407a8ab900860b7403785e11e4101be925820503c23b6a030c001155901469fb8293040a315a000c07115720004028802900c2522c052925311622abc5588a9114c60064364866129be27e418289b7180e31f45399589037a06ec81084e52052224c5248aa92c0e051c85e40618e6e216403081c51031018e27385952da10146038800100120144a458005014a018c03080b915962c1c57f84e70cc2494c55287ff130e27e40374061a9161cdc42c925317c220640398e5700c239a205cc00100a2029403187fb291600245538aaf14f62ac453186611e65029600087370eda1c5c039c85919820bc48ab406fa9be2bfa031c859038a073419140518002216439b948b00a2494c5f088191cae39a40e2828100c30a2c94a871b2452089a028c0012916001402887dd00c22ae4000948b0012001488889f717f622c4638806323da2aec53f8ad309ce01ca031c859038a3302030d25300010146000948b000a1e3c004869b00a244443ee8ab91162014e00289f717f624544348c71154e2aa40318a7a80a31db439b885924262f24734882316ea136c39c86f7018900ee08981db043900a60048aa68003000403840218eae0c6a000cab900122a9c55986e71eea27dc5fd802100760004458963d22222a44030882d00de014c2c8805101a6051c51682db0032298c0148381033d014692e805080df27dc5fd8a9107662acc8a2830d001258f4554806f1562034c106847280df2a44379805080c32a443ab8fcd174a0146103909280030b8c010805100122a9c5598f7513ee2fec3fd80cb105a17d401d816109ce1cf44ff89c513f231f43738a7b076a228c0008ab105d601841f88e0719ce161c02f8ca914c5018639e8009154e126434881af01a6074400c89ab14c50006010803b00122a9c5598f7513ee2fec02887fb019620b40b085f514f60ed444c88bd167221ec9178aa90bb61b9c2c884e70e7a24544ff89e513f231f434d82dd019e484c00c8a630f0200dc44380011c0e5704ae5858716ba28b413a854d030e4afa000c66d07e20fcc24c88ad035e00040ce829080771cf40048ab31eea27dc5fd803b116220bc3ab8fcd0e2a1c5ca84849904fe069473480bb216100ee5598f7513ee2fec02887fb019620ba010c009154e2acc7ba89f717f627fc4f289f9180e26dc373862d10022abc20080b9004200ec8888a91228a0ecc030882d0186034405284e70bea570444f806f1f85030e7ba89f717f6451420089ff13ca27e460386e709ca49f46b7922f02b2570444f898b0b563e9c857406187662acc0048aa71eea27dc5fd9145100218b405c840113f2301c4db86e70ebe20ac16a889f00c22aa402980a509ce098c0b6909280c33324272894d2096026464084fc80772abc1718021100218b40048aa7156602e42008f7513ee2fec4ff89e513f2301c4db86e714f60ed41db803b105a018405284e70bea570444f889300df3e9c3cd827120d901862ed806e807729ec1db83b51566002455387570ebe20ac44f927900762aa406182dd014a139c53195c102d900ee2728568804320043168009154e2acc05c84011eea27dc48a8bfb13f2249460389b70dce01844178c7110621d8401d8a910042034405284e70bee02f4ae0889f0ace224c7d3816d142e41b415c826b06c503460298aa8804320c46388009154e100401080a509ce17dc05e95c1113e159c1368892804329ec554862d234e00846c081ab283e298a01dc009154e2acc7ba89f717f6200431680b9105e0b8c01d40b99eea27e460389b70dce1fec05c403b94f601845548009154e2acc7ba89f7122a2fec3ab875f0ec249e416e80c314c61fec2738d811e664a8c04c8b390076427a030c009154e10045598f7513ee33245fd89f9124a301c4db86e70c5a2004272927d23da0264ae080b9105e20c40b5876105aa176c44f88f700de3e9c0308a90819f484c174947f04762dc2065c73d0eae1c5c93c8e6906e242c2061ce69039a008410e81a7021a009a029c1cd038a008410e82e50356014a05fc1db006d02ee6fd830103a902e651e87d10f9e10045c78d2d2b8216ac3928990814b139c7b9409d8bf6025c04e408f968e0b2a03cc313130e15e41ca820d018101be0e2829b03560ba407240518e7a06dc0e28051055a069c5ba406384263b3c6934061a0da34b48788875213d01460e288208053139c2fa8fc30b2a277a010c1cd05350026004807080173d046fd400980122ab401480211b2a003c00587dd13ee33240318ab1240e2aa4037873d00a2421c205828d039e034a028c0290016002400780211b2a2ab453187dd13ee33240318ab1240e01845488aa90e7a01bc55984d50daa28044d3891513fe25544fc8c7d14f65b8c02890b10af60dfc1f882f5089a111402a9053145a030c05d81ef0d4a0902028cf610e7a13542c380cb1b3e)) (q (ReplayFast.packedGroup 6 0x24014862d0fba27e44ff89f7180e31f44c289e5154e02245588ab309ce19dc82d85030d9e0fc402e8a7b0e7a12640d782f305c62a444fd87ff04820e04227900f0cd22d5c771886d20fa178c422405d8012010c0008a63003200a431687dd13f2301c6ca8aa709ce022428183f11402269c55984cd20b632c40118ab113ee332448a8c7d00e6200424c81af05e6024c02e8a910ffe090480781830cd221b404d405d8fba27e46ca84e706be1b3c60396d3196228044d389f7199224544ff89c500ba026c497839104f609cc65d405d8d9e48140c193e3084e37e41dd805c8053008c021800114c600640398d9500122a9c5568ab11566139c42694a30d9e0dfc3ef89f9180e31f417981af0e7a126490f83f104dd008e00480011b2a010c00c806f0fba27e4603802909ce022401140938bc6024c31b409b91722ce404d85288047140c1f880730086000439e877f00461262039c071008601cc00080090185032e80791e3130d030e6ca8aa7001e1f744fc8c07155a3e1455740bb96ae0bdc057c6730ba101ce0388001132a01bc0218001003221346ca88250012003405487df13f227fc4e292c7023601cca088da90dba1d5cb30898709ce39345608e03158501ce05487df1a8227e4b30898680df02bc000404380e20b6c00080431b2a003439e80530052139c16e82f90d8a01bc0008043073a2ab2037c5891c0a0fc424c806183a2034a029c77f0212304438b81a926520fb4a0f405189ce261a021caaf0002365401484e7017a00040218d9500120222021c001109a25da000c07100022ae2020c58900a50006004800100860104028800f0fba1e3c5568aa70112014a028c0711572014402080430f1e00040048aa7155a022402987d90d8a018455782dd05f101869cf91e515624e1c52440538bc2139c3fd89f913ee28040958c07130a2fec9ae89a700e6140c2b5933b087e0f6c588405180e22ae402880050082010c3c7800100121fec5538aad011229ec53184e70bc2416c3ee934513f227dc095898700c24d743348667154101460388ab900a201043fd805300020d7cb0d82f90d8a5064a5740538082010c000800900a60144038961b15721ffc55384e7155a2abc53d85e100de52bc3388f9a80a701c455c80050f1e50643fd87dd13ee2a9c5578aad09ce4e7c2c4812b26b9014616e8a908083010c000800900a201041718053017641a406140bb85c602ea061c1c90083002402180510082014c0008a9120d202ee37e963c813f1db49c940538e6e2f4417c8f13034e5424b1696cf00a5014602880708083010c39b804100861cdc01a809f01764e5c63940bb96ea0df412e80531041027e39b8035014901460218001001201441718aa715722ab45578a910ffa027c5588d4f13ee2fec76586e505b6003c0618a62813f4e1c16d9068808307840204053840a009a028cab90002002404f800f0fba27dc5fd891500a2014c8888aa7155a2abc53d8a911562198418982410ffa3b2c98393e080a701440048001013e003c3ee89f7122a2fec4fc8c7d180e26dc021878f10020d7c5538aad155e29ec5318ab10d924f7c02983b5076e030c3e88c31147a5b4c0da80ba8187198436487dd13ee2fec4fc930714e6465c4434053a7be1b241af878f1002014c18987d1147a07acb6980bba036341c9ee83070a01014e39b882f10621d5c2ed831b25f6039410282ce80a30024000809f001e1f744fb8bfb13fe25544fc8c07136e010c3c788010d3602ec5539111018621a479080530bb614845568a7b152217b402840c3955a1ff454d827914c102ee02187370eda02e618d8b70813f0004004809f05ba2a9c8888aad155e29ec5488ab10d92353c33087fd03da52bc44389f70bd6179c2f684e909d624549f08321281a4c8204fc0430e6e1db4047c31b283d01ce2cd92d880c3139c603806080df139c61c85891b21018e27584e913f226dc90d8bce80c326142828123049d01464fc89f717f624547e984ab010e02dc09f404380e2000407a8ab90012010c39e8bd117c2244440c800f02921b140308757155a0cac02883a105161afa030c73d10322f840a487170e2a0a0473b40438086000407a8009154e2ab45598aaf15624e7c037852314c5010e00080f515720024030804317a2244436286f320d2018c3ab8db900a22a42031c73d0e2e1c544d695090931010e030800101ea2ae40048801154e2acc55786db0fb227e44ff89f7136e301c4aa8bfb008636e40378a6300e6000455c800900c22a9c5598aaf0db6010c6dc880100c603d4037800f14c6023c2f581c90db61f644fb8bfb228a027a047c6db0fb227dc5fd89ff12aa27e460389b712c201ce13c882c8087018c1868061000200245538ab3155e1b6c3ec89f717f603d455c87570ebe1d840398043001e027c548808f0ff616241b78c38813f298c55387d913ee2fec4fc8c7d0ffa3b2cb64902114e6027c7c481bd2d55010e559800115721d7c0308009154e2abc36d87d913ee2fec4fc898501ea492c02182dd00de161c54885e109ce30e4127856b1c0a441c64080ff07b621b2039cab300021d5c0318009154e2abc36d87d913ee33244b08aa91216106436186b903fa0302031c061000200245538ab3155e1b6c3ec89f717f603d455c880114f6018c6dc8e7f00de2a440078a6300e6) (ReplayFast.packedGroup 6 0x16a203ac05919922fec27691ed245e05ac8d882a71a4d0026004807080e7016459c82d518fe40ba033c05909ce032a004c009154d008e1428455007a17dc2b94009955e0024531809300461b6c55940238032008a02fc05907e900260388aa70012003c557800900ce024c37080238fba27e46038c7d2416017c0114067800201640068a7514d629dc2ce87dd261e1b8420080bd13f227fc4fb8a0102561cb43958c4f0fa613ac2748c07138a2fec48a89a7254a142c82a812f139a2d7490d8a6f1672290c8a4938714bd008e02c80230fb9017e3e986650cc6107405d4009801201c200dc059071a169c03386308013002400d8ac1149601d400c800100b21e3c3168a6515922b0c0098abb0d921f644fc803f152627fc4e289f717f603dc62488cf122a00d44e68d8105c629f201ac059023e38cc1c68edd039a313c01a80728027016436487d913fe27144fb8bfb25da03dc4fc8c49119e2554212805f09de13c464e8091139a227c26b900b00da222419f8012812301642fd94af02ba39d203ac00d159501b602c838d189e04c409a405f80b2266a00dc01b155d01260868edd0069006e3c7862d0012298c705804900b210043ec801b13f21f4c3328663136e301c624809913a2233c5ab40498002382c316878f1a222c14330801b8fb24a944fc89ff037606d40de89b7180e011c4aa8dc92052006c44489651a7a4744099819f0025011e02c8986804727e453980590fb227e462488cf136e312c91588932052221a00ec0910fb10026038800d154e008c00c80090f1e00742a6806902161f7c4fc805f007e011c54d809b0185011e011801900120074034810b0fbe27e402f803f13ee245463e8c07136e01b4024804714ba06ec8199077100a0bca024c54d0f1e026c0e6804900ea021c4f08a7880db01a417194f92b720bca02fc00100b231f460389b715fa3444539805e80d31db437b92471c2a0aaa02fc00114b6557c832903320ee47d4179847f04f62d5a00ec0590046006400e805f00d22bfc5688a8508fa3c5404e87dd13f227dc6038c4918fa2fec48a91d922e605cc0bb8b5e80d3016402f801d004600643ee89f913ee301c62489151992233c95e806915b63504547841d1e2a084c05a406980b21f744fc8c49257a233c01489f680bf00740118019270e042c3ef89f9007e017c1718a9a80bf008c00e8019270e042c3ef89f9007e002402c938702161f7c4fc89b70eda1e3c25180c90e3e3b74505818903960dfc03694f920d900a65548059199224545fd84e508fa47640b58b5d167205dc53d401d800201640118019001202dc56c8afd2a82344437094592a6e27e44ff89b7180e31f4455898712aa141c331806700be00745ab81bd05e609ec3444023800229d453b8a6d00121e3c01489f913ee128c48a80230a9a0734024905f00ea021c0028a5f1fa62982011c00100b2332448a8bfb016e29d453b8c49180e26dc533802322e605ac20e80cf041a4e1c0028a5f0dc21004034872d05723aba067ca431eb2000402c86e314ea301c20e8a7717f63324533816b189245cc48a878f016e128c4db80cf14be1004034872d03721a22034c059180e225c05a88b323a601a2067c00114ea1db405e858701921c7c76e8eaf03120dfc03695b881930c6c84340c3839a01d204dc7dd0123128c4fc4049839a14f2014cbab14d900260068071154e2abc004802900920014048809b145902be0d582968137016403280050fba27e46038c4918fa233c95e92191b3a02bc04d84eb205223ec44985a50a150246000876d151a28fc688806526f2516452d89f90dee491c70a8c0719fa388c8a682390a16420410d8072805300040248005001218b43c78a7514da29dc5328a5f0fba27e44ff89f7136e301c4aa89150eda1b844e880290dee388c5f581dd16e24c84530402988021b8451385210d36290c0148045241a106424d896512ce1b0c4a381dd08562f8c27481b92b822d72024c001012201245178ac91a6627e401f82e3152501269c3804902161f7c4fc82e30002030c54d803f15f9030e4db80c3007e53e45238a2b134a1142061c001147e0cec52d409180020024290869b0c5a1e3c53a8a6d14ca289c37084010fb227e44ff89b7180e25544e893870eda290c0148045241a106424d896521a635744a3936708560f5c042400980e22a9c0008a63001200140618afd01222bfa061c0a700b2298c004800501861f744fc89f7189231f448a8cc9257a233c064806514f61fa455480af27c5032602c8a31145211f404e80b51e29030e0009541000228fc0328098812328dc5688a8509ca02440cc40098c5a01c45538a6315724e1c004409380022ada004c00100b2012477b810b0fb2280446189f719922fec4fc8c7d180e312c0498a53146e2b440328c5f09ca05ac84b83f30011024e00080591dee042c62580490fb227dc6648bfb13fe22044fc8c49180e024c22088cf083a4d1c0dd889302d631ac14c889e80b3000402c409b80ca19f2049c99903762692045c7fd0cc21b9444391d309d20c82044c4d503ad01be0d8806e80e7161c10e406f84860874089803680bb33245fd8f1b29fd0126b17804880870a8c0a94029944e47f4521402394ca139453340098022053c064818101160f12000c0710002003401180430002298c00c80731b2a))) (q (q (ReplayFast.packedGroup 6 0x2aa44e6814d1b024fbc1748a7b009a03f205bc0231561024602c872d101209dc341403580b21b243ed89f717f627fc4e289f9006a0e24686403580b2312467d86c90cc203dcabd89cd1f8647ea009cab90126298c011930500461ef44fc93e913ee24545fd89ff138a2ac400980591892233c01f8a91006a017c6c0970280271e3c3168aa90cc2004a027c0590cc2392201cc1bf031d008e55780590046298c6ca800900721b6c59489f91892024c390818b00de00fc87d92df1c66161c5568893165227dc48a89ff13ca27e463e89b70db6209434d8a91009e0b8c02ac02b14f5013e0dd90d1206641e41f8828519c201546b98a2c8073008c0068ab28047008c55c402b805631e43cd402b9136276c76788951d421daa011c02b14c6008c049804f041a00e4048812500b22bac3ed89f913fe27dc624803f13ca2fec87d81a3153645c426a80b7018607d46de40b780b24b3a048c0590056024c0278039041a1b6c39082b7155900e6557800100b2008c316804f041a024c015878f14c6002427c86db0e42062c59489f913fe27dc4db8c4913ca2fec87d880901220e34566949f08d640bc3d08757047a27bc48081ab20f205a401c404f80b2024c011802b0f1e298c68582070fb627e44ff89f7140231244f28bfb134e43ec05b804f14a62bac54d81a322e213544ae80c31c76168405d8b5e81871c7c3938b5f029a00f2027c059016e298c01580931a161f6c4fc8c4921f626dc011800909f21c840c580c310122b341c68b5d056e0ad423a82d50bda013a05dc4d50bda52a205bc0930012008c0158a6309f22abc3168d0b0e420362011c02b0046024c05b8aeb0b1a17846f040b780fe062a011caaf00b2008c106802b0f1e04a4049806f14c61f6c4fc8c4921f638cc01f89f7122a2fec4ff89e50e422d74481823d0f360b546c080abae062a42011c09300561e3c0948a6300120304011805900561e3c0608129012601bc53187db13f2312487d8e3313ee24545fd893d0012294c44980b715a208dc2a28f5f01562a140ba9191113d02de02c8bfb09da17c499d80ce80df016439385971b79008e02c87db13f2312487d8e33007e27dc664891517f627fc4f2893d0e42062c2cb8b5d1126240c0378023047a29343cd82370a8a3d7c16a80ab1b022912011c05912b21f6c4fc89b713ee2fec4ff8881130a06ec868829923ea1f4c83c8023113d01be2f8894d00dd02ae7389123020501be02c84ed0be248bc8f688ab06664cec8f982d502223312015c0b7155e00ac559403d854a376a015c001005600f4531800909f21bdc04980ab01d203443b680d50e3e3b7410480bb02e201ba05dc7dd13f22ab4624964901762aa206ac7c326e61c52068ca63016b1f74059c9f9007e2a42055c6f7001206fc055803b288603440598edd1caa0a7a055c6f70012298cadc93870eda444405a85db03b607644f980ab006d02d60df80b121d6088a015caaf1566000402c8009007a298c34d84f9016a03a404980c502161f6c06c8dbd13f227fc4fb8a01141616842d18c7d11022fec4d3838b1492224c0dd829921a2275483c802b19c224a2062c71f0eda1c5c38a9373204a031205ac62d14c6002427c809301aa02d406cc0590fb636f44fc89b71892233c4048a49231e2b3206ac059001206fc31684f90e3e1cb439580d12b72042c627806d0b5103463b682a50636484c97d80bf01c9033e02c8cc917f605ac6358b5e81870164b24918f14a102ee02c86e10fba27e462488091c7604cc46789f7199224545fd8c7d136e2b3444985e7129a02ec3418abd05ed02ee02c8eeb192e0a9c0da8d49096605ac49a403d807a02de0538b0c807b1f740008093007a27e44fb8a011892269c55986f7016e03a434c871f0eda1f0c262818c816f002405180b38a8a1bdc9e9876d19fa491c70a9081229a4df429e40a38d36027603a8aa8813701d456a403d955e2ae45318009013a028c085869b09f2292402c8dbd0b321f6c4fc85971892233c44d890711d2224c5ae89f7122a2fec4ff8881130a31f40dd90d101360a643e990791b020bdc59c803d0bea464c5fe40a38002027453180a314b6557c06e87db01661f4c332866313f20fc414292f907fe000402a80a30fb627dc5fd89f9124a296c05b800100b2028c3ed89f7122a2fec34d800904ce0e0455180bb15e617841718a8d1b0235349ae40bb80021a6c31693bd0a3e01d456f40b780b204bc44d889311fa24cc4358391007a20341b5882f0542094204eca63001213e4049809d016b1b8c524409d8d360164396872b0fb627e46248e331136241c47489f7122a2fec4ff888118fa292404d817700b21cb43ed89f9189238cc395889b120e0b2444b88e916ba27dc48a8bfb13fe220463e81bb013608949118d8103be201459c90070bea4d7204dc1bb05320b2411281f3183e3dea039c05903161c8459489f91892202409986db127a165c04d80590316165c59489f717f64ad448a89ff13ca27e44c287210db609dc1398d5f0f361f4c331919100e6228c4ad909f11ce11541ca8313062e20ac781409b80b21f6c4fb891517f627e44db8b5d071e23941d7932122920f240f8409980b2062c3908b2913f2312440481332296165c1c78b2913fe22044f289f9136e1b6c13b82c50d121e84221822c812304cc341960704ee) (ReplayFast.packedGroup 6 0x540748ab1156629ec7e686cf023e02d42ed81bf095e004a043c09314c6006400a8b4500af1f6c4fc803f0391003e0388aad1572003c0498057041a01940438ab080af005455c800f00ae298c55980ad13f227dc6248bfb021a048455681a30bda039c95a8a7a80af024c02b90690391015e00787dd13ee2fec1068ab9019a3c04556800f00ca015c55840cd802a3f32032c015156501161d9817a80871f7450088c313fe22044fc8c490dd203bc0088043019a06540968131029d010e4fb8bfb02d20044022806516ba27dc5fd89ff11020b5459c8f010222010a032c7dd1402230c2fd8064816b1f6c03689f913ee31245fd8915021a02d2077c729058a02ac13b8c1e808b1c9c268816508f6011205ac17302ae02d2076c7db127a27e44fb8c4917f62454059817302ae2ce2032d10100b500ae03282210639002e412869b041a002c38f802a81d704340d180e7822a2ce48eb8b5c816b24f40378b5e80630434059813305aa00c200bc6cf002e039c3ef40978be6025c7ae409d965a27e4624810d13ee2fec4ff89e5013900b607e86cf0eb2047c0b08b2d13f2312408689f717f627fc4e289e50266048c01683b5115202740f38140805b00b4059c10d0266048c5ae402d82c224dc4cb802d077102b64f48b2d14a902763678759256a00c2044c5fb076604e2043c0fd00af1f744fb8bfb13fe27943678089026901062c9905b00cd00c65ae889502f21e7a00ac07100320052014cc490e923b2c02f4015801a005200bc6d502a500560388015006200a200ac17d002e02d4043817d002e0fdc00a869b005201043c781550b8e015c0538071269202744fb408782fa005c9c380b4802b01c40be8041002e00a400a80318f1e1f744fc80b9012500563778cf30a8a4f4c04380310c1a39c4163853d002a03b49be81c70169021e3778cf3006e492405a401780e200a400b8ab900932ac40248aa8802f2ae455880170052024c3c786d501f21f6a00bca631562010407885451ce200a43c780ad0daa024c07587db13ee2fec21f86d50fb627dc48a8bfb13fe220400b814d14f6292456b81e70a122d9c18b822b010e03bc51640ad816602b2078cab1015a00a4020817d01261b543c787db13f202e42a2873527de05fc97d8235278a03c4abb417fa7de2f2207cc9f90173128c55340b382fe05f2052d2d10022079487b86ae80931b5444192c8805301c455c8a63008205f405680a50172024c55387dd13f2312409189f70e6a06dc89e803703b6012410e82e30382099c01440a58092073405240ad816601c2042c1cd048a02c496981ab0a8602b45fc8084817301c4020817d016606fc01d873527de02e2059c7dd14c602cc049405780ae255c37e8e66816b0bf44d6903c808301c455c8aad016a03e455380930fba05f4336930f14c627e4624859d032a09ec6598a01134e1e3c0208db5009211e431a85db014903e607c87dd13f2312453181810126167499e418181ba00fc54940f994d603541c28a98816b01c455c80b520d205f454887dd13ee2ab45fd80e10bfe1d5c07c85db0bc2012405240278412009a05aca63012605f405a817f9e821bf4899417d801201c201cc545007105ee2fb813881974ccc16c8ba9042a046202cc0590195014602c805082f3016416b417780b20af20bac05903d905ce02c8d0482e3016446d416d80b208fa02dc059295d0006000805a8097000402540078002001a0b5c059095504ae02c812a82d3016461e4167800230220b2c0591b79058e02c83dc82bb01643a5415980b245220abc0591b0103de02c80f682a70164599415180b231320a4c00121c1051e000958e828b0164807414180b2129a09fc059189d04ee02c933a826f000487f413580b236ea099c0590bb104660008118825f00049e5412580b2584a091c059257904860009628823f01645fe411d8002559208dc0592159045e02c93f2822b01648b84113800248f2088c05924c1043e02c9190821b016487d410380b2447a080c05918e103f602c8bfe81f3016441640f580b220ba074c0010201039602c883081c3000407440df80022a3206dc00101b503760008ac881b3000458240d580022bca068c0011625033e02c836a818701641b440bb80022bf205bc059100d02ae02c8808809f0164407402380022a8a004c009155d004e0df80b0801300040118013015636540048b0515da16340c5800d160100260008ab70d92004c05d80ab14c6002427c80b7009e2bba05bc05914c6365436487db13f231247198661136e024401f89f7122a27fc4e2858d016e4b7cad08897113623f4171804d1512401c0da81eb12720c4c0d082a704a502ee00680ab80462ac40098ab914c6000455b80ab0d921f6c4fc8c4903462ab2055c0590d921f6c4fc8c490cc226dc04889f7122a2fec4ff89c500be360401f80aa816f016439585a11b79004e011800909f218b45318ab10d92004c049804f1565013602c8f7c80270034000862d0046002427c8093002602a467b804d009e4c14586404f80b219843ed89f91892233c4db872103163df463788092c0e06d4099824d159901369828b068027024c0098009016e2ae436487db13f201340df8a63007e2a440248079043d013602c86c90fb627dc5fd89ff138a198407b89f9136e31240488915006a298c548804f1c66)) (q (ReplayFast.packedGroup 6 0x4c2ed9685157100ee001876d1b2a4e1c37b80a7006a00243ee89f717f65a142ed82ae80731db437b82ae806b000437b8d12806306a4361402f8fbe27dc66494ff17f627fc4aa80030d360174072811f0276291451483b30206349a012c3af02b2043c08b401d80021db400a82df124e512c71181ab0dee06a45db401995960064549401b804a08441874019a2962b1200bc891000100463ee89f9180e1792004cab90fba27dc5fd89612d09000e0498011168a00246ca8017003a01bc3ed89f9130a312400c859309ce471c55880b704f62a4400787b3112e256402c8003184100665538017803600440048d9500320054559802f1562005c53d402f800215149e191e7000100660048d95002202a43ed89f9189204942cc85970b0e006c0178031152244244498ab113f228b44db8d9500322abc4fb8cc913fe27144f2872107f258fc2968aa88033151400c8aae80630044559402faa2a000200dc093000200440048d95005e2ab42c680310fba27e46248e350e3e006c0e8869707e22acc5028aa6803700440048d95155a006c01887dd13f2312471a871f13ee245455880db267e292401a8e4f0c1e29ec10a8b8b0752046201ac58d0fba28b450089a713ee33245548aa70c523392018c001005e00440048d950b1a2d140b2871f283e0a340308646805f00440048d950152384c016401b812600040088009005e00c45a280d30fb627e44fb8c4919922ac401a94c51c6a1c7c07d93b50d22120c00d4035800236544a280e31559007600e8ac480630024008802f0f7a27e4624802d1b2900be0008011001236545a287db13f2301c624802d03a22bec71a871f0d2e0fc49568aa6805b01fc0924029a1be0492008c00d0011002e09b81648013024c55c80090052002c54e8b0122961f72005c00900522a44559914b1659002655c8ab100021e3c01480090cda32fc0058a91154e292409b84e70dae04fc0b287db070e0e244fc89f718ea36d45fd8233087e011437280ff00ce228a005c001001232fc3c786d5000200a43ed89f717f610fc4ff89c512aa220463a80091522012452480450dca25140178a2d120e004400580a521ea2ab420c86a70a8a253c08f402980520054888804a80532ae400a80090406000439a808e804706aca0f401f8102087200dd5090e9e103a005c0050015005616d8000801300240494013800206fc00981ab034e328c918400995722abc55880090cc21b243ed89f913fe27dc4db8c49138a2fec048801515222aa4044805f001e2a9a00ac0010d921f6c4fb8bfb0cc227fc4e280f725da27e44db8c4901222804461892500122a440148aa901122ce402f88f7071204fc2c38131024e04b45569515145a031c02685270236030c0cd8c9c801f169c1c4819480132abc55c8ab10036002454885210d921f6c4fc89ff13ee31244e28bfb122a33ec00a8029003e29ea004c01b0012148406c802301a202ec00780dd01be1984364862d0fb627e44fb804709ce007e1d78bfb122a3c6c0ac8101021e22a200dc093155e2ae4558801b00122a440a38035154e18b436487db13f255ec00f871f0cc200b40428587027e29241c48063017900b600086c90fb627e46038661068a021420092a50b0e142c0d7938f027d00ae38f93ef0f91007e36487db13f226dc3308c49012227dc0b280ab159a13ec0b8401b812600243ee89f913fe27dc4e28bfb15622abc3648c491c6a2abc5588ab90e5a2a440148aac80130024049401983161c842c3806a802b011401a843f150a439c1d7932102d6051404640099522002455c8ab1006a2aba004c0390011003e06c802301a202ec06a80df023a1b2433081750fb627e44fb892517f6245461c80f502023b2c9908fd3005e22640b5808d11fa23340b1815d21e24a72004c0090125002e2c6825e80132ac45578a9115722ab43648d4f13f227fc4fb8c49138a2fec67d8028800b0bbc000c07114c6024c00a8ab30dce00545598005003200243ed89f9189200fc548800b003629ec0078137016a02dc55c871f02120bb43bf800125f602545d4400f803629ec00c80150fb627e46248ab300162a9c05988d5007e2a4450088c313ee24545fd89ff13ca01b40028d95157205cc0ab817700620b540758b39155205e45568497280e1c7c0158a2d24260b1a005c019002a1f6c4fc803f15222acc624810d13ee332448a89ff13ca01b40048005001e01bc00f889313ba006c53d80b5157200b455484ed012e002c5248009000a1f6c4fb8cc9122a27fc4f2869b01421c7c12a83a31d9e1daa00dc01900ad003e00c8009000a00543ed89f9007e2a445598c4913ee24545fd8d9505c62ae453d817302ae03ac55681bf007600f47068079053d0016038801b000a003c5318d95002a024c5588ab30d9e2cb403789f900da3124086889700ca0104553406581262ac400a8ab30036001459689f9001e298c01f8a91001200b400780151566006c0028ab114f6365400bc017155100b6016860b02bd00b600a80db0195006e0438070801f01c455c8087000a003c316801514c6024c0568065156229ec7e68aa7005a2cb419b847d00360272016c005002a2ac453d8fcd154e1b3c18c80ed005902b60568065010e001400a8ab1155229ec7e6804b165a27fc4fb89c5062102b60078545010e00140498a63001e) (ReplayFast.packedGroup 6 0x7100060b7400040038002000c0038003001e024c000800b00122bec0e88aa715661b9c00080051b2a164c001832d02a21f641bf89f90616301c21e400b8002002457d81d1000a365437e8cc301262f1458f871f21e60fc41bf8aa70b26013c507897120e5002600080090016000a004c093001a00440008093001a2acc55787210032024c0028d950d32002450740118a2e27e4624800500523652006c00d0009003e00a95fc800b0004001800500170b6cafe40058002000c002800785b6020a002c001002a444455c80930022002c00281d10de6304460581c30e3e54240a1944d0eae07ec43495191436161c6248e35003e001c0584005800a2acc5578e17012600145598aaf0e42002c4fc89f718922fec092801f00420072005c001002a2ae403d800b0026003a005c01500162ae2008c0152222012c002c00100060cb400280152bfa020c8888ab901261bdc00d8011002e304460581d1283e1c7c47983e903660c2c0c4814306fe04bc4f985db0f4d00460018015000a444455c801b004657f404180930dee0094019801100b6176c01c40258002154c03d9515283e50a428d8587069e0fa41bf82bb0d71008e00195fd00d2020a00dc001000600540498ab92bfa001400d8961001e0d24b428c1114361c7c6248e348037000c01a95fc8023001434d878f0fb227e44fb84a3006100160008003002a57f48888ab9000a004400d8cbf15622abc364866102d9006e00080832bfa006603d80138aa6507ca8a94290a36274c1a740118002000c0498ab9222257f44b0968500b6286c3628c49001e382c4ce8e34801f000400180832bfa2bec1a440058002000c04980832bfa0cb4007854d000a1bf40e88be9112206cc1858bc50e3e0dfc0978189002627ca002c003001e57f40418093002208345588aaf0d920012008c0010a9a01eca3b9471283e08d41f4853b05a20d3c2ed860d0c8218fc0158f86801f1484049800b001e00040018cbf2bf9003e5538003281a2a445588aaf155a29ec3648d4f0b3a016c4fc89f7025617ac5fd89150115002e0008003010657f457d854928e2507c1f4853b0bb65a1450e800998ea0d02002c0050fb227dc5fd89ff138a27e44928c49180e26dc5488aaf154e19845e789d119f6003c6bf805f14663f0c0cb805b02b659a2003c1d9017d000e04980050012000c0038d9500161f744fc8c49004a007a005cc1d0002005400580071b2a000c004802f003238343a0807d0035002e00280010006001c004871f2126014a003cab900161f7400380271565001e004800700161f744fb8bfb13f23124074802d002202dc55c858700460054b4285db016200040d384812a12196c32a96cf0326035a016c0010e3e1f744fb8bfb157200544348757011d007e09b80b68023307471a40078002002c0088009000600b401782470fb605944fc858718921a6400382df12ad001e016800b0006002401782470fb627e46248ab302ca161c0088699000e007a017c0010ca2302a016c00100160024001871f1822091c0088ab315721f6c013d14b1521007e00f914b1571006e0008699277a1f92008c00100120044706807d04121f92008c0010006002400d86510021008e00081cd004602c2012c71f2126014c000401f954a2a7c5238a2b00862a5200cc1090efe1c5c00f81a922a24ca2008c0012d9e2b94013851c8017002400186ef002e0bf47f4809e80130004005801900061dfc008800901821aec72a834d05062cd40894009802204a400187db13f2312400c8ab3104a002409285970b3227dc48a89ff13ca1a6c106801515222abcad8910900a9002e00c80030efe004409487db13f231240928587001200b455795b1001605242a2851480332ae40088009000604a43ed89f9189200b409285870b26006400389f70d36026c8a580250076291a012c003002204a43ed89f918921a6c00489f7005a04942c385930032001c04d820d002a00da003c0010a8a51dc71680070a2900460068ab900120044012810b0fb627dc3c780a300050096006878f00064e1c0539111185e000c34d8bfb122a47b40128a9480230024008810b0fb627e401e878f0171004601e8003001a1e3c0049387014e1f744fc89f718922fec48a802f09ce164c9c88011155e19d4028403d8002000c3b68009006a042c01e854527863b7400f403d8fb627e46248003006a1db434c871f003d00ee0028099153500de09487db22960014001869b153601cc53c4031959601d455d4025804a29fa017c0030d362b2c549802514f9007e00082df05b61c5c49381a92895002600481290fb627e46248125003e00860b3858700020b7c49381ab02dd007e00481290fb627dc5fd801d802a00046ca82df1572249c01088688027176c9ce4009800236543c7803b02161f6c4fc800900063124009801d00621c7c76e80ab002a0f3c888837f03961cec4928037157204140178f0b0bb6007a01bc0011dba072c12295df031201dc0a580f3006e06ac5db83ef0162092c20c85db019e04f201bcedd020e00dc3b68435042e07fc15f87b70d7900c600e800300761db438a871722a200c4001876d01910076000800300121db400e95df015e507a00ec08f0001004e6ca80e1018a38d2004c03b02161f6c4fb8bfb0006365400e80150012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471392 : (runProg 6 (evenMask 217) (s2471392,get4 s2471392 0) p2471392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  intro h32 h44 h58 h59 h64 h96 h100 h105 h113 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2471392 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3158,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z939,Z3863,Z939,Z939⟩,(R u36 Z1707 36),Z2409⟩,⟨⟨(R Z469 u66 66),Z3335,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1091 70),Z4068,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1935 70),(R Z2562 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3545,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u89 Z1300 89),Z4154,(R u89 Z1300 89),(R u89 Z1300 89)⟩,Z2135,Z2691⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3722,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1486,(R Z2326 u125 125),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3209 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z969,Z3885,Z969,Z969⟩,(R u36 Z1751 36),Z2429⟩,⟨⟨Z504,Z3384,Z504,Z504⟩,⟨(R u7 Z1126 7),Z4087,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1971 7),Z2606⟩,⟨⟨(R u6 Z635 6),Z3583,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1353,Z2170,Z2764⟩,⟨⟨(R Z814 u25 25),Z3759,(R Z814 u25 25),(R Z814 u25 25)⟩,(R Z1528 u96 96),Z2343,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3259 u123 123) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z999,Z4031,Z999,Z999⟩,(R u36 Z1803 36),Z2464⟩,⟨⟨Z533,Z3434,Z533,Z533⟩,⟨Z1163,Z4116,Z1163,Z1163⟩,(R u71 Z2004 71),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3632,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,(R Z2221 u123 123),(R u117 Z2786 117)⟩,⟨⟨(R Z868 u2 2),Z3786,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1572,Z2365,Z2904⟩⟩,⟨⟨⟨Z433,(R Z3313 u96 96),Z433,Z433⟩,⟨(R u117 Z1045 117),Z4049,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1889,(R u57 Z2490 57)⟩,⟨⟨Z569,Z3495,Z569,Z569⟩,⟨(R u121 (R u89 Z1252 89) 121),Z4134,(R u121 (R u89 Z1252 89) 121),(R u121 (R u89 Z1252 89) 121)⟩,(R (R Z2062 u72 72) u100 100),(R u36 Z2661 36)⟩,⟨⟨(R u7 Z706 7),Z3670,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1431,(R Z2275 u100 100),Z2815⟩,⟨⟨Z902,Z3827,Z902,Z902⟩,(R u1 Z1653 1),Z2385,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3180 u58 58) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z948 u67 67),Z3873,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1725,Z2413⟩,⟨⟨Z477,Z3351,Z477,Z477⟩,⟨(R u70 Z1099 70),Z4073,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1944 70),(R Z2567 u58 58)⟩,⟨⟨Z612,Z3563,Z612,Z612⟩,⟨Z1312,Z4162,Z1312,Z1312⟩,(R Z2142 u58 58),(R Z2698 u100 100)⟩,⟨⟨Z778,Z3737,Z778,Z778⟩,Z1491,Z2330,Z2849⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3227,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z975,Z4017,Z975,Z975⟩,Z1763,Z2433⟩,⟨⟨Z513,Z3390,Z513,Z513⟩,⟨Z1132,(R (R Z4092 u32 32) u96 96),Z1132,Z1132⟩,(R u7 Z1977 7),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3595,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1365,Z2188,Z2768⟩,⟨⟨(R u65 Z830 65),Z3763,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2351,Z2889⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3291,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1003,(R (R Z4035 u32 32) u96 96),Z1003,Z1003⟩,(R (R u36 Z1823 36) u44 44),Z2469⟩,⟨⟨(R Z551 u44 44),Z3443,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1187 u8 8) u32 32),Z4121,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u36 Z2016 36),Z2649⟩,⟨⟨(R u70 Z679 70),Z3644,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1409,Z2253,Z2791⟩,⟨⟨Z878,Z3792,Z878,Z878⟩,Z1578,Z2369,Z2909⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3317,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1060 6),Z4054,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1900 u69 69),(R u57 Z2503 57)⟩,⟨⟨Z575,Z3505,Z575,Z575⟩,⟨(R u121 (R u89 Z1260 89) 121),Z4139,(R u121 (R u89 Z1260 89) 121),(R u121 (R u89 Z1260 89) 121)⟩,(R u57 Z2072 57),Z2665⟩,⟨⟨(R u71 Z721 71),Z3696,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1453 u25 25),Z2283,(R Z2830 u53 53)⟩,⟨⟨Z911,Z3833,Z911,Z911⟩,(R u65 Z1670 65),Z2389,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R (R Z3184 u58 58) u64 64),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z953,Z3877,Z953,Z953⟩,(R (R Z1742 u66 66) u100 100),Z2418⟩,⟨⟨Z484,Z3357,Z484,Z484⟩,⟨Z1105,(R (R Z4077 u32 32) u96 96),Z1105,Z1105⟩,(R u70 Z1950 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z619,Z3569,Z619,Z619⟩,⟨Z1339,Z4166,Z1339,Z1339⟩,Z2158,(R u117 Z2736 117)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3746,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R Z1505 u32 32),Z2334,Z2860⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3234 u59 59) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z981,Z4022,Z981,Z981⟩,Z1786,Z2439⟩,⟨⟨(R Z522 u67 67),Z3413,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1146 71),(R (R Z4096 u32 32) u96 96),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z1991 71),Z2626⟩,⟨⟨(R u6 Z651 6),Z3602,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1378,(R (R Z2195 u44 44) u59 59),(R Z2777 u53 53)⟩,⟨⟨Z847,Z3773,Z847,Z847⟩,Z1549,Z2356,Z2894⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z3296,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4040,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1857,Z2477⟩,⟨⟨Z556,Z3456,Z556,Z556⟩,⟨Z1202,Z4125,Z1202,Z1202⟩,(R u36 Z2023 36),(R u36 Z2653 36)⟩,⟨⟨(R u7 Z691 7),Z3653,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1416,Z2261,Z2796⟩,⟨⟨Z886,Z3816,Z886,Z886⟩,(R Z1583 u96 96),Z2376,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z453,Z3321,Z453,Z453⟩,⟨(R u6 Z1069 6),Z4059,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1914 6),Z2544⟩,⟨⟨Z579,Z3512,Z579,Z579⟩,⟨Z1286,Z4144,Z1286,Z1286⟩,(R u57 Z2080 57),Z2675⟩,⟨⟨(R u71 Z729 71),Z3710,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u89 Z1459 89),Z2301,(R u117 Z2835 117)⟩,⟨⟨(R Z921 u3 3),Z3840,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1693,Z2394,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z3205 u122 122) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z964,Z3881,Z964,Z964⟩,Z1746,Z2422⟩,⟨⟨(R Z495 u3 3),Z3376,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1118 7),Z4082,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1962 7),(R Z2593 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3575,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1347 u59 59),(R (R Z2166 u105 105) u122 122),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3754,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1516,Z2339,(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z368,Z3246,Z368,Z368⟩,⟨Z992,Z4026,Z992,Z992⟩,(R (R Z1796 u67 67) u100 100),(R Z2459 u64 64)⟩,⟨⟨Z528,Z3424,Z528,Z528⟩,⟨(R u71 Z1153 71),(R (R Z4101 u32 32) u96 96),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1999 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3610,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1385,Z2214,(R u117 Z2782 117)⟩,⟨⟨Z858,Z3778,Z858,Z858⟩,(R Z1555 u32 32),Z2360,Z2899⟩⟩,⟨⟨⟨Z425,Z3304,Z425,Z425⟩,⟨Z1035,Z4045,Z1035,Z1035⟩,(R u117 Z1881 117),Z2484⟩,⟨⟨Z563,Z3472,Z563,Z563⟩,⟨(R (R Z1215 u72 72) u96 96),Z4130,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,Z2045,(R u36 Z2657 36)⟩,⟨⟨(R u7 Z700 7),Z3661,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1423 u96 96),(R Z2270 u100 100),Z2811⟩,⟨⟨(R Z895 u66 66),Z3823,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u1 Z1644 1),Z2381,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z460,Z3327,Z460,Z460⟩,⟨(R u6 Z1076 6),Z4063,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1921 6),Z2551⟩,⟨⟨Z590,Z3521,Z590,Z590⟩,⟨(R (R Z1294 u25 25) u58 58),Z4149,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z2117,Z2682⟩,⟨⟨Z739,Z3716,Z739,Z739⟩,Z1468,Z2311,Z2839⟩,⟨⟨Z929,Z3859,Z929,Z929⟩,Z1699,Z2399,(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3167,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,Z3864,Z942,Z942⟩,Z1710,Z2410⟩,⟨⟨(R Z471 u66 66),Z3337,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u70 Z1093 70),Z4069,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1938 70),(R Z2563 u58 58)⟩,⟨⟨(R Z602 u5 5),Z3546,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u89 Z1303 89),Z4155,(R u89 Z1303 89),(R u89 Z1303 89)⟩,(R (R Z2138 u44 44) u58 58),(R Z2694 u100 100)⟩,⟨⟨Z766,Z3724,Z766,Z766⟩,Z1487,(R (R Z2327 u105 105) u125 125),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3210 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3886,Z972,Z972⟩,(R u36 Z1752 36),Z2430⟩,⟨⟨Z506,Z3385,Z506,Z506⟩,⟨(R u7 Z1127 7),Z4088,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1973 7),Z2607⟩,⟨⟨(R u6 Z638 6),Z3589,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1356,Z2181,Z2765⟩,⟨⟨(R u65 Z821 65),Z3760,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1529 u96 96),Z2345,Z2886⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z3260 u123 123) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1000,Z4032,Z1000,Z1000⟩,(R u36 Z1812 36),Z2466⟩,⟨⟨Z538,Z3437,Z538,Z538⟩,⟨Z1170,Z4117,Z1170,Z1170⟩,Z2005,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3633,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1400 u32 32),(R (R Z2222 u105 105) u123 123),(R u117 Z2787 117)⟩,⟨⟨Z872,Z3787,Z872,Z872⟩,Z1573,Z2366,Z2906⟩⟩,⟨⟨⟨Z434,(R Z3314 u96 96),Z434,Z434⟩,⟨(R u117 Z1048 117),(R (R Z4050 u32 32) u96 96),(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u117 Z1890 117),(R u57 Z2496 57)⟩,⟨⟨Z571,Z3498,Z571,Z571⟩,⟨(R u121 (R u89 Z1255 89) 121),Z4136,(R u121 (R u89 Z1255 89) 121),(R u121 (R u89 Z1255 89) 121)⟩,(R (R Z2063 u72 72) u100 100),Z2662⟩,⟨⟨(R u71 Z714 71),Z3684,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1449 u25 25),Z2276,Z2823⟩,⟨⟨Z903,Z3828,Z903,Z903⟩,(R u1 Z1655 1),Z2386,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3181 u58 58) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z950 u67 67),Z3874,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1727,Z2414⟩,⟨⟨Z478,Z3352,Z478,Z478⟩,⟨(R u70 Z1100 70),Z4074,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1946 70),Z2579⟩,⟨⟨Z613,Z3564,Z613,Z613⟩,⟨(R Z1321 u122 122),Z4163,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R (R Z2143 u44 44) u58 58),(R Z2699 u100 100)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3739,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1499,Z2331,Z2850⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3231,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z976,Z4018,Z976,Z976⟩,(R Z1772 u3 3),Z2434⟩,⟨⟨Z516,Z3408,Z516,Z516⟩,⟨(R u71 Z1139 71),(R (R Z4093 u32 32) u96 96),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1978 7),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3596,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),(R (R Z2191 u44 44) u59 59),Z2770⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z3765,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1545,Z2353,Z2890⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3292,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1004,Z4037,Z1004,Z1004⟩,(R (R u36 Z1824 36) u44 44),Z2471⟩,⟨⟨(R Z552 u44 44),Z3445,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1189 u8 8) u32 32),Z4122,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩,(R u36 Z2017 36),(R u36 Z2650 36)⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,Z1410,Z2255,Z2792⟩,⟨⟨Z880,Z3810,Z880,Z880⟩,Z1579,Z2371,Z2910⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3318,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1063 6),Z4055,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1905,(R Z2511 u53 53)⟩,⟨⟨Z576,Z3508,Z576,Z576⟩,⟨(R u121 (R u89 Z1261 89) 121),Z4140,(R u121 (R u89 Z1261 89) 121),(R u121 (R u89 Z1261 89) 121)⟩,(R u57 Z2074 57),(R u36 Z2666 36)⟩,⟨⟨(R u71 Z723 71),Z3699,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1454 u25 25),Z2297,(R Z2832 u53 53)⟩,⟨⟨Z913,Z3835,Z913,Z913⟩,(R u65 Z1673 65),Z2390,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3198,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z954,Z3878,Z954,Z954⟩,(R (R Z1743 u66 66) u100 100),Z2419⟩,⟨⟨Z486,Z3372,Z486,Z486⟩,⟨Z1110,Z4079,Z1110,Z1110⟩,(R u70 Z1951 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z622,Z3570,Z622,Z622⟩,⟨(R (R Z1344 u25 25) u59 59),Z4167,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2161,(R u117 Z2742 117)⟩,⟨⟨Z792,Z3749,Z792,Z792⟩,Z1512,Z2335,Z2862⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3236 u59 59) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z982,Z4023,Z982,Z982⟩,Z1789,Z2450⟩,⟨⟨(R Z524 u67 67),Z3415,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1148 71),(R (R Z4098 u32 32) u96 96),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1993 71),Z2627⟩,⟨⟨(R u6 Z653 6),Z3603,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1379,(R Z2196 u59 59),(R Z2778 u53 53)⟩,⟨⟨Z849,Z3774,Z849,Z849⟩,Z1550,Z2357,Z2896⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z3298,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4041,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1863,Z2480⟩,⟨⟨Z559,Z3469,Z559,Z559⟩,⟨(R (R Z1210 u72 72) u96 96),Z4126,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,Z2025,Z2654⟩,⟨⟨(R u7 Z694 7),Z3654,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,Z2262,Z2797⟩,⟨⟨Z889,Z3817,Z889,Z889⟩,(R Z1584 u96 96),Z2377,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z454,Z3323,Z454,Z454⟩,⟨(R u6 Z1071 6),Z4060,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1915 6),Z2545⟩,⟨⟨Z580,Z3515,Z580,Z580⟩,⟨(R (R Z1291 u25 25) u58 58),Z4145,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u57 Z2081 57),Z2677⟩,⟨⟨(R u71 Z730 71),Z3712,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u89 Z1460 89),Z2302,(R u117 Z2836 117)⟩,⟨⟨(R Z924 u3 3),Z3841,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u36 Z1695 36),Z2395,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R Z3206 u122 122) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z966,Z3882,Z966,Z966⟩,(R u36 Z1747 36),Z2424⟩,⟨⟨(R Z496 u3 3),Z3378,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1120 7),Z4083,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1965 7),Z2594⟩,⟨⟨(R Z631 u69 69),Z3577,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2167 u105 105) u122 122),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3756,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,Z2340,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3247,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z993,Z4028,Z993,Z993⟩,(R (R Z1797 u67 67) u100 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z529,Z3425,Z529,Z529⟩,⟨(R u71 Z1155 71),Z4113,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z2000 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3611,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,(R (R Z2217 u105 105) u123 123),(R u117 Z2783 117)⟩,⟨⟨Z860,Z3780,Z860,Z860⟩,(R Z1558 u32 32),Z2361,Z2900⟩⟩,⟨⟨⟨Z427,Z3307,Z427,Z427⟩,⟨(R u117 Z1037 117),Z4046,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1883,Z2485⟩,⟨⟨Z565,Z3479,Z565,Z565⟩,⟨(R u121 (R u89 Z1246 89) 121),Z4131,(R u121 (R u89 Z1246 89) 121),(R u121 (R u89 Z1246 89) 121)⟩,Z2051,Z2658⟩,⟨⟨(R u7 Z701 7),Z3663,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1424 u96 96),(R Z2271 u100 100),Z2812⟩,⟨⟨(R Z896 u66 66),Z3824,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1647 1),Z2382,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z463,Z3328,Z463,Z463⟩,⟨(R u6 Z1077 6),(R (R Z4064 u32 32) u96 96),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1923 6),Z2553⟩,⟨⟨Z592,Z3522,Z592,Z592⟩,⟨(R Z1295 u58 58),Z4150,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2122,Z2684⟩,⟨⟨Z746,Z3718,Z746,Z746⟩,(R u89 Z1471 89),Z2317,Z2840⟩,⟨⟨Z931,Z3860,Z931,Z931⟩,Z1701,Z2401,(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3178,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z945 u67 67),Z3866,(R Z945 u67 67),(R Z945 u67 67)⟩,(R Z1718 u2 2),Z2411⟩,⟨⟨(R Z472 u66 66),Z3339,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1095 70),Z4070,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1940 70),(R Z2565 u58 58)⟩,⟨⟨Z609,Z3547,Z609,Z609⟩,⟨Z1307,Z4156,Z1307,Z1307⟩,(R (R Z2140 u44 44) u58 58),(R Z2696 u100 100)⟩,⟨⟨Z769,Z3733,Z769,Z769⟩,Z1488,(R (R Z2328 u105 105) u125 125),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3211,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z4015,Z973,Z973⟩,(R u36 Z1754 36),Z2431⟩,⟨⟨Z507,Z3386,Z507,Z507⟩,⟨(R u7 Z1129 7),Z4089,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1974 7),Z2610⟩,⟨⟨(R u6 Z641 6),Z3591,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u89 Z1360 89),Z2183,Z2766⟩,⟨⟨(R u65 Z824 65),Z3761,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1530 u96 96),Z2346,Z2887⟩⟩,⟨⟨⟨(R u1 Z386 1),(R Z3261 u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1001,Z4033,Z1001,Z1001⟩,(R (R u36 Z1820 36) u44 44),Z2467⟩,⟨⟨Z544,Z3439,Z544,Z544⟩,⟨Z1176,Z4119,Z1176,Z1176⟩,Z2011,Z2647⟩,⟨⟨(R u70 Z676 70),Z3635,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1403,Z2250,(R u117 Z2788 117)⟩,⟨⟨Z873,Z3789,Z873,Z873⟩,Z1575,Z2367,Z2907⟩⟩,⟨⟨⟨Z437,(R Z3315 u96 96),Z437,Z437⟩,⟨(R Z1051 u69 69),Z4052,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u117 Z1892 117),(R u57 Z2497 57)⟩,⟨⟨Z572,Z3500,Z572,Z572⟩,⟨(R u121 (R u89 Z1257 89) 121),Z4137,(R u121 (R u89 Z1257 89) 121),(R u121 (R u89 Z1257 89) 121)⟩,(R u57 Z2067 57),(R u36 Z2663 36)⟩,⟨⟨(R u71 Z717 71),Z3689,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u25 25),Z2277,Z2824⟩,⟨⟨Z905,Z3829,Z905,Z905⟩,(R u1 Z1656 1),Z2387,Z3096⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3182 u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z951,Z3875,Z951,Z951⟩,Z1736,Z2415⟩,⟨⟨Z480,Z3353,Z480,Z480⟩,⟨(R u70 Z1102 70),Z4075,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1947 70),Z2580⟩,⟨⟨Z616,Z3566,Z616,Z616⟩,⟨Z1322,Z4164,Z1322,Z1322⟩,Z2154,(R u117 Z2729 117)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3741,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1500,Z2332,Z2857⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3232 u59 59) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z977,(R (R Z4019 u32 32) u96 96),Z977,Z977⟩,Z1783,Z2435⟩,⟨⟨Z519,Z3410,Z519,Z519⟩,⟨(R u71 Z1142 71),(R (R Z4094 u32 32) u96 96),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1979,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3598,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,(R (R Z2193 u44 44) u59 59),Z2771⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z3767,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1546,Z2354,Z2891⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z3293,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨Z1006,Z4038,Z1006,Z1006⟩,(R (R u36 Z1825 36) u44 44),Z2472⟩,⟨⟨(R Z553 u44 44),Z3446,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1190,Z4123,Z1190,Z1190⟩,Z2019,Z2651⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,Z1411,Z2256,Z2793⟩,⟨⟨Z882,Z3811,Z882,Z882⟩,(R Z1581 u96 96),Z2372,Z2911⟩⟩,⟨⟨⟨Z448,Z3319,Z448,Z448⟩,⟨(R u6 Z1065 6),Z4056,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u6 Z1909 6),Z2541⟩,⟨⟨Z577,Z3509,Z577,Z577⟩,⟨(R u89 Z1263 89),Z4141,(R u89 Z1263 89),(R u89 Z1263 89)⟩,(R u57 Z2076 57),(R u36 Z2667 36)⟩,⟨⟨(R u71 Z726 71),Z3707,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u89 Z1455 89),Z2299,(R u117 Z2833 117)⟩,⟨⟨Z916,Z3837,Z916,Z916⟩,(R u65 Z1679 65),Z2392,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3199,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z962,Z3879,Z962,Z962⟩,(R Z1744 u66 66),Z2420⟩,⟨⟨Z490,Z3373,Z490,Z490⟩,⟨(R u7 Z1113 7),Z4080,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1952,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z625,Z3572,Z625,Z625⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2164 u105 105) u122 122),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3750,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,Z2336,Z2863⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3237 u59 59),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z986,Z4024,Z986,Z986⟩,(R (R Z1794 u67 67) u100 100),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z526 u67 67),Z3417,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1150 71),(R (R Z4099 u32 32) u96 96),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1994 71),Z2630⟩,⟨⟨Z656,Z3606,Z656,Z656⟩,Z1383,Z2201,(R u117 Z2780 117)⟩,⟨⟨Z854,Z3775,Z854,Z854⟩,Z1552,Z2358,Z2897⟩⟩,⟨⟨⟨Z421,Z3301,Z421,Z421⟩,⟨Z1032,Z4042,Z1032,Z1032⟩,(R (R Z1875 u5 5) u53 53),Z2482⟩,⟨⟨Z560,Z3470,Z560,Z560⟩,⟨(R (R Z1213 u72 72) u96 96),Z4128,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u36 Z2028 36),(R u36 Z2655 36)⟩,⟨⟨(R u7 Z695 7),Z3656,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,Z2265,Z2805⟩,⟨⟨(R Z892 u66 66),Z3818,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1585 u96 96),Z2378,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z457,Z3324,Z457,Z457⟩,⟨(R u6 Z1073 6),Z4061,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1918 6),Z2547⟩,⟨⟨Z584,Z3517,Z584,Z584⟩,⟨(R (R Z1292 u25 25) u58 58),Z4146,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u57 Z2083 57),Z2678⟩,⟨⟨(R u71 Z732 71),Z3713,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u89 Z1465 89),Z2304,Z2837⟩,⟨⟨Z925,Z3854,Z925,Z925⟩,(R u36 Z1696 36),Z2396,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R Z3207 u122 122) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z967,Z3883,Z967,Z967⟩,(R u36 Z1748 36),Z2425⟩,⟨⟨(R Z500 u3 3),Z3380,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1122 7),Z4084,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1967 7),Z2595⟩,⟨⟨(R Z632 u69 69),Z3578,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u89 Z1350 89),(R (R Z2168 u105 105) u122 122),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z808 1),Z3757,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1525,Z2341,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3257,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z997,Z4029,Z997,Z997⟩,(R u36 Z1800 36),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z530,Z3427,Z530,Z530⟩,⟨(R u71 Z1156 71),Z4114,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z2002 71),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z668 70),Z3613,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1390,(R (R Z2219 u105 105) u123 123),(R u117 Z2784 117)⟩,⟨⟨Z863,Z3783,Z863,Z863⟩,(R Z1559 u32 32),Z2362,Z2902⟩⟩,⟨⟨⟨Z428,Z3311,Z428,Z428⟩,⟨(R u117 Z1039 117),Z4047,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u117 Z1884 117),Z2486⟩,⟨⟨Z567,Z3488,Z567,Z567⟩,⟨(R u121 (R u89 Z1249 89) 121),Z4132,(R u121 (R u89 Z1249 89) 121),(R u121 (R u89 Z1249 89) 121)⟩,(R (R Z2059 u72 72) u100 100),(R u36 Z2659 36)⟩,⟨⟨(R u7 Z703 7),Z3665,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1426 u96 96),(R Z2273 u100 100),Z2813⟩,⟨⟨Z898,Z3825,Z898,Z898⟩,(R u1 Z1649 1),Z2383,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z466,Z3331,Z466,Z466⟩,⟨(R u70 Z1086 70),Z4066,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1924 6),Z2557⟩,⟨⟨Z596,Z3524,Z596,Z596⟩,⟨(R u89 Z1297 89),Z4151,(R u89 Z1297 89),(R u89 Z1297 89)⟩,Z2124,Z2686⟩,⟨⟨Z752,Z3719,Z752,Z752⟩,(R Z1478 u125 125),(R (R Z2323 u105 105) u125 125),Z2841⟩,⟨⟨Z933,Z3861,Z933,Z933⟩,(R u36 Z1704 36),Z2404,(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3179 u58 58) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z947 u67 67),Z3868,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1724,Z2412⟩,⟨⟨Z474,Z3341,Z474,Z474⟩,⟨(R u70 Z1097 70),Z4071,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1941 70),(R Z2566 u58 58)⟩,⟨⟨Z610,Z3550,Z610,Z610⟩,⟨Z1309,Z4157,Z1309,Z1309⟩,(R (R Z2141 u44 44) u58 58),(R Z2697 u100 100)⟩,⟨⟨Z772,Z3735,Z772,Z772⟩,Z1490,Z2329,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3225,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z974,Z4016,Z974,Z974⟩,Z1760,Z2432⟩,⟨⟨Z510,Z3388,Z510,Z510⟩,⟨(R u7 Z1130 7),(R (R Z4091 u32 32) u96 96),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1976 7),Z2613⟩,⟨⟨(R u6 Z642 6),Z3593,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u89 Z1362 89),Z2185,Z2767⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z3762,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,(R Z1531 u96 96),Z2348,Z2888⟩⟩,⟨⟨⟨(R Z391 u25 25),(R (R Z3263 u123 123) u125 125),(R Z391 u25 25),(R Z391 u25 25)⟩,⟨Z1002,Z4034,Z1002,Z1002⟩,(R (R u36 Z1821 36) u44 44),Z2468⟩,⟨⟨(R Z550 u44 44),Z3441,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1184 u8 8) u32 32),Z4120,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,Z2013,Z2648⟩,⟨⟨(R u70 Z677 70),Z3642,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1405,Z2252,Z2790⟩,⟨⟨Z875,Z3791,Z875,Z875⟩,Z1576,Z2368,Z2908⟩⟩,⟨⟨⟨Z440,(R Z3316 u96 96),Z440,Z440⟩,⟨Z1057,Z4053,Z1057,Z1057⟩,(R u117 Z1895 117),(R u57 Z2502 57)⟩,⟨⟨Z574,Z3501,Z574,Z574⟩,⟨(R u121 (R u89 Z1258 89) 121),Z4138,(R u121 (R u89 Z1258 89) 121),(R u121 (R u89 Z1258 89) 121)⟩,(R u57 Z2070 57),(R u36 Z2664 36)⟩,⟨⟨(R u71 Z720 71),Z3690,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u25 25),Z2280,(R Z2829 u53 53)⟩,⟨⟨Z907,Z3830,Z907,Z907⟩,(R u1 Z1659 1),Z2388,Z3097⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3183 u58 58),Z141,Z141⟩,⟨Z952,Z3876,Z952,Z952⟩,(R (R Z1741 u66 66) u100 100),Z2416⟩,⟨⟨Z481,Z3355,Z481,Z481⟩,⟨(R u70 Z1103 70),Z4076,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1949 70),Z2583⟩,⟨⟨Z618,Z3568,Z618,Z618⟩,⟨Z1330,Z4165,Z1330,Z1330⟩,Z2156,(R u117 Z2730 117)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3743,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R Z1502 u32 32),Z2333,Z2859⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3233 u59 59) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z979,Z4021,Z979,Z979⟩,Z1784,Z2437⟩,⟨⟨(R Z521 u67 67),Z3412,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1144 71),(R (R Z4095 u32 32) u96 96),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z1988 71),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3599,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1377,(R (R Z2194 u44 44) u59 59),(R Z2776 u53 53)⟩,⟨⟨Z845,Z3769,Z845,Z845⟩,Z1547,Z2355,Z2892⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3295,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1015,Z4039,Z1015,Z1015⟩,Z1852,Z2473⟩,⟨⟨Z554,Z3454,Z554,Z554⟩,⟨Z1196,Z4124,Z1196,Z1196⟩,(R u36 Z2022 36),Z2652⟩,⟨⟨(R u7 Z688 7),Z3652,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1415,Z2259,Z2794⟩,⟨⟨Z884,Z3813,Z884,Z884⟩,(R Z1582 u96 96),Z2374,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z451,Z3320,Z451,Z451⟩,⟨(R u6 Z1067 6),Z4057,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1912 6),Z2542⟩,⟨⟨Z578,Z3510,Z578,Z578⟩,⟨Z1269,Z4143,Z1269,Z1269⟩,(R u57 Z2078 57),Z2674⟩,⟨⟨(R u71 Z727 71),Z3708,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,Z2300,(R u117 Z2834 117)⟩,⟨⟨(R Z919 u3 3),Z3839,(R Z919 u3 3),(R Z919 u3 3)⟩,(R (R Z1687 u105 105) u113 113),Z2393,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3200,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z963,Z3880,Z963,Z963⟩,(R (R Z1745 u66 66) u100 100),Z2421⟩,⟨⟨Z493,Z3375,Z493,Z493⟩,⟨(R u7 Z1116 7),Z4081,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1958,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3574,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1346 u25 25) u59 59),(R Z2165 u105 105),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3752,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,Z2337,Z2865⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3245,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z987,Z4025,Z987,Z987⟩,(R (R Z1795 u67 67) u100 100),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z527,Z3422,Z527,Z527⟩,⟨(R u71 Z1152 71),(R (R Z4100 u32 32) u96 96),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1997 71),Z2639⟩,⟨⟨(R u70 Z661 70),Z3608,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1384,Z2203,(R u117 Z2781 117)⟩,⟨⟨Z856,Z3776,Z856,Z856⟩,Z1553,Z2359,Z2898⟩⟩,⟨⟨⟨Z424,Z3302,Z424,Z424⟩,⟨(R u117 Z1034 117),Z4044,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1879,Z2483⟩,⟨⟨Z562,Z3471,Z562,Z562⟩,⟨(R (R Z1214 u72 72) u96 96),Z4129,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R Z2035 u8 8),Z2656⟩,⟨⟨(R u7 Z697 7),Z3658,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1422 u96 96),Z2268,Z2806⟩,⟨⟨(R Z894 u66 66),Z3820,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1640,Z2379,Z3052⟩⟩,⟨⟨⟨Z459,Z3325,Z459,Z459⟩,⟨(R u6 Z1074 6),Z4062,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1920 6),Z2548⟩,⟨⟨Z586,Z3519,Z586,Z586⟩,⟨(R (R Z1293 u25 25) u58 58),Z4147,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2086,Z2680⟩,⟨⟨Z735,Z3715,Z735,Z735⟩,(R u89 Z1466 89),Z2306,Z2838⟩,⟨⟨Z928,Z3858,Z928,Z928⟩,Z1698,Z2398,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z3208 u125 125),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z968,Z3884,Z968,Z968⟩,(R u36 Z1749 36),Z2427⟩,⟨⟨Z503,Z3382,Z503,Z503⟩,⟨(R u7 Z1124 7),Z4086,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1968 7),Z2600⟩,⟨⟨Z633,Z3579,Z633,Z633⟩,(R u89 Z1351 89),(R Z2169 u122 122),Z2753⟩,⟨⟨(R u1 Z811 1),Z3758,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1526,Z2342,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z3258 u123 123) u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z998,Z4030,Z998,Z998⟩,(R u36 Z1802 36),Z2463⟩,⟨⟨Z532,Z3433,Z532,Z532⟩,⟨Z1158,Z4115,Z1158,Z1158⟩,(R u71 Z2003 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3620,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,(R (R Z2220 u105 105) u123 123),(R u117 Z2785 117)⟩,⟨⟨(R Z866 u2 2),Z3784,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1571,Z2363,Z2903⟩⟩,⟨⟨⟨Z431,(R Z3312 u96 96),Z431,Z431⟩,⟨(R u117 Z1043 117),Z4048,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u117 Z1886 117),Z2487⟩,⟨⟨Z568,Z3491,Z568,Z568⟩,⟨(R u121 (R u89 Z1251 89) 121),Z4133,(R u121 (R u89 Z1251 89) 121),(R u121 (R u89 Z1251 89) 121)⟩,(R (R Z2060 u72 72) u100 100),Z2660⟩,⟨⟨(R u7 Z704 7),Z3666,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,(R Z2274 u100 100),Z2814⟩,⟨⟨Z900,Z3826,Z900,Z900⟩,(R u1 Z1650 1),Z2384,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3333,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1089 70),Z4067,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1925 6),Z2560⟩,⟨⟨Z599,Z3539,Z599,Z599⟩,⟨(R u89 Z1298 89),Z4152,(R u89 Z1298 89),(R u89 Z1298 89)⟩,Z2126,Z2688⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3721,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1481,(R (R Z2325 u105 105) u125 125),(R u117 Z2843 117)⟩,⟨⟨Z937,Z3862,Z937,Z937⟩,(R u36 Z1705 36),Z2406,(R u57 Z3124 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471392 ok2471392)
