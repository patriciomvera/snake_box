import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 15906218149) (lf 126458199326806) (lf 15906218149) (lf 15906218149)) (lf 12101532530700077023240) (lf 129757943210148)) (node (node (lf 47830836387863) (lf 3195205) (lf 47830836387863) (lf 47830836387863)) (lf 101167217803412) (lf 14966972619) (lf 9150666052579047833768)) (node (node (lf 2214846491) (lf 3506545) (lf 2214846491) (lf 2214846491)) (lf 103916399665309) (lf 119311441764553) (lf 13577312605488510992432)) (node (node (lf 125905692598437) (lf 125356405981236) (lf 125905692598437) (lf 125905692598437)) (lf 9445602263833815416992) (lf 69825498701855) (lf 208915598884924))) (node (node (node (lf 368669) (lf 3178773) (lf 368669) (lf 368669)) (node (lf 11745452199) (lf 138553498501216) (lf 11745452199) (lf 11745452199)) (lf 8560262138234951729288) (lf 15503777959)) (node (node (lf 101715631349909) (lf 3342667) (lf 101715631349909) (lf 101715631349909)) (lf 136902151184565) (lf 114912858317001) (lf 68726792429645)) (node (node (lf 14966579355) (lf 3441021) (lf 14966579355) (lf 14966579355)) (lf 9298023808193998979228) (lf 136904298930329) (lf 132506789224625)) (node (node (lf 126455112851618) (lf 2031736) (lf 126455112851618) (lf 126455112851618)) (lf 55531042021443) (lf 140202833862863) (lf 14093884496544365527102))) (node (node (node (lf 1812127763) (lf 3277089) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 139654889193596) (lf 97318524526761) (lf 97318524526761)) (lf 1679437) (lf 66527500738633)) (node (node (lf 102815008792731) (lf 3391835) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124558541550665770) (lf 5704933395) (lf 139104396091597)) (node (node (lf 106113677893785) (lf 109961363914776) (lf 106113677893785) (lf 106113677893785)) (lf 864796144299262110) (lf 999920078253801626) (lf 2040039)) (node (node (lf 101716705222821) (lf 116561118134336) (lf 101716705222821) (lf 101716705222821)) (lf 1026932878649893058) (lf 193520556703776) (lf 141304358904001))) (node (node (node (lf 86321931657363) (lf 3506485) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 15906611405) (lf 136904835915945)) (node (node (lf 2214830101) (lf 3506533) (lf 2214830101) (lf 2214830101)) (lf 33539064504349) (lf 120960776315028) (lf 16175194319)) (node (node (lf 93469629776035) (lf 119858042454056) (lf 93469629776035) (lf 93469629776035)) (lf 141300197744825) (lf 139103322218653) (lf 16711884985)) (node (node (lf 12550774955) (lf 131954818023496) (lf 12550774955) (lf 12550774955)) (lf 127007083520195) (lf 6778806339) (lf 9482770504547611443392)))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 139652339056726) (lf 3288719399) (lf 3288719399)) (lf 119311039013063) (lf 57731273482311)) (node (node (lf 118208171548823) (lf 3227975) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542185) (lf 16040845519) (lf 16040681643)) (node (node (lf 2080595991) (lf 3473779) (lf 2080595991) (lf 2080595991)) (lf 106115557138605) (lf 136904298930391) (lf 132507192107241)) (node (node (lf 1026915284316102818) (lf 138550545711156) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 5033746499) (lf 69825364451359) (lf 141304224522429))) (node (node (node (lf 1417373) (lf 3211543) (lf 1417373) (lf 1417373)) (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (lf 1486230763086635074) (lf 66527500755045)) (node (node (lf 6789122479188201341064) (lf 3375445) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 132506252353743) (lf 16175177957)) (node (node (lf 8191210140627843104918) (lf 3359103) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956079) (lf 9150593986187843240088) (lf 8892402629997261095088)) (node (node (lf 31339370061861) (lf 109963645616186) (lf 31339370061861) (lf 31339370061861)) (lf 55531042086981) (lf 122610245099679) (lf 17249067231))) (node (node (node (lf 10134659219) (lf 3424553) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 5436448837) (lf 66528037642281)) (node (node (lf 120409073885339) (lf 3318163) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 6107586627) (lf 9298240007367613317292)) (node (node (lf 864779649745649816) (lf 125354526933016) (lf 864779649745649816) (lf 864779649745649816)) (lf 1144019321196232862) (lf 123709890977997) (lf 1892567)) (node (node (lf 8560118009301034123428) (lf 125357211287616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 123710025179297) (lf 141304224751809))) (node (node (node (lf 117108525670547) (lf 3440955) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834773) (lf 5436465223) (lf 132506789388457)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (lf 35738221977645) (lf 52232641372183) (lf 140203907735759)) (node (node (lf 55528894275619) (lf 131952670539816) (lf 55528894275619) (lf 55528894275619)) (lf 106115557171377) (lf 8265136760400524181660) (lf 136904835801273)) (node (node (lf 12550758563) (lf 117661971955796) (lf 12550758563) (lf 12550758563)) (lf 127008023044291) (lf 1876069) (lf 3219847)))) (node (node (node (node (lf 40134926082057) (lf 3293453) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449468971) (lf 131956025983066) (lf 7449468971) (lf 7449468971)) (lf 119311039013061) (lf 13208364209916567371846)) (node (node (lf 18143619768341) (lf 3424585) (lf 18143619768341) (lf 18143619768341)) (lf 66524279119913) (lf 62128917192783) (lf 15839346858)) (node (node (lf 6375596055) (lf 3449251) (lf 6375596055) (lf 6375596055)) (lf 139101174472861) (lf 123709622493385) (lf 132507192074449)) (node (node (lf 56627600613411) (lf 1638472) (lf 56627600613411) (lf 56627600613411)) (lf 13356277955) (lf 105785658228184424664121374) (lf 140754468700348))) (node (node (node (lf 148439304618014) (lf 3522841) (lf 148439304618014) (lf 148439304618014)) (node (lf 35737416622121) (lf 136354877866086) (lf 35737416622121) (lf 35737416622121)) (lf 13893214411) (lf 62129454243913)) (node (node (lf 7969822190145161576584) (lf 3490133) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864792845361676440) (lf 132506252353737) (lf 16980484325)) (node (node (lf 53330676293661) (lf 3473791) (lf 53330676293661) (lf 53330676293661)) (lf 11732417495893935505438) (lf 12765696389844703002698) (lf 1007715)) (node (node (lf 57728186064937) (lf 123157785346106) (lf 57728186064937) (lf 57728186064937)) (lf 125907571876035) (lf 9371954918370892693662) (lf 17114587327))) (node (node (node (lf 1220629) (lf 3244331) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 13758980293) (lf 132506789404901)) (node (node (lf 120409073868947) (lf 3440993) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637210) (lf 1531270608053633044) (lf 62129856897071)) (node (node (lf 1335331) (lf 139648178307096) (lf 1335331) (lf 1335331)) (lf 11806208975238779568176) (lf 139103053766869) (lf 8121024568)) (node (node (lf 8560118009301034107016) (lf 138551351017536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151028807) (lf 123709622460577) (lf 141303956250849))) (node (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (lf 11363446580124630417428) (lf 7449731147) (lf 136905372803273)) (node (node (lf 10805813397) (lf 3309933) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 1540282755446259734) (lf 17114718415)) (node (node (lf 55528894341157) (lf 1474612) (lf 55528894341157) (lf 55528894341157)) (lf 141300197728433) (lf 1826911) (lf 8389615675)) (node (node (lf 11879686315) (lf 126458065109076) (lf 11879686315) (lf 11879686315)) (lf 1035945575865442498) (lf 13134568226422340206628) (lf 3326211)))) (node (node (node (node (lf 110512261243017) (lf 3244303) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702699) (lf 125359358771296) (lf 11879702699) (lf 11879702699)) (lf 119311039013001) (lf 15638257863)) (node (node (lf 88520954929301) (lf 3162443) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023577) (lf 62128917192777) (lf 62129722662989)) (node (node (lf 12819112095) (lf 3219847) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401697964) (lf 119311307448473) (lf 132507057856721)) (node (node (lf 127004935774371) (lf 1835104) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 123710025195679) (lf 69826438225983))) (node (node (node (lf 13825851550) (lf 3277083) (lf 13825851550) (lf 13825851550)) (node (lf 62125695672361) (lf 138554572243056) (lf 62125695672361) (lf 62125695672361)) (lf 13893198019) (lf 57731273269289)) (node (node (lf 50031738740763) (lf 3424599) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 1080987069898653896) (lf 16980484269)) (node (node (lf 106113677910173) (lf 98966247473176) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117039) (lf 121510733373595) (lf 811059)) (node (node (lf 97318121824421) (lf 136351925076026) (lf 97318121824421) (lf 97318121824421)) (lf 125907840344261) (lf 193520556818512) (lf 141304359002353))) (node (node (node (lf 46732801155093) (lf 3375413) (lf 46732801155093) (lf 46732801155093)) (lf 1080969475564880044) (lf 14832771277) (lf 136905372803303)) (node (node (lf 1286173) (lf 3375461) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 121510599237781) (lf 69826438291503)) (node (node (lf 6644129827) (lf 105564391079976) (lf 6644129827) (lf 6644129827)) (lf 106115691421881) (lf 123709890928845) (lf 17249018073)) (node (node (lf 102816082665643) (lf 119860189937736) (lf 102816082665643) (lf 102816082665643)) (lf 12027664488512367419458) (lf 9445746397716005126304) (lf 9482770506747171700960))) (node (node (node (lf 954862087250813074) (lf 3522881) (lf 954862087250813074) (lf 954862087250813074)) (lf 103916265447573) (lf 14027448523) (lf 9150666052579048063176)) (node (node (lf 14832345237) (lf 3408241) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 122609976533143) (lf 62129856946281)) (node (node (lf 99517413499043) (lf 116560312827956) (lf 99517413499043) (lf 99517413499043)) (lf 9445602264933595545776) (lf 53332690001999) (lf 13946306041455445753914)) (node (node (lf 11879686309) (lf 139652204838996) (lf 11879686309) (lf 11879686309)) (lf 57729796874311) (lf 130307766132901) (lf 3482023))))) (node (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 15906349229) (lf 131955757547606) (lf 15906349229) (lf 15906349229)) (lf 12101532530700077006856) (lf 127558718357668)) (node (node (lf 1252017190694215698) (lf 3227973) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 103366241058964) (lf 16040714443) (lf 16040960203)) (node (node (lf 2214846487) (lf 3359091) (lf 2214846487) (lf 2214846487)) (lf 139100906021045) (lf 136903762043093) (lf 13577312605488510795824)) (node (node (lf 125906229469349) (lf 126455917625396) (lf 125906229469349) (lf 125906229469349)) (lf 4765294659) (lf 52232909938767) (lf 1711436586065690684))) (node (node (node (lf 630813) (lf 3227925) (lf 630813) (lf 630813)) (node (lf 12819226795) (lf 139653010145376) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769480) (lf 1071984270166769830)) (node (node (lf 119307817394325) (lf 3178833) (lf 119307817394325) (lf 119307817394325)) (lf 101716973658265) (lf 132505178595533) (lf 68726792429613)) (node (node (lf 12819095703) (lf 3473789) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 136903761928345) (lf 141303419117745)) (node (node (lf 126455515512999) (lf 2064508) (lf 126455515512999) (lf 126455515512999)) (lf 46734412161093) (lf 140202833862815) (lf 1720444884026638398))) (node (node (node (lf 3422740499) (lf 3309863) (lf 3422740499) (lf 3422740499)) (lf 106114751783085) (lf 5436448843) (lf 66527500738601)) (node (node (lf 120407194837147) (lf 3440987) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550665754) (lf 6107619411) (lf 139104396091565)) (node (node (lf 123705863938201) (lf 116558433779736) (lf 123705863938201) (lf 123705863938201)) (lf 1144019871287689390) (lf 120960977551514) (lf 2040023)) (node (node (lf 128104984289445) (lf 117660629778496) (lf 128104984289445) (lf 128104984289445)) (lf 1026937276696404162) (lf 141302345490653) (lf 141304358772929))) (node (node (node (lf 99516071190675) (lf 3522869) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 8707854109071898132676) (lf 128108608430249)) (node (node (lf 4093911069) (lf 3539301) (lf 4093911069) (lf 4093911069)) (lf 68723570860085) (lf 118761551593620) (lf 16175194287)) (node (node (lf 1351717) (lf 123156577386536) (lf 1351717) (lf 1351717)) (lf 106115691323553) (lf 139103053717709) (lf 141303956185305)) (node (node (lf 102816082649251) (lf 136352864600136) (lf 102816082649251) (lf 102816082649251)) (lf 118211393167559) (lf 6778806307) (lf 3162371)))) (node (node (node (node (lf 1597603) (lf 3195149) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 123159932829786) (lf 4228259887) (lf 4228259887)) (lf 128107132035271) (lf 61029942616135)) (node (node (lf 117658348617879) (lf 3342663) (lf 117658348617879) (lf 117658348617879)) (lf 35737953542169) (lf 8781650092566125297862) (lf 15973843146)) (node (node (lf 4228112411) (lf 3506547) (lf 4228112411) (lf 4228112411)) (lf 106115557138589) (lf 123709622509721) (lf 132507192107217)) (node (node (lf 1026919682362613922) (lf 139650057355316) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 6644359235) (lf 69825364418639) (lf 139104127525053))) (node (node (node (lf 1679517) (lf 3227927) (lf 1679517) (lf 1679517)) (node (lf 16040583343) (lf 138553766936676) (lf 16040583343) (lf 16040583343)) (lf 1486237360290627659) (lf 57731273498697)) (node (node (lf 7969714099905612644488) (lf 3391829) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184553) (lf 123709085556937) (lf 16980517101)) (node (node (lf 1318945) (lf 3383707) (lf 1318945) (lf 1318945)) (lf 69823350956063) (lf 9150562459341049888920) (lf 9445818464107209818288)) (node (node (lf 57727649128485) (lf 116560715481146) (lf 57727649128485) (lf 57727649128485)) (lf 11953940561512800755778) (lf 140202699612367) (lf 17249067199))) (node (node (node (lf 10403094675) (lf 3522857) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 7315529805) (lf 62129453998121)) (node (node (lf 102815008776339) (lf 3342687) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 1744981) (lf 1957999)) (node (node (lf 1008894837821505688) (lf 126454038577176) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1581121) (lf 139103322218715) (lf 139654621610198)) (node (node (lf 8560081976655523119240) (lf 126456722931776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47833655337027) (lf 123710025113761) (lf 141304224686305))) (node (node (node (lf 117110136283283) (lf 3506491) (lf 117110136283283) (lf 117110136283283)) (lf 33538930286613) (lf 6376005711) (lf 136904835899593)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (lf 68723839311925) (lf 1540282755446358086) (lf 140203907735727)) (node (node (lf 29140078370853) (lf 136350717116456) (lf 29140078370853) (lf 29140078370853)) (lf 106115557171361) (lf 9298167940976811344028) (lf 1153058409375531192)) (node (node (lf 837765199746654370) (lf 119860995244116) (lf 837765199746654370) (lf 837765199746654370)) (lf 1035941177416278210) (lf 59930162520133) (lf 3227907)))) (node (node (node (node (lf 145138219417609) (lf 3326221) (lf 145138219417609) (lf 145138219417609)) (node (lf 4228243495) (lf 136354072559706) (lf 4228243495) (lf 4228243495)) (lf 128107132035269) (lf 13208364209916567371814)) (node (node (lf 10330428900450345598996) (lf 3457353) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279119897) (lf 53331750395977) (lf 15973564586)) (node (node (lf 6375858207) (lf 3162491) (lf 6375858207) (lf 6375858207)) (lf 139100905971885) (lf 136904298930389) (lf 132507192074417)) (node (node (lf 56628003282983) (lf 1736788) (lf 56628003282983) (lf 56628003282983)) (lf 13624713411) (lf 123710025195735) (lf 139104060407996))) (node (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (node (lf 62125695688745) (lf 138553901154406) (lf 62125695688745) (lf 62125695688745)) (lf 120410282221763) (lf 62129454243881)) (node (node (lf 7969822190145161560200) (lf 3539285) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116998273120764056) (lf 1008921229322191048) (lf 15906676941)) (node (node (lf 53330676293657) (lf 3506559) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405487) (lf 12765696389844703002650) (lf 1007699)) (node (node (lf 89464347826477860678582308) (lf 125356808634426) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125907840311491) (lf 9371950412022486253726) (lf 140203773386943))) (node (node (node (lf 29138736029715) (lf 3260715) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 14832738507) (lf 136904835916005)) (node (node (lf 837756402579759250) (lf 3473761) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 1531270608053633044) (lf 69826572574799)) (node (node (lf 2617548835) (lf 98967321215016) (lf 2617548835) (lf 2617548835)) (lf 11806208975238779568160) (lf 121510733455517) (lf 991288)) (node (node (lf 1400875) (lf 139650862661696) (lf 1400875) (lf 1400875)) (lf 56630687899719) (lf 9445746397716005191888) (lf 141303956250817))) (node (node (node (lf 117110136348821) (lf 3375425) (lf 117110136348821) (lf 117110136348821)) (lf 11363464594523139899412) (lf 6375989319) (lf 136905372803241)) (node (node (lf 12684894365) (lf 3285391) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 12617996332616565440534) (lf 17114718383)) (node (node (lf 95119098552483) (lf 102266661453876) (lf 95119098552483) (lf 95119098552483)) (lf 141300197728417) (lf 53332690034775) (lf 8523833435)) (node (node (lf 11611234469) (lf 131955623329876) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 13134550210374361710628) (lf 3350935)))) (node (node (node (node (lf 11275534473) (lf 3260687) (lf 11275534473) (lf 11275534473)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443769540) (lf 16040911047)) (node (node (lf 119307280507029) (lf 3195211) (lf 119307280507029) (lf 119307280507029)) (lf 66524279021593) (lf 12396644407632502292552) (lf 62129722662957)) (node (node (lf 14966595743) (lf 3375485) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401697948) (lf 136903762026649) (lf 141303419347153)) (node (node (lf 127005338443943) (lf 1867876) (lf 127005338443943) (lf 127005338443943)) (lf 46734143692867) (lf 123710025162959) (lf 1720444884832075870))) (node (node (node (lf 1204243) (lf 3490077) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 139654083887216) (lf 62126769446957) (lf 62126769446957)) (lf 14698537163) (lf 66528037642341)) (node (node (lf 50031738707987) (lf 3473751) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399027) (lf 5839167571) (lf 139104396091621)) (node (node (lf 106113677910169) (lf 1245208) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117023) (lf 122610245001371) (lf 679987)) (node (node (lf 101716168335525) (lf 138550948364346) (lf 101716168335525) (lf 101716168335525)) (lf 125908377215173) (lf 193520556818464) (lf 141304359002337))) (node (node (node (lf 46732801187861) (lf 3391797) (lf 46732801187861) (lf 46732801187861)) (lf 1080969475564880040) (lf 15906513101) (lf 132506789404873)) (node (node (lf 2214830107) (lf 3391845) (lf 2214830107) (lf 2214830107)) (lf 35738222026805) (lf 119311307415701) (lf 13503521126143398363182)) (node (node (lf 11208532131) (lf 109962437656616) (lf 11208532131) (lf 11208532131)) (lf 106115691421873) (lf 139103322218709) (lf 17249018041)) (node (node (lf 11745468587) (lf 123158724870216) (lf 11745468587) (lf 11745468587)) (lf 12027736546106405347394) (lf 9445746397715736690848) (lf 9482770506747171700928))) (node (node (node (lf 954862087519248530) (lf 3547567) (lf 954862087519248530) (lf 954862087519248530)) (lf 103915996881045) (lf 14966989007) (lf 9150666052579048063144)) (node (node (lf 14832607389) (lf 3441009) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 14430036119) (lf 62129856946257)) (node (node (lf 125905692565667) (lf 117659824472116) (lf 125905692565667) (lf 125905692565667)) (lf 9445602264933595545760) (lf 69825498701911) (lf 2072701)) (node (node (lf 12685025453) (lf 119861129461846) (lf 12685025453) (lf 12685025453)) (lf 57729796874309) (lf 128108474179749) (lf 3514795))))) (node (node (node (node (node (lf 141841429446674) (lf 3227913) (lf 141841429446674) (lf 141841429446674)) (node (lf 8707709976289488486564) (lf 136353804124246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614661) (lf 129757741613220)) (node (node (lf 87421443301523) (lf 3342661) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163456660) (lf 14966972615) (lf 16040960171)) (node (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 119311441764505) (lf 13577312605488242360368)) (node (node (lf 125906229502117) (lf 131953475846196) (lf 125906229502117) (lf 125906229502117)) (lf 5033730115) (lf 69825364451415) (lf 208915598770236))) (node (node (node (lf 630829) (lf 3277077) (lf 630829) (lf 630829)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443753096) (lf 1908841)) (node (node (lf 101715094446217) (lf 3211601) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280873) (lf 123709085573321) (lf 13429734148748914294828)) (node (node (lf 14966579351) (lf 3506557) (lf 14966579351) (lf 14966579351)) (lf 35738356244527) (lf 9150593986187843240136) (lf 9445818464107210014928)) (node (node (lf 126455515504802) (lf 2080894) (lf 126455515504802) (lf 126455515504802)) (lf 55530505183301) (lf 122610245099727) (lf 14093884496544365527102))) (node (node (node (lf 5570224147) (lf 3375401) (lf 5570224147) (lf 5570224147)) (lf 132503030849709) (lf 5167996997) (lf 57731139051561)) (node (node (lf 102814874558611) (lf 3490139) (lf 102814874558611) (lf 102814874558611)) (lf 94905178115550791936065562) (lf 5839151171) (lf 139104127590605)) (node (node (lf 123708011454621) (lf 117657945423896) (lf 123708011454621) (lf 123708011454621)) (lf 1144019871287689374) (lf 122060489179290) (lf 2089191)) (node (node (lf 101716705222793) (lf 119859653066816) (lf 101716705222793) (lf 101716705222793)) (lf 1026937276964839618) (lf 123710025212065) (lf 141304224751857))) (node (node (node (lf 117108257235091) (lf 3359035) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 1695823) (lf 136905372803301)) (node (node (lf 4093878293) (lf 3359079) (lf 4093878293) (lf 4093878293)) (lf 68723570860077) (lf 120960574849172) (lf 132507192058063)) (node (node (lf 29139809902627) (lf 125355600674856) (lf 29139809902627) (lf 29139809902627)) (lf 141300197744817) (lf 139103053717661) (lf 141303956185273)) (node (node (lf 11745452195) (lf 138551887888456) (lf 11745452195) (lf 11745452195)) (lf 127007486189767) (lf 6913024067) (lf 3187075)))) (node (node (node (node (lf 13020446866) (lf 3244301) (lf 13020446866) (lf 13020446866)) (node (lf 7449485359) (lf 125358956118106) (lf 7449485359) (lf 7449485359)) (lf 128107668906183) (lf 61029808365639)) (node (node (lf 117658348609682) (lf 3375433) (lf 117658348609682) (lf 117658348609682)) (lf 66524816023605) (lf 1712209) (lf 15973843114)) (node (node (lf 6375596059) (lf 3539315) (lf 6375596059) (lf 6375596059)) (lf 139101174472885) (lf 136903762043081) (lf 132507192107185)) (node (node (lf 1026919682631049378) (lf 1523770) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 6644392003) (lf 69825364418591) (lf 140754468831452))) (node (node (node (lf 1679533) (lf 3277079) (lf 1679533) (lf 1679533)) (node (lf 8781505959783715651750) (lf 139653278580836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113813212455107) (lf 57731273498665)) (node (node (lf 7969822190145161576596) (lf 3424597) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184537) (lf 132505178579145) (lf 16175177933)) (node (node (lf 53330676293663) (lf 3408255) (lf 53330676293663) (lf 53330676293663)) (lf 69823216705583) (lf 9150593986187843141784) (lf 9445818464106941382832)) (node (node (lf 31338833158153) (lf 117660227125306) (lf 31338833158153) (lf 31338833158153)) (lf 112713432342723) (lf 140202699612319) (lf 17114718431))) (node (node (node (lf 10403111059) (lf 3162411) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 7315497029) (lf 66527500509225)) (node (node (lf 120407194820755) (lf 3375457) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 186922681647172) (lf 69826572574823)) (node (node (lf 1008911880453079196) (lf 131951596797976) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738356228129) (lf 123709890977949) (lf 2039929)) (node (node (lf 8560118005452542083208) (lf 131954281152576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56629748359235) (lf 141302345490593) (lf 141304224686273))) (node (node (node (lf 99516339658901) (lf 3277117) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608782372) (lf 7449747535) (lf 136904835899561)) (node (node (lf 12684861595) (lf 3506535) (lf 12684861595) (lf 12684861595)) (lf 68723839311917) (lf 1540282755446358038) (lf 16040911055)) (node (node (lf 55528357437477) (lf 138549740404776) (lf 55528357437477) (lf 55528357437477)) (lf 141300197728441) (lf 9298154428528259072156) (lf 8523849851)) (node (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (lf 1035945575462789314) (lf 59930162274341) (lf 3260675)))) (node (node (node (node (lf 145140366901257) (lf 3162383) (lf 145140366901257) (lf 145140366901257)) (node (lf 7449468967) (lf 138553095848026) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 13208337187768711561254)) (node (node (lf 10330428900450345598984) (lf 3490121) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35737953443865) (lf 62127843418185) (lf 1941613)) (node (node (lf 10805829787) (lf 3187075) (lf 10805829787) (lf 10805829787)) (lf 139100905971869) (lf 123709622493337) (lf 141303419363537)) (node (node (lf 1324083581899038754) (lf 1753174) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 13624729795) (lf 123710025195727) (lf 1153060608667254972))) (node (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 139653412798566) (lf 62126769446959) (lf 62126769446959)) (lf 13758980291) (lf 66527500755017)) (node (node (lf 1269787) (lf 3359063) (lf 1269787) (lf 1269787)) (lf 1116994424494424216) (lf 1080978823360118984) (lf 15906676909)) (node (node (lf 10625612834976808796184) (lf 3539327) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115691405471) (lf 122610379350219) (lf 1007667)) (node (node (lf 89464347826477860678582280) (lf 126456320278586) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125908377182403) (lf 1843297) (lf 1153061708313116862))) (node (node (node (lf 46732801122323) (lf 3309867) (lf 46732801122323) (lf 46732801122323)) (lf 864788446912544936) (lf 15906480331) (lf 128108608659657)) (node (node (lf 981871590655615122) (lf 3490145) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366643761306) (lf 186922681532436) (lf 69826572574767)) (node (node (lf 2885984291) (lf 1376296) (lf 2885984291) (lf 2885984291)) (lf 11806208975238511067168) (lf 139103053766861) (lf 8121024568)) (node (node (lf 32438613270563) (lf 116561655005256) (lf 32438613270563) (lf 32438613270563)) (lf 56630687883331) (lf 8302034753247350751392) (lf 141303956119745))) (node (node (node (lf 810733705035423890) (lf 3408193) (lf 810733705035423890) (lf 810733705035423890)) (lf 11363464596172608667668) (lf 7449731143) (lf 132506789159081)) (node (node (lf 14832378013) (lf 3309935) (lf 14832378013) (lf 14832378013)) (lf 95507501207548606221221916) (lf 14967054551) (lf 9372026984762097385646)) (node (node (lf 99517145063587) (lf 105565196386356) (lf 99517145063587) (lf 99517145063587)) (lf 141300197630113) (lf 69825498701915) (lf 8523833403)) (node (node (lf 12684992683) (lf 136353669906516) (lf 12684992683) (lf 12684992683)) (lf 44535120453701) (lf 13134568226422339960868) (lf 3416479)))) (node (node (node (node (lf 13423018121) (lf 3293455) (lf 13423018121) (lf 13423018121)) (node (lf 12819243183) (lf 131956428636256) (lf 12819243183) (lf 12819243183)) (lf 7969930299079227113608) (lf 16040911015)) (node (node (lf 119307817394327) (lf 3244363) (lf 119307817394327) (lf 119307817394327)) (lf 106115288703145) (lf 12396716465226540220488) (lf 68727060930637)) (node (node (lf 10671579287) (lf 3391869) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401632412) (lf 136904298930377) (lf 141303419347121)) (node (node (lf 127005338427555) (lf 1884262) (lf 127005338427555) (lf 127005338427555)) (lf 55530236715075) (lf 140202833862871) (lf 1720444884832075838))) (node (node (node (lf 1543675923) (lf 3178785) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446953) (lf 138555109113976) (lf 62126769446953) (lf 62126769446953)) (lf 14698504387) (lf 62129454227529)) (node (node (lf 10404224882845128286226) (lf 3490135) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638710399003) (lf 6107603027) (lf 132507057823949)) (node (node (lf 123705863954585) (lf 102264782405656) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866543) (lf 122060556427466) (lf 1666398938913718322)) (node (node (lf 92919941079177) (lf 139650460008506) (lf 92919941079177) (lf 92919941079177)) (lf 125908377247941) (lf 1585320401457250336) (lf 141304359002305))) (node (node (node (lf 10182836931263069331474) (lf 3424565) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3959857203) (lf 14832738501) (lf 132506789404841)) (node (node (lf 1946378261) (lf 3424613) (lf 1946378261) (lf 1946378261)) (lf 68723839311931) (lf 121510330671253) (lf 16175194343)) (node (node (lf 11476967587) (lf 116559507521576) (lf 11476967587) (lf 11476967587)) (lf 106115691421857) (lf 123709890928797) (lf 16712016089)) (node (node (lf 102815948431523) (lf 125357748158536) (lf 102815948431523) (lf 102815948431523)) (lf 113812943986883) (lf 9445746396616225063072) (lf 9482770506747171569856))) (node (node (node (lf 1237015) (lf 3391811) (lf 1237015) (lf 1237015)) (lf 103366442524836) (lf 16040730831) (lf 8855486620552901755048)) (node (node (lf 8117414157133615939732) (lf 3457393) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 999917878962077846) (lf 62129856913489)) (node (node (lf 125906229436579) (lf 119858847760436) (lf 125906229436579) (lf 125906229436579)) (lf 9445602264933595480224) (lf 53332690001951) (lf 208915598884972)) (node (node (lf 15906250925) (lf 123159664394326) (lf 15906250925) (lf 15906250925)) (lf 12101532530700077023300) (lf 130307497435301) (lf 3547567))))) (node (node (node (node (node (lf 1335443) (lf 3293449) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (lf 128106595147973) (lf 1892455)) (node (node (lf 118207768879251) (lf 3162439) (lf 118207768879251) (lf 118207768879251)) (lf 1515577) (lf 16040714439) (lf 15906463915)) (node (node (lf 6375612447) (lf 3424627) (lf 6375612447) (lf 6375612447)) (lf 139100906021021) (lf 123709622509769) (lf 13577312604388730732592)) (node (node (lf 810742502202319010) (lf 136351522422836) (lf 810742502202319010) (lf 810742502202319010)) (lf 6644342851) (lf 69825364451407) (lf 141304224653533))) (node (node (node (lf 147339658756124) (lf 3162391) (lf 147339658756124) (lf 147339658756124)) (node (lf 12819226791) (lf 131956697071716) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 62129454243941)) (node (node (lf 101715631349897) (lf 3342673) (lf 101715631349897) (lf 101715631349897)) (lf 136901614280857) (lf 132505178595529) (lf 13429788191944442740780)) (node (node (lf 14966841503) (lf 3539325) (lf 14966841503) (lf 14966841503)) (lf 69823350956091) (lf 8265118743802991411352) (lf 9445818464107210014896)) (node (node (lf 1384489) (lf 105565599039546) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 140202699612375) (lf 17249067247))) (node (node (node (lf 3422773267) (lf 3408169) (lf 3422773267) (lf 3422773267)) (lf 106114751783081) (lf 7315497035) (lf 66528037642313)) (node (node (lf 120407060603027) (lf 3211615) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 5839151123) (lf 139104127590573)) (node (node (lf 123708011454617) (lf 123155503644696) (lf 123708011454617) (lf 123708011454617)) (lf 1144019871287591070) (lf 123709890978005) (lf 2089175)) (node (node (lf 6789194545579406164104) (lf 123158187999296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026937276964864197) (lf 123710025179345) (lf 141304224751841))) (node (node (node (lf 99516339626131) (lf 3391803) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 5436465227) (lf 132506789388489)) (node (node (lf 10478020867438799962132) (lf 3408231) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 68723570860061) (lf 1761367) (lf 132507192058031)) (node (node (lf 55528088969251) (lf 126455112319016) (lf 55528088969251) (lf 55528088969251)) (lf 141300197744801) (lf 9298167940976811344076) (lf 141303956054201)) (node (node (lf 12550791339) (lf 139651399532616) (lf 12550791339) (lf 12550791339)) (lf 127007486173379) (lf 6913024035) (lf 3195139)))) (node (node (node (node (lf 1122313) (lf 3260685) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 126458467762266) (lf 4228243499) (lf 4228243499)) (lf 119310502125705) (lf 61029808136231)) (node (node (lf 1253401) (lf 3408201) (lf 1253401) (lf 1253401)) (lf 31339638497305) (lf 53331750412361) (lf 130857723052202)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (lf 139101174472877) (lf 119311441666201) (lf 141303419363561)) (node (node (lf 1026919682631073957) (lf 1572928) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 97322144410151951708749891) (lf 105784551419033653416149022) (lf 140754468831420))) (node (node (node (lf 13691617436) (lf 3424537) (lf 13691617436) (lf 13691617436)) (node (lf 1450033) (lf 131956831289446) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 66528037642343)) (node (node (lf 7969822186296669536392) (lf 3473749) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 132506252353741) (lf 16175177901)) (node (node (lf 53328528777241) (lf 3441023) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705567) (lf 1794139) (lf 9445818463007429755056)) (node (node (lf 57728185999397) (lf 119859250413626) (lf 57728185999397) (lf 57728185999397)) (lf 117111478853827) (lf 8265145767599913156766) (lf 17114718399))) (node (node (node (lf 84672462880915) (lf 3195179) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 14027432139) (lf 108807751488355205353373736)) (node (node (lf 120409073901723) (lf 3408225) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637226) (lf 186922681647124) (lf 62129856897103)) (node (node (lf 1008911880453062808) (lf 138548666662936) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738222010401) (lf 121510733455565) (lf 991336)) (node (node (lf 8560118009301034123400) (lf 136352327729216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47834058006599) (lf 123709890961617) (lf 141304224555201))) (node (node (node (lf 117108525703317) (lf 3277119) (lf 117108525703317) (lf 117108525703317)) (lf 11363464596172608782356) (lf 5302214727) (lf 128108474212521)) (node (node (lf 14832345243) (lf 3309929) (lf 14832345243) (lf 14832345243)) (lf 68723839311901) (lf 1540278906820018198) (lf 16040911023)) (node (node (lf 55528894308389) (lf 139649252048936) (lf 55528894308389) (lf 55528894308389)) (lf 106115557105825) (lf 9298167940976408625308) (lf 8389615707)) (node (node (lf 7315365933) (lf 125358553464916) (lf 7315365933) (lf 7315365933)) (lf 1035945575865450695) (lf 13134568226422340206660) (lf 3285391)))) (node (node (node (node (lf 145140367032329) (lf 3211535) (lf 145140367032329) (lf 145140367032329)) (node (lf 7449600047) (lf 139652607492186) (lf 7449600047) (lf 7449600047)) (lf 128107668971721) (lf 16040927463)) (node (node (lf 10330428900450345582600) (lf 3539273) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524816023593) (lf 62128917192781) (lf 68727060930661)) (node (node (lf 10805829783) (lf 3195259) (lf 10805829783) (lf 10805829783)) (lf 7084401006900703232156) (lf 136903762026697) (lf 141303419347177)) (node (node (lf 96218610196643) (lf 1785946) (lf 96218610196643) (lf 96218610196643)) (lf 111063963566275) (lf 140202833862875) (lf 2089087))) (node (node (node (lf 1695919) (lf 3244315) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 136355548954736) (lf 35737416605737) (lf 35737416605737)) (lf 14698520779) (lf 66527500754985)) (node (node (lf 50031738724379) (lf 3408215) (lf 50031738724379) (lf 50031738724379)) (lf 1116998273120665752) (lf 1080987069898670284) (lf 16980484301)) (node (node (lf 10625756967207516225564) (lf 92369177608216) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 140200686117051) (lf 122610379350171) (lf 811091)) (node (node (lf 89464347826477860678565896) (lf 131953878499386) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111747322053) (lf 53332689952801) (lf 141304359002361))) (node (node (node (lf 29139004497941) (lf 3309873) (lf 29139004497941) (lf 29139004497941)) (lf 1080961229026328744) (lf 14027432133) (lf 128108608659625)) (node (node (lf 981886983952629915) (lf 3514795) (lf 981886983952629915) (lf 981886983952629915)) (lf 104466155389082) (lf 121510599237829) (lf 69826438291535)) (node (node (lf 3422871587) (lf 102265856147496) (lf 3422871587) (lf 3422871587)) (lf 11806208974138999439392) (lf 139103053766813) (lf 17249018089)) (node (node (lf 1342097980676988962) (lf 117661166649416) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630687948871) (lf 9445746397716005191840) (lf 141303419248833))) (node (node (node (lf 954848893111279762) (lf 3440961) (lf 954848893111279762) (lf 954848893111279762)) (lf 103916265447589) (lf 7449862223) (lf 136904835670185)) (node (node (lf 12684861589) (lf 3375473) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 14564384919) (lf 1974385)) (node (node (lf 125905424130211) (lf 109963242962996) (lf 125905424130211) (lf 125905424130211)) (lf 7121298999747529801888) (lf 53332690034719) (lf 8255135803)) (node (node (lf 15906218155) (lf 138552693194836) (lf 15906218155) (lf 15906218155)) (lf 57729259987013) (lf 130307766132933) (lf 3449251)))) (node (node (node (node (lf 13423149193) (lf 3326223) (lf 13423149193) (lf 13423149193)) (node (lf 16040468655) (lf 136354475212896) (lf 16040468655) (lf 16040468655)) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 101715094462601) (lf 3260747) (lf 101715094462601) (lf 101715094462601)) (lf 106115288703129) (lf 12396716473473078771788) (lf 68727060930605)) (node (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (lf 9298010295745849426076) (lf 123709622395033) (lf 141303419314385)) (node (node (lf 95668787273890) (lf 1966192) (lf 95668787273890) (lf 95668787273890)) (lf 46734412128323) (lf 123710025162911) (lf 1720444884831944766))) (node (node (node (lf 1812111379) (lf 3211553) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678124) (lf 139654620758136) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 981897982156300482) (lf 62129454227497)) (node (node (lf 10404368998033204142098) (lf 3359067) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576115739) (lf 5704933443) (lf 132507057823917)) (node (node (lf 123708011454623) (lf 105563317338136) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866527) (lf 122060556427418) (lf 2089209)) (node (node (lf 101716168335497) (lf 109964048269376) (lf 101716168335497) (lf 101716168335497)) (lf 954875284611965122) (lf 1585320401457250336) (lf 141304358904033))) (node (node (node (lf 10182981046451145187346) (lf 3473717) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3557187619) (lf 15906480325) (lf 136904835915977)) (node (node (lf 4093878299) (lf 3457381) (lf 4093878299) (lf 4093878299)) (lf 33539064504365) (lf 120960776315076) (lf 17114734831)) (node (node (lf 11476983971) (lf 117659019165736) (lf 11476983971) (lf 11476983971)) (lf 106115691389089) (lf 139103322218701) (lf 16712016057)) (node (node (lf 11611234467) (lf 126457259802696) (lf 11611234467) (lf 11611234467)) (lf 118210990497987) (lf 6913040483) (lf 9482770506746634698944))) (node (node (node (lf 47830433718291) (lf 3178821) (lf 47830433718291) (lf 47830433718291)) (lf 103366442524820) (lf 13893198023) (lf 9150634525732254580904)) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 123709622509781) (lf 13577312605488510992464)) (node (node (lf 99517413531813) (lf 123157382692916) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933327044768) (lf 69825498701903) (lf 1711436586065690684)) (node (node (lf 12684992677) (lf 125358687682646) (lf 12684992677) (lf 12684992677)) (lf 12101532526851584983048) (lf 129757943210180) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ac45d48ff8c761d3a47ec8ff11f92fde24c83fc97eb10fc3484bf38cce2cba566c1830cae180a458c8b1159a09ba5f8c3270f392fbe36683d317db2d3c3cd4819903200c2222c44508512fae32885fe97d32c642dd4be785261d4a5f2c5c111ab235c46a4be3850e0ddc5244be18d2e17ba5efc77105c61e02578c77115e12f765a588cc923b18943a747f58fea24743be4bdb9576246a494c92917b324ac47b4bd78dea1a2a5eacb570f012f4e3be8bd196ae1e6a5e7c5bb0f022f3657388ce979701ac1414bc982de2ad25e3c6470e9d2f1602c8270978712642dc4bc1925e23a648888e8977f05bc1368ac9156d2ef64998ad309992eee1e988b5893213ac3ffc8b50ffe23342dc4b65916e247c48248ab96ca22aa5dcc4bb07a60e9c2758a9309992ede16c87808ff71fec4588bae969b2d345d74bb5826616ea5d9c23d0e012ec625d84cc975f12ec2674bad8c521d525d5c54b0f212ea61938ade974f1ee43c748798f721e323fec7fd10f12e962bd879a8fef1fdc46e4ba389321bfa5d0c4990e0d2e7e314874e973b0f4c30a4b9b874a17ba545c4c50fc51f9e48c87e68fd31fa41d08a8a94eb29d40184b9980ae09ba579c05915e52e5e26c8282901320240134b9589762e4e02c84ce8fcb09843f1c7e50fc52e461e984ea971f249456984ce971b016413748f5874e17bc45784cc8db700c436d881d119223d23d0c3270f41226648a889886370e4c22883c486330c6c014831895d31f345c58ad50d822ba25c5c7910f1e15945944b2b895e2caa56ac31115a92e2622d84570bfd2e1e550843e970b11741df450d8a1a276c28489d68a1b143428e89fc970711741e24b7996f22e0c4ad863f13b92e0e325863d12c92e064ff862714012de65bc8a2696fb2dec36286c716f92dfe5bd86c30d822df6541802f06221e425bdc78d0f1e0c3c5414b7993c219144b44b7796ea277c322896696eb18ac316895a9507155c5414b73890611e43964b718dd2129c3964b6f8552051c0584b6d8a3e176a5aac30d04fd216e5aa885a954f1b9c5534b0b81ea11845854b6b84a60de25b4c28d0ea52d9e397821f0e492d963fa88cf0b752d8e0cb81cc912723fc4494b618d2a17fa5afc1ff005d2d763c8878f16b7155c5344b598efa2d5e563891a96ab247c4234b5385d61e025a8c57b163a2d3e56084ea9173244445c4b4d952613aa5a5c92b11692d260ff828090df2aec46c433180620cc440d88f310dd2d1e0c186690c012cfe18a8313167d2d161e986109687060c33486a90c01209e413891510792c462358b1096830a7457d4add853a2b7259fc6c1005d2cf617b827c903f0a7412983768fe700c43f9881e967722ac48f88ce96730c0c3c94b3781a20b5a59ac6bd005d212e3fe884a96671b5c3cd484992222122598c8df156d2cbe1dd85fe965b1b043974b2b8d7a1cba594c6c116152c9e3fb885c964b1fdc4564b238d9a2c862ef8610963f177c36686270c252c762bd879e96371e6c58ccac711992c5e2338428962b089c01c4a87950e24a2589cb0f10e92c46236879a961f247c42d4b0d911e236e48f88da96171b0c0174b09876e137a419c91510652c1e0938346960b1e7c23b879c902f00c405f8817106b246441a4b038d2e189c55a4b0195fa216257fc4eb08ea1e6a57ec7ff12521e7a57dc25306fd2be618182d095ef09ec3024af5877a00ba579c4bb09a12bc616e878095df1cf442c892b12052bb62d2843b0a892bae363802e95d3158c3c64ae7923e2472572cac710b12b8e2b8879e95c30cdc5314adf8aea1e7a56ec25307012b6e21e854495b3151c29f48638ffa218a56bc7ff12521e7256ac30f005d2b4e3fd88b091bf1344457c8df11fe22ba568c271159f22c4566c8d710c12b2e48f88aa95931fe442f4ac7925624a2562c7ef017d21363f2884d03ad21963ff8864912b1fec44a4ac38d621e3a560c8b9122224ba444c90f1111214e0188853102d160e261858307ae13aa429c7e9109e075a2cec7c30a0e16742ed47ef90721fbc42981d6957f23cc4294abd84ba0b8c1364abb9256239255cc45d005d2ade1d385f2956b177c2f84ab385062ac61858aaf861200ba550c45315412ab6301860108be1afc0174aab8c06180422f83be955307a43494aa78dca00e2552c22b00712a8e22a8542954311543c64a9f867e0cf401c48eb91fe23aa54ec051099d2a6e07d82d095330b44093853e952f034429f47f98ff2237a54ac3a709992a4e54388b49523118434547a78f4e1e3a547c5ad151b16ac01c4a8b8fce0012544c055099d2a1e3ff88a8950b18142ff866d030d29b6002817114d92a0e2aa802e95030c1c5344a7f860e0c140174a7d8d1a1a4c1018455005d29ee113816094f310dc0174a778de200e253ac8171017009c3f4880a8fc71f8c0024a73887a1a42538c05b14df0014536c0270fc624544044a6b913224544514a698d721adc0174a67887629962d5853c94c70bdc1684a6185d61dfa52fc00500621f9c48c881694bb205c01847f78fee248252dc3930d15296603884e294af267c52ac99d14a718bc3a74a518306180a524ca49148d293e146898e949329240c18a4d931e292e14b895494930a1c13e8a47931e0a344b84a45948a28a45188627146d29165228a250c5e289a522c6290c7628ba521c0eb005d) (ReplayFast.packedGroup 6 0x34063ba8777142d1cf639e8992888f11bc67f84290c8a0e9422385f499fb1e343c8831114d11cf639e899a910f0eac43f88870fc6179c1ed4cf389d613b423783f50b722334563879f065a303a39ec9970e7a2552413c8c112591cf666d8995133212f412e8d01116e233c27584ed0b7216ec23481030e7a0a2414788270a66230c4568cfd1039209e08180b7017604d441380828e7b11a40b784bd0e7a17842f18cfd115222cc43d88630a6614c460680b70176110c6794cfd8bc617842ef84cd175e0e9c02a8cfc8e7b05bc25e825d103a20ec39e88c315a6218c2998531175e242c60680b70886016416f8d05826a340e3f888409a0312f412e8acb161e22fc46084cd175e242c29985310bbe17842f183a70752016c02c8055017233fc2758b4b119a16e42dd8467026a10a444f884099ff11bc67ec3db000a222a67dc741140133e61d484cc99ef10a43f5889c99eb33944d04cf385be29ba678c83d026933be25e85b90b762c444078841026a036c0708533099e33b645688c296030c9c580890a99d720d452e4ce98c861d3a14bcce9052e0a344a94ce992b20a444ba4ce792aa0a444b84ce592aa25c4671c2910ea5338666f8cbe92170b6c4854cdf8eea1dcc4d74cdd8eea32fa66dccdb19ba282c2c289fc99bb15d42bd89fa99b7288c5048573142d33660ed868e99af11ec242842299ab07a459a4cd3892e124453a4cd1882210543944ccf80e60c2c13f429b92aa0a6c49d414b8236052a666c22504520582665c1e918fa1a32664cc7d0d15331e01b84810d2624140f54cc5890a12041cb4cc3824a022a660c48507e132fe4c68cbd98721e7a65dc12101a532e624486f50e2f00cc2d8470f8e1e1c5c3454cb78ee21db44de4cb5824a0232659c955052a24ea658cca70ef932be27180f909bd244e2a78912994f1dbc3b889ae9647095c564c1fd125707c43464911800e244248fc77117be1df434b898092331a2c48286c8922f1814481c15d120524563248750922714d42a98905005d2446035890f850209fc0ff8188921b10f421b85350782137a485c25d051224260b7826c920f10f41cb49058d1607dc349490383e6061a479ca5b077a10fc345416d82da2ad246bc62d159123263138b2290e30864653402790e2009a002c871000900c64648030900f2324403480f91e6203a3f8c8f30fe11fb647987ec913f23cc44f47eb921e1faa415c90f1055208e4878822900b243c402477992321de244dc9191135213e48c884e90fb245443e481d92222072460c91f12090e3e48f838e917f247c4604867923e219a40dc92b103521ee49588be906321ec41840e791ae039a462c8d7118922f646b88bc8ef3245c3bc487d92261de239ec90d0e7920ee485873c903b241c39e481b92061cf2409c9090e790e3e43e838e81cf20ec0734031903a00c2407c81b0061009e4098026901b203401347f1901e009a002c7f100091fb63f680048fd71fac0024bdb8c4e2f6a5dfc645177d21be2ef886e91eb18ac47a4b7f8f9a2dfa3d0c7750f41317e1578c5e98a70abc6294bc98c5a2f22656c76d14c132ae3b6879c98b307cc62c4c618f923182654c2a11679312614e8c48994f07c412c4ca582660a2c1a94ca3803202c2650c43b0a79327e21d8690993b00740e78c9b83a232660ad81a4992f0bf45d54c958bb2174c0a3852a99271aac3c74c9182820e02647c48908f61cb2646c72708fa1cba645c43b0dda1a2a644c43b09152c666058b190b7d321e00c80b2990b1a1c2a1485d92222172641c6b30d1611442ff4c8182420b4263fc4af0bb12c2e3c78b0b0f2131f635686af005d31ee534878e98f307841674815902a00c263bc2f30f0131d62c0879e98e7015c179826e98e331bc1684811804e23244084c6f81960032636c5d10e5d31ae393845b0e5931a608d837e98cf2b9c45b4c658eda1dfa631c8030fcf1f9c0024883921e220a440c9191101318617e878e98bf19dc62ec5230ed5316e02580eb00f531660ae818c98af00640544c5582be0b3a629c0190a4602c2628c76f0ef9313e0f982ce989b12ac2ea4c4b83d20b3a624c18316792f6608a80e9029523965ec88e4988f130c4f54c458fae12c43964c438e021dfc620cae711f130fe1dc85fe966b0b5c16780ed14f91afe35f8b34910f24544434c3d8c7e2eca61dc79d18730c9c4c74c378aa21e441a2c53f0a7a080c0768aa1005d0d0e1a28033068530d631a874e98671cd439c8c010f3930c64b18a1d144626c411e832706a130be2b28563005d30b62af8561005d30ae2bc85bf08d213aa614c02b005a0c5a613c28104fa03dc03b4c2588b612ca47ac5df11e92416482873c961b2c341ff4c2384921bac3964c21844e067a60fc9ab135226bc60ec4bd1529306e12e898c98330a244c74c178a06138260ac33900712b260b78ac91791304e0768542902b245440a4ac9959209b2437c61110de17ba608c0f716512d9639e8b6509d5303e0188083103623cc4164c0d84ba09b2457c4cd115e17ca605c76d174930263b6877c8e0f08f43834c078c4e17ba3fdc0590ff62492602c697074e1df4601cb25099922b648888ac89d313a420048dd92222372417c911105d3006600893097b71db434b8b2317b61df2448c91111213006475861097ff1b2c3464bfd87a62fee275861117f3)) (q (ReplayFast.packedGroup 6 0x343e67e85550aae343a698c2b9107f15443c686b10aa21e443c68203186e20fc07b802f1542150c609c04b197520fe101855109c2139428b845f078200bc1c98c12871725c41c58b17107d0b7e12e82de962f338c4aa4ad1870e0eaa41fc74313410af625e825d051e01645c988a9116621ec4318533057a09ba1c6c05915a22e4a002c38d1602178c3f38005107e228409a85bd08862c5a697c4bf09821f8a696c2ad127534ae4e48653139534a632187509a4f1e3c3c8856514d1348e2ba89969a4319344ee4d1d826a1702686c1930322297a249c4930b71342e30185ff0402061a684cb8909652e1e11e835085bf0b7c4b1c16b04d9111e35884470e7b30bc3c644478d8e1e3c0ff81f50c0a1a3434883b509062e1a1c5c44707161cf44d148b5897624bc49988ad1172343440e473d8e7a22d451f896f19c6262a45ac73d1a121cf466d8d01116a258a618c8d50b7122d631288b50e9e261a45ac625186222d43a78a1e986318943a78a12916b097431285e918621e6c36588b49863130c4978933115a22e440e88d509d61d3c68589f4916b1ac4345878d0f1e2a8445a473d99b61cf45118a0913f212ec61889628e7b336c680873d13fa258c33286530cd6280c50089d716371b3458d8bc28e7b336c680873d12c527ae1cc81630c05258e358878d0f1e17fc22e88b581f615a239ec6650cd61cf44bc897f12c626144bb84bb11691cf633586530cca1cf44f589d91422283c68ac4bb17dd33ce560879a8e7b19ac329866509861cf450e8a1b12c32fbc4ed473d8986097433586650bd21cf44b08cf309d5258645b88bd159624cc3cf879b064e1b344b08b9313e533ce26183d313aa2784366879b125e24cc456881d11aa342a4b0c8bd169624cc466879f0f360cbc19686cd19de27ca39ec4c30ca619944f88961145e2f0c46888cf115a22e445f84cf099a14cc298805900aa02e4679438b888e1cf41c589a29a271ff449a4cff97de27921c5ccdb0716288c5048a17098630c435886010f1a1e3c0ff8c2e98631994329866b147628d45dd89e687170e2c4b849638ca619ac4c183d312ed0e2e66d8d0105720e2c4b18d11138e0c9c16d82890f3e24bc49a885d0ffa3034618816319fd341e11e828906a12586329866b13bd20a6156876a8717336c4ca825d099634041c589611a222714193828905b62c74412c92f125a24d442e88670ffa208e13782c3194a0d4c06d803f0202017e05f805f104620da1c5c25d098620946888959064e0b6c58e892f125a24d445c881d10ce1ff427584ed05820b0c652838b02b202e405d8828912724b43cd4825898609742658893064e0a2416d8b1d125e24b449a885d1172207443387fd181a09bc27584ed058632940b2803d071602dc41248938986345468987410cca1aec2ff83991a0e34741e9863909d622ec45e889312660ff43cd848d0d961c9268acd15126623545e18d1d9a2226fc1dd866b0d6217fa68acd150f3d344e68889cc9a0f34444e54cff8d76338633286008e7b344c39e8d1d130d1cf6691873d19b634046708d211a0e33fa690cce3143d341e67189350ffa34844338b0f04ba132c68f832705120b6c652826f05860b046068351016e02ec0aa816b0462213602f884d104133866808ce08e7b33944b5444793360ae439e84471a0e344e4c48a3d19c625b2683cd131a0d3496197832d14e9348e51f8ce312dd34864968ce18f3e0c9c6704d1f9a22273a689ccdb1a02344c51f8b691a2d344e689896b1a3b344468cc2970ea5344e5808ce19a22338c4e7444799b634042238a09140e257c4bd8b011a22270a44ec0910b75111e6808447142e25844be8a15160234444e2482580be1fb441244479a02344c4b884c31a020974223896f12da2274460892d0f3e0c9c6888958913b177c3a08966888f09742618d0102de33842238a41113a2c72223c25d0986111c40d88c110b224b4485879f1a2d111e0b784c31a321594223879f1a2e30bc4858a6910b21e3c43d81f50a62109c34844478bc617842ef84c3125e24b446e88b9117e111a68dc79f1349346668c8d1712160a2416d8b0f0f1a21d43558351047a28ea68cc5e30bc205bc12e84c3163a24bc496885d1172219c276879105b209cc60682c3007a0a3c05c88298fce20a40414ce193463384587890b1a2a345e68889d29a2b344461c4ce1925a269415c8d1119c1344e5118a2112c625fc58089c71a2333f42b285631a1f29a456a878e913f20e444f84289a1b23542758d0b910e16e2684ca0512be338c4bd4d0792a633a44c34cff99c6284a67ac859121522161d580051109221e1c58469099e133402a83f50892221a60fc25d11812276497892d11ba22e440e88bf0bbe17842f184478a6614c405d87eb113a111c275473d99ea1cfc66d873d136226ac4de89b312e626bc4d68cdf097a341c56588bf183e13345d785330a620fcc1d0805b00aa33fc45e8b4b126623343cf879b0b760414238821719d733ac05e4cff89d613b467f8109118202f412f87eb106d341e4d589b1135e12f466f88b7119e24b427584ed0b7216ec3cf879b08d2040c10b87f3101e222c45388391a1214cc46188ad183e133468383f307521b3424e4d098206010406d80bc9a0f26ac4d784bd183e13341f983a107b51cf6680873d12e133fe2ef85e319fd) (ReplayFast.packedGroup 6 0x25544cc883d0572040465b84c902121d4c509810917be246c5638b1d0e8627ea264c4c9124f218c4938bde89930c9c196832f04ba0b8c60682df04de05944cb857517be246c492887b158e23542648bdf124a235448d8ac719e308cc2dd881501c233c2264cabf00a6110e2ba82330b72297440587e7088613242984d3b81ea02ca084c5751add01060848041017d20f641e89a48be7177c31685f2841f042c6ac41d7841e075a41ec999020220f44aa82b9196e34ec1488d6d1adf354c3cf4d6d8af6352c4d04d3b9a7631ce12e82e318e534ee297825d05c62f7c490891b10ba21945638c0d05be09bc16182c10f3a1e7c0b2803f042216045624c7398ee248448d885d10ca34ea55fcc77164e31ca40bc57f0b0209741718bdf1242246c42e8865158e09bc16182c10f3a014c40b483d907a25522fac5f51249011627884eb008a020a41ec2b9020232dc55f883d064e0a3c143832d065e0c8c3bd82b91872352c2bd8bdf1236249456388d508d93596128872e907b040415c8cb7107a2afe55f8d651ac535ae0b281d69acb2174171825d04de14bc5ef892511aa359407085bb1ad315ec6a54d678a06146c4a24d6597be249446a891b158e2194196832f04660b8c42e8c0d02ca097413782df1abd358e4908bde9ac30cb4197825d05c615fc6afcd3914b935761dd84de9ab70ed426f4d5984ba0b7c13787f1007e20e405f4d57820a16ea6aac25d1242246c42e881d10ca0b0c160815903ae00840b580bf00aa09ca6a9cd4912592ffe0e98bfe9aa3016c13947ef9aa205943f74d5184ba304c1378055017d353e02d8d4d84e6133c0b2838a951313045444aff8b162bfa5a7c58b169e2cca6a5c743132935265738bde907b0a444d0446d8b761e6c2dc812b08da0dec1bf881503f620f418f80d9026908ce2bf8232873f20541cf8a5c820304044b84d47875229d26a2c6ab0f1934ce4c286cd130534ae3c8878f0d8e2a0a1cfc809073e1f9a2f0c5e30bc21f9a682c57b1a7d0406080899898bb1ac430041018202268a412cb93071712fc26087e682bf057c0f54101904a0e2c08087751349040608089a496f30b6c6a24b5b8976282214bc8b1175d04060808b5b16f225ac687829696f32d6c08082910512343c4e74237846e04d42dd420d841a08540d9439f897e0e7c2664b5b82022afe3a989a0846f20f440a8233962216e2080c95502020a24687898e8203343c4aa8101046e097455f85710f322de4119886916b61e4416c82c3016a14fa5bcc2b90f1e1e342ab831703ea2ffa55fc955046e2afc119892f197908ce42e8c0d05b208ca55fc2b90f1e0b646068859158e32fa11bcd0f046e32f42b88581157e05bc0b182b90f1e1e342ab831716f227245ae860097d31b344e54b798f1e07ec16c87990af605bc3658d05161e21d41a88b79047a2fa462e4d058f1e07ec16c816b02ca05bc365825d0a5e304c137805516f22fa462e823d0daa0d4443a886705862b141604c5d8e86280a5f4c6650e4d2d764e48d2b0cca1b344e642379a1e08dc1978b5c846f14bc49a87fd125a219c4978237131d04060808be91a1e30ea5f4cd33125d08ce5ad8790820325540b781011a8e30ea080c95502de04042bd857f0b0215c41198b7d16f31d0c4ff4233925e2174609892d10ce05ac0b2825d0a5e08cc1968a5d068a2d6c3c782d91a7209ba119c233157f2d6c1a24233925e2174609892d10ce05ac0b2825d0a5e1e3c16c826f05860b0402a80bf10722afc4c789350ffa0d4411881d6820325543cd892f10ba0b7c119832f0f36097449988d5125a219c5ae8b7b16b61e4416c82c3020216ea5aec9350ffa34a44c742338a5e25543cd892f125a219c49a87fd046e2174609825d16ba30e46a48c0d04e20b6402c87910f1e155c11941ab8dfe06ac3814b5d8a5e25543cd892f125a219c49a87fd046e2174609825d16ba0b6413782c300aa016405f8833107a04d45f445f591aa16ea119c2330bea18945948b7d16f225241568c5c8beb18fc3168b7f0e8228ba119c0590d2a24cc46a892f11ba08cc2fa83a91a0a16ea6a4c16f1a8f2df44cd4233926223f434a8b2916fa289c38086ff0466334a11bc85d1826097419382db06a2303413782c3058208c411b816500aa2b126a2c059194a2c4c1374d43801a29a46a0c1df0d1934fe25d84ec9a530b6c09683529a2f12ec40e4c1384ba0b8402d826e904b0e2c15c88250eea25bc52089f90aa220fc3c68d17147e1ac41448d29145920961c588251826268a69ec11b06f934ee13780dd058534e641a884f03ae0b1401f80be9a6f1ad43024d318022100a609cc1312de27e451f855105221e346948c378d6228b2609cc13186e27d268fc699092e1bfa61bcce312b9304e6098c3705220a2468f4c37982615443c68d311a6e15c461b4d378f3e0c9c6888753139d34d60b785f49a6315443c882d90a5e24bc411885d0ea6273c6068b7d02de28a2609c5510f221e3415c896b068a1d4c14b831115aa2a8422f854318261392412c38b104a268a411c9350ffa24b4433892f10ba097419382db1045209615c8825107e27e2412cd31104a257240bc211102d2096412857b0e8627a21a2c791068a1e32699c85d181a0b645ae482584ba14bc69989ef16fa270419382db051220943cf405f807e017a699cb011382))) (q (q (ReplayFast.packedGroup 6 0x184a40bc3930beb11441e044c18a7e35d42724005800a25c223ac5f517bd11161e983fc888711141fe43cb892e113437f438b897a133211bc3cb10d5084609885ba835b177c51a4005800a2692084c55109c1040642e826e800b00144cc40db90222154171825d01b5017e582879d02ca04341088852800b255400282e319c61dd412e810100be06b4084899317be246c4328ac705861e7c582879d021a097448d886505820844161892110ba00c44078a5d10aa20e46aa84c1071602fc0b28d5083ab1804302866b077d06b60d68c3883a70a3c5c641ad8fa606b40e989930aea267c12e82e317be248442e891b10ca22b42bf832d065e1dd46ac8819106a353402a805b017e0b1411b81d507161fac40e8387099908de5ef832f00b615fc196880f1082249446a83271a39083e593826e835b083c2218bdf124a23543ba891b158e1e6c12e82e31242217444888ad132608dc011805b04e606bc0d6816502de11d440b82331ab1205e45688810716207456884d288eb1dd423a84cf0716356211bc775064e0cb4197823688872f7c49288d512362b1c49082e304ba21741378775064e0cb41978cf0841f0cb419782e30eea09741478abf17be248448d892510ba219443d8ac711aa2af413782df0f36059402c805313e61b4c6ac84431a71036e55e820f1135017e00282e30eea097426580db104615d42c08c39102e30646398bdf1242246c42e886504de017c16148178eea09741478abf0aea205a411c4cb0eea30e408488230f3d2b1636b83d118022cca435c4c509d5036e6718d6901b521360d48704847308e434f8700857b18cc11841d3851e1dd412e8abf05c62f7c490891b10ba21941378abd05be05942ba87751ac1036e0028d53109a1dd43cd86d30f3e0cb41978ce3000a074c08082bd06960b8c5ef89211236249442e886511aa036a426c10119c61f4c4cf42bd8fa60af46a987750f3e0cb4197877504ba0a3c55f8d6310ba0b7c66987ef97be2f342dc42bd8eea09741478abf05c628440848bdf065e0cb4490891b124a217443d8ac711aa09bc55e82df00a6059422141d399c6040400281d31aa60af2352c8f10d4911165a5888c857b1dd43cf879b0fa60d2c4cf86d317be248448d892510ba219446a832d065e0b8c3ba80db9ab2213c15e85bb0043008412e80e101b6226c13942bd9af216ea118c7411339074e0028d5319c6001408087d30a5e1dd43cd879f133e1b4c493828f157a059416f82e304ba09bc196832f0eea2afc6ac8cd31a7230c443540bb85162de2002c95519c604044268005134502e625d84ea800b1dd412e87c90f8a08c40e98005064e0b6c144823d06a221dc43a887310ba219c563826f181a0b7c161879f0f3a2c1406e8165021a15d436a8d5e800b1dd412e89c1138a15d425e82bd125e24b449988ad103a22fc46a8b931afe14c42998bc3084e02ec05c89bf000a2724358866b1b061a4215ec5750eea09743cf879b065e0cb415e86d3088a29720e9c77504ba27cc50889cd175215d425e832705b624b45808867117e289c160853103a6109c3588690846314bc562892f125a24d443387fd0462363c4c7423190ba1dd412e89f3139a0c9c16d82891a520d4460682c305820b7c11887ee958b14bc3ba825d133e36442c0898f064e0b6c144823d0f3a0d4436a887710ea217443382df04de303416182c1007e03740b28ac49b231dd465e4d438d161e1c29e484d9a8621344d14d8b90f623326b3c28f17320b7c405484d8996338c08087c90f8a359c6c5892f125a24d442e87fd109a36346c7c3271a0f0b6c6834d8d8f92263a426c8670eea09744e6832705b60a241a9835104de303416182c105be04c4118803f1099362e3ba8d8b064e348c3cf4d8b8202338c3e48775057227142ba8cbe97531dd45088ba9139935ce193879e9acf040467187c91ace24d43fe8d81131d359e14787c50f9230e43ba825d0f3e1e7458285750b02271450882db1b0235cc36a8877101e217441c8b9904de014c05f4d439346362c2978ce309961dd408087c91a86208c3ce4d438202338c3e4852f09961dd43658d8d1a86208e411898e9a8715443cf8b1d0ae2359c29e853f09c2137c22883931aea01bc0328d43148536360808ce30f92263c2a8852f09961dd44118d730f3e02d42b8853e9b17040467189a30f9230e26c4c5171ab9305e60b8d750a7d35ee6bd853c9b0f1aa42ff4d8592061a426c1c9030c01340e02d8bae909b059442641358b7616e40818135092e340a6c0c327194b0b6c65248238eea0a244114d7f816e14ca6bec01107fd35ee09085429af304d440788409aef109c3454d7581d6012c03a4d7384ba0b6c65282c310ce21d26b8c0c7001935ae4c787cd133d33be5348792913735ac1624445913612f467788d1119e22b440e88bf099a14c41c384449adf1ac43c94ce392aa338c4d04b9984ba0b845cc4b7984ba2de26b6c1d30d1934766698d1c98771dd461d4d59865e0cb452e4475962211d4200483d8d4605b2236c32708d90406080897088971e7c196832f0f021df42dc823305ca112c53a44c9889e12ca236c2dd02660d4a080c9a512aa20f4080846d13320ae465b8109132d11b64cc84c9051e0a2414882870572040465b8d6d17be249446a891b158e0cb419783230ef60ae42368c388993) (ReplayFast.packedGroup 6 0xcf416b4d5f822e02326abc3a10fd52186175805904de218442e8ad31242133c3998b52916301644588b949aab1f4c338876a973305bc3228b989aa7083c3bf4d518aa2139205ac5750ee61e7c2998323016a0b426a7c3e5083d2dae3e68b6a836314840d8435985020d641414d4d825611d2436c35f0bad1fc62be8d5685eb1fc443682f498eb087c12b432f8eea0cbc63a4d39897a133a1a9c4491761038669a835301c22eba69ac0e5175d008e2c580229a5315cc5e14d1d83ce1a325f8c77517e117ae573877d159623042f584cc9a331db45a94cfd828e0dfa678c07d025602a2671c25303a12e661d38ab704e21cdc5cc43eb806a0faa66ec76d0d9a310a196c05909760cb2669c5d90ec6175261ec0b3015e045c0a64bbb89762eea609c6ab0d15303609988ab17292fe630a80811a192fb640d891a97b712042a14b8d8af6337227fc4ff09c12d7e35a86b3005d2cf61538b2780e209fa588cbf90c292b46338842494bf0f541eb8a5e959f0c4c18a802e95731e3c3c68313062a2ae255ec78f0f1a180407d8b5e955f20fc2a887910f1a0c14183845f005d29b625e8b9292d712c4211492787220fc247cc4b10bb9239616881f505ad228e0c18600909f0bac144816f0d39213661e87f591b623e234ec8dd10ba17c439c826c8bc72ea42a38d750a7e24342a1458f8f4224a461e458782360522286c18309371ad4359827d05020fd607b802e87b3178c12f881c879f05a453642f185e21a8c3bf420b8bc6097c460411397b61db434b83f50eda1b34286879b08e60f3c3ce820b0226189c2ef86970dfe20543f988a311160e7c239838308920f642bd849a8a1b1db434b8b58879f0f3c3b6869707eb1fd447c43cf8d9a189c2ef876d0d2e1bfc1fa839f8bde084e3fc89230ef9082e36686270d2e084c1058b1f11ca1c02196cacf099d0b8614f8b3c80a7014c130826e85bf138427180fb15e90af66678aae852319bc00c8420847317e42fd84628363051c05941af8b0e2cca0d5c55d0ab200ba0d4c24b0071059648d8bde82b30ef45f540e78ac231ea06dc58513fd02de25785dc812b12f4299405f84a21caa012c02112a9008e36983cf17d9008602f80050522267c01087751a9224b4426879c8043267c4b582e304ba16d43cc80210a42144c284851d00460a3c4a18941012a2f7c6ac864b1242248c48d88ad10ba23f44328ac7047200946a6869d09a5008e12e82e3064e008c04a8927065a0cbc171825d18262af413782df02ca01545ef8b25073d02562c5847308d614344a2864b0022074c59384008047250c4f489d50c962f7c4908923123620bc42e889111fa2b1c04a402192d6267c15e82e317be248442e891b158e219449188fd124a036c19687750b6a009434e869f0046161c6ac8d25109e016c01080b701cd008e2da80db17be248449188fd1236219456380250d3e1a7442e87991a96162c01181ae804b0b8c42e88ad0f320cb4197877503622c446ac88151146008c25e80250936192c621823903520b84405402588921332011c32f065a1fcc465825d05c621743cc8d59115a1dd42c784bb103a008c196832f102a228c171849b0c9608e40ac4023804a008a06dc799065a0b8c3ba825d17be2484491891b10ba23f44328ac718262af413782df02ca015456881ab0d3a34942c380da95a322b4196832f0eea2c441cf42bd933e25ac56887990ae20b8c12e8993057a2f7c490892310ba23f46a58585132e2ea42a3805104e606a4382848d18721f542e94ad192d60b8c12e899317be248442e826f00a22ea44cb85851a9525ae4cf8bdf0eea246c563879b109b1b3411844d380b634920d7cd2505c206bc42641599ab209746a78d24804720d412e80230892134c02a8d39017e056416241b18dfe06c438146a590221a92439c91b10f614c202fc05f12a913a61458b8c826f12ec4ae405f92d61dd412e8005026e13a44398a3913a20c9c16d828900bd21ce2b8825d05721f1c4cf8c0d0a42144c284851d19a621cc4e189e9128a0b6c1448ad11626074a669c54b0f1a1e446148203062e03b407985410bb211e425a4c0d981a267a568c32715a130363e382b90ae2334c6a588738eea09742c6858b0b0a271419382db05122b4443b887510e621744338ac7181a09bc16f82c316f2059406e8d5e99a7152c2eb878d0f2203cc101831698e7101c1c883c09753151c2704137975204dc4cf4c198bae177423d84b4826f263c1448136980323a445c8abe975325ac00284e989d2268a5cccacf09a113a63ea84e892d70a444b58d19052225b40028b878f9e13a667e856109d1167e2cf859b0071017e02f8ad096f31dd419686d50f392bae3628aea964f22544304b0587460ff2420c54b068913a667e8c7b061f0c3c6164291933e0a444d04027804e229a170c25d05c2354224ac3a90d3234d2226c3a3099904de3ba832715a2344c3cf40959732004416f87750b1a162c226879d0daa203c52e88411ace04dc24a84e9012911363cc8d25092a1bfc2268d3080bf21dc43a887310ba219c56382df181a0b0c02f82c095a30b6c5c349158a22151c6ae42918522245255fc3d3113b184439b84ea88db0a54236489b85ce1e02440c2e50d3e1dfa048c8b9115a34fc0488bae90ab22b445c88d5175e227469f48538d361c02411c5e70322)) (q (ReplayFast.packedGroup 6 0x35742ff8603195e1184750c201005d37be475893111da22f4366857b1bde2e426bec2ab0fa635f274fc437005e1534061853e9d3b05dc66645078bae176428384b49ca704747294e9b8bae1c6c2ea4e9981920b5274bc1e10d19379e33a8de69d2b00646f64e6d824e39b2749c7d71bc53a460a385da9d1f00642944e8d8cea1cba60ac33b18293a2e091804e9d131a542468724804f15ec5dc84bb0eda24bc4968933115a22e457388d517622ebc2758c090f020f3c1d480e507ae1a8c0134bcd8e5a1c9c2468695179a16e270cce191d0f071400d4e85855e321a264c4790991301625d8c049d0702140064e81827e00e273fc4b50ba52f4e3b68bd29cfb00144b94e7b8226261273cc5cb028a31f43954e77812216ea73acbf116ae3812739c199039939c62428b1489e716343cf810f09e539be21e8437019203440178a7b001939b62ca80389cd725cc734ce051ccf2d5c44d4e658ce212c428e8d550ba60ab4155801b15a2108c1c88b829cc719c428e841a9cc315cc2dc4e5f97da1df272ec9b302de255a72dc123068139662a2853d01de034a72bc0290add39564db86971365394e02680d297ef18f41d38bf69ca318ac31389e09c9f26ac02c893c980f177c6034e4d91220ff2538c4bf02d229c2725c4590add392623c844f096d391e18d85450a7a03bc22e856e9c8b04cc4558b929b3b01641458d9c9c8703dc19044438976189c1e983a70932110c5c84e4187e238fe210842308ae0f1271ec0bb129d38ee00c81d09bcf00640e74d73845200e25c6c8611289213e4278966910f1cdc4434021834e0082109c62b042515ae1a58b8c804b1e5c01245678ace00ac2b548f58c7a23d2010c79700412c063ba8b00804b099c012442d885a379a44dc7751ae52186145886085d30a24174463f8ee2226a0acc6bd02b1125631f849491031dc44404d7f8eee35fa663c489198d38963b88e24907b18b441e41af8ee606ba71cc73f1349057e110815e9b4f05746d34e3785fa1e4271ac7310f3538ce1dd84e49c63001c0be8c269c5f23545e14e2d8af60f4c1fe889d111938ae5658bb09c531dc41718d529c4f01c415182809c4b0b8c3bf4e238306388614e827c833f056c0cf42138bbe084a70fc15d0311387628c84e09c3707a43464d31800e01ea631c2a30a3201c46434ba18026015463148d3917e14c2322cbd50f390a563228011052a04cc11e84990b7e23444698849112223f40db8d310bda2e825e6cbcd1811386656889270845385e40180149c2b177c3094e1396ae3022708c21514b9383e2618585172138363cf810f09d91be63b688a9115a2b1c490879b0e9e1be460442ef85de1e02380c69f04761c0257fcb4b158e2bfa705c17d05053826497892d115a2b9c5b084cc9c0f2c9469c4e058ee20b743bf4e03887a14f2700c6410e9d37fe06882d49bfb06940e34027804e12726fdc8a509390e7e34b839e9bf323a43084df791d624c46054df589762ff26f9c631174537c6068854291eb12641d386ff0fea17ba399cbc10f39084e1d388f50bde1ccc1094def8e661e6a5b0c39916c21df26f6c0b1016601240464deb80e213826f4c423124e10926f3c6b307661a2c24383969bcb0b744c64de384a61c9a6dcc6571b71378618182ce8beb296c2fa4ddf926a1ff41a84ddd83d21a426eac28104fa03dc6ea4ddb84fa376617f8301005d375e140827d0c02180c07b845f1bab080c017450d8a1a180253dc683040229ec59a4dcf9b9e14f429f843b019e00e46e8c1e7059e08ac3464dcf9b9e079c6e8853b08760b446e9c1270071374634585430912033c01c4dcf85aa14ec3484bf985a20b5c07d81f5005d131655d8b4b113a13ac27886d70e6e13142638bf8913b2aec5a5889c9b9b0a94153801a9b97149c6e4c01b083d371e46289329b8b044c4d2483988c203ec01745e1917e1dcc29880950f3e11c4085803f01ba085c407881914ba20e43f585e1017a098c46045619b8215846168b291b870c143c74dc18f221e341838b289b7f29a418a87909b7b13942fe828297371a845cd448f8fa6123c1bd8139005d123e3e9825106f1038e24985b90b76123c0718a749b771f34129872e9b7319743644db789621f5c2ee4bdb97b614fa59dc05b04222cec5d74db5892e0f3a6d1c0f700e921ae20a8b8487070e0c435482580b204cc6d18097104a200c00b4db381f603bc1694db188be0f026d7c7730b0a1e6a6d6c51900e936ae228843e9b530c4c6174da783e607aa6d2c0f106f934d607780d48be309fc14182a5031111ce2c6832b0f450f3e2bd85b8841b0ea41d083ce82db13bc23984ec82cf2ad40b68166820f064c10686128127020427681070125059e0b38a6e84e312ec268816f1b460e8413882750e72098469a85f10fd607bc4064da382d2097c13848df80b2237a6bec6730ed52e663778d1c909f18fc42748df8c8a0e9c46f8b9896670f4c261857309d50bce31683d3074e35f202bc2f300ae09d22c5c58b1665368645c8d049b3f130c6cf4b9982de2e6439c8ab69b3f16142764d9d8266024a6cdc3291b330cac53a4d978ee616143cf4d95898615cc2764d93890e1ed26c7c53d1b0712243454105820a041c3cf4c43847a0bac6214d698ee21dfa6b3c15702a609b24b1c76f0f010ba617489629ac708ac1a34d6183ce) (ReplayFast.packedGroup 6 0xcf419b825b0f661ebc54182c91e83078410247af867e0cf42b780c91f590d66552845d0f5e17ec7b78fb11e823ebc33681d50a8e13741a1835914ed3d060058f751e813e367c68a089f6f14d434584890de921ae26b886a9f6b302c4d64fb18e7e3eba3d9c5350f661a2a7d7c6251e6d3eb62a2843b00713d06004843d1e812df63e48b7c9f5325bc4c581d312a13e862a6802e9f3f2ec44ca4f6d81f203ec1414f29806a3ea21b0cab11e510d7e1af83610bb53a460b0800c9cb726ac4fc802512f12a363e18e908f5f2a943d785351eda049c1a4812715191ebe7d68aa51f3e3e8426e83af0f5e396c7628faf006a00cc091811f1f66350430b86f4993f077c64f80389cb719c432d874a94ef00144c647af954a3e7c7d083af09ba104c22e8c730f5e0cec19c8a771f611ebe76287af1cb53aae17182dd12e9396e6a08eab1ede14e472d8fb3809e00327d8cc8900710e7e3b885df073d3e7e22e8f9e9f5b1d1c5528fad024e14d47b683489f5b2a9422e8c731f5a105427e81231f5f3dbc1a44fad88ba0f1c40b855309ae394a7d5cab104fd3c0e1158f029f3f205c7cf83c080bf1f4c02f4e5389fa394c2a24fa9806e0d227d0cb8306363e7e0048f419e8215127cec74f14793d06077811f01a52a967a08f9d1f3e3dbc55283b51ef63e847d3cf97001932860f087af0d192a967cf8f6f1f3a3d0465081271f2e2a947d2c3b100192a966508f9315493e8e6ec82829f3f3e7c7bd8f9d19423dbc7cb8f411f460ebc0064fa3902e2a927d0ca9700193e6e54b8f9a9f3f3e7418d8aa50a820b343484f9d9ede3d046508f75824e331c01c4ca19ede3dd465080389f333e4c7cc83be9f37380c0064f638a7a14fc40b8f671ec53dfe5148a3f147a3dfc5184f99805a3ab27cbc039090237c27cacab1179521b61b0886c9f2711441c983be9f2326e451f8025130d3e3e4dd8a41004a26227c6c9ad004a25ea7c5c25d05b60b0a7c4c0051379397672e897290df0f4c4374f8780d600327c2c9b3139228b44b28a19129211b6236889a9f07104c22b84b29f03062c1024a4f949e26827b3c04b1ecd3dfe0898a369efb104c22b83c69ef7049c7ba4f79828a00ba236cd1308d9078e0f181609eef0a643a84f419e823dbc01c81271ede00e47bac11f0a7d3dce65b877513753dc63cf879d1e961b347a64f6f8456088c3464aa5954a1a2a7b6c22b0d153dae093811f0a813da67b28005137a26cc4da8113136d3d9e07580d29e8300d47a0803714ce0d227b2c00513752e765048a35173a279a7b1c41509c13d8605780b101e201ea652ca1b136a272c4c18ca512953d7e4db89cd130a287405d894c9ebb12ec4ca4f5b93e612ec5014f499e9228227acc9ad097626aa7abcce70ea13d5614f8b269ea71d3c5184edf854a3b7a7a8c2a504f93d3e5208a070af6288279ecf3d13fd3d3650d857b14013d2e51d8a030af628727a4ca2313ce27e45dd8a349e8f28bc1e989e09e8b068c0b04f4394122ec44fc4f418876377279fca050af6287a79ec57b14313cee13e8283054601da79cc4511bb93cde3a789a09e6b115c1df4f33819203dc16a4f31805e10dc6644f2f8d1a1ab463e8e999bb23a62796c227068d013608e804d01190ff61e984bb07fa225441d4f2b805600b418f4f2983060a7414240b78fae02da793c45708ba1772792c2530cba073a538cab71512135453884cc9e470c4c361878e9e43154478fc6b10f193c763958725043207c433482548beb332463e85f49e372ec426684bd13f53c661d6841f089e0e5a589c02f15622c4a78bc1751ce52db62588b6c9e2b19a42864f0d8a223c32789c26510353c460bf82849e1f0c6c20f4f0d8caa3572785c5011ab920ce4048833017901d62718caf00e93c2612381c69e0f02ec4a543e987d20032782c4b50bb93c0e10e872a954b12240938aa49e031bbc77fc6ed00713bf6396872503fa095277dc43d1d593be60fc827c9def006c2114ef5805e0ef426f4ef383f2095a778c51503561382777c1851baa1812776c3e309f93a7e2cc8e9e9dd709243944ee989762d92773c21b04ad36ce23087c91b660df407a802f1dcb07dc1674db388c207f40178db304321aac12b4ee385560de41bd824d01ea00ba582c35316092c4e036827e94f314fc29e80c914f10d463b6892116a509b61a88b1304d936a61828c78853324ec14c898e8b0f17742c385d2967f2e2c59f878f1b521e32770c1770c053b7e0ba827c9dbb1e4459f878c9db7242c2ef8aee9db3079401c4d118f7a344276bc1e905ad1c7e38f85d69dab0b5408f80d49da70bec17c802e9da307a400645618f961582767c48900713b3637086e300713b2e37080389d9314bc65387809d8f019470e42f583de0bd269ac2d5059e047c69a4cbd92362b1c1a58cbd13493b162a9854f005d3b0e0ff818c9d832b3c3c78ebf84020a0a286c1830a193af62eb85db08b212d275dc06d053e09fa75cca690d190b261838305059200bc54184370a81310662086fe9d6f03bc7294eb5933a2684759ca53133d32060938c809d63002400383c5005a06325e0c7a317823852757ceaf14821dbc50b4eaf8eda1dcc50a4ead8d221a2c11281ea90a708ec4294eab8f5e1a2a754c22303d53a9e2aa8557159e31ea6dfcdbf0f193a9607c827e9d471f246874d5d8776)))) (q (q (q (ReplayFast.packedGroup 6 0x313c7d144db8a06104c63c841509b632ec40b8ef8997717ec1de8fa298f3140c270806b001a104c281825b09c201cc79c8dd918f200ba281c41304b632ec5c185031709408606785990a81078e0f180389fb716547ccc68b1fc21bd265dc41304b632ec77ccdf10f650b2e16586908a0717ec1dc8dd90a0532ee228831b1bb217ec281c2cf05a23e8c0f08a4288273ebc7d88ed9082632243c687930f8e1f242818c29078219dc53b45039f5e104c76c8c890f1a1d8c3c98acf08a2140c6af81088a07104c76c8c891f5e1e4c56784511f6240841e144139f5e1d042098faf1f323b647d88ef90ce21ebc40b802b005a11747b485030a7a150c6bd8cbb0b62001c01b86e120491c5e01b87169df3104c7d78f991db23ec477c8817078200ac016845d1ed2140c29e85431af632e465d85b1000e3f6a812c1eb0d1d3da66af84e09df33ebc33b8fb108263b647b48faf1f323be426e90239d8a407e3af901f03fe09fa7dfc11313653be67cc83b71f5e10542708073005e01ac2098ed91f623efc3a1800d19723502209cfaf1f32144c5d48ed906b2104c3388ef888273ebc7cc851317523b641ac84131df3205c6af44139f5e3ec433b901b1f320edc7d785131752096c039802f08260a8455887d51df20de2209cfaf1f32144c5d480731db20d646f584130eae161a810c65f0ce22f5a7cccfaf1db20f0c32f867117063ec418d8bd69db33ebc7cc8ed90eae3c82683c99f12aa341c4c74f999f5e17ec7d88ed91f32137480f86650a8e19b44b8901d1f11407e3af8280a03b00944c64f999f323ebc33686651f62406e4b8898d004a26927ccced9077a3ebc2fd8f9905422ac413e4f999f5e194c3328fb11f322f5e7f08d8f17ad3e667d78fb10bf61994329866b1db20ef421d84b50eba1d0c3ab875f09c237ac13e80731f320c742c3853f03ea32e43464ed99f5e19ac32986651f622e1476c5019944a259c4e5890b1305405e25d88aea02b0a0c13e82a700ed399e7338af0a0272b9c806501195e22d5c5f8500f9ff2262a806ccb70f023aac4de89731a32269a805c7811d5625cc5a989a6922726b45ef897a8f5b1eb4489500998762632803c77511362fa43cd47218e420dfa802c5151bd5400e2c9853c9c432ac47105001936e00944c24fff936a0c9c4e54f3f9e7e28fa5adcb5b13f13ff6340879a9f6b172c1be4ba5974a2fc44dd8fb513613e567ca800c9ff726347fcc02512e13f560378ef09b1f10ec6c74d838876360a5f4cbe913993e667ea8f669db33e4c1df8f990d161a447f0802b000e3b6401a86f49fef32dc3c04e918876165429e42c58d1a35cc74841d7858a075c1614ff597be26b27f9cfd3005d3fc617589a69fdf1b7c3da4445932226644ca849908893fb64c88b91133911164c8844513393fae4f889e9172227526d2c0f71b493fa60338ab29fcf3f8401c4fe586f20df41548bd89fc73ddc4d04ed981a63b6424485409f8f27bc7e389f69fc31a2c11286909fbf0a4c49d4f7f8e9e3dfa340c99d0d9a267a0d6ca2d035a1a027eec1db1fb200327edc68f006e07aa7ecc19702c13f5e7e0800c9fab00cc37a8fbc9f7f14f421d84e11ec63efc01986f4873f1d3c1cf4fd38de6076c34640cd819a00321cfc9b9145228f4518839f146d247e48f8a269fa31fdc7124fcf82fe09f27e6c99b1f97044c4cf4fc99c4a25fa7e3c9f3022627c27e2c1f30d193f0e09f8db6809301240064fc19db21a327dec0c3019a3ef25d2c9d31386271c7b98ba49f7b3ef40174d5f8a7a357c2a14f579eae26827dfc53f1486012c7decd4100193eee034800c9f73281c5198b9113c93e0e60d89709abf04847b34a4f949e25c2488c0b31222357c0574f8193660c9c4e44f41902e0f04767c45d0a79327e4dd832713a132262a88b8297c3092c39543598a8e2e0a12dc359059a096a552c2a104fd096e12d8359154a11743d78be10bf6194c0ea8ec50e7e32825f0caa508ba096c3d7835918e60f141e08ec50826197c7dc8ca08f5f199433883c084b70d6412d82cd87261a447b78a5b059a15140938ece87d70784348425b86b22a9422e825b1d8a1ebc1f5861717c2195c6504be1954a096c3d7845d07d6185c1ac83c10cc63284762486b8eda268a340ca2d14762f8452046178cd219d41e043eb87d62a9412d8ec506b221ac1dd86170d0121ae552835904b63b141f5867b0c2f078430b868c87d72a9412d8ec506b232242fd83eb05f209447a043eb954a096c2a88c890ca20eec2a387af10d61f7464f874b1f760fac1a34c9f806e3e0c7814c89954a096c76284dd06b211747de8333066a0be41288c8903c2327c7c04fbd954a11741e0865b082631cc3d7825b0aa2151c43587dd1e061d2c7ddc3470246049c27e4c899f4607cc0bc8fac8f5f2a9412d854706b2117419e833f1f760eec3d786570cd212e43a383ed19111ebe12d8fbb07761ebc3a286808f5f2a9412d83590f5e3b127ddcaa506b2117463983c108263ee619f833d191300e42d586f119113eb616a8f7581a200323d7c1e1080f1b7c346425b954a21ac1ac8b83170a101c32a866704b61eba650cf6f03c21a34348843b0de91ece6ee800c8f5f3dbc7db87af08761a4416685448f5f3dbc3a584fd0593048c01c425b954a2e0c5c286670cde17ec1ac845d04b61534650802e84b7) (ReplayFast.packedGroup 6 0xd4282bc6d707ae184282ac3330e2516f652e849d025a16f2829cddd1ee920f635085c10fee3022176c83d0fee0bb2828cec514f1413e769903ca09b1ab421b84ad076e153c231504b80ca0032824c0051365411e5678792a08b18fc69250439bb240f616882cf019240f2820c6250ea140fe6d48a829c2b1ab414a903885db1a8c1768c648327064c36c8e14a07b0784017503b94e6003281cc6ad086e152423142ef95ce0bba329c5110ca5387e0f98e1e9b330bbc6cc45c187521a842f741318262170281bc7d7028e2db281ac115206703a40a4502f87be0032777c02d1ddd40b603584e4a05340a40c28a831add40a60ff86b102fa2b3c21b8eac9fcf2a0c3c94c73887a394c701854501de2d7a52cc51914b1126e2fc849a97ff01b414248a78bca1842434c07318e50ffe3f988a707fd127e434892f05822ffc3ce43ff87fe1004224849e9fcb151c802418b8bee062a7edc333007121ae4358ffc9f431b344ce4f9785f23b927c2cec50a7d3dde5c88f658976264a76ccf97152d1ba6374872a89af07fc65084d71add395e59c8185150539566ec82d09ca710f41cb868b090e3e6268ecddd03d2058421d868d04521bd265ecb590f3931ce76284e4980314fc29e80c9086600ba5d2c0d1152e239416885451d8a1e9c07d84530add105e2ec84170bad0b1648182c5030d2dee064830105a12a6e14f8b128f5f1b8c68e47a78a923e82389c335007119e621d86e10d15194e2a384de882b1b6440a4413805a395a1cfc1ff06410b160ff82d2852b062c3a08fae84b700e406785448317062c12d82c508ba0f141cf8a83052a296c53981f50f4d0a560c5825b06360b1422e83c5052a0e7c2a285570012104c06980351f32062c12d831b058a11741e2839f150629cc0fa8cbc8827062c12d831b058a0e7c1f58a82873f0e7c39f8652873f062c12d82c508ba0f1400483c7082a3df418d82950732189472385450a9a194c20980d3022a176c3df839e8ca70b1422e818b04b60f1414a8e470a9a0c6c2a28009078e10547be841301a600d408a85db0e1e3e62209c2c508ba062c12d831b052a391c2a6841284b73ebc39f82c508ba0a540c5825b1db20e4c7d786530012151407786788cff1d743ab8ebc8cc330e44d244db9bb2405212dc2c508ba096c26d802f01922a6a26dc2c504b6135a209c3eb005d062e0c5873f052a0b1426d85530cc2104c00483930a8a19e606980351f311986162825b0cc1136e0c586650ce2205c14a8545058a11743a186730f5e151c2a88ec509ba096c52d8a731fc20fac36586e10e2607d40f98039022a40c414184da8c2f177c5a244db9eca3e2465b900b16ae2e920c5c2c508ba096c7ed818b0cf20ebc30b418b8316136c36f8a5a8c2f104c30b8ec483170b1412d818b1fb619e41d78f8489af39541f5418b858a3b142a984d7052a11740c58fdb18e6136c1c983eb1ca5185e1f5853917f1062e16285511fb6151c76284dd0c4a062c26d83af0cfe0e4c52d8a7307d61b2c0fa81f30c2e0a1414382a318023ddc79f4617a0521d3c79f44db858a096c7c2418b858a3f6c2a38ec5052a096c0c58393075e151433f825114e61c3c0fa8fe483173f6c1628ec508ba096c20984db0c2e3b4c0f08c4b03162dea7edc2c504b60ed47c2c4130cc3198476286911cab14e44724b7b84a23b4c102466183c23b12329c6650ce20f1a14acfaf0e860a5229bced305a5140e4d489b113562eec4da4295858a0a542d685ab0a6a3f9a14ac5031f5e0b1422e82950a96154438b86530a6d197e3e48b7a852b140c7d782c508ba194c7ed8717052a14de1e3865f1f6d0a567ed82c51d8a14dc1d78faf205e198400f84dd09ae194c281857104b6296c5398d830d9607840fa81f10b62049408d80ab2062395451d8a23145a279c4e9896f052a254272acba5125a24cc57388d51ee640b472a89e5178628e272acf850efa395434b8e67139940c61be876506ed40be7ed82c51d8a140c65c90308a6f0b1429b825b205d40c6162853514b61a3c0f084129fb70b1429a8fe11be1194e2818faf058a14d43298fdb19721a2a817c8e508253f6e7d786530a060b1429a8fda8a073ebc39f8743058a3ebc332845d0ce20f1c2a385511d8a137426b8673003e1ebc32c85350ae2096c3128a5b14e6360c38786cb0e2607840fa85b1024a046c055837d134a2e944978933117223a446a8995132240b455f85bb0a06272a816ca211362399c4e3502b825a297265ec70f0f1d300660087511479300665b8c01137a274c65e8af0980332fc3a8892f13c628c46008a04a05340a451e898913a20a343a85029996e403448d8ac70e9e1e6c51f50278a6e2fe238fc5130e3d37c62ca8df09f4f0bdc15082cf04320de238fc71f0ba90b1616283930595363e25d8b90859735ec6c78fe6858b104c12d82c50596096c20982c5204e32ec12d84131f4e0b12813cddd0a763b5a7d3c53b05a10b2e16584510a763b5c165853b05ae3e9c0f08125001a00bc07b804e9f4f0b2c29d82d703ce3e9a165c2cb0a850b16209825b0a7a14fc53c843b03c20b3c0f080cf152e07fc1625025832e08b25f0c6eb0f822f8279cc0cf05ad3be618287929be3166401c4cbb9be2003264ac7d7192931e67f689948a0704cc4a544db8826096c28184db08ba13747628c4f9bb2)) (q (ReplayFast.packedGroup 6 0x1c7c39f86730cca00141508165132a18944cc857b008a14fc5d3853d17b2047c21b82bd06f50596038851b204637aa09bcfaf21963ebc33881370e86199439f8f730ce618942ef816502d20bb44d58f59135239741d388ae85db177c339867105da256c4df8cd919ea25da176c67305da3aac2ef873f05e612ec7c1881d12424032179c95f138625ec144825d177d0bb64ae8979138241644854169931a3ebc33981370ce21d0c39f8f7302ca18944c889951872177c3e8873f1ee6264c7b290910d9605a44aa80e187a630e42ef893b05e6223c4468897131e236c5658ac715762d2c3fe8cb305da2e6c07084f307a105a6153852116a20c742a681430bad05962ef8faf0ce21d0c5388673003e18942978165135a255c4d58f5913520f4c5a7893712e605a444788b705e613bc49e807d1a5a051c29080b0926f0a845588b3082cb177c7d786710e8629c43128f77126e33640b28976926f3e0c39089950bbe19cc3128993074e12ec49b881b127222a457989528e431f443388673003e0ab40a385210162176c6f681230e412ade1478bbe92730e9c1798e2b111d24de49c893704ba05bc40d88d9156d3dde1508ab1132226545a8cf650bbe264c598c3a704fe09f4028816316612a560ad800c94eb272479e8e66882b26fc0718e6682ab105416e83270b0205544f4458187a62d4220ac9c11a5e270a09bcfaf0ce2433486882e50e7e3dcc09b42e5935a26ac4d48d2f136104de3388991133210547bb86731332189453a86730bbe266431f82e50c4a236c54a8b9b0b0204da20ac5df1332189447388ed11d6236c57388d512622e6c20a4f77924222e47bb899494eb24b453a4f778af63dda53ac63f05ca30243508a74826f04dc4af458194ea24bc45c83d10b023ddc4ca4a75865e25541e8c5df0326433c1e88a74952b2b2c54a8992a1a31d0c7d750cf8c221b5c53a44158c7e0b9420a844aa19b3ebc865c665133534be2bd8bb88e3f151c56c85130e3e34bc27050918e662d121a2c55106891b1636290909d6f14f475b854480ab133c02d8054a193061430250c7936e255c5d989a695ef2bdc3c950c59ade14fc0ff80ed005d2e4e4c98971172624ea687c7bd1a1d430e82384370d1543064c085df130542fe2438483072e003285bcb5f0d06153485b50bd8d6a42e285dc7a70a7d42e63d38e9f0a7942de06185409f8b154c7628b5f1f8a34da85ac43b12090c7653e81f5063942ce08c812301613eae14e8faaa16323fc4cd4a91886e2a42854c24d06ed421e19d80389bf3118429e4dc380721b7c85446eb8dd60ce43da4d6d822a00e2697c1151ecd21e636f86a90d873dbc2e0c68d1b4e181226aca830d86370a25fcdf912410b0e21d908685831aac43c421398fa19e20aac5df0ee21e0449088dd0b82246c43288ad074e2adc10984cd09aa1a8c39d84bf05860b0406e81551a5d219e16e877115ce219c70282c10d2a35b2857c9dd144a27bc6c789fe99b327544eb897709763362856c9b5135a26a47ac8b909ec727c44f4861713a91006154837e867b0cf42004d699d5635a25d3cf630a7e3d9c2724879974e21e2855c54b1a890b2e21e82ca90f32a0c43c4ba780521b7c75c81f5174d21a60148868a1530cec2d687b4a14f018c00650a580de38727b0c0190552143c7b050a3826a34fa106c1e1212e40ea02ac055041942866af84e4a13f29a42ab8a810f21427625d8892a137392425b847d0d154266006909783c237fa5d6c299175942562aa8a7f0f1d224e3ba8893183f1dd460f4087810e0032849c51909bd42462aa878ca11f01bc5d442418d7221c41208eb90d22120c37a508d8eea0c9c16d825d093d32160648c851d31422e28f82a300da050c6434ea79d4e36fa844c17f005d421e4829050a10b044c50e4f09832e3c22841c0f101e609fa840c5490956174a83fc9f3022627da83eca030226281a789c5191bd534be4048d2f1e261f8a6eec6ad1bb941ee0c4815d20bd41e63e58baaa0eb31f483a5077a0ea00e400681e71bfd419e38c9067165134f60938d3c9cf341541684d2584460b4266cc25d10351c26217870908c531de12586e31cf11c26384848a958b07641674abf8aa2351244ccc7d0dc63362278ced306660df2249c29d02fe071a200ccd50019040e4d8825d12fd038e4eb857b13b501161e98ec503da0114497892d126622e44748ae711aa2afc2788ff70b761b6408180e2808b0f4c3b685df158a1e6c3cf832f0db2100440788b7119e20b424985bb008a04bc692440191b62b9c5cd9044879b25cc44d897485e30f4c2004169874e177c46d8ae7156e17041788c7702d2202440688991a5e10ac46082610fd60f341c7504585ca411270ac253053a1f5c558837894e312bc70a48a5874e236c5658a708aff1abc45244158eda15fc2c0863f208a202420a879ca0a7414c2a242e58d460b9463250758cf241d277dc00b1df541d601c86e31f8141ce3eb8adca0e33d744c9506f82e6077c102506d887a2412835c9b515e2272a834c7d7027e2b72833c0f30bb1377621b8ddc9d172e947458038a0bf417c74c5065887a19e43d7825aa0c73a9401750618192151282fc4370d213a6674c802ea0bb1e9c53c5039895e40e2452c2ff049e07840bf82048b7b22942de505b9bba312c21b8ed29b330ca46cc505990ba) (ReplayFast.packedGroup 6 0x26d451989f1146a28944c1869d14023d3412e8cb70976094c2f58bcd125a1b2c605467d8086011454e853f0a7a1f4c3b5867d0ec6148c1298bd916e60e041bf80ed023e0c7c58a81ff039119f64d1889d135627e44f489790cfa15ec6a6467d93ee26ac4fc89e90cfa32dc171857b04a61e045e6837f12361b2c1918ad6953b1f4c02182a10ed614fc29e8bbf171a2a725dfcb7704fe2e3621b8ab096ef012c0758076953b09fc0518f67023e0dea022c99d13321d0c022473b8e762a7413f4b0594be13aa022c6f7008a1f4c485c90b131922966d3869090c3229452089d312a2262c12e8860914b3dcc53a825d114a2c1253ac97b131223d44ba4155882a29d43158154962729044e88c9f1c792c165038f4f13a230344a748a5a016248440e84bb171a270a022c6f7008a1d0c4c68999114a242e4d2890b134629d44ca898f004e15aa485c9f713f227a44e088f58af6399a452c9b5146628d47a68e67139522764d28991132a34bc4cd480588c22012022c043008a094c155886f905603ec07a8380905731f42b7880588b21cba3fac2e3177d0e367c1867d000a3d644b98e5d071a24f23b1c76b0a463e0c33e80051eb2255c4b98e5d127a05941c6467d800a26aa022ca770086104c15087430ed6391c02285230036197c63e856f04263bec25683f1083d197e1858ea4808b1d0c1508413003e149c589802b0d5a114c54882131fc2151475b86cb1ada02a4028899d132626640228b7713ba18e44b24045932a12ec5d788a9158e2aec5a5804518162c1451640459e9e3ee2021cfaf008a010c41f85510ec6138429f84df01d629a414a40bb935a27a44fe89c3017625122c7cf5f13e5010e7d88faf008a010c2c787c70a963c7a2c7c0451f5e010c3a1844596fa1994336866b0c4a11145d3869d1f121b3400289ad12ae26a44d889a707a615ec24c823d113a23dc38244458eae105e69586c5159d010e7d780450b1e010c3e3854b17561e348338203088a30a418b80ed01e615042ec843b082e12d2222cbab0a962b54550853c80873ebc3a1858f008a3ebc31280430cee19cc4ce8f8305ca266c751844485cb26dc51d8a2f13e6289c3ba85df1215010e2c780451f5e0b94338865f0d3a3a8c021465f8cbe28ba172c58f008a19f41728b7f136a28d4512896713063d3458089ca85e727244d98981145a27bc50c8949064e02ea007c8ad112222e446a84d1001e100a071c5df0d9a30143fa82f310562014071869b0d320e9c24c8e2d135a2fc4452892c905725ec61c8976900b20143fa42f393b60bcc4fe48058bbe038c1d388f510de27f2071c9a913ae038c84e47f593aa27a44f68def1ec51a7600289b484db009451641ed8dee177c6208ea31cfa00147c489ad1eb2255c72e89b1134e1b342bd823d17f60f541eb81ed04da0b643c98695218e1fd45e4426d847a0a242bd86cd0bbe405c59d83a90d3a235c136869b1b351a7639a826104be1e6c3f5892f101a1a6c34e41ed851215ec5419017181a2cec0f683a9101a20144158015036e211c4228acb158e2d2c544847301063412620c6f71cb5242e5018f4b1e8e3ba232fc58f008a3ebc1728671136e28ec513898512d23d6c3ba85df04ba206c46c88591792242c34a865f13990b960228faf0cfa1f1417290790a96419c3c642e58b1e41247c4800505c9163e0228faf0c4a163c33b90d117822672007cd050b7e01440078cf08b1f163c4ce4bc198823a9c75187c7088a26cc4ee8a2d1e7a27bc4ff87751a2911164d286cd088a26b44d48bc1136111163668c3b125e23a47b1899111220e9c2224c4187a2267a61cc57b0885301636689bf1386271c5e0cdef0c2d163e7d7804507a243447538ea30f8e267c021c98d1332263c4aa899b008626944ca81918d9a15ec2c7404393362654312869b0d32177c4d289930eea1b3461c8bf10af612ec5e08bfb125e24cc0c883d51172207446a8d050086084453743d18f8a3c8c5418edc865b27c46028a32808b01144ce4165851e24ea022cfb121a23ebc0b2866d03160f44022891114ed01167d781650cda0f440228f8f07a23ebc0b2866d0cd6007c0228c41065a33644d2901d18e50cb67c18cf5131a396c1968f8c99eb403c4b94cd98faa14840a382ad1d7a00d46f64c7392e6262c699901112e90cb617180251f520cb44a84c419f1200145d38f8d136215ec2814b058c2e279a0b4c1691335134e3d38bdf03da248448d88ad11222b1c5d78b0509a61e725d3d00114752e6e11381a496a328e43668a409663289c3668a2c90e331640ed88711bf905ce00681731fb925762ef899a92a7118436448b193f2282445889509273268c089899a926f061469b49118a8e22be28984de87a33ec41e8489795621c7e841837a87a33ebc3a18165008a3ebc336866b003e062c3af875d18e63bbc24d860502fa3ab421d843707a200bc019800d2106019c0638ded09e7022c027446d81c62f4a1e8c6f50b810bce1d386171c56239a176c4370a9214f215ecc410ef904de09b89bc82d33f2c4d241659346059471c8fae82cb01147e641379f7e26da022c99d1f5e1cfc4d289a31f5e1cfc09b871f0e86011433986650ce2263400f800502ca26544aa893b131e26642bd846c82cb01c4153851b122101167d7866513363ebc3388743132226347d787d3026e))) (q (q (ReplayFast.packedGroup 6 0xa9c1fe8a830f121e1c13f827d00c607cc0bc903a90e31ac481486008483090435885ff0c020ee40c08a832189090615785230032317c75183fd0aaa155c54187890f0e0904837909b10e2109418d8690953b28744db8f5b140627344f083270b010ff6291853d1c920ff2539cc3b126623544cc857b0b7624ec099898e921728045c080e313fd0b964db825d05c922c61938bf1121602ea2c7c9cd064e163a24fca0912a2262c14b89d288331cfc011804304df1f1431f809f8d561f143c78d45150607d4539854b153a1d0c0fd8c8d07e21c9c37181ff191209bc62f852303461dac210809f014a1a440b085391f6509be3e28d450d561e3c54183d11f06152c54e874303f607fc16c8b7f131a198400287270d961cbc20c8287132625c44588775093e09bc4568737172510663b5841903a12a762aa855715062ca43c781fb15171cbc64684b284df22c43ce892f10ba207413784bb00b2251205dc0bb12f518fe36286bb1579008e3a180228adf18e44b6456b8ad618e431889688ad72784319895a808b33d40c181d1039a091c0d24023808a010c2b58023054215bc3ea867d0ed6147431f8ab10a9214f47c984550bfd18fe13e827f030a2ddc85d456f9346265471c8043008a15bc4c9873f196e18fc17889b08c7f267402180450ad61cfc2b789931c722a74678808f06961b34636892f125a24cc45c8ae711aa18fc4cc44c7898e2a2a67ac17d1bad18fe440857b0c7e428a678c99d153a1b34636892f1266235449d89990af639da54eccb705e228722b7c043008a15ac01182a1153a197c35f856f188311742ff44d384ba12ec5ef8e0912423dc42c588ad103a356454485e50bce1f9a176c7fb17bd004e0098a34804715ac0228c4113462654678873f131a25c40218993097632dc3ea89a5133e3fe4155876b0a3a0bb411889910d9a18c401183d309a6380c7488aab096a06047bc85d899e3010c66cc67d0d52229433c85ff0a3a12c449389571ded31064d180450086310439f8cb719b226ac4d889ad05e226f266cc995008a310439f8cb7008633644f88a1b05e228d266cc04518821cfc65b8f830ad6010c0098993193f2664178c4bb1c121a046054013800a069c5118b5b13f2262c51d8bdf124222b4448881d1e862e545d78a890bca179c1cc895100a21f8c2ff880116be004c0a08c7313ce126431882f098e7148c7424c6d98162662620c56b008a010c39f8c398d5217fc4528a7712af1f4c6be825308221cba2b5c56b134522964528b6c928f14844ab456b931a263c022856b128e1cfc61c8043128624fa4f5c521054e1daa13ac059115a217457989eb04e9251e4a3873f131a263c61cc99d134a267c601c6cd20212dd62ec90330a81251e2b5894700892db635485ff0c023e4c6c249478086250c4a34957855e1daa4a3c6a9114a0bb42ff8601077e240c53949438fa21474258876b0bb6174c60281430f4e2ab435f81f90e5d0a5e16d825d00b20a2c14b456b8ad6268a49fc6a90bfe18047c9818502fa3ab2452c6a90bfe18047c9818102ee3ab2430cf9310533f84452456b808a010c39f8cb7132615ac4d889bd135a15ec7ac8e09197d1fd64c78af1124222b435487f50bfd15ae39f8999131e2bc448d8ac7132a15ac4d24103996e237c47a882902060402414ccb710c21aa439b85ff073220a2080ceab138e25fc0808a2291eb251c49f894511ea254246fc9ed13d227044fc897912860c9c6c08d13163920a6601900a8feb0e647cf4045808a268a1acc7d10a3a1dac1ac8c048cfb1f5429088288ba31cfc80d4045933601144ce447f9eb6044c5ad4045808a267c39f8dc487fb0c6c20d839508fe0fc2070c3c9091a106a022c04500861f442e882871326038473282a105560ab43a1899b1f060ff43fa8f5912e6255c49e867d13511fd62ef88df13ae25ec3fa895e91bf1dc456b43fd9402260c4b3894b11be277a070c743131a26744cd80450ba22dd44ca85df0ee2264c3e88043097603841538f831182239c1fe83598fa212c45b685d3014e2b44211839106b1038625d87710fa2010c39f80e1180b1f4425885db0ba603d43d38149006a38645dfc6af0e5d2dd602285d11326010c4ca87d10a3a1dc429084bb0e7e03864d28ad71f060a944c8895516ea03822e8c5d11319237e25d867d851e237a2e8c67d0ee217425c6cab712bd17b602c82e304ba1dc425d881b1152246c42c8af31c4a17b41394b7384a6073c0e8815b1d8606341c0820118d917464ce899b008601143e8876b0a42147400e85d10a122dd44c9899515ae3e0c1768f768ba3094c0e781d102b6069411482270e5a17441bf4ad78bbe12ec46088e707fb0ff44c8467d933601140218993133a1f443b585090e7e26943b889950cfa263a022c73f0089242e68b892e9027288450c8a1b210a288a022c04513391fe65208a071e9e4272022c9a3008a05a23b1d07f13dd0406145805902020d42022c045133119f625d85df15e2404473389210dae1b642c688ad103a2064266826304ca355a2f5c4bb11360e3660f892c808b01141c68a33146a3ffc8358cb712362b1c58e874314010e363a180450dee242a022c045153a17ac14382ab055a1d0c1c645eb8bd626621fec4bb0bbe204c3fc83a70c56185c1fe85ef0d963a222f5c0450e86010c3e98a9d0cfa) (ReplayFast.packedGroup 6 0xbcc5c6426f8a3a075c6be8d550d2a09bc4af449f8ce6007c6f6438d8ce60bce1558b731af9055604f815505db28244e18e67140d09be14388d68477274c274895082ab12ec12e82670bd61dc441d881b118222f448d892d1b1e35a401c869502aa075c1c689a483af1f4433884b116cd05564df889b13cd040e4e484e91291038e12481d6813f27044fc8e6713ed004e697826f133a1ce4398857104ce177c39f809f1d46004c4d689ab136226f44d988b50f361b344db86651871004e2ef873f013e05543988571002628245018a070d9a2f447fa40138e621cdc39f809f0bbe0554133800513261ce42b880e310a2040c3368297002608ec4b08a1c852f1cdc3988a4119fe28e211dc26705e2004a071c267000a038c336823b144633c4510423b84ce0014071866d047629045a888b50f3508ee13384d300250556133823b0ce2055211dcb7f0ae2099c081866502ab04040024103945642bc1718c671fed04063e982ab04a6323c2d8812718d1038e51582ed1291027e4c6873f0e2e177c2b88267013e32e400280e3047627fc503866d0d6231746d3868c81c71cfc133809f000a1cc439b88650bbe0404081885101c619b41fe40e3945a038c513410384ce001424f82f30cda02ea080c267000a1cc439b88650bbe15c408088510cc2040c50e89611445040e2ef87370e621fe4520858113c9040639c8267052e23d43fc8100813f1cfc2ef87370e62099c0818591013e4122081c26710ca0014339810310a222945158a2d02aa2862081c26705e6040c3804865935627044f489ed13f2001446f832710a216044ea47f98e6e1cc4133900b0fde248445688b9110e13aa281c72d184a1c9a137c26f133911de62f89de84df34bc2b8826704de11dc39f8503135a282450187750d9a1e6c4968ae712263a8c50345038ff2263209bc9b7136226f436684bb1376218409b8c0b0a0621663358e088ff3264c39f84771d4611ac5a887f888ef11dc4c6458f855a148c6aa447796fe264c4ca846b134509be4c68d2f04de264c23b857104ce1cfc2f580050b1e21444328a0314122164485486589760e345118a3b13ce110c5168859888a0ff2428c523003219dc66b85b1024a046c629438d871a401a2c7c267093e163c36688b0852f27445038297129d09be137898c8e071aa47b7426f9a5e264c23b857104ce1cfc002867304de17ae4e88a070bd62902380cb13144118fe42c8b4b1b1d16463e286650c7d027e339809e88ef26344c9899508d712ec268432588b612da11dca091cce270a0ebc6730e4d04461268181079504361dc802e817f15345af40418bce17943b884bb017e1a7c11d88811242248c48d88b911fa219408684ef09d6044402086cd1ce9044623b846b0e0501060888591118e232c41a87f300820c947c5410d8c12183438040bf8ee20b6c12e84bb16a6248448d88ad1172219454487eb106e21440eb8041017e043427646c38d521efc36f87b50e4a1a2c36184b11f2534be00789a0965b12b459648938d9a224a55accf902e2202c02d84ce82e31a6c0b88ab48bc312f42f041678c5a059a696c7971ee11e2e3c58c609a2f0c2c75d4d158d720faa30bc62b0c2d111e79084468f971f2c7918c2d1db9209614588249a271db46cc4ca58e823d125b9c7d716e53216642802e991303447454c77805241725a7c3d7169d1c86390867c8f171e2c6d94c6d8d0e39ba627c7d31cc92fc60168ec094f707a453d4bed8b9a31da5efc599216d2f061998fa6832718b40c94ba1805a313a5c0c02b1fd12b7e3b98ade960b09747144af38a2a423a54ec553214922660148898867b1bcc19e4493849a124a539c4b11cc51bae3e086ea93e7154426f48618f2e3dca41cc3931b551e26101883889a309743b8841997da2f7a1e5c2a91c750eae1e583aa85cb04b42db8b04846f15f40f6c12d0b75008e19486d90f4500863548678801f008c0108743001d00863e38840801f1cfc0118ea30832010c71c81ed07fa008411b84d1136a27c450d8a011ffe3d344ef8a250eea0b9424c84bb1ee218f41d382a7125e003c49944d18832008c751873f1c7207b402183fd00423a8c11b8403932218c45e042e58832008c7518e3903da27cc11bc9b7145e1dd454e40219702023c172890b01c626d44f88a1b13063ffc7a689df144a1dd425d80211ee212641d3863d125e22b444888b907b2134420182371741038e48586cd01c627bc79e89dd130212ec5f789b30e62224a071ce5101c50b96172898487fb1ac42ff88610c0107b620c8023008607b4753887107fa010c01181ed10e20fcc71c873f1d4610643c4898d13e7267449ec9950d9a29ca3c4ca1d136e28bc4f98f5b140627344a68f4b144e1dd42ef8133113624bc49988ad1172207446a8cf909d6098c13285bf18560f543f38dfa83db38e439f80230832010c0f680bb048229da05dcea30f1224f43ba80bb11be2fa469986cd064e3c1c50d493d935626c44d68f59134e24f44b9857b1c8902ee35885ff07323a8c3ba88df1876198449780bb115a25c4579893a83db0fcc39f80230832010c5f8824120922e9c34e862703d92fc671c873f00463a8c20c8b8197020bca458c77504ba22c44e389c30af642725c0cf83131a1dd433088df1ee202ec4978935097620743fe85df19491e262c789b687fb)) (q (ReplayFast.packedGroup 6 0x74e33287d305421c9435e88970d7d06460e9800f0e7e1c5c1a485b1091211ec24289930fa60a842b882590cca04043b58c8f0e4a094435e8a9b032109664c9873f04b219c4136c89d133109664c981d3001e1cfc38b83490b62122423d84850fa60a842b881010ed6323c39282510322345c10941919b96064422f82d90e3e00ba0e9c9930fa61cfc75182a1001e049c092811b06f60dfc16c89951346094c0078571097606442c7801f01523fdc0288b8e832326640aacff71242249442a893a8177003c2b8897312f625e425d8041130a1cfc4c5877509a5010639f80050ce6040201ec99d131a05542ef802503221cfc020803d03a6266a01ec00f1972177c39b87310ae2264c17682590cc200f44e389d313a21604178866b082900f639c8661007a288c510889b10ce24b2020c00f1316010400290c1088a0ff442880ba807b268c2f385e50bbe1cc416e87811242249445688b911aa2ec45d78d8f1a7e16e401e83531109064600785710e7e06441e889930bbe096433287f5134509665158a2d1cce27220c8c0410b2243020aac99d131a26544cc8025001e264c39f826d02aa06440e9c44510e1064612c8025001e264c0e9873f04da055465c87171336267c4c7895503221a54139419183222692139cfb721850966012800f1326074c39f826d02aa09cc152800f0e2e11140c18cf5034a072412c81fd114509ce012800f1326074c39f826d02aa267c2018851127a2692136c4bb0ae2262c7c18775104e0f320aac73f02aa003a132cfcd1345098e45b823b95962b9c4608bb70e75017625d877115e2248449288ad1172207446a8bb1175e0e0c1328263042216ec3f18133104201720e9c00f0ae21cfc0aa83d1131625ec3ba83cd097608ea0aac5711346263c73389a48083262c53a897e804b2684009cd2f002605544c685970b2a16642b88041133a3a8c39c87310bbe264c4d2826d03a609cc4d182e3004a19b44cf86cd0f3624b457382ef0efd09ce2ef87370e6209cc4ff41d384ce0bcc13a801d04ce28ac4ff89dd12920b8c6c788b7161e074c1c6896484db1f5428e826d004a040e15586770ed5027e0a385211bd9010639c85970b2a15c413380410a961f1c5d5878d05b2080c614831701e6351404f89f1146a272c8038025125e2174274894b0a42317c782409f8f8e1ce42ef8c37013e040c25a85dd0a4217ac35885df0e6e1cc4139ca2717de2772081cc370f8e09bc3588b3113921e84497802510ba317c081409f8d6227ba020c5970ae2010451a89cb1cce28ca020c52f0ae216d42cb809f0e62165413385df04e60b6c0209007004a0c64497866d11720e3c503839b9b1e27921c7d007125a2b9c1338d6905df1a542ff8f931f31010604f8731141228ec4e98a4113ce363c02082ef116d0b6e16d827506333e044ff89dd0f3e2b046c742db945a09d633288a484e7177c2b88597013e099c18c87390b2a166428e838f134a401c012892f125a19dc42e8ae704ea17342e1839b04e6274416d84e9129e0abc74a427384ce0b8c6b486950bfe18041dc83b102c606040bb8273005e003402880c701f90e6e2ef8267123e28aa13ac85d0cee14743b58c5f050e0e6c4ca89a305c609d449d439b94560b8c081438f92ba081e35481d70071055669780130b2e15c40aa89f1140226d451a84bb183e24b4103838f1d4628ca1c7c9f1140212ec4da82e3146a1dd412e881b12363fda103c89b1395055669780130b2e16542cc857102aa26b47ac89bd0072081c75189ab135a099c430838f13520f4c7c18ee8871f21847ac826d136e1b343cd892f18362072103c207137a26ac133852f134e0e3c2a587c70f1a1e44101831701b203cc1cd89a91b1e22ec47586ab136e1b3423f439b8d2a1f1c4de851d04de17744db848d0d9a1ac44d986270dfe23ec47b88dd11d22b1c2f7817120ae11cc6a3438f934e081c430841913520f4c6c78ee9169e22dc45c825f04c22b2c497844d0f3e0cac3f98a5d11421f9c215839b071d10664308267083226dc269c6cd0f3608ee11d892e8833269c4dd886104ce075c34a8cad124208ee7c1881c82ab34bc00985970b2a15c40aa8ea30f8e152c3c6879104060b6412e826718520c5c07980f70832264c2e484b50bba14842f584d30eea279c31f823a8bd7097450489c31406251436684e915ca1e822e4c99304ba17ac2e48b5b09763d6c4e186cd0f4200944978c7310ba13a44a245eb8eea38e22e4c25d118224b42e489a485630ac43b545c98cc2267c36687a488ff18c45a244198f8e42aa137c51d11f10556697801302aa268a136c2f30ce2127a0aac77104ce16642ca85970ae205544c987d504de10642e4847f04da134c4ff866d1f1909b662f866b04d911fe20c877108fe19b433b84d313fd17263ea867d08fe0aac3b585c90a3a007401c824706fe2c540e744d384ba12ec5b283d31e8e224c4f3447f8ee20b8c12e8267004a2d6c5778fa888331dc412e847f083109be3b8826702aa264c12e82f304de265425d883b117a363c26986650ce22772269c49f097620ec45e8cd9215d127e28e84b11afa11ae00d8de885e719f40a382ad0a42163c24f426f85c6097413786730ce20bcc4a2895f156e275a179c77104ba12ec5b285ed07a62502137c5e905c60974133846b0072251413789d7003a) (ReplayFast.packedGroup 6 0x12ec2bd8d0508e613ac3cd802307ae1cc40004083932604b4497807f0e7e12ec4d2857b08e61e6c011873117f60f5c40c8883176204b4497857b0f361cc44c984bb17f60f5460588fb00aa17a41cc83ab035a27841208a38800300c44078613108620b40ca8001010501fe0d3893b00b20a2c0998387115222cc55d883110c605ac6ce809700fe005c40087e30bce097c3098153178904b64c789711332082c0968633071a2552096c9991326082c39f88b900aa0e341ab838f025905ae1ea88a6802b2004404801502d606da096c8e912aa208c11e8289097622e445688490bd213345448271065a1f8c3f6812d100220b400a8083036a05b4686438f915a2e521c6c9930e7e22e41ab899304161bdc39f838d071e0f361208990871f1f7c62f8990871b22b41c3cb9512750d5e6c783538af62692196c7e310fe22141d5849717ca2402138c3d5070e1842134c8ad1725082e4c98055115a2ec41cc81ad133d06ce06482d6835b19946c341318b22267a097c7b71a56041e3628a7e80ab25c44cd8055131d038609785ba80ab26544ce8999071e264c1a980550e9a009407081070af61b3459d8443026206b2083c32d07e6041a098c955051208f413841078ef60ae4297896f051208f4138887711a223ec08385790afa06cc3688a5d0ef2082c34c869b0df604c4405420b847a0a2431385df09762f2438388d911c216dc40d8ad306ae09a45d741b3847a0a24313838d0e0a1a542db835706aa0b641918793189608345414107851208f413888d102de12ec3138b3b020e1b4436781b3179212540b886fb101640ac2df41b391b2238c5a5884b09d6183c0d9410796760a2411e827111f605bc2ef84bb0c4e0e3468f870517f61a6c24883d510162024401887d0416211c45b88e7020e06dc69f8a5d01020052105c8c104161f92138c16f0976189c46e88ad1092217424a8271156a06dc02c8e1681c3264c1c7835301c20ff41e6832d8bbe12ec31389e708860cb42bc857d111e223446d8acb15762ad45ce8e110c2d0ff64488991065b0f4c5fb40e193260e3c070835300aa0cb44d283cd8af61b3459d81ac865b0fcc12081a7065a24ea1c7c0e1133d090633b885104810e364268bc886a701543a680250f6e0cf684f8318865b22b4417885d10490c6684a878c80ab038402a8983130226244c281130e7e262a02ac0e10e9a009415c873f00aa0bce519826514810bc601c82e7867e0b9a177ca9f05ce0bb601c82e385c603446b042e7806616b40678ba51dae0034172c43d04b50b8e37981e7067a10f434942db9dae00320d6c5df0976189c5fd83d711a223ec4978db5004611cc40a88531011015640987df00aa1db47e381ad144a272479e8b3117a234620d6c76d035a28047a689cb145e303468c8697065a252c49089df18be213a0d6c11305b641f202aca3513f22d6c4e98a2d14760bac34b86270f0a248446e88ad035a015458140e18e9a009407087c509aa370216dc76d05b6009c58e87f1021e368446842db89761db41718b4f004e2c746058217066103864b889a3132a264c39f89a50eda12ec16d89c914323cf47228b531292248449288ad117223545d890af09d616e41cc86710a46038216dc4bb0eda1bdc1728a1b13962d4c490891b115a0f645638aff17622a2458e83a706520b6a172c999131e0b8e2bd84bb0eda2d4c490891b124a22b445c83d9158e235454480230b720b942dd42dd8876418410942db8af612ec68c8921124a22b446a8cf917621fa42de4275887a3b420c8c51d0cd61daa0aac00f0b2e06444ce8ea302a909ce83e89fe84b31d8c4fc4191801e165415087d50b3204de01c824b0dc62fb41c08ab114e231aa08dc98d12e2046c09b87c7082d04de0c8800f0ae204dc803892d15ce263c0e9caf11345064600785950cca24fc0c5c7d10a3a12c43b58dcd1bd104de00785971349046e4ce8971023626540078597026e05a63b88775148104de0078597026e05564cf8939134904de4c9800f0b2e16542cc85710cc226943cf892f131e00e44d188b91cd2363c34a81d71321046e3e38ea681772b2c5738b61176101060c18cf5007b07440e6821b034900964d0899d007a3a8c4d18025007a02ec02081370e7e003c65c87170e6e1cc42b881690236282450186cd17a61a546c18f990b82296c34684371b4e075208dc9931332003c65c87170ae2046c139899f0d9a2fbc178846d03161a542e0411b99721c5c150866b19ea14345918cc7190616c4558812702360dda09bc025007a02ec020873f0bbe1cdc398800f0ae204dc4d689b1137a074c4d94137804a00f405d8041026e1cfc2ef87370e62266c4ca800f0ae20a8433281550b1e24fa0aac99902aa382416c82e704fe01442678acb115a233c490844b134904de39f85df0542003c4f786a9004219942ff85b1127e0ee40938ab1091d010605d8ea30e6e1cc40078571130625cc4bd897912fe43040208989130a2eec4bb866b1c121cfc4c58d33181502ee4ce800f0ae202ec751873f032209644d681371355096675189a3132a1dc439f800f032232e438b857102d2264c25d82590cd6062c139899f0b821b345f7869508d909ce7a48a3a84b31dc464f89a483a726ac3e982a10cca1dac7048c0b0f3e1b2c19186a9127e074c20885fe8323265475181911345))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc392821f04a90b3612481ce858f108c2108457096d09e66c8898c841f19b41528040841b15ac51789670c96277a000c743000106d610183208203117c1e3407f97ae09c42a140018002265202dc20f0f01000639f81b500021d34012807f00b60bdc654819502020624357820c836b1cfc4ce8993133201fc02d800116fe1d3401289a313360d4c3e9889d0b1e19c425d86f7134a1db40da86cb179a0944798802b209e0c8c0138b1c836b302c134892e82032dfc3e982530ce60aac080886f1c060b7453c853f0d5e0be4067907680ff1cfc02d80011d4601fc4d28fcd133901fe179805b80021d340128b7d00b632a415082790fa62f040c2817d004206b4354807f001a06d401c42798e7e000402d82a10e9a009417b827f1952061417b8097207a00bc5218335066603e412dcbdb007109665438bae80b7000402d874d004a199401081ad0d521ebc300825916da240c09883b11da637fc01c800d066a416a12cc7d30cca094c4ab8d090e5d016e39f8993133a26944cc80010696096412d805b06461d340128135812e413a02dc57b097634b42c0892f125a24cc70488ad11722b9c46a866b175e3414604897713c2016c02c869f026909c60648b5e84b709643b689a484b300045be89a282db060c7a840018002265203fc3b3059a410a000c74d004a00040b681950e7e01fa0cac1e905123cbc3708039019e0b546ee8dd880ff00040b683d100fe1d34012828904f2096c06882ed032a00d416382e900ce09c43ad82590ebe425c168825510563dea138c28905da00d406882c705d20144196827c84b709e43a68025000205b414483d100fe003421e82711af600d4209825b031209542b88c811eda376422e890707920fbc338882b0eb6243c028899306ab12ec5a642798e9a0094000816d05120f44152857f04f203441768035058e06d41748f5100a20cb616c8993175e22b449089a3134a1db43c042ed81a20d1c01c8ed905a21e2433c41b581a200d416382e904f637fc64081b485d303440278cc319110b1e0318085009d09e63a68025000205b4144800d1eca09e2144c6e303ce3cba13cc43d000205b41e8874d004a09c401a8d7b04b615c46408dd915221174365890707920fbc42884eb1172234449789a3133216ec60589d302662542138c039068e2dec109416d8e7e05b212cc0d11bb209e421b804f1986151211ac86b1349065670f818903fe37fa0a9c3032132054a0b6c07f0e9a0094000816d03d2065468e8161046a068c1138229166908d63a680251ea20bfc1808789046a29f2120c25913e106563a68025000201fc0b6819503d205d40bc907b1d32254c22a8aa9046b32e453c419583d2001c1818de11dbe0b540648a69202a328483d416d8e9a0094000816d046a090413e8283054e2ddc16a82d103c2079c1a38195006a00347bd86f500ce097e548802e8483376417f8437032a0034068820b0a8a360c7cc42358e9a009411a81891c3e08040ff8ca1059d08d63a68025054a05fc0ca800d01a2082c82f81b51b0616c47cc8c81086e3762105c6c912a62a8a0dac0d114f22e942a282c7086e418a0cac43d032a1b244a9845f1c0635ec66285b0832b10f45eb8e531fc23edc723416d86063a9c0b6875b04f905b60b68189040232846d4416d82fe054e5418b390d6e3212098c6bd187d01fe39f807e825f00a40c28aac80ff1d340128001006201fc3328021035a1aa43d7860102fa061409790431bb200bc1668347190200340338c88825f10dc1d9845d197501fe000874d004a00c403f412d854e020a04bc6b3086e3f847cc8bd71f6e10b482940938cda0a9428640839bb2376c13f818500da00ba03fc9a3132626744cc89a5133e1db425d857b17de21ac42c899080ab1acc74c40318d62395c00bc605052a1802000c9950002267200ac25f110900064cc874d004a015400080151326005c4e889750e7e1b2c25d85e913a615ec36c876d17d22d743548021035a1ebc345868d017600e41cc88b701fe09d45d884eb007622a43068a5f04be206a00bc73f002d008e2d585ad05d9005e4c98001002e269436b86d912e215ec68c8c0d1242249445688b911aa2a246828237181d005e3a6802500aa00044d180158d96164435880150d161a347c981e103d22a12000c99300aa1d34012812d125e00044e3801713a2302c39f89d2802f271c2c8812f139a274c2bd879b0e6200544df86311be90056358812f0cd631742ff83b909ae29fc7f3400193321cfc4b880550002264c096892f11f6005400b89a5181615bc03f401787e61644098856b093201fc382823d12dd00560968015125e024a00ac001025a264c02a8131002a18cc4aa40158ef624bc47d88d1002a0d4c606893a802b17a40478955134a0a245d9823d0af611cc3cd80231b6a1c1459d8735092200c440a88f10d4e0ba442d8014800325c409688d11326000400b873f0105024e4d28c0b1345020e25d835317222a4c5d883fb0b71005e39f8001025a234443b899300aa020c49d8133051601640d384bb0bd21d345ca88a911662d2c4188c2b0126025c00b8801100e2054477864f046a0d5419489a481070154096892f134a302c4d18591079900064c9812d125e000439f89a500ff15ec71a8df48003264c0d3812d125e01fc047873f010622a455d8b4b134a) (ReplayFast.packedGroup 6 0x17c009800f023625c42ca8599054204da02fc0e3041e00043e88195066a0ccc01c8df10dc20ff402f84a90b2a1cb412883630f4e17620cac20f032a1b8c10781d9032b083c0008561032a37c420a4195841e000407181a10329017e25487d100be0a543d38c010bb20fb40a28709005d0686538904e832b00042b087d11be20b6c01c84a907fa1c92071c20f01c60a240ca418f85a20b3c06480d11c3e4052071c195041e1b8c0ca80e3041e00042b0821f0fa206842b8822d064608741138223134626943b683190f3e24b4573818f06a23c0a0c7c9a5006e0fbc34a8c6505b237fc53883c7031d0c660008561134615c400f87d10e5a1c9c2e585c70d2a0ac418c8dff07af0b641e1c76d0f3e2d5c6324319996a02ac62d807b01ee0ba2121c1e7166908b60ca820f03b3079c34681b318f906860ca820f0002158410f87d1034226941a883fd1e05068618c8195006e0fbc071820f0002158410f8ba503423df41e141a18fa2090c3d381d9048a1cac116878903410c660ca820f0002158410f89a506320d462468350831f00cc01b89070d5e00340c781e2834331540d043c399aa241c00643198fa21cb412287a70485095610084da832b00041078df1032a1f4412a83190e220d1c08c875d0bb50c6612a8001041e37c40ca834702320f0c669831915921e9a1e1c20f000237c40ca8255068e1c6413a8e970f4d09d654b902104ea1a3218cc3c300010956000820f0ac237c420a820f01c60c641eb8ac904a90f5e00083d7095200e21ebc0011be20f0e3e883fd0e55090e12185210ba50c6610780010ac237c416d4195843e083c000831907ae0d1c172819507863dec00690390f4e376484b43d78002083c3e8831901c615841f583d7082b0b6c76543d798d6410a18cc0e3041e00042b087d107ae0ac418c8347019e14fc2a287a70b9e3bf45df868903f60b5218cc3eb05b600e42548c8d0632090a1ebc0e3003e083c00085610fa214844d183d706460d1c067813d024614fc055854d0f4e01ec84b8c7d05b207ec39386cb1c721db432243d787ae0fae12a81f103f60b3a1ebc2db007212a464685d306331e9c3c48ee481c7083c00087d10ce6251c00e83190b2a166401c824901c60a943b581cf0b8e08a439640e3841e00042b087d10ce6251c18c85950b3200e4124801d043e0fac2b087d101c50896100818c81c70924339822501c631ac20a81e705ad0c66000820f0fa219cc4a3801d0ac20f5c0198249082e0a940e781d11e5a065c0bf8ba50631105e10783d7049200cc00087d10ce6087c2b0841707d7358c1f5872c882f083c1eb80010fa219cc4a3801d0ac20924339822501c631ac2018415819200bc0da8ac488072fe429f4225806600dc1128d7305ae0b3c0e580c9073d0f5e000820f0fa219cc4a3856107ae0a943b58403068e2e94613817f02ea0c663d383188807033c29f87a70b9e093c5df43d78002083c3e88673128e15841eb8347007212a4121854d0f4e093c64681f7036a0b3a1ebc001041e0f5c1fecc7718f90fae24689a506a326544d18993131e26744c8899b12e20d441e983a70c5639321ebc001041e0f5c19187d10ce6087c2b090b9049e1c9c3658e39132a268c4c9899d1322266c3b68ad707a618ac61943d78ac20b6a1c6c21d0e59087e1078001043e16642ca80390d521eba121c5d9206a14fa10fc001041e087c121431998020032121c7d1035a1aa47c99065170a0efc25785d30a422dd210fc0010ac206b417282db1f262e147b5420f80021d341218013023625c40aa80010e9a004c08d897105421f5400785990b2a0fac00e8e31041e0c641c6821f043a3dbc1c0814516bd087e1bd8379028a087c10c8b5f0d190e361a486f516460de218ccab1061210dc3598eac8487000418c85950b320e343ea83d70b8a15243d38039048613c21ebc001071a1f5471b83d706590fae33e82ad028e14846f6866d003d027e156809e87af0e3418c8097000216642ca8fdb209d0e36000838d0a960cb4000838d0f4e0c642a6853507a307845af8690871b0e341e6c00107570cb41cdc7c706790e360008107063216642b8809700fe3e4c29d838d068e3dbc174869505b22694435892f125a22e45738c65140e27dc1cd8a32820f1f1c083879086af00740e8431980020c641ab832c84e709cc500438f92962534089894886af00041ab87d5012e0e1c70183bf04e210ec25a85d90ba605143ae8353005d09c67018a970f6609c42a04387812e15343d38b5f03c232841f585390a6d0d5e0008319070e0eac1c785490f4e07841e68d63068e32841ab8c6d12310f3681e8bf90f1214e4348438f952e14f47488a79071e00e453d8dd103fe34721d5c38700020c6400083ab068e3dbc35a905c8757025c0008ba5207a410c1d5800d1dae03245af839f03a90eae21e8e030f4e1e241f5438f801a10f47018549078e246448390bf07dd0e3676b904311ca0b5c3438a84870f000418c8035019e14fc2a285490f4e2fe47c981190cfe0d4c1964357994207843c482d486a7180c10085fe865b2694132899c85b70b940678ba505b50b96019803505c90c663e3854b17560c6471b830714fe116c55085d90ba6408429081488643260c4c589891cf6260217cc1a5039d0bce3e4878b1c6d0bb665f901312590ba669282d485bb)) (q (ReplayFast.packedGroup 6 0x32050c73f083101961be80a106f1008e0118597068a2b64288806500962ea2032c0230b2e151c39f8345122a09cc56c8a670a2201947f280d3022a1d142eb8a450f863f8a069c0d300710196011859715b20d1448a82730a8e299c0698191073200e43a280230b2e09cc2a38a6705ce0d142888ad9022a175c3e1873f122a01945228a470ea1064620a802281a700cc379838f01a5019651b8a29147a1a5c032414b856a0dda032ca37130e26e45148a3d14623f4460340238e7e008c1a283bb041d008e39f802302963b142a8874500ca06fc03581e300860d4c0c841e385c6078c64441bf8e8e0d140328a590046052c3a285510a9e3b1439f82b3008605cc1a984b705e21b2c1e6841b09b206fa1e6ca4507921d3c51b89b9145228f4518877107571a5c2ef84bf0ef906fe1a98907083e0eac006817f03be0a040df816085e33b142a9906d001a0fc40bc81df083629f45cb42b38aa20b8c03a40658046052c3a28ec500ca010c1a9873f041f1d140c8ca451e6d0196011814b00ca154403a4173806a10ec72c407583c60bc2032c7450a9e3b141a2803700660b8c37984b700863f14032807500121d1c482808b07e214e4107841a80eb00dc01982e300ca010c0ed86f3068a1cfc0c88075001a14047e083f1040207f41d59025032e0ce415981c880cb010c1a2851909c6106c03281910e8e0fc20a5c023068a1cfc701853d0a7e10dc0a58f1310d240b401780d3001a1d140bc81df1a6e3d14710899b13422eb44ce40d380660b8c069414b80460fb41a240238f5a008c2d383450e8a052c7898869205a13946af843d086e39241e6802f126e0d1439f83ab02e62a3a1c7c02b00522464364843d1fad052e54785a70e8a008c2728d5f079a392421b843d068a1cfc0a5842b00d20e3c017442b89be1464006820b0036107c3128f56841719bc770414b8f621ea437985a70e8a008c2728d5f079a392421b843d068a137c28c842b0b5a16ac39f83ab041610640348247029600bc1be82031fa50e7e7ef89708417137c28c84e51aea0e7c006802904163f02215c73f0aa235440118d5f086e10ac4348a69208d10ae68884199342105e4b88b69131d1056329834487fb19541a943ef8552328a1f6d09309810f468238acf1d7d0f361ca8cc0878f11242dc43bf87c20e5a1d5c67b1b910db61b683731bd90e7e26f8dad09c90e6e19c86f30f690e3e5af8fd28187380c29e853f086e030c63e8fbc871b04d48284387a162267a1afc5510d723be2190c32113390d66702898e86430c843a7435185e61d3a1a2c73f13421d144ce8c3513210cce3a28a56864318bc31a89e0849f093c0bf81d0839700740e54319803e02a217fc17b0c010bce314863513b90b6e12781d104021ca2161c2a30a190ac614c87528513191c4ee42058c7a28a20ddc24d06ee06ec10242758bee0a52139c7bb068909c63dc8abe84ab3f244d8424180d6087a116c6410c86256a10fcfa305fe07cc16a420f89b2013a0a6c14d1bd9081e49382c683c716ac37882c2829b053407880f509c1076628b8d5c83ab205c34941c5a03226d20d9caaf13e506565558d0b030e00b41df4191887a39620c7c6ef0d25062e3b68bd50f35055622e83c6826f19f43ea851d0846040c00d413583c21abc346411b8c3e1ca2083c037006a0d1a04bc2e9191101fe4f789ff145a3cf405c405f8e82004e39f801280431f44339894680271d0c007c0010e9a003c0108013023625c43ea82a103220552010c001001e1474010807f1aaa163c33884b10542127c2ca8c4f06be017a03fc00100421f54007851d020601fc65482f705422f047798191070209fc70f814716ee0b5203fc00100421f5464b800f0a3a01fc19a8333020e00e42ca84a50ba6176c3d38147012e1a546504097812e0c82083c3330faa14740c88e6d070e21b2071c7d50a3a040c33e846a80ff008400087d5001e147408182f300fe0cb204bc24113462694139838f0ff6302203fc1350041017e28e87d50cd6040c8408ed3080604dc16780c90762240c0178f9703a90086000800f0a3a01fc3e886710ed600840c589eb0b2a3012010c001001e01fc33887d10962017c01083590b32358c1c68346804319c44a185990041017e000800f0a3a01fc33887d10ed61584258805f00420d642ca8de9012e0ac4053826f0a92409a04bc671038a00e4371872c80430084103407f80fe041c000839b012e038c0c78dd90d9200a484b8254831f152421b90211ac60d1c1118692812f025c07186b50f4e3a640f3868720420d1a083c10700fe06540c78303065906560ca807e834318cc5d94195812e410a083c07f0002003c28e8677054a1dac04987c70659038e7b78ca1068e1e9c2cc8a7880ff00041d5800100fe0c8c08389a301c63dbc34a86b516be1e9c064853f0ae20ba416c83c31349038e000807f068e00d42cc86f5217a166465087a704e902fe3198c4280ff0f34000800f0cd6041c03f81950066038a03fc001001e06540f381a100fe2cdc006407f887a0ec472980bf00fd068674e8cd4832b0004083819481c700dc0f382430452038c59b81a081c7038c62541a19f4a342a071c0e303c5041e2a58106832b017c01c8595087609c42a683d10f4d04de3018903059d038e48181b3073d017e2cc82da801f00043a6820f0fa2) (ReplayFast.packedGroup 6 0x1d243a18faf007a3c64844439b8b5e008c2d84065873602141b083ef061a01941b38c7a80cb02141f78019055202bc031807106c20234006813b07ba00e412383df07c20c3403287bd0f921d2a1cdc01905520214057806300e20d84046800d061a2dbc1cd802f02fe124c12683cb0cc606941e6c22904423ae21cdc3ad0842107433a84a1064a11643c94361855201b41a9c141190d06e6249802e810b021408ec6771f5d026e2678099897a12ec4fd408d82ea0c3479d4085810a026c1548019011a00d4044813b008a318c04c800b1c81026604d82a9011a04ec643806d0112021400c80351bd204740918049037200f4210817f04f60e54017845b05a220a2046c05d010a026c154801900e2018c036809906a601240dc842107be02321a9c00b02ea33d45b18039011a0f8c71f41b980920eb4558802f049a0d4a042c09b05520064331835d010a00e41f281b900c61d2404640858cc60aa400c8f1701360214091813b001a321c1f0806d0846108422b8ab1215200ba1aec19b048e073a142c3e502c7128420f409d86c20ee4566409b813a198c04d805c813b0aa404d827f050a008c00c82a90756027429182d9061a0d740b18faf0736094c3e08b711bce2d0419d8b14873729143a78f53146e284c51e8a2916061fdc4b1435d81360aa4140428580320aa404d83ab0a460e6c1ae8285061a0d6a1d5c66f00890e6e129867506ba0f2a1b9c2a916a90d760c1809b0a460aa45aa835b0cea01721adca451efd0d4e17c8309806e00cc12381cf162a0dda0dcc2a90032321c21184210282115c061cab11e2200ba02ec2a9003209fc0dc81cf06e20dbc62f8c870a1e0c243a58019055209fc0dc81cf06de02a4123850d16aa3eac17b828102ea094c1ad837118be321c184805d0072143c0468009018633046c9405d948a143c04281250e96003401187b51e321b2c1e48f9d148a329c3a7805c86130aa413f80190372073c1b780a9048e0a040ba8fab061200e4042835300190c261f286ed0c4506e6154828102ea09fc17b8fab16aa00640dc830918e6321c28f835d0e8a066c30e86211e3200341c7834900720dfc25087d9083e117c668435d85520a040ba839a86130aa414081b902ea09fc7d58019028e04ec1ae837318be0eac057850f0612069401b82290e96008c2d787b486130aa413f830b06120bdc0af861d14f90eae00c809d0756066c31080390942108a1d5c1a5006e08a463582c709f60fc4004808c87370aa413f830905ee057c18581a5045229f2061c2a9071e09fc18482f70a1a0064129824706e20dbc01c8c5f18c602a464384a109ee147c20f80c308be3ab21c7c0850276315a1a9c3e11e310d4632a85fe868b11f424485da86830a8466742f38cd60762178c30d0f921e3a177c55f159d0b8e13f8ddb00e63a82021c98d1c4a25c2012cb5f0c0a06140be8ead08a600ba011c73f134200942cb82f305e20bbc012859700460e6c6e1899e80470bc417780250b2e1d1417180430046267c36f87b50d860c7485c8341043a1cb4258833d86a2267218ec6af12561c9a18dc1850c010bbe3a28a5485c70b8c17742f3806e1bc40b9843b0de200942cb8aa920ba15148368f7485e300943df833285cf195c45142e583022ab2171c0250b2e2102160c13b0801009639f802484bf3db480a405d946e28c45148a45075500964d0805d04be0b04378802502e710ec85a869302e6001c0f542c1804a0b0484382c100ba1d141388eb48583078c12f8745133a017402187530e9e0ac452386370586255215ac8ff133d09c63e08fee84bf0174011827105de1bc421d8a650a8a104c064825e84e3009402e82710de22a7c01c82e5019e3b5c006903f152d09c6012805d04e200e421d8d4306790ace64c83ca8513286c5cf8a1884e7060c151827c84e3033c19f84030aaa14fa122c6470c92256a102ca270c822782020c041040a278a012c747004a2652061c31b1c920644747841a808318ec14440258046139c3a2804105c60092020c74500ba0b8c02181e306661bac4ce85e90e9e1d4c15886350c6e0a1c52380c31496264400c804081871d4c14380c3137d078e3a281d3933a06fe5cf899a83233924787405d951e017401187450025017617185a700461d14012805d1a1e0ce43798eb50f82092c7d78c6b0e4e034c143875280bb008c2d38745032215c41718025132626544c7898d133a06fc3a787530c120a3402e41bf817222dc57381d283230b043a286f3032218945228c830d621ea455e41918e8a008c2d382e30e9e009208aca4d0ea5034e1bc837f1da62ac410180f3063d030e4e489590492060c0e88019056101764cc89a300ba2632050c2f313be1904512407593da34fc4fe402380461b7c39f8faf0186154c7628c7d00ea1f04122407581863b1401186df0aa631f46a0906d01a609c40508075001a0c743468da7179501d601180d304e201d2061ca6701a606fc01186df018600e2069c3450046413406985530229034e0c88345004606fc70186eb0066034c15841bf8e7e3ebc0f181bf151d09161288726837f008c3e08345209a1b7c1258339037e1cb42a98da509ca104427041e3951e008c0f180a10e7e0d14789820f856226820f1cec50a6a22620dfcc7d005e091439341918e7e268208acc7d1fe5034e7638a9d20ea))) (q (q (ReplayFast.packedGroup 6 0x1d0c33e81470e42027c01a867e879b24bc3d241499bd200d466b85d30bb603d40a443ad8faa147408143958ede0e521d5c57b0ae60e564d2838f8046265a1bacc3112650dce4ce89a50d9a15d43b9879a86db1db4366863106c215ec39b8bee84eb09d44884367824a02c21b2c02f08a6137a1b0cdf716890d6e2898ba8869324ec4b8899300b234e41a4435185b2062a1a4c05f132d0be671588b685db263c6f289a2823f0b54167811f1ac50b1e19182cf05b50266163809913d10b6e330898c858f026462342b38986265a144c94513fa2ed44e142219d5e29045a8879a83772c147f88d528323239472182d0831b348c4cc41638eda0bb208ec99912e224ec4c78d811319046e7e7802e821b1e4435c8c2c815f12f472240a38f1e1e341828c2c813b04941cd40038fe6222c25d8d3f09d6303c00183da811b0444086406580320aa41ae808d0a32147c032408da16600e2032c06500320aa41ae80390276023412683cb03fe0e02046c03d011a0064154835d013a00e419a81eb008a188430e81910d2502760e781cd049a0632046c7450222415400c808505520d741a4813b024602a40068061005e0ee45af835080cb011400c82a906ba00f41b28367039e0f2c01c90b302460cec291851f0a3202a43ec8065031a01fc02e8a95010b0f841d8841e80ff00bc5758c3e80cb00a40c0807b1d62188420f404580320aa41ae803d04a63c941e5803902760114014820103e607fc0c081bb070242cc0918519015201ec75880650c3e102416d4065883e1c543464045803200f412982a91e4a0f2c0cc8045027600bc0c6805d152a0f841d8841f00ca0b041c0812301ee02a2032c71b06a101761548061071d0116015802d095a06341dc86bf0236107a01ec2a9003202141b6805d0cc60d7478b807f005e00f41298f250796011401c813b0152018c03283e11529011625682850dca117c394403d807a14641b6807f005e021402e80190552198c1ae851f008a018c1c78039013a315c1f282850322117c04681cf01460bdc0af868f0032017433182a906ba0114031838f1dfd028e154804500c609fa046c36f04fd01161b6807f005e017415480190cc63c5c022808d07c20032046c05d055200643318f17001a00f400c805d0cc6146428f8acd03220efa03fc05d0cc60be202ec03d0a463ebc02e830d06da00f428785190a460aa400c80af049a091c017837300c6028c046800d00fe1d2c3de833b06f502be02e836d055200640e783cd0185017601e85231f5e017203fc3ad00720f740b1405d80fe014402e407f855200641d5808500320aa4057812b0152018c01e852300fe0f2408e835b06da0aa412986751bce01941e5800b15290476057812b007a143c28c8523004608841298675023908865228f9d148a1d3c51b89f5142628a434b809b164a314203fc0af025600f428c85230a1e147c03f8023051204741298a4504410a26312822193321d3c4fa8a13140a15cc1aa411d823a030a03fc50f0a32147c291807e815f00f428785190a3e148c1548019015e0f24206840907560acc129807f0f82308c061407f80fe28145008b9f13fd01fe03f89f51e7e0d5203fc07f13de2e7c4f8407f851212ec03f8221116d01fe03f80b9173e15ec51a40af86da0d840578037007a143c28c851f0a460aa400c83ab058d0db604282a900da050462b4361855200641d58033007a143c28c851f0a460b1e7d780c304a60ace1f68a4500463dfa110cacb099d030e15480190566073a057c03d0a1e146428f852305520064057806300720eac06182471f5e00e41cd81cf1ae6088416384ad0e52117c20f42c787da06446fc868e815f00f429180af1f5e00e408ec08500320aa40548247061209ec1e54065855200641278065005d02be00c82a9080600f428785190a3e148c05183ab018602bc1f6867500c902be28f850f0736146429180191f5e01940c8800d075a14f422c841e80cb0064256841f008b0eb4006403d810a0aa400c80af16de0d841f7805100e2018c095813b023a0114201836d007a0dd403280011f5e0b1a1bac045010a0fbc09d80190552198c1ae803880cb0194163cde908420b1c22b824f005d019633786750cee0fb201ec08500320aa40578063023a0fbc09d804508060db4032812b00e201441b08b6f001a0f841ca8375007a19dc200403d810a0fbc00c82a9015e018c1b0811d008a04ec201836d001a0f841ca8039048e37a401e81cf02fe35cc110802f08b61a3a1bac0011f5e14f47258de886db40bc27e4045823a0214776836d023a00641548085015e01c41b08b6f008a00047d78375049a00bc250842f1d9e10921bac36d010a00645b782a9015e01c40008faf00c60d840e783cb02b600340bf83dd1e3200ba1b6c3610032198c1f28423094200bc17cc17f049a0f2a022c037010a0fbc09d82a90032011433b8c5f06da0dd476f82f8808b02141f7812b00320aa4057806300e201445b78401082201141f644118552006412984a7039e0f2c211815b07ba00321f6c999148a0fb2200c62513320fb63a789f51426281404d85731155047600c83ed023a335a1f6c08507de04ec00c82a9015e018c5b7839b080640bc00c82a9010a0fbc09d840316de0d841f68400880705d47848038880300641548085214e02ba1f6c39b0016) (ReplayFast.packedGroup 6 0x263c4cb8995134a08dc3a08372846f1dcc59d892f125a24cc45688b9117e23545d88a89070602542988db5046e16e405e826988ce227a057c9991326017c2b3803b02da09a4057899300be159c23b87430ce6317c39f823101ce227223bc74308ed02be4c7899712e202bc49d44779332264c134816d00be159c01d84950e8211da24acc5f1276263c4b88c0d132911de4ce899304d226444ca8bbb133d09a639f89a500be06320b6c05f132e266402f85670f92318423082fd1dc60cdc0b68575134905b64c9849500be159c01d87c90e82318423082fd1dc60c8c19b82ab0ad203d41c0825308ee09a4497816d134909a604784bd04d1125649d899300be159c01d87c90e82318423082fd1dc60c8c19b82ab0ad203d41c0825308ee317c3a18cdb092a24bc24b849f177230dc3b987a515862cc224fc16d13cd125e0b68a08892b12f4249c8b918f111de50d8a0f130628d451785750ee61e7c4978933115a23545368bc308ee252a248c57517a5123e2a98012881f144c20784e11ab63eea110c2211465026e45c88ad0132026c7f544899c0e3022239c1e905a911b64398c5084170eec105440f83563bd208bc1170ba90fa630085ff030a2bd21f3c0730aba1382111c6570a19081675482230e25070e0e1838080d7046c22f8461205a2b3414e806b033205d40b081c90d0a1d0426f82050cc6073420786228393197412981c880d701ac08d845f159a115414e800d077e11b4038827b003a1d04102865d19c501ae08d845f08aa0a7413f827d00d605d400683970c321d0408d845f159a0a745938455077e118426f827f00d609f40ba839707d200741ae83e7007211cc102c9a100831d3c020820488e71d04834852c82370a746678ab1023511b614e827f1f561e2422f84e4889f1b743568729089e1a2a234c6ad095e1c92222c07309c9104e01981eb1da60cd41be43db8ce6146c64e43d18bb2175c258852a87131f3c56a837a85c710ec3768c8b07ca42d43498b5f0d66104c0af904f01920c8c5718544851307c412b42598a3e006422242419d8a3c4a10fc66f0585085e76290a084231e6c10b879e840f0aa457d4201983e25c20fbc9a51b5e26520a9c9a5131e0bb416d8ddf201104ce15087d50ed5047e4f5900500e2407c0d540e78d62035e3c685ff08ba2af206ac99f1336189c4ce40cb81ce1e4203bc95d1039018e03b860700c601cc065802d167a12dc06a827d1f9e080400d878f0eae37a206ac60700c601cc065802d096e37343af8de880ef181c0318073019601ac03b800d02f209f435c875b0f1d032e617802f0f26117c26f40778c0e018c0398b3d075e0f7426f8c2f00ee09f47e7820100361e3c3ab842080ef0ebc6e684210eca31ea031cb3d007609fc141810909c2138c6e68c2f0aca0ebc5f881790eca0034103803501ae13ca01dc30301aa1f1c3e487b70f8a01dc00380090076181c099821100c601ac3a1827f0be237343b28767005a138c12083c10196081c01b834680c704cc108832301aa054c3db87c90f8e018c10f8051023d05b63d182e30f3d047e3a18259023d04ce01d860700ee002406a87c50f6e1f243e38063060605b4099801b0e8607dc17482d11ade1ac43ab8759068e17fc01a8207170907de06a830300ee012c0fb403b8e8600ea10fc15300ee001c06a87c7060617c401680290ad20f4201dc03b19f5047e50489fb0ee6336c1448afd119900ee06a87c9023e04cc01d898e826701dc06a830300d62f2c13f81850ece30bc270403b8606018c06a87c70f6e01dc0a98cdb134a00ec3e282b908da09fc5bb82d1064604ca08fc0d50f8e1edc0a980770f8a1f2403183031b1a0844191811f1349054e03b8009000e054a108c077000e0c0c57c804b174217c208fccdb00760ae408f8133933202640998996823f0024003806b179617c4016820103e6087c08f80cb068e00dc21f868e82671dcc6cb892f125a24cc45c88bf11aa13ac1088e61046e14cc29885bb08d202f41c48133106e25344448d2907b501de06a87b700c60c0c03b846d04fe01445bb82d10646017c3a1899504b326944c9899704b2365a236c75b01a90b8e3b986cd142101de03b8b3905c62ce4534807309c10b8e06a83030ece0b8a12fc4df09c2117c521407781aa018c181878708d634d403b81e1185d01de12f815d03e601dc07c81f78eb609fa03bc077005e09fc2f8845d0eca17fa06ac3030f2207dc06a846b8aa2017a0fbc3030f22115c0038c7b005203e42f840d586061e3c3c8846108ae34d40fb8c2f005e097c07c815d0be1018e18182a7164e09f413f805f00da018c23581f3005e03543c784610f21035618182a704fe01b4593805f00c611ac13e815d03e61f243db80d5006629a4006802f006a1f1421a868b0e821bd206ac0d505d20d1c168446b86063b546f042e38d6e0b8a22dcac710f602d222bc303158511362ba889a878f0f1c266410d80220ffa051c10d0145111625886750845110e129867518890436540810c84bb097476d442f9b3e1614679442b89861dcc2c28bee829b19c43a0814c88371474338896a883319f43ea8d7505421daa20ac6230e95104e32a862288231f34649414d8a36006462f82af029a00d40198de90e46326c6f3440d81f615b2204c5591899100e3b985e10f35100614e850c87db)) (q (ReplayFast.packedGroup 6 0x2b6427f8cc3009d01d621e83b5042d010e00386b50f4e2d7c021800d1c0610f46f8854301da03a400186b5087a063c75489a104322f8c3a940438d6a1e9c7488b5f018e14fc00380230a861a0c2b886b10d52000c3598695008618946dc85f900ea1d4451e8f91147e26e45c08e69139d01d6354802300060a1c24d8ce71f21010e06387a70a7e166401c80230b2615c40218067009e022c0a18a9b058603f416d82d9022a28f41e18a3e8087010c311819b00ab33947c840438792268c4ca8993017222dc5738042800f1ad43d38055000e103c02f405596be01d402a8741002601cc1ad40758d6a1acc521835b00bd015635a87a716be14fc2b8874100262bcc1ad8b5f01e2014435a87a71d22000c01186b30d621aa434a80791b12144c25a85dd0faa269402a89891cd625d202ac86118360a2c0dd89a280071ad45af80c900aa000c02f8ec501a22bcc1ad840f00d2368c23940038046269404b800316be032435a87a70a861ac42b882d71345000e4d0819f012e000c01185710d2a26943b68e130f3d000e5af80c90646000c16c82d080071aa402a80970ae2008c0cf86950f0a246c4928ac711aa000c4c2898b12fe1db43a780750f35000e3548b5f012e067c068899301b21a5475a8571021e3194490891b124a22e456388d50005043e01189a480072f9c3b6879b0422000c50e8b690b7608cc082c1051af1000e5e386d300061d3c03ac6fd0b71000e3038be70e9227f403a810f00050b5e34a868705ae0b5419183d681a3025c5af80c90d6a03420cfc6b113450346762854317b61a1c16b82d51e66049c16f84f50735025e5af80c9012e11cc07d853e812f2d7c0648adb0d6a1ac47cd80d1001a1e2407c809680ab2d7c06486b500aa1a1c2a286b500aa1a145af80c90d6637641748023190200e457683ab17b61214624865f1eda067c15085f90829015602a905e8757008c6c186b3020e410a068cf9b0876151407780d1005e10b400643a7828e147c2ea421d843a3bca1b3c06f0aa6138204fc743055a051c04f836707d90c16693830515021cf21b7c51b0aa204240378cee86d701c461e42f18ce60aac6be87d304a6145c1ed80370a050a2e49d89710516263a159c9990756265212ec0f703fe09ec18b4227844e068a10dc5b5000a3e245d389a9098226ba0b2c16512a9016e7c18e7d000a393c02d41cb9e560dac2068f04831b030416b40db87a62c445c840d78b0a265a057c0af0f8a2cfc06b8992815f035c05781cb132502be0578659133a035c4c982f10566086c057867312aa265c4c689710eee0974574898e81af06345c3873f015e196433880d70e86036a1b4cced0a610bbe6088380831b1cfc05786711322063410d8996831b0634178803b043602bc33886590e86263c3e58cdb134a0bbc50d8bb913f90bbe2658c1d11522b1c5a5844d215906360578659133a263c06b821b132e0bbc4cd80af0566086c339895512e226940c687730ac209744c642b384360acc6a5431985662652178c0d713350bbe3a180d7133626540578659133a0bbc0e580af043619cc4c7897112aa26344cb84c30eee0972177c993015e19c44c880d7133602bc338821b013219641d38f1b11522d2c63c426d931628b44de89d312de28d4680825c843702bc32c87c5157e004a0e5c7c505de2e2a0aac11d134902be35580ae81b709b44ce40af81ae1f143c6878f01f61cfc3a08743015e117401781f503f61cbc64680db157e053641c869081b711740aa800f096215a2057c73f0f8a1e343c780db005a20142af85550ac6116439280af05e20b744d2873f0e8600ec3e2878d0aaa337c2af8cdb05e20b6c36587a5125e265445682a500761e342b18aa1029a01445d78992829b20a414040af8f8a1d0c04c873f19b6035c0578c6106d2094c1b7876b134a337c118899b1f061d0c2ef883b15a622f44c984cf00a226543a180b909da0f2403e814d0b1e37220a6c3190a4d02be07d82dd015e0c5a06dc7430e821cfc3e2878d0f1e03ec16c80d7005e2b3c56a8a7f03ea07fc0fd82db1f061cbc3938c8d0d9605342ad854b0962026471c8cdf0436072c03b892f0f4a036c26f85df1182239c4c886171329137e5008585141d036e06d8a0c80ef3e0c42e80770389072e01081ca8437086c0d2800b17e905363e287270d961cfc16d874301ae2a2c26f856919b6145c3b582871c72337c3d2892f126a21743fe84e9029a0472274cf8312e2266c484895489bf1d043e28abf0001035e35d86650f8a035a10dc22904361c9a26dcebd005603d473f44d9828e1f5c1c041318cce04c21b8c72906e21c9226bc2a317fd13563e7879486eb0dd444d44d380da34ea260c5751635115e6e38530804b115c3588dbf15862ae407d8024897f019c00644bb8d8e0c6a202c4051e69125e2d08496896f1aa467044a186f60e0410e8256893f24a43cd44978b4600e224ac485024a00e223bc5ff0c0220a4481846f9072120c34644559d3e35ea1d4c6ab13461b7c4d2876d0d961a541918cbc86e71a343498455087d0bbe53f87c50ac637020abc5df07420ea447484bd0ee62c7c36688c9103a1e6c0ab892d117e0254298804708de33da065cdbf05de032a057c74300be159c01d80af12e105b63668dae815f264c02f8567015e1edc04c8cdb0f8a05b415c8999133e) (ReplayFast.packedGroup 6 0x1cfc75789a30efa246c563806680ab1d0c021805b00021ad45af86b10d5201544cf806f0e7e3bc47578cdb01a21a5403c89a480ab010c02d800300021ad45af86b30d621aa434a80c702e6157428980ed09c2097c39f805101ee11cc1458eaf00aa3e0c4d281bb021e02fc261897a818f010c02d80010d521cfc0638a1d1416286c4ed89fd0856288a063c6a90d620004021805b0e7e015466d8eaf0d2a031c628891b158e26943548ffc818f284450b8a0f13b20db44fd40bf932a023e06b8ffd125e22e47f6405b8cda0762021c73f134a1a5435480010d621cfc7578043017e1cfc358800100061ad45af86b30d520c8c0b4818f00b6023c0798ed31896067468581951f260e444d280c7033e1d6c1bb40c789723abc34a812b01d204e429b81e70d0a00e42458571018e302451c8a3313ca2c6c51040c7924a23542dd8998811f016c063818f02d20c8c05f873f00062d7c35886a90d2a1f540a2819f13463fec047419f8d6a1acc3548ed318960df4685825718ea08647c9869280b7031c0c78169064602fc39f800300021ad45af86b30d621aa434a805b1da6067481880e905a1067612b8219059d016e19181a100b603cc0a284a120621da412b803709b615c475789a3011e3ff45ab8cb081e73abc0cf405b83423abc16c840d01e606741bf82870ed206c402d89a28363072c2ee847b0bad0676106822f04ae00dc01984b5033a177466985090b6506767c4869d174e33744d140c78d52063c106801f064602fc39f800300021ad45af86b30d621a544cf8141055a031c0ce81a101a60dec11782d901ee06c47c4869d19ba3e3a0d0ceaf0faa067e002869d043626c20cec2ad1da61d5c25040c7817e0ab45af8141031e007c0b483230d62000439f8eaf00061ad435986a90cfa1d0c2b38cdb0132067476980c706ee316c12b82190a6d06764c98f891f1e38247fe418f8cd60c8c05f80030d5217445af86b31da6312c1688d0b018a3e920b4c2f30d521acc5af80bf02e61cfc00086b10d2a05a20b9c7d50aba144c0a28c1882d308347578169147229045198a1516a227940b98a2082d33abc0b489a482e715d424f8ba282d308344cf899902d2277c4ec86cd092105a624c877d057a24943cc8e2e817f1aa439f86b10006000434a899f134625c475789a5133a263c36680bf12a9052e00583f0821f25f458289ae81db157420740c781fa013405440979966263a001c73f0006024c00086b10d521a543a189a5132e025c04dc5851329025e4cf899d0d9a3abc7fe892d12622b9c47e898f034230244b6406799b608d2001c00301261acc0968dd90d62000475786b516be1aa434a8341054232a48418e3104fe17f403a805100ce290c3ea800d05aa0b4434382050e860e5c66d83dd01362484497877d044101e65ac8ffc80ab28e45208a071466285421589e48087268c3408cbc80071ac40008eaf16be1aa434a874300061e2407c827f05420b6c4d2899f1346015465e86cd09bd000e0008b5f0d661ac435486950086126c6ea85fd088a420c049874300062ac403a87d51346269466d80991d5e3ff4704899280eb0e0410e837a80071d0c00140559ffa24b457383591319010e3a186b100021aa434a82a1000726944cf89a3000626d426f8e691395000e3668e13201100065af80430006015403a8001091e21a403985fd09c21d8414040758e82015202ec32306f501564d080030d521d4c143899f0e9e1894324850d12a9000e02e80550d6a3b143548b5f000601bc70e89a100d326445e3899e8007008c001804314ee1ad402a8ec500f2010c00186b30d6236e4034817703321d24301816107761a1c2968f6880d31ad4001805500ea3b1403c804316be003403484e509c20eec3a4852c811f26f44fc895112de262c1478059160901763a0807880ab015403c8741134101564b886b11346000c4c680551fbe1d4a02ac07900461ac40218005012e1acc35a8db90d2a000c02a877d124a235448d8ac716be1d4c3a7828d0c8e263c4d2899916f208cc197828d050e023c06c899105c600646bc835d08ea00e4159805d01123d8204bc6a9133d01e63548a5700461ac435480430006015434a8079147228ec51b89b7130a389448d8743158e3d2c7fe40798d62010c35a8b5f00f2025c0118ec500de0d9c70e851b0a0a278c51e8a3f1462287c1b68a0480f301e404bc013134101e635886a90086000c35a86951d8a26843a1899d004626946c4802300aa031c03c8096818f1b345108f4f018d03465208a211e9e28cc5a880c7940e279414b8def08fd025e4de89a913620db44d640798d9a362403c892d12622b9c47e8e2504aa37cc4bb40798f3615c460b82b2809f1e9c22a404380861ad43d38b5f2006164c027853f087a35c202ac169196e26ea021c0070046010c3a5404f800e010c35a87a70006008c5af86b30d621aa480185931d223a7c343853f0072290c07680e90a0e1f6c0278079012e05f402a409782c22acc1138ee7029501e60bb8fd8809f141c3ed8a9b0a16175425a80550552321a021c6a9000e000c021804f08761a1c03c8039033a008c0b0817d02ee015203cc04f0d6a3a7a027c0430d6a1e9c001804f00f2025c2ca8172812f35ec01c40798dda2f7c01c404f83ca063a021c6b50f4e000c5af804315e601d400680c700d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2c64aa8743132a08c43bd86cb0e7e26943a082f3132218e405889990566302c1b0892f0e6e124a058c513115e13846ad83bd0322012c52181dd02f63334652409f868a16cc2eb40358a42007c3e88743015e1cfc3658035027a0a9c058875f013e176c2eb870b02423abc07284b70bfe240c0a641218a8e003a072c73f134a266c3a1899513221b2c4ce861711d624c404d409f8e96148400f809f027a26942b88599024e04940908eaf0156064416d87a5125e21744748995132203940e28617133502c609e87d10a4202c4164876a854f04f43e88521054e27ac05882c98e2204942ed422d845a34844b242c38eea3ff2144d0a704fd086610c8288857b1db41ca42ad857a1d3c67486250c92266c156899e857b00f44aa4173828e05ca157cd3d0bb50ab60988297825e2a6a14ac6e119a907be0f786a484af0a7412b866903060c2c556426b84d61e0203bc0130a261f1c03b428f9ae23eca145c1e903c231bc0608435005d09b605789a084c704ec74183ee84bb265449d8993132e01642c2835484b7156405b425584a6095212bc18304f909561548de684a30b44006c00d005d09063348b2a836701c4713817f1de100c662e803109761ac42ff8829036611447c98c2f208d00c60189028830b2b5420840cd819a061211fc1e105a900060008faf165d08f6126802e83cb03240f240ed8bfe18041de8177030203b40174235860a20fa056c0a9015a147c00f423384ce339c4cc898f02123f7a0c7c7bf0f6a30540c784a904a20d8c0d585d8845f19a46f14227890220e4302421d931e25546be86730556094c28d851706ad086e32e8de284133b142a982e48293052400b41f19af60e6c29e41ed8aee07b20c9c547019e06162cc853e82a707fc1fa414982ee06040178d711f09026e04d879a812f064c36c83290e65017e28e81328087017c04b81530cd60a8467a8741008618042ff818507720ec45588149005d054e3a0866b0086082204bc0970435026e04d8996812f1d0404b410789560ee42124097808619ac30085ff030a05f40a983b9005e0ec408380971bb200341684097843a07c404b4153802620e47cc4097931a269404b89a3131e267c0a98c0312cd054e11e8fa102a50876335821b0e82010c00986010bfe0ee41d8812d014a20a401bcda7006e20e210dc7410cd6010c00982098c0217fc48183b9076202920f8c66b03e2017c62e86b1120617fc2378690802b24cc46a892f117222b45d88db507062a2400a88b483e319ac01d88710076075e33581b398ba1ac441485ff10720ee41d880371b4e02920cfc2a7002609040388b49164d014e10486a10d4620344088857047e0bac0298d670fd5052625f8aa4814f12bc05340db87a6217c58788eb033e036a0a1c639161a17ca053c5590b0d02963468691090610fa03bc1b3002500b633887d1096207c403b802d08be0b7203bc1f1014a052428e86710fa21dac258807704de174c053813d0286335c20d80390722075c35f83c480ef07c4052851d0ce21f440a489eb096202bc39f87410e86004c206856d0052050c16e85db0d523abc1e280770016331c01b8c8f020e0faa03bc571013216cc0198c811dfa09b4365807683e329cc3e884b10a3a19c43b5814915a2029c2ed84850ae2177405289eb015e1cfc3a087430026330471c8eaf013216cc0058033024e04846858efd0d9601dc10d86ad17f101de16d8077079902960a4851d0ce21f443b584b103e2138c0528ad083e31f4433887430e82052428e876b09621cfc1d783b7043a106c05280a706b63bc42ed81f1044300dc01985b283e33bf41a2843f177e1c340f88690843b249c01b84871df9052625887d10ce2147400d87410e86052210dc4b10fa2075c1f5872e842f265c4c98b9317623984291801907321234212421585f202e2106c2631b3d081e36e868c83f712fc7d941e583ca0ba412d41e5819e2a620ecc1e5185e0c4c0ec41e583ca2bac03983151b7907960fd81e515ed07ee27281e5877a411a0eccc2f030a0a0c61781850aca2bac26e860481471f1c05141cb84560b220e4c7d10a261daa0ddc9550c5a08c20d8c67109621474397876b1d0e05220d0c2a306d5067e30a82150c21067614a8910821b2254498858b021906563eb825309623a320c7c4a90f821ba20c3cac1181505d60ba81c882e7147c6db41718b1a38320b4c7d715620dec1bc814504a200ba0abc4970f69044e32e82531bc61ca43eb84c8821f1624195879e8213051c3eb820681e702ec46740cb8f8e032a074c15b030d0396021847681b70f4c261888f116e13bc2c1808107fd035e2898d7d0b1e007c04f40d18aea12f40b6892f115a055c26640c78a360d9c157836f0aa227cc0848f6914d2097418b829503f631740e88019102d0316072834f04d60bd205fc99b0c76267a047cb5f07d101ee2ef80da80f31db422540278226009a033c02317ad01063a6804080c3189c0b8405b8dba3322007c023001d0036062800c80ab0184006404b80960032004c00900f5000e00086b10d521a54001804300aa1d0c02d873f134619b4033899f0cfa25c475789a5133a1b3403c89c5138616145e9407994c2246c56381f7132d019e7578067075a25c44c78a61124222b41a440679d5e264c4d2806713f62514244805912f5019e04c808e80b7) (ReplayFast.packedGroup 6 0xc01386890e8626544cd86cb046200444cc873f134a302c49788e90c2e264428b892d15ce1db43bd85390f020b6416a898d05da35246aa82a112e1009e0158013000e267c39f89a500221d0c15987410d1a1a2c21b843d004e00bc6a081f303ea07844c68029050600141788162805326344d28f87209625c40028d4905e221d408e40278026001c4cf800300561a2c21e868d004208c44cd85df0e7e2694008876d0e86265406c8553005a263401386a10d462024014815102ba131c01a807312e23e0c002881d034e423410e403589ca138428b88168053154c01481eb1ae21c5c29f402d871a07a404e8fbb051d00ae0108013000e267c39f89a500221d0c159869518fa154c0f88683004e263406482d6804f1cfc4d280110e860acc003899f00261d04734898f05e20d0400240218026001c4cf80030dc2008433c8213216a10ec35685530a8614f452180c904be13946638517001636c2010c007133e000c37084650462266c2ef873f134a00444cc874305661db44ca899706320084664868b01b21a546048e5f12362b1c43d8b1d042214cc15f8047021633aa010c0111332265c3a18319000e267c00186e108ca266c39f89a505661db44ca8427087210c4298846d117e2314350892d124a2c743c08323208a0b644c68135052a0942001c74300220acc003899f00261cfc4d2876d132a08c43a082f31322000c01086790dc2265c18c868b1c1e109c46988b680431d040018007133e06b400982f31322199400889990e862654118873f134a342401580210126009c18d80730aa60d0416e875909c100ae4cb88f31c1e1b2c0c340218026001c4cf81ad076a1d0400184b70cca1cfc008802104123b14002890305fe07fc7d6898c8043004c003899f035a0ed41de8741000612dc39f80110e8607c40108005120626343468dcf1d9a3b4c7bd80b0804305240c08177013a14ec0178fbb1f6500463a08011000600440168007133e1f4400985130e7e1d0c63e86af0aba32bc270806f01ee03c474d85dd04de12a43858db10bc616cc0ea800b044232040f54011800e267c3e887430e82004401584b1004206c439286e101c500ae008802d000e267c009802b0bfe180407683bd076a240c3a18741014a1a340908ecd019a0bfc027402b93220044003899f0fa2004c015803508d20c7401740358462266c3158013000e267c3a1899507a600b44b8873f134a1db43658ecd1642239c4758d491262026c4c6402b8a261cfc3a1802b0052157465784e10782205c07b80eb01e2002c1658a5b1d5a0b4404f81270bad00460168971000e267c2da80130e862654118873f134a189433986650ce206744aa899b1322265c18c85850022035c4c78b01131a00d409a8fd5009500d63a080351d99012e2fa8135035622ba008c58507a6177c4aa816f0eda059449d801101b6050c03d8b65098a015c1d2839d04c22364422816700a606da016c007133e004c289873f134a1db43a1899504620f9c013899b0bbe31f401686250ce206744c88997063216147078bfd116e1b2c45f8cc9084e14c2016c007133e004c28983e7004e31f44cd87d1023e24ec2da873f134a1db43a1899504621d040e48133054a263c0d880a7037625544c8802f012e0f4c18e86cb1d9a2c8407f88ed11d60432013c665002f1afc1f4400780261dec3a1899504621cfc4d286f704ca0bcc4c8836d1332144c003897107ce10ac4cb8275011d001e009873f134a1d0c4ca82310ef61bdc13282f313220db44cc85130d9a1db43a08267004e265c090835b122209d46ad83bd000e1e743cd85710a7e10640258a4301d60b6c0ee82ff036a0b1a003c77b04621cfc4d286f704ca004c3a1899505e626441b68999004e265c48883bd06b61d04090892d1a922634003801702a6373a013c0130e7e26943a1899504621dec37b826505e610ac4c840138e7e26943b6877b0e86265411887410026264c4cb80e51322009c132899f0cd605b405d892c804f1d0c39f89a50e82004c0728991132a265c2c2899301321db4118805d12e201e44cd85df169e00b44cc802709a21e7c108805f066205c45ee87f0805b264c3388013132e1f4425880211276097402c83c9091204dc34a81b0804300842c7802c80f303944c886710e861cfc4d287410026264c04c876d1c121d0c4ca873f134a265c2c287411b5e1b2c0d6800307321a2c5d8842706d1017607289910ce21d0c39f89a50e82004c4ca89970b0a264c3b6805d131e399c4c68079133604c4049812d005a24ec4cc80f3176901e611885df00ba263c3a1873f134a1d0400980e51322264c4cb80990eda265402f892d004e08ec4cc82a50059017e3b68b4f0b0a36bc3cf8211021e1fcc450805f06aa02e410a88b70742100a02fc5df0b0a1db430583d5107a10a423685310d4623144928d1280bb03944c886710e861cfc4d28741002626544cb8585132602643b682310696163c02f82a1127626645a7805d1336177c013823b041a1e7c10888cf010203842dd83310122248403c405d8fa619c4150873f134a1db4098812f1c122ac4017879f154a03c402e40e58e86265439f89a50e82004c4cb8585132602643b6823107a62ee46c780e5042a22dc1d18ae7117e14cc06e876d08561e040f7877c81cb0f4c1aa409b932a026c60581931331)) (q (ReplayFast.packedGroup 6 0x89a05ec6df0d521a2c01180b5006e189403740378d52180401b8d868177000c4d040b58d52101a01ac7bf006902c615e89a280eb070c03a4057835e015a053ccd5166a1aa4053868b001a0b42057c2fd082102ae34584c90e5102a61868410814f37641de860504f61392014c7d718fe00a2052c2530481028e25886670e4900360f381e1051600e421884390019027e3e78ad507120de40a2823c813b1f5c25484af00722ac4375833904963ed204dc1470a2a096c5588f54813300f4023c519008e3c4a04bc515028e0064331804b081200ec017408f84d62eba045c25309b1002e15480550151000632a8b2f0d2a3c2c7868d5d0a2e002c10586b100022d7c04c8fbb1c66022c19187451d5e023a045c0990caa2cbc0058b5f01161aa435986b10776357428b8f0d1e16180c34a87450fb2025a04cc655165e1aa41dd83bf0d06026204bc0011d5e025c1058fbb1c6603d4047809b17f20b6a04cc00b0caa0eec30183e1013206f4311409b86f607041be409781de03ac719408f8aa6336c4d1877d12362b1c68d408b81ee1e24719400b8caa2cbc3548655165e1ac432a8d5d0a32006c04c85171e1a3c2c1dd83fd0c062cbc005817d0e8a023c35987d900e613943c480f501de09fc7d9809b012e086415b84130115026e6108ee706fa0ada04ccf0d077619545978085077e11e4192400b8caa357428c801b07760ff430180e91a16240c00580978caa357428b8f0d07762cbc00080970c460f941b940978dda0c9430d841e812705dc32b8e728123049408b408184a6113c08d407b84a60de456e8de302322a9a03cc003041d01de61a899c80e30a6c3a9406f80063cda033c99d14a606fc12b899e80c712a425787d71c2a2ac456e8119028a2c540dc40618552324202fc3770e3a0dea02ec8ad071500fe01f80dd01790166078814e80af043c1088a5c80a71af4620404f86760b02025c06f05520d4a023c0190546134c0d0404387ca129c211403b839a07e40e740358486055a016c0f9062a09fa015c13d1d0602aa014cad509a9009e0938e70804301c415181830501004e03990c9005d00466ec82e8801f339c4d0400782fa0b82001c73f134a1d0c3a082310006268c057899f0d9a001c4c68011001e3a8c03b8551046a30ec3ab8759126a27cc7b487fd0726004c4388021121a3d02009c98d1d461984057897102aa031c68340118e86265439f89a5132e1614003898d0462000c4d180af133e1b343a082c3125e22e4474801113321f1c00989910c2e363c4cd84471325004e00380031346075c00189a3015e1d0c4ca873f134a265c2c28741000e2634161892d063208c44cd85df0402000c4d1801101962662008c003134602bc3a189950e7e26944cb85850e82001c4c682c3125a22fc49788b90632267c11885b5166635fc4c880111336004c4b8802101a2264a010c003134602bc11887430042145c1898acf185e2c22010c51700c500464cb8743132a000c4d180af0e7e26942c28741000e2634161892f117208c4599899112662354456831905e619ac0218093042d001e00189a3015e267c3a1899504621cfc4d2800701462664010899702da24bc45c80110e7e26941188743132a000c4d180af133e001c010899702da24cc46a892f115a1d0401d897101b2028c4cc831900260bcc33582170085004e4cf899b01aa004a010c30708d60792009c5df0d9a1dcc0b6892f12622374474881d07b223f4030816b04c2347c537401196662642003c7430006268c00380110632265439f89a5132e161411880af133e05b449988d5007625c415c8741014629a468a89990d1631847cc802f1786263c23e8991046e264c2b183b708c50046057874108d629a403340078006268c057899f04621cfc4d287430e82109c003800f086e0d7c0174007932a265c18c87730b0a115c0b640038e862654118873f134a1db40098007133e00444cc82b30006266c2ef8021004e265c18c8029084e20e429888c3117e231445c881d125a24945998b1d18161e044c882bb0d96145c4c68135195e0d92014c0111332009c4cb87430632008411880031336177c003899f0e7e2694159876d132a00a44c6802b03c2079c01c80ff005a332401786cb0882302c0c5892f125a207457388bf18a214cc351804701be20ca016c0210026001c4cf80030052263401581e7007207a40f0873f134a1db4060802d0f020b641688205131e0bac4b880730be100b60088999004e265c3a183190e7e269400989950462248448d88b9158e21ec59980b5132203ec07b851709c100ae348869318fa0ea40c68ecc805300440018013000e267c39f89a50e860acc3a08e67131e00ac0028029068231f4348402b85e235f415582530dc6145c1ed40298e7e26940028e1f06820a84664827d0d960d42013c0210006266c0098007133e1cfc4d2801113321db43bd8743132a08c401580270d96302c497892d11d22b9c30b89910a2e00a40f886911d8a1e040f082ed131a1f4c0818d5505420012014c027000e267c766868900523dec0168f39131900b60098003005200d4003899f004e1a2421e8743132a266c36582310022266439f89a5181624bc47486171322413449988d5125a1b8c15987411a9225c47c38073033e00bc49d817902c2068c0d38bb5043900a60098007133e) (ReplayFast.packedGroup 6 0xe7c03a82870cea095400c825303a2056c62c82250d1901d612a867504a608a406186e50089013e09d8aa6807702ec1cf800f0032000c143803b04a619d412a87c1009e2dc40e88d7318d62c540ad8de301a61aec112406f86ba0552028c0bf00dd00ee19980ba806700244cc8971001e0a1c6438c570a32143c03e8993132a0acc6ca8051116e02c44d18acb15ce023a004c00f003202ec0018287028e147c05c8009016601d4255809f006626943e1814906f6093407b8ed3063d00ce05d8009094a02e403a800f0032000c28f8b6f028e0a1c3cb803300761d24044899d0072091c0a7403b8f2e00cc05d80b9001e000c1438075001212ac04f851f0032051c0598b6f132a021c01d832d0cde03740e68177009100ee00c851f16de051c6f68125009a01f405986630c4600ec365802f01ca03e40984087801e006428f82870006051c6f680bb0172267c004840b039a1d3c05f862f02ee26741f082628067003c0018287017602e403a80090956027c25280190a3e2dbc0a3803300720224043809702960692043c00f0032000c28f8b6f017600242528287028e02e403a84ab013e00cc01c80870cc60664210826307620e1a043c0bb0172295a019c0190066066c0cb8ded065a041c0434009873e02e403a800f0032000c28f8b6f028e0a1c0a689a50122002401982470336065c6f6837f133a021c3e78265020f0f7c06e40098032147c5b78147001204942cf8dec8013147c00c8147016600241d385db01f21f3c04b81a5065a082c69840978a3e051c00c874903320f841318dec8123147c00c814701662dbc083899d0cc61d241ae803b084610946f68151092a024404b80f908ba04f407d414d873e000c0a684971519041e28f8019028e02cc0a7824d02a20994337810708460734212802f02ee0e4402a41518f9e30b42ee414f839e0dfc33787cf04c901d628f8287001e0064001814701662dbc0918ded0e9226740a781510b3a108c20e8009134a19bc2cd859f04ca2c5412387cf1e4e01d20a8c00f00060a1c25584a50072305412389a5162a01d60e781c70cde054c13287cf00e9002628f8019074e108c20e80f909ba19bc0048b82829f003c00c851f050e000c0a38b6f024637b43a4899d07be0f8c27c808700722c5460a82471e1226940e78177081609943e785da81730e7c007800302a240dc12c802704a9014605d891d02ca02ec1cf8993001e000c1438051091a03fc2dc825311a222e405c874f07ee264412a84a7095a0f2c0228ad502b62e6c5b5405182ca0e6405d839f1326003c001828702d6267c5e389910032107c1e480b906aa22e402888d10b761d3c529812b017e267462b83e506ba024c042814e82d71f341298dbb0d822ca456a806082cb02ec1cf8993001e000c143874f1762085431288a915960f245a588cf1a7e16ec2dc807d025612341fc89910032315c20f81650f9a094c1778dba82cb02ec1cf800f0032000c143899f017e18bc0b28093133903fe4cf80ff02cf2f1c4c840ff9326267c529874f0c76266c4ce848d001e0e7c00c8003050e024c0b3816501fd059e27385b500fa0acc3ff8d3e82cb00641d8800b011903fe00c80930cde16d472480e3077e002c5c4802e81f703ec07f802e82c704fc55340a58fae02920b0c0cf021604c20aec5311b1616ea005c1410015037e32b86e703360924311872901be17fa086c3b50bfd03c608680f10071055e12289690c9a27820aac285007105461cf8109001d053e7418038829b003c3e18339048e05261438cfd073d050e52580ba80f7197403d40998366026209ec52f0ad904de29785688267150c4cb41318a7e265a096cf75132d04866b88996823f14d44cb411d8aa6265a08cc557132d045e29c8996819303244cb40cf819e265a088c433132d043e2aa8996821b16a44cb410b8b32265a081c595132d03fe2a6899681f715244cb40f58a8e265a079c43b132d03c62d2899681df10f44cb40ed886e265a03dc29d00f50196331806480af1dcc02b40818cea0202075c28d046503a63b9810e811b19bc04640458cc60112072c773085d012e28c804a8087196c02140e38cde0442042c655010902fe05f80ba81c300344d240df8722101206ec3b10521036e29e899681b315144cb40d797e60eec28c8caf0d7d034639487250496027201ac0b10069019e03382b0819b00bc25f8ab31f560622001c003149d003e001800e8197000c1e840c780063252060c0030a4902f600189ce816b000c3f040a7800614a2051c0030fb1027600187dc80f3000c2964037800614aa01ac77d1345003605d800d03c5008e00182991341003636f80230d5202d4345800d0f7e00d4117803704e2055c24085a317c220e404e8916806f1b7c00687bf006a0304354868b014621e43d8818f1f2500d600687bf0dbe1aa434580b500463c742548839006a1c0c01c833f10f100d6001800d0dbe1aa405a868b004600d401b86250cd226845268754801b02f406080b503ce1b7c354868b001a0cfc01c84790f563c72006c003017a030403c80b50dbe1aa470d868b001a1d1c0638d870c0a199c334801f058a0b4413b8dd9060209ec2298c3d014e1492063c0bd018202d436f86a91c361a2c00680bb08a2395420b40c1816a1b7c3548e1b0d16003401183370f8208bc5708271058a))) (q (q (ReplayFast.packedGroup 6 0x18d44ad4059808203640798e78807f1b743eb82530cba086c396803f18f9000e001879e8003000404e405780061df2028c0030f05013602082d105d2415407880f301b10116000832c8037144432d84b1003601140d5820303fa1cb4553813f055d012632e86950dba3a4a022c7d70cb6006c2588d65035500fe2548145007d006e32d851102e63f0c00d8aa7008606a462240338d2a1b740194041819231f4026403f85f60112002c0011345000e058800180022e1c05d8001000a02a400140058176000c0068003000202bc01f8005162e25ca01fc001007e1f3402480410cd2039a024c0010f9a0c345858adc808300fc020800104a619d43e68b2d03090106020803f04da028403a4041808200fa022d05506f9010600087cd0dba1aac10d403f800602ea01ac29f028201b40594029876a0482001c029000201bc1568387000600c60ab874e805301c41c3800300dd009625e845a800700041868e22800302ec20b80bb0002000c000830314921d4a000c1e30001002e25e87730aea002c193844d06ea1d3c028892d08920fec45f8531070a119c2148a6b0939002e2ba84bd0ee6002c497892d126622b445f88d5078e133c2668531012a07b42dc838504d200fa005c575097a1dcc0748adf04221e6c020834d0db611c40ae4001817601bc00080ba80072474018400180060004004cb430229000600480030d560004005802d004a02ec4d28993131e12f43bb899913362e7c2ba844d133a24b436e88bf005100b603780ba805335dc29840258176263400186ab16720024000800b0ea60a1c016813708a6016c0e940098176002c0018009006a105c35580250062199c38780ed1f26411c49b80288013002405d403580061aac02280030d56013401a80491ede2c1a024ca7f05a607840148792806b1aac0268a7f047e00d2022c10f00ed00d601a8131005304640174009882e074c00186ab00021b740148c13008a1a340768acf208e046408f81170012003c0ef81f303b60d0c1418039214e012402c8128808315d43b98adf00ae03a441a8041119e16ec1a68752808312f4565804080a312f45de8ade808322fc267803f012900d60878034800702ec00080b5070e009407380032081000605d80010f9601ba000c051008202140008023043e0182042c753017501fe06a874e808302ec4c7899f00821ac45e3874f0ea618940ab828d114625da004ca69001101f650c864113b501de0768133009b01340678ecc80eb00043a8400b8176002c037c0010ea5002e05d800b0ea5019656f8d9713f9002e01180610132076400540618286293405e405581da1a42026c0c9008a332c096404b82261a2a022c0ef0d1500ce5cc8e1b0d1603cc07780ed20aa00e47698c7080531bb4026400980121a2a007c68b026a0026076802e800300cc4cf80e1008a16d4000804b001e0024019899f0cd2000c12980290d9602aa014c04b0002264405d80450052268c00780090066267c334800304a625c4143806100aa0c8c655892d1266352446a8c35131a267419a8aa70e921ca44ca848d079d018605d839f000604ec095804b0002264402285b500521e5c019899f0012003c0308077007219a455380df01a205642594061809601142da80291346003c0048033133e19a4001825300c2267437287490e522654159848d163101860008991186a02ea02ac9a304a60ddc1a885b501760acc3a48076809700cc4cf86a90011011605d80291346003c0048033133e000c1298971073e0a1c4cc80eb0fae136405283231da626346a4892d19561b2c354822e80531e5c00780090066267c334800304a6000405d8971073e0d2c1438d6b0d7605ac6468045133203ac0a3802909b101162da8d08807703cc08180da806b03b406d40298fae2b5418882fd16520c3c2578f291e06374c014400b9322002c05d4033800226445e380ba802b2644005ce01133500264cd80011322380405d4001806602ec1cf8009001e00d44ce874905662654331800b05b201144cf8999007626941f989710526000c1a585e901c600044c9804b0162268c37c818b179e005468186d50da60412025c31100fd00d605d80451d65002e00180bb073e002c0a0813b001e0064143803301c619bc046802f00de00d2005c00b006b02ec0228a568017002c022803b01760e7c0048999001e006400182870cc61d244ca803301c602340498001005e0a1403f80ff014601941bd4033817601141c3400b817601144cf90b101760e7c001800f008a267c00c82870cde0c2401a8a5501760e7c001800f00960114004899900320a1c3a48093132a03fc0428055001600cc74180391e020136079868a806b02ec1cf800f008a267c00c82870d2a294c4ce809301760e7c00489990006003c025804500321d244ca82b320e203fc0428055001600cc03e804d09da03f445b811915ce00d2022c0bb073e0024007801912e2000c14382530cea09540e8815b010e01d435f85fd0282022402f806117361c6c6a78044811302ec1cf8009001e021c06b8971050e000c03a86bb0d2a00d449088b90d7e05044c980f7190e315c287807d1eba265415984ec80eb038c03a867504aa006412981d102b6266411787290f9a123425384ad134601140178b9b02820ddc07b82fb190e263428782b30fdd021e001800f0176) (ReplayFast.packedGroup 5 0x7a004c02d0012267c022821f02cd006615680308027004c3a9829b0012004c0378030802700240098079070d004e004801300320c8200fc009070d0066016866f0801004e0228009805a1d4c14380090026293411187530026002400c8a4d0046005400dc02d211631f40154019805a1d4c0098005134a293400480190e920acc00a827905ce24b434a8028803300b43a98a4d0cba001401182870e92006415980611e2e093c13c81eb125a2b9c02b8695040d004e01680090ea60a1c048801b05360ab4009809b028e007c328808919ea00d43728aa7005e12bc35e805317d6031c1d98125214e02b2017c02d028e05a401781cb00da02b201ac6510fae00d425786bd0e4900d60168651052d007e016875300360a6c1568036802700b400d875305360ab400f89a5000a002414380910026030401a874f0c4a08b40448cf50d7e00bc5f58b890766429c14480b3009e0dc2009c02d0ea60a1c01b8651011233d4009815900ee2ac4017891b05120504563810d00be0c8c0324037845a1d3a00dc02d012200243a982870cba094c01c87d700e6001400d801d00c61cb43978aa7011e01ac230813f006e02da00dc02d00921f5c04281950886006c16c8ab108c21b2c55380510086021a039c02d0fae094c32e803d013604240458ab1095e31ac4028aa7024e031a01cc00900e600e400a404396ae07da01cc02d001202443a98287055a020405386dd005a094c32e844f156200e402183e10c4606f413e404384a61974227806700e600b4558808d04f900e601682530cba113c55880731e4a0184127804302be00e4017813915ba025c1f0868d078a1c6c212409788461c6c103409583f600b2040c0810059024e37284a30e5102463a4800880cf00b40cc81748013019c0e980090059023e0168ab11c2a41cc794822b1d01019e016875300ce0a6c156805b80b61d3a033c08f00ce00b2047c02d04ae0ab419e4079805a195c20040038646000c4d24073805a19442004013805a05645588651011200bc0398e0b0026047413f84e1053e1d2403c404b8dba012a046c17f01990226097802c805700b4258865b0a3e0a8c00c82591e2e010c1f08089214e00aa044caa71dd600e2043c7d7027e042c0654085805a110c0b19072803700b400d806b032901de0168cf518a23b2434a82d9021a0a2203acf15005901be156802c80532b9c02b4017968600b2009c029002e1afc009802d077a0ed42fd8f94802700b407a860509ca004c7c384af022208e2014c02d01ea0514185807301fa13947058028802f005c016405b80b6277c32689668077058401d803880c3066c166405b8c6e)) (q (ReplayFast.packedGroup 4 0x2e0058035000200b4190403580fe00060068000805b087c016403180f600b2017c223005900ae035802c8053046c016401f989200b200dc81f00590066531802c802b0bdc0164011853a00b2007c2a300590006000800b005a0a8c03a4001800e000408a400b800e0452000c0150002006c0e94001802a00044d28007003e266437b87530016263a000c00500020024016857f008203ec099803b01da0042000c015134a19d40038001005a002402080290012010400c82d505d20b44583834701b2048c34480ef0d0e0254007402983d211cc6ec86ad00a9007e0168007008e264a00cc02d00120b646ec84ad0012010435680ed0e4a036436585710315001e016800700120bdc00f82730031001e016801f053e002404182f704fe001c85383b304e61af40378beb00b5007e4cd82b5003e01bc01b4021805a12f400482f701c2012c22d86951236302200fc02d001200f43a780a10c4a00b4129857f089e2a6a009c02d05ee0132004c753003e008c00f8753149a00b40048013043e01a2004c02d002600840c18009071e19a45a38005155a294434a84d707320b644c9805100ba248200fc753003e0a6c016801f055a00243a2805a803f00b4009807904ae295a009c387001a00263a98013149a004c3a98023005a1d4c14380090446) (q (ReplayFast.packedGroup 3 0x2400d8387002e003400780071326000c008800b0e9e002401f802100f9004600080110012002c00e8f2500ce005400980410096016400c82d518fa04043438cc3004e0e5c04a40038012002c0038993002a021400184bd00120ae40708753133200942ba88a9123623342dd83c71a72258c0628c0880070024005803300ae246c5638002800f000415880070015006e00f82b0801f0004158400b83a61d4c00580010045002e0048001003e0a6a003c009002a000432e802904a600ac049803120aa1f5c00382d08007002400a804100b200642b88002800f2f6400d40018016001c0008115001e00ba000c001070d) (ReplayFast.packedGroup 0 0x5d80050006000403840038002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h27 h44 h46 h53 h58 h59 h64 h91 h113 h122 h123 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u117 := (R (R (R Z4072 u27 27) u53 53) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1102 70),Z4126,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1824 u44 44),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z481,Z3633,Z481,Z481⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1999 71),Z2698⟩,⟨⟨(R u7 Z688 7),Z3831,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1513,Z2251,(R Z2881 u64 64)⟩,⟨⟨Z884,Z4056,Z884,Z884⟩,Z1639,Z2392,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3412,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u71 Z1148 71),Z4145,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1849,(R u123 Z2640 123)⟩,⟨⟨Z565,Z3670,Z565,Z565⟩,Z1414,Z2038,Z2770⟩,⟨⟨(R u71 Z727 71),Z3876,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1533,Z2268,Z2904⟩,⟨⟨(R (R Z948 u67 67) u91 91),(R (R Z4074 u27 27) u91 91),(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1701,Z2416,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3472,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1190,Z4167,Z1190,Z1190⟩,Z1905,Z2661⟩,⟨⟨Z609,Z3735,Z609,Z609⟩,Z1450,(R u57 Z2074 57),Z2793⟩,⟨⟨Z777,Z4020,Z777,Z777⟩,(R Z1581 u91 91),(R Z2326 u125 125),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z988,Z4091,Z988,Z988⟩,(R Z1742 u66 66),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3299⟩⟩,⟨⟨⟨Z448,Z3569,Z448,Z448⟩,(R u57 Z1226 57),(R u70 Z1951 70),Z2682⟩,⟨⟨(R u6 Z644 6),Z3782,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1487,(R (R Z2166 u105 105) u122 122),(R u117 Z2835 117)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4039,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1620,Z2371,(R u123 Z3088 123)⟩,⟨⟨(R u117 Z1039 117),Z4109,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1775,(R u57 Z2496 57),Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1116 7),Z4131,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1830,Z2597⟩,⟨⟨Z507,Z3645,Z507,Z507⟩,Z1386,(R u71 Z2004 71),(R u117 Z2742 117)⟩,⟨⟨(R u7 Z697 7),Z3839,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1518,Z2255,Z2886⟩,⟨⟨(R Z894 u66 66),Z4061,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1653 1),Z2398,Z3200⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3424,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1155 71),Z4150,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1875 u5 5) u53 53),Z2649⟩,⟨⟨Z574,Z3707,Z574,Z574⟩,Z1418,Z2045,(R u117 Z2780 117)⟩,⟨⟨Z735,Z3880,Z735,Z735⟩,Z1543,Z2272,Z2908⟩,⟨⟨Z962,Z4078,Z962,Z962⟩,Z1710,Z2421,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3510,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,(R u6 Z1918 6),Z2665⟩,⟨⟨Z616,Z3756,Z616,Z616⟩,Z1457,(R u57 Z2081 57),Z2805⟩,⟨⟨(R Z786 u72 72),Z4025,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1586 u91 91),Z2357,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z999,Z4095,Z999,Z999⟩,Z1746,Z2468,Z3303⟩⟩,⟨⟨⟨Z454,Z3593,Z454,Z454⟩,Z1275,(R u7 Z1965 7),Z2686⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1492,Z2188,Z2840⟩,⟨⟨Z854,Z4044,Z854,Z854⟩,Z1624,Z2377,Z3098⟩,⟨⟨(R u117 Z1048 117),Z4113,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1786,Z2541,Z3320⟩⟩⟩,⟨⟨⟨⟨Z161,Z3378,Z161,Z161⟩,⟨(R u7 Z1126 7),Z4136,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1836,(R Z2615 u59 59)⟩,⟨⟨Z528,Z3654,Z528,Z528⟩,Z1390,Z2019,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z704 7),Z3861,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1523,Z2260,Z2891⟩,⟨⟨Z902,(R (R Z4065 u27 27) u91 91),Z902,Z902⟩,(R u65 Z1670 65),Z2406,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3439,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1168,Z4155,Z1168,Z1168⟩,(R u117 Z1881 117),Z2653⟩,⟨⟨Z578,Z3713,Z578,Z578⟩,(R Z1422 u91 91),Z2054,(R u117 Z2784 117)⟩,⟨⟨Z755,Z3884,Z755,Z755⟩,(R Z1555 u27 27),(R Z2297 u46 46),(R u57 Z2923 57)⟩,⟨⟨Z969,Z4082,Z969,Z969⟩,Z1722,Z2433,(R u123 Z3256 123)⟩⟩,⟨⟨⟨Z421,Z3521,Z421,Z421⟩,Z1204,(R u70 Z1938 70),Z2674⟩,⟨⟨Z625,Z3760,Z625,Z625⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2141 u44 44) u58 58),Z2813⟩,⟨⟨Z792,Z4031,Z792,Z792⟩,(R Z1609 u64 64),Z2361,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z1003,Z4100,Z1003,Z1003⟩,Z1752,Z2479,Z3307⟩⟩,⟨⟨⟨Z463,Z3613,Z463,Z463⟩,(R Z1293 u58 58),(R u7 Z1974 7),Z2690⟩,⟨⟨(R u70 Z670 70),Z3816,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,(R (R Z2195 u44 44) u59 59),(R u117 Z2846 117)⟩,⟨⟨Z863,(R (R Z4048 u27 27) u91 91),Z863,Z863⟩,Z1628,Z2382,(R u57 Z3112 57)⟩,⟨⟨(R u70 Z1086 70),Z4117,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1798 u67 67),(R Z2563 u58 58),Z3327⟩⟩⟩,⟨⟨⟨⟨Z187,Z3385,Z187,Z187⟩,⟨(R u71 Z1139 71),Z4140,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1843,(R u123 Z2628 123)⟩,⟨⟨Z554,Z3661,Z554,Z554⟩,Z1394,Z2028,Z2765⟩,⟨⟨(R u71 Z720 71),Z3868,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1529,Z2264,Z2897⟩,⟨⟨Z928,(R (R Z4069 u27 27) u91 91),Z928,Z928⟩,Z1693,Z2412,Z3231⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3446,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1176,Z4163,Z1176,Z1176⟩,(R u117 Z1890 117),Z2657⟩,⟨⟨Z596,Z3719,Z596,Z596⟩,Z1428,(R Z2063 u72 72),(R u117 Z2788 117)⟩,⟨⟨Z768,Z4016,Z768,Z768⟩,Z1569,Z2311,(R u57 Z2927 57)⟩,⟨⟨Z978,Z4087,Z978,Z978⟩,Z1731,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3292⟩⟩,⟨⟨⟨Z437,Z3563,Z437,Z437⟩,(R Z1213 u72 72),(R u70 Z1946 70),Z2678⟩,⟨⟨Z633,Z3775,Z633,Z633⟩,Z1481,Z2156,Z2824⟩,⟨⟨(R u1 Z811 1),Z4035,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1614,Z2366,(R u123 Z3084 123)⟩,⟨⟨Z1032,Z4104,Z1032,Z1032⟩,(R Z1768 u3 3),Z2485,Z3311⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3619,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1307,(R u71 Z1988 71),Z2694⟩,⟨⟨(R u70 Z677 70),Z3827,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,Z2214,Z2860⟩,⟨⟨Z876,Z4052,Z876,Z876⟩,Z1635,Z2387,(R Z3129 u53 53)⟩,⟨⟨(R u70 Z1095 70),Z4122,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1805,Z2580,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1103 70),Z4128,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1825 u44 44),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3635,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2000 71),(R u117 Z2729 117)⟩,⟨⟨(R u7 Z691 7),Z3833,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1514,Z2252,(R Z2883 u64 64)⟩,⟨⟨Z886,Z4057,Z886,Z886⟩,(R u1 Z1644 1),Z2393,(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3415,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u71 Z1150 71),Z4146,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1850,(R Z2643 u113 113)⟩,⟨⟨Z566,Z3689,Z566,Z566⟩,Z1415,Z2040,Z2771⟩,⟨⟨(R u71 Z729 71),Z3877,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2269,Z2905⟩,⟨⟨(R (R Z949 u67 67) u91 91),(R (R Z4075 u27 27) u91 91),(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1704,Z2418,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3505,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1191,(R u6 Z1909 6),Z2662⟩,⟨⟨Z610,Z3737,Z610,Z610⟩,Z1451,(R u57 Z2076 57),Z2794⟩,⟨⟨Z778,Z4021,Z778,Z778⟩,(R Z1582 u91 91),(R (R Z2327 u105 105) u125 125),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z990,Z4092,Z990,Z990⟩,(R Z1743 u66 66),Z2464,Z3300⟩⟩,⟨⟨⟨Z450,Z3570,Z450,Z450⟩,(R u57 Z1234 57),Z1952,Z2683⟩,⟨⟨(R u6 Z647 6),Z3783,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1488,(R (R Z2167 u105 105) u122 122),(R u117 Z2836 117)⟩,⟨⟨Z845,Z4040,Z845,Z845⟩,Z1621,Z2372,Z3095⟩,⟨⟨Z1041,Z4110,Z1041,Z1041⟩,Z1777,(R u57 Z2497 57),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3373,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1118 7),Z4132,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1831,Z2600⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3651,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1387,Z2005,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3840,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1519,Z2256,Z2888⟩,⟨⟨(R Z895 u66 66),Z4062,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u1 Z1656 1),Z2399,Z3204⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3425,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1156 71),Z4151,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1876 u5 5) u53 53),Z2650⟩,⟨⟨Z575,Z3708,Z575,Z575⟩,Z1419,Z2048,(R u117 Z2781 117)⟩,⟨⟨Z739,Z3881,Z739,Z739⟩,Z1544,Z2273,Z2909⟩,⟨⟨Z964,Z4079,Z964,Z964⟩,(R Z1716 u2 2),Z2422,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3515,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,(R u6 Z1921 6),Z2666⟩,⟨⟨Z618,Z3757,Z618,Z618⟩,Z1462,Z2117,Z2806⟩,⟨⟨(R Z787 u72 72),Z4026,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1587,Z2358,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z1000,Z4096,Z1000,Z1000⟩,Z1748,Z2470,Z3304⟩⟩,⟨⟨⟨Z457,Z3595,Z457,Z457⟩,Z1281,(R u7 Z1967 7),Z2687⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1494,(R (R Z2191 u44 44) u59 59),Z2841⟩,⟨⟨Z856,Z4045,Z856,Z856⟩,Z1625,Z2378,(R Z3104 u122 122)⟩,⟨⟨(R Z1051 u69 69),Z4114,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1795 u67 67),Z2547,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3380,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u7 Z1127 7),Z4137,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1837,(R Z2616 u59 59)⟩,⟨⟨(R Z550 u44 44),Z3656,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1391,Z2022,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3865,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1525,Z2261,Z2892⟩,⟨⟨Z905,(R (R Z4066 u27 27) u91 91),Z905,Z905⟩,(R u65 Z1673 65),Z2409,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1170,Z4156,Z1170,Z1170⟩,Z1883,Z2654⟩,⟨⟨Z579,Z3715,Z579,Z579⟩,(R Z1424 u91 91),(R Z2059 u72 72),(R u117 Z2785 117)⟩,⟨⟨Z758,Z3885,Z758,Z758⟩,Z1562,(R Z2299 u46 46),(R u57 Z2924 57)⟩,⟨⟨Z973,Z4083,Z973,Z973⟩,Z1725,Z2434,Z3257⟩⟩,⟨⟨⟨Z424,Z3522,Z424,Z424⟩,Z1207,(R u70 Z1940 70),Z2675⟩,⟨⟨(R Z627 u69 69),Z3761,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),(R (R Z2142 u46 46) u58 58),Z2814⟩,⟨⟨(R u1 Z795 1),Z4032,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1610 u64 64),Z2362,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z1004,Z4101,Z1004,Z1004⟩,Z1754,Z2482,Z3308⟩⟩,⟨⟨⟨Z466,Z3614,Z466,Z466⟩,(R Z1294 u58 58),(R u7 Z1976 7),Z2691⟩,⟨⟨(R u70 Z673 70),Z3823,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,(R Z2196 u59 59),(R u117 Z2847 117)⟩,⟨⟨Z872,Z4049,Z872,Z872⟩,Z1629,Z2383,(R u57 Z3117 57)⟩,⟨⟨(R u70 Z1089 70),Z4119,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,(R Z2565 u58 58),Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3386,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z1142 71),Z4141,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1846,(R u123 Z2637 123)⟩,⟨⟨Z557,Z3663,Z557,Z557⟩,Z1395,(R Z2033 u8 8),Z2766⟩,⟨⟨(R u71 Z721 71),Z3873,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1530,Z2265,Z2899⟩,⟨⟨Z931,(R (R Z4070 u27 27) u91 91),Z931,Z931⟩,Z1695,Z2413,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z368,Z3456,Z368,Z368⟩,⟨Z1178,Z4164,Z1178,Z1178⟩,(R u117 Z1892 117),Z2658⟩,⟨⟨Z599,Z3721,Z599,Z599⟩,Z1429,(R u57 Z2067 57),Z2790⟩,⟨⟨Z771,(R (R Z4017 u27 27) u91 91),Z771,Z771⟩,Z1570,Z2317,(R u57 Z2928 57)⟩,⟨⟨Z979,Z4088,Z979,Z979⟩,Z1733,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3293⟩⟩,⟨⟨⟨Z440,Z3564,Z440,Z440⟩,(R Z1214 u72 72),(R u70 Z1947 70),Z2679⟩,⟨⟨(R u6 Z635 6),Z3776,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1482,Z2158,(R Z2829 u53 53)⟩,⟨⟨(R u65 Z821 65),Z4036,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1615,Z2367,(R u123 Z3085 123)⟩,⟨⟨(R u117 Z1034 117),Z4105,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R Z1769 u3 3),Z2486,Z3312⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3620,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1312,(R u71 Z1993 71),Z2695⟩,⟨⟨(R u70 Z679 70),Z3828,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,(R u123 Z2216 123),Z2862⟩,⟨⟨Z878,Z4053,Z878,Z878⟩,Z1636,Z2388,Z3158⟩,⟨⟨(R u70 Z1097 70),Z4123,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1811,Z2583,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3353,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1105,Z4129,Z1105,Z1105⟩,Z1826,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z501,Z3641,Z501,Z501⟩,(R Z1321 u122 122),(R u71 Z2002 71),(R u117 Z2730 117)⟩,⟨⟨(R u7 Z694 7),Z3835,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1516,Z2253,(R Z2884 u64 64)⟩,⟨⟨Z889,Z4059,Z889,Z889⟩,(R u1 Z1647 1),Z2394,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3417,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u71 Z1152 71),Z4147,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1851,Z2647⟩,⟨⟨Z567,Z3690,Z567,Z567⟩,Z1416,Z2042,(R Z2776 u53 53)⟩,⟨⟨(R u71 Z730 71),Z3878,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1536,Z2270,Z2906⟩,⟨⟨(R (R Z950 u67 67) u91 91),(R (R Z4076 u27 27) u91 91),(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1705,Z2419,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3508,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1193,(R u6 Z1912 6),Z2663⟩,⟨⟨Z612,Z3739,Z612,Z612⟩,Z1453,(R u57 Z2078 57),Z2796⟩,⟨⟨Z781,Z4022,Z781,Z781⟩,(R Z1583 u91 91),(R (R Z2328 u105 105) u125 125),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z994,Z4093,Z994,Z994⟩,(R Z1744 u66 66),Z2465,Z3301⟩⟩,⟨⟨⟨Z451,Z3589,Z451,Z451⟩,(R u57 Z1235 57),Z1958,Z2684⟩,⟨⟨(R u6 Z650 6),Z3784,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1490,(R (R Z2168 u105 105) u122 122),Z2838⟩,⟨⟨Z847,Z4041,Z847,Z847⟩,Z1622,Z2374,Z3096⟩,⟨⟨(R u117 Z1043 117),Z4111,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1778,(R u57 Z2502 57),Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3375,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u7 Z1120 7),Z4133,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1833,Z2606⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3652,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1388,Z2011,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3841,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1520,Z2257,Z2889⟩,⟨⟨(R Z896 u66 66),(R (R Z4063 u27 27) u91 91),(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1659 1),Z2401,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3427,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1158,Z4152,Z1158,Z1158⟩,Z1879,Z2651⟩,⟨⟨Z576,Z3710,Z576,Z576⟩,Z1420,Z2049,(R u117 Z2782 117)⟩,⟨⟨Z749,Z3882,Z749,Z749⟩,Z1549,Z2274,Z2910⟩,⟨⟨Z965,Z4080,Z965,Z965⟩,Z1720,Z2424,(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3517,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,(R u6 Z1924 6),Z2667⟩,⟨⟨Z619,Z3758,Z619,Z619⟩,Z1468,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2811⟩,⟨⟨(R Z789 u72 72),Z4028,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1593,Z2359,Z3052⟩,⟨⟨Z1001,Z4098,Z1001,Z1001⟩,Z1749,Z2471,Z3305⟩⟩,⟨⟨⟨Z459,Z3602,Z459,Z459⟩,(R Z1291 u58 58),(R u7 Z1968 7),Z2688⟩,⟨⟨(R u70 Z667 70),Z3791,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1496,(R (R Z2193 u44 44) u59 59),(R u117 Z2844 117)⟩,⟨⟨Z858,Z4046,Z858,Z858⟩,Z1626,Z2380,(R u57 Z3106 57)⟩,⟨⟨Z1057,Z4115,Z1057,Z1057⟩,(R Z1796 u67 67),Z2560,Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3382,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u7 Z1129 7),Z4138,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,(R Z2618 u59 59)⟩,⟨⟨(R Z552 u44 44),Z3658,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1392,Z2023,Z2753⟩,⟨⟨(R u71 Z714 71),Z3866,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1526,Z2262,Z2893⟩,⟨⟨(R (R Z919 u3 3) u27 27),(R (R Z4067 u27 27) u91 91),(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u65 Z1679 65),Z2410,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1172,Z4157,Z1172,Z1172⟩,(R u117 Z1884 117),Z2655⟩,⟨⟨Z580,Z3716,Z580,Z580⟩,(R Z1425 u91 91),(R Z2060 u72 72),(R u117 Z2786 117)⟩,⟨⟨(R Z760 u8 8),Z3886,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1563,Z2304,(R u57 Z2925 57)⟩,⟨⟨Z976,Z4084,Z976,Z976⟩,Z1727,Z2435,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z431,Z3524,Z431,Z431⟩,(R Z1210 u72 72),(R u70 Z1941 70),Z2676⟩,⟨⟨(R Z628 u69 69),Z3762,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2815⟩,⟨⟨(R u1 Z798 1),(R (R Z4033 u27 27) u91 91),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1612 u64 64),Z2363,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨Z1009,Z4102,Z1009,Z1009⟩,Z1760,Z2483,Z3309⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3615,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1295 u58 58),(R u7 Z1977 7),Z2692⟩,⟨⟨(R u70 Z674 70),Z3824,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1502,(R u123 Z2202 123),Z2857⟩,⟨⟨Z873,Z4050,Z873,Z873⟩,Z1633,Z2385,(R u57 Z3118 57)⟩,⟨⟨(R u70 Z1091 70),Z4120,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1800,(R Z2567 u58 58),Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3388,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z1144 71),Z4143,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1847,(R u123 Z2638 123)⟩,⟨⟨Z560,Z3665,Z560,Z560⟩,Z1412,(R Z2034 u8 8),Z2767⟩,⟨⟨(R u71 Z723 71),Z3874,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1531,Z2266,Z2900⟩,⟨⟨Z937,(R (R Z4071 u27 27) u91 91),Z937,Z937⟩,Z1696,Z2414,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3469,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1181,Z4165,Z1181,Z1181⟩,(R u117 Z1895 117),Z2659⟩,⟨⟨(R Z601 u5 5),Z3722,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1431,(R u57 Z2070 57),Z2791⟩,⟨⟨Z772,Z4018,Z772,Z772⟩,Z1575,(R (R Z2323 u105 105) u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z980,Z4089,Z980,Z980⟩,Z1736,(R (R Z2459 u46 46) u64 64),Z3294⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3566,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1223 57),(R u70 Z1949 70),Z2680⟩,⟨⟨(R u6 Z638 6),Z3778,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1485,Z2161,(R u117 Z2833 117)⟩,⟨⟨(R u65 Z824 65),Z4037,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1616,Z2368,(R u123 Z3086 123)⟩,⟨⟨Z1035,Z4106,Z1035,Z1035⟩,Z1773,Z2487,Z3313⟩⟩,⟨⟨⟨Z474,Z3623,Z474,Z474⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1994 71),Z2696⟩,⟨⟨Z682,Z3829,Z682,Z682⟩,Z1511,(R Z2218 u105 105),Z2865⟩,⟨⟨Z880,Z4054,Z880,Z880⟩,Z1637,Z2389,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u70 Z1099 70),Z4124,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1820 u44 44),Z2586,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3357,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z4130,Z1110,Z1110⟩,Z1828,Z2594⟩,⟨⟨Z504,Z3642,Z504,Z504⟩,Z1375,(R u71 Z2003 71),(R u117 Z2736 117)⟩,⟨⟨(R u7 Z695 7),Z3837,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1517,Z2254,(R Z2885 u64 64)⟩,⟨⟨(R Z892 u66 66),Z4060,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u1 Z1650 1),Z2396,Z3198⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3422,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u71 Z1153 71),Z4149,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,Z2648⟩,⟨⟨Z570,Z3696,Z570,Z570⟩,Z1417,Z2043,(R Z2778 u53 53)⟩,⟨⟨(R u71 Z732 71),Z3879,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1538,Z2271,Z2907⟩,⟨⟨Z951,Z4077,Z951,Z951⟩,Z1707,Z2420,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3509,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1194,(R u6 Z1915 6),Z2664⟩,⟨⟨Z613,Z3752,Z613,Z613⟩,Z1456,(R u57 Z2080 57),Z2797⟩,⟨⟨Z784,Z4024,Z784,Z784⟩,(R Z1585 u91 91),Z2356,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z998,Z4094,Z998,Z998⟩,(R Z1745 u66 66),Z2466,Z3302⟩⟩,⟨⟨⟨Z453,Z3591,Z453,Z453⟩,Z1269,(R u7 Z1962 7),Z2685⟩,⟨⟨(R Z656 u46 46),Z3786,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1491,Z2170,Z2839⟩,⟨⟨Z849,Z4042,Z849,Z849⟩,Z1623,Z2376,Z3097⟩,⟨⟨(R u117 Z1045 117),Z4112,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1784,(R u57 Z2503 57),Z3319⟩⟩⟩,⟨⟨⟨⟨Z141,Z3376,Z141,Z141⟩,⟨(R u7 Z1124 7),Z4134,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1834,Z2613⟩,⟨⟨Z527,Z3653,Z527,Z527⟩,Z1389,Z2016,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1522,Z2258,Z2890⟩,⟨⟨(R Z897 u66 66),(R (R Z4064 u27 27) u91 91),(R Z897 u66 66),(R Z897 u66 66)⟩,Z1661,Z2404,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3434,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1163,Z4154,Z1163,Z1163⟩,Z1880,Z2652⟩,⟨⟨Z577,Z3712,Z577,Z577⟩,Z1421,Z2051,(R u117 Z2783 117)⟩,⟨⟨Z752,Z3883,Z752,Z752⟩,Z1550,Z2276,Z2911⟩,⟨⟨Z966,Z4081,Z966,Z966⟩,Z1721,Z2430,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3519,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,(R u70 Z1935 70),Z2673⟩,⟨⟨Z622,Z3759,Z622,Z622⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2812⟩,⟨⟨(R Z791 u72 72),Z4030,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1599,Z2360,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z1002,Z4099,Z1002,Z1002⟩,Z1751,Z2472,Z3306⟩⟩,⟨⟨⟨Z460,Z3610,Z460,Z460⟩,(R Z1292 u58 58),(R u7 Z1971 7),Z2689⟩,⟨⟨(R u70 Z668 70),Z3799,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1497,(R (R Z2194 u44 44) u59 59),(R u117 Z2845 117)⟩,⟨⟨Z860,Z4047,Z860,Z860⟩,Z1627,Z2381,(R u57 Z3111 57)⟩,⟨⟨(R u6 Z1077 6),Z4116,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1797 u67 67),(R Z2562 u58 58),Z3324⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3384,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u7 Z1130 7),Z4139,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1842,(R u123 Z2625 123)⟩,⟨⟨(R Z553 u44 44),Z3660,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1393,Z2025,Z2764⟩,⟨⟨(R u71 Z717 71),Z3867,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1528,Z2263,Z2896⟩,⟨⟨Z925,(R (R Z4068 u27 27) u91 91),Z925,Z925⟩,(R (R Z1687 u105 105) u113 113),Z2411,Z3211⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3445,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1174,Z4162,Z1174,Z1174⟩,(R u117 Z1886 117),Z2656⟩,⟨⟨Z590,Z3718,Z590,Z590⟩,(R Z1426 u91 91),(R Z2061 u72 72),(R u117 Z2787 117)⟩,⟨⟨(R Z763 u8 8),Z4015,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1564,Z2306,(R u57 Z2926 57)⟩,⟨⟨Z977,Z4086,Z977,Z977⟩,Z1730,Z2444,Z3291⟩⟩,⟨⟨⟨Z433,Z3550,Z433,Z433⟩,(R Z1212 u72 72),(R u70 Z1944 70),Z2677⟩,⟨⟨(R Z630 u69 69),Z3763,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2154,Z2823⟩,⟨⟨(R u1 Z806 1),Z4034,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1613 u64 64),Z2365,(R u123 Z3083 123)⟩,⟨⟨(R (R Z1027 u5 5) u53 53),Z4103,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1763,Z2484,Z3310⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3616,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1306,(R u7 Z1978 7),Z2693⟩,⟨⟨(R u70 Z676 70),Z3826,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,(R u123 Z2206 123),Z2859⟩,⟨⟨Z875,Z4051,Z875,Z875⟩,Z1634,Z2386,(R u57 Z3124 57)⟩,⟨⟨(R u70 Z1093 70),Z4121,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1802,Z2579,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3390,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z1146 71),Z4144,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1848,Z2639⟩,⟨⟨Z561,Z3666,Z561,Z561⟩,Z1413,(R Z2035 u8 8),Z2768⟩,⟨⟨(R u71 Z726 71),Z3875,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1532,Z2267,Z2902⟩,⟨⟨(R (R Z945 u67 67) u91 91),(R (R Z4073 u27 27) u91 91),(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1698,Z2415,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3470,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1187 u8 8),Z4166,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R Z1900 u69 69),Z2660⟩,⟨⟨(R Z602 u5 5),Z3733,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1440,(R u57 Z2072 57),Z2792⟩,⟨⟨Z775,Z4019,Z775,Z775⟩,Z1576,(R (R Z2325 u105 105) u125 125),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z985,Z4090,Z985,Z985⟩,(R Z1741 u66 66),(R (R Z2460 u44 44) u64 64),Z3298⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3568,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1225 57),(R u70 Z1950 70),Z2681⟩,⟨⟨(R u6 Z641 6),Z3780,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1486,(R (R Z2164 u105 105) u122 122),(R u117 Z2834 117)⟩,⟨⟨(R u65 Z830 65),Z4038,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1619,Z2369,(R u123 Z3087 123)⟩,⟨⟨(R u117 Z1037 117),Z4107,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1774,(R u57 Z2490 57),Z3314⟩⟩,⟨⟨⟨Z478,Z3632,Z478,Z478⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1997 71),Z2697⟩,⟨⟨Z686,Z3830,Z686,Z686⟩,Z1512,Z2250,(R Z2880 u64 64)⟩,⟨⟨Z882,Z4055,Z882,Z882⟩,Z1638,Z2390,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u70 Z1100 70),Z4125,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1823 u44 44),(R (R Z2588 u113 113) u122 122),Z3341⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
