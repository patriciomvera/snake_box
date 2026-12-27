import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 13422862408) (lf 548899) (lf 548899)) (lf 129205167022243) (lf 14027432139) (lf 128108608430249)) (node (node (lf 1695919) (lf 16912621692) (lf 1695919) (lf 1695919)) (lf 846776247694688404) (lf 188022797295686) (lf 140203773485263)) (node (node (lf 119309428007063) (lf 123159932829786) (lf 119309428007063) (lf 119309428007063)) (lf 16980091067) (lf 123709890977997) (lf 14020102025498287898684)) (node (lf 15235080355) (lf 125907571876035) (lf 123709890961569) (lf 3350935))) (node (node (node (lf 565253) (lf 1187847) (lf 565253) (lf 565253)) (lf 15906349229) (lf 14966989007) (lf 130307900137643)) (node (node (lf 10403111059) (lf 126455112319016) (lf 10403111059) (lf 10403111059)) (lf 1515577) (lf 119311441764553) (lf 1071986469257216176)) (node (node (lf 120409073901723) (lf 139653278580836) (lf 120409073901723) (lf 120409073901723)) (lf 12819325103) (lf 9298167940976811278492) (lf 140203706269886)) (node (lf 125906229436579) (lf 56630687899719) (lf 15772442819) (lf 3490133))) (node (node (node (lf 110512261243017) (lf 15704580202) (lf 110512261243017) (lf 110512261243017)) (lf 1369121227842879504) (lf 15101206735) (lf 15906726093)) (node (node (lf 117108257235091) (lf 119859250413626) (lf 117108257235091) (lf 117108257235091)) (lf 12416622745) (lf 123709622395033) (lf 17114783959)) (node (lf 12684861589) (lf 12819341473) (lf 140202833862871) (lf 3383707)) (node (lf 127004935774371) (lf 40136939708425) (lf 1062977070778040516) (lf 3359079))) (node (node (node (lf 1417373) (lf 14228267092) (lf 1417373) (lf 1417373)) (lf 12550824099) (lf 186923151433796) (lf 69826438324327)) (node (node (lf 14429659287) (lf 117661971955796) (lf 14429659287) (lf 14429659287)) (lf 105015911211163) (lf 122610245066907) (lf 136905708208312)) (node (lf 1318945) (lf 15235326147) (lf 53332690051153) (lf 3490073)) (node (lf 128104984289447) (lf 8560262142083443753096) (lf 131407143526599) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 15033475168) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 14027432133) (lf 136904835899593)) (node (node (lf 270353) (lf 98966247473176) (lf 270353) (lf 270353)) (lf 12819308711) (lf 122610110881991) (lf 9372022478413690945710)) (node (node (lf 6789122479188201341064) (lf 136354072559706) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021037) (lf 139103053766869) (lf 16980345020)) (node (lf 1351717) (lf 125908377215173) (lf 8302034753247350751392) (lf 3342661))) (node (node (node (lf 1613957) (lf 12080701492) (lf 1613957) (lf 1613957)) (lf 7449468967) (lf 16040714443) (lf 1071986469458690250)) (node (node (lf 7748434236364146507923) (lf 139649252048936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524279021593) (lf 136904298930391) (lf 2023651)) (node (node (lf 1286173) (lf 139653412798566) (lf 1286173) (lf 1286173)) (lf 1564831) (lf 53332690034775) (lf 70927023808609)) (node (lf 125906229502117) (lf 98531217785703672605851654) (lf 59930162274341) (lf 3473751))) (node (node (node (lf 237585) (lf 17046757502) (lf 237585) (lf 237585)) (lf 1450159) (lf 8265082710607389065360) (lf 130307900350637)) (node (node (lf 99516339658901) (lf 128655343566906) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280857) (lf 8265118743802991411352) (lf 2023639)) (node (lf 6375596055) (lf 12685090977) (lf 122610245099727) (lf 3244301)) (node (lf 11745419427) (lf 1477224663142137864) (lf 1062977070777794724) (lf 3178861))) (node (node (node (lf 253969) (lf 14630920282) (lf 253969) (lf 253969)) (lf 1387141674337476628) (lf 1531274456545656852) (lf 16040943847)) (node (node (lf 7895918115861830975622) (lf 126458065109076) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855787295844155546) (lf 999920078253801626) (lf 1024107)) (node (lf 15100813471) (lf 14161633475) (lf 53332555735073) (lf 3162407)) (node (lf 8560081976655523119240) (lf 129206375243971) (lf 9076843046387410583718) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 15436128358) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 15906480325) (lf 15638012073)) (node (node (lf 1319057) (lf 126454038577176) (lf 1319057) (lf 1319057)) (lf 16577454247) (lf 122609976533143) (lf 16040927441)) (node (node (lf 7969822190145161560200) (lf 126458870415456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980091061) (lf 123709890928845) (lf 70927023726687)) (node (lf 55528894308389) (lf 8412670170696942895236) (lf 1013430876934635680) (lf 3457353))) (node (node (node (lf 581639) (lf 14362402902) (lf 581639) (lf 581639)) (lf 11745452199) (lf 8781650092566125297862) (lf 1071985919098699946)) (node (node (lf 46731190509587) (lf 123157382692916) (lf 46731190509587) (lf 46731190509587)) (lf 16711622837) (lf 136903762043033) (lf 1859763)) (node (node (lf 6241624093) (lf 138555109113976) (lf 6241624093) (lf 6241624093)) (lf 12819325103) (lf 69825498701855) (lf 3195139)) (node (lf 8412526040113556504708) (lf 127007486189767) (lf 1603340847750348836) (lf 3490145))) (node (node (node (lf 630829) (lf 11275477032) (lf 630829) (lf 630829)) (lf 1450153) (lf 14295916691) (lf 15906676941)) (node (node (lf 7822122132367603810436) (lf 116561655005256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614182553) (lf 9150593986187708924056) (lf 206716776947768)) (node (lf 14966595743) (lf 104466222612640) (lf 140202699612319) (lf 3162383)) (node (lf 1384489) (lf 128107132035269) (lf 1612349146650951718) (lf 3285391))) (node (node (node (lf 1302673) (lf 15302008932) (lf 1302673) (lf 1302673)) (lf 103915996995733) (lf 119311307415701) (lf 17114718439)) (node (node (lf 10330428896601853558792) (lf 139652204838996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723570860085) (lf 53332555817045) (lf 1040475)) (node (lf 15100813465) (lf 55530236715075) (lf 12987084341976450695200) (lf 3522857)) (node (lf 102816082665643) (lf 129207314800843) (lf 136904835916005) (lf 1106053)))) (node (node (node (node (lf 1089541) (lf 16912449541) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 5436465223) (lf 131407546245323)) (node (node (lf 1543675923) (lf 102265856147496) (lf 1543675923) (lf 1543675923)) (lf 1107989974287270038) (lf 9076770979996205891734) (lf 15906513073)) (node (node (lf 120407060603027) (lf 139653010145376) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971869) (lf 139103322218653) (lf 140203773386943)) (node (lf 99517145063587) (lf 47833655337027) (lf 15369789603) (lf 3342673))) (node (node (node (lf 1630343) (lf 15301927012) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 114912858317001) (lf 68726792429613)) (node (node (lf 46732801155093) (lf 139650057355316) (lf 46732801155093) (lf 46732801155093)) (lf 12416524441) (lf 136903762026697) (lf 16712130791)) (node (lf 14832345243) (lf 140200551866527) (lf 123710025195727) (lf 3449251)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 130307497681093) (lf 3424613))) (node (node (node (lf 1679505) (lf 12483436602) (lf 1679505) (lf 1679505)) (lf 12148170899) (lf 14698569923) (lf 139104127590605)) (node (node (lf 10256777031044682629126) (lf 126457259802696) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103916399648923) (lf 122610379350171) (lf 136905775456441)) (node (lf 12819095703) (lf 4765294659) (lf 9371954918371161129118) (lf 3195157)) (node (lf 10920724719606218145800) (lf 7969930299079227113608) (lf 128108608643271) (lf 3408249))) (node (node (node (lf 1433735) (lf 15704662122) (lf 1433735) (lf 1433735)) (lf 6936804533563976614036) (lf 972894631594852500) (lf 17114718383)) (node (node (lf 84122774184073) (lf 128657222615126) (lf 84122774184073) (lf 84122774184073)) (lf 11658900734477227884572) (lf 68725987057749) (lf 745531)) (node (lf 12013838499) (lf 55531042086981) (lf 123710025212065) (lf 3473717)) (node (lf 129205167038635) (lf 6241787981) (lf 15638257865) (lf 10201636888))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228168788) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 837765199746654370) (lf 13758980293) (lf 16712016101)) (node (node (lf 927837191354318982) (lf 17046683665) (lf 927837191354318982) (lf 927837191354318982)) (lf 846777897163456660) (lf 188022797295638) (lf 140203773485231)) (node (node (lf 101715631349909) (lf 125358956118106) (lf 101715631349909) (lf 101715631349909)) (lf 103916399665325) (lf 139103322218715) (lf 139104127525053)) (node (lf 12013887651) (lf 125908377182403) (lf 123709890896033) (lf 3547567))) (node (node (node (lf 1122437) (lf 1187975) (lf 1122437) (lf 1122437)) (lf 8707709976289488486564) (lf 16040730831) (lf 131407411962059)) (node (node (lf 14161207443) (lf 128654135607336) (lf 14161207443) (lf 14161207443)) (lf 31339638497305) (lf 136903762043093) (lf 130857723101360)) (node (node (lf 120409073868947) (lf 128658296356966) (lf 120409073868947) (lf 120409073868947)) (lf 12819325087) (lf 9298154428528259072156) (lf 1148553160883421374)) (node (lf 99517413531813) (lf 56630687883331) (lf 15772442787) (lf 3539285))) (node (node (node (lf 6198790635083801870468) (lf 16644104312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702701) (lf 14027432137) (lf 15906726061)) (node (node (lf 99516339626131) (lf 123157785346106) (lf 99516339626131) (lf 99516339626131)) (lf 16711622837) (lf 136904298930329) (lf 2089207)) (node (lf 14832345237) (lf 12819308721) (lf 123710025162911) (lf 3178761)) (node (lf 11745435815) (lf 1477224663142154308) (lf 1062977070778040484) (lf 3408231))) (node (node (node (lf 1679517) (lf 14362001425) (lf 1679517) (lf 1679517)) (lf 12550824083) (lf 186923151433748) (lf 69826438291535)) (node (node (lf 10671546515) (lf 119860995244116) (lf 10671546515) (lf 10671546515)) (lf 102816351084699) (lf 122610245001371) (lf 1121531562716496056)) (node (lf 53328528793625) (lf 13624729795) (lf 53332690051105) (lf 3522841)) (node (lf 128105521160359) (lf 120410416455883) (lf 9076870068535266394310) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 15301640197) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 14832771277) (lf 136904835899561)) (node (node (lf 401425) (lf 109961363914776) (lf 401425) (lf 401425)) (lf 16577405079) (lf 135804653084887) (lf 16040960233)) (node (node (lf 7969714099905612644488) (lf 138553095848026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021021) (lf 121510733455517) (lf 139104060407996)) (node (lf 55528088969251) (lf 125908377247941) (lf 1013431976714764448) (lf 3227975))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 11879702699) (lf 14966972615) (lf 1071986469458690218)) (node (node (lf 1220629) (lf 102266661453876) (lf 1220629) (lf 1220629)) (lf 1515701) (lf 123709622509721) (lf 2023635)) (node (node (lf 2214830101) (lf 136355146301546) (lf 2214830101) (lf 2214830101)) (lf 2089151) (lf 69825498701915) (lf 70926889590881)) (node (lf 6641602578041397330052) (lf 113812943986883) (lf 195720318328900) (lf 3490135))) (node (node (node (lf 368657) (lf 10200743953) (lf 368657) (lf 368657)) (lf 11879686313) (lf 14430150867) (lf 139104127639757)) (node (node (lf 117110136316053) (lf 136351925076026) (lf 117110136316053) (lf 117110136316053)) (lf 12416524441) (lf 9150593986187843240088) (lf 2039929)) (node (lf 10805829787) (lf 12685025441) (lf 140202699612375) (lf 3260685)) (node (lf 15503515811) (lf 128106595147973) (lf 1892455) (lf 3309933))) (node (node (node (lf 385041) (lf 15033171985) (lf 385041) (lf 385041)) (lf 1387139475112755220) (lf 117112149942421) (lf 17114718443)) (node (node (lf 1253401) (lf 128657088397396) (lf 1253401) (lf 1253401)) (lf 846779546229620890) (lf 990912328639266970) (lf 1024091)) (node (lf 10805813401) (lf 15235375299) (lf 70925010214945) (lf 3408169)) (node (lf 8560118005452542083208) (lf 129207314784459) (lf 9076870068535266164902) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 15704342533) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 15906611405) (lf 9150634525732254580904)) (node (node (lf 1450129) (lf 138548666662936) (lf 1450129) (lf 1450129)) (lf 16577257623) (lf 9076798002144061571270) (lf 16040927409)) (node (node (lf 102815008792731) (lf 128657893703776) (lf 102815008792731) (lf 102815008792731)) (lf 16980091053) (lf 139103322218709) (lf 14093889002892771967038)) (node (lf 55528894341157) (lf 8412670172895966150788) (lf 15504023779) (lf 3490121))) (node (node (node (lf 1122439) (lf 14630838362) (lf 1122439) (lf 1122439)) (lf 12819226795) (lf 1712209) (lf 1941613)) (node (node (lf 46732801122323) (lf 128654940913716) (lf 46732801122323) (lf 46732801122323)) (lf 1515689) (lf 123709622493385) (lf 1728691)) (node (node (lf 10805813403) (lf 139654620758136) (lf 10805813403) (lf 10805813403)) (lf 12819325087) (lf 69825364451415) (lf 3219847)) (node (lf 8412526040113757855876) (lf 127008023060679) (lf 1603340847750348836) (lf 3514795))) (node (node (node (lf 9887797121271134814212) (lf 12080021521) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1482931) (lf 14698602707) (lf 15906676909)) (node (node (lf 7822230220957683957892) (lf 117661166649416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1531963) (lf 1794139) (lf 25233924152)) (node (lf 10671579287) (lf 104466222547104) (lf 140202699579599) (lf 3211535)) (node (lf 10920724719606218145828) (lf 128107668906181) (lf 196819494158374) (lf 3482023))) (node (node (node (lf 1433745) (lf 15435874321) (lf 1433745) (lf 1433745)) (lf 103916265447589) (lf 121510330671253) (lf 16040911055)) (node (node (lf 10330428900450345598984) (lf 119861129461846) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723570810925) (lf 68725987057755) (lf 1040443)) (node (lf 8264866511433774596240) (lf 55531042021443) (lf 12987084341976450596896) (lf 3211569)) (node (lf 129204361732267) (lf 129207314768067) (lf 128108608659657) (lf 1187845)))) (node (node (node (node (lf 73733) (lf 16912523388) (lf 73733) (lf 73733)) (lf 15906250925) (lf 7449862223) (lf 131407546245291)) (node (node (lf 10134659219) (lf 117659019165736) (lf 10134659219) (lf 10134659219)) (lf 1107986675349635222) (lf 9076798002144061472918) (lf 15638077617)) (node (node (lf 120409073885339) (lf 128658162139236) (lf 120409073885339) (lf 120409073885339)) (lf 9298010295745849426076) (lf 139103053717709) (lf 140204243271902)) (node (lf 125905424130211) (lf 56629748359235) (lf 15772475619) (lf 3375445))) (node (node (node (lf 1122313) (lf 15435874311) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 14027448525) (lf 13429788191944845393964)) (node (node (lf 46732801187861) (lf 109963645616186) (lf 46732801187861) (lf 46732801187861)) (lf 16711622825) (lf 119311307448473) (lf 16712130775)) (node (lf 10805813397) (lf 17114325167) (lf 140202833862875) (lf 3482023)) (node (lf 10846892702916925472774) (lf 8486430125394151096454) (lf 130307766132933) (lf 3457381))) (node (node (node (lf 1286277) (lf 13422362641) (lf 1286277) (lf 1286277)) (lf 1532083) (lf 14698569875) (lf 139104127590573)) (node (node (lf 10268893331) (lf 128656283091016) (lf 10268893331) (lf 10268893331)) (lf 103916399583387) (lf 121510733439179) (lf 136904835801273)) (node (lf 14966579351) (lf 13356277955) (lf 9371954918370892693662) (lf 3277077)) (node (lf 10920724719606218129416) (lf 8560226109437932765320) (lf 128108608643239) (lf 3424633))) (node (node (node (lf 1695879) (lf 16643981329) (lf 1695879) (lf 1695879)) (lf 846777897163571364) (lf 990909030104334484) (lf 140203773485287)) (node (node (lf 119307280507029) (lf 136353804124246) (lf 119307280507029) (lf 119307280507029)) (lf 12685107381) (lf 53332555767837) (lf 2072701)) (node (lf 15235063971) (lf 97926090784102505085681668) (lf 123710025179297) (lf 3506485)) (node (lf 102816082649251) (lf 6241755205) (lf 15638257833) (lf 11275378728))))) (node (node (node (node (node (lf 1204357) (lf 14362386518) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 14832738507) (lf 15638241481)) (node (node (lf 1187857) (lf 17046839422) (lf 1187857) (lf 1187857)) (lf 12819308723) (lf 188022327394326) (lf 140203773452495)) (node (node (lf 119307280490633) (lf 126458467762266) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665309) (lf 123709890977949) (lf 16980476124)) (node (lf 15235113123) (lf 117111747322053) (lf 123709622460577) (lf 3227973))) (node (node (node (lf 1220741) (lf 10201653272) (lf 1220741) (lf 1220741)) (lf 3288719399) (lf 13893198023) (lf 131407411765419)) (node (node (lf 12013756563) (lf 136350717116456) (lf 12013756563) (lf 12013756563)) (lf 66524279119913) (lf 119311441764505) (lf 130857454665904)) (node (node (lf 837756402579759250) (lf 136354877866086) (lf 837756402579759250) (lf 837756402579759250)) (lf 17114325179) (lf 9298167940976408625308) (lf 70927023841401)) (node (lf 125905692598437) (lf 56630687948871) (lf 8634112179769926238370) (lf 3359063))) (node (node (node (lf 7379382255801213173892) (lf 16912539772) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702697) (lf 15101206733) (lf 139104127639781)) (node (node (lf 117108525670547) (lf 125356808634426) (lf 117108525670547) (lf 117108525670547)) (lf 101716973658265) (lf 136903761928345) (lf 16577781975)) (node (lf 14832607389) (lf 12819243169) (lf 140202833862863) (lf 3178765)) (node (lf 127005338443943) (lf 1477220814650114056) (lf 1044961022799544484) (lf 3457383))) (node (node (node (lf 1679533) (lf 14362484822) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 186922681532436) (lf 69826438291503)) (node (node (lf 14429642899) (lf 123159530176596) (lf 14429642899) (lf 14429642899)) (lf 855787295844221098) (lf 999920078253867210) (lf 136904768684216)) (node (lf 10625473221738958618640) (lf 14161600707) (lf 70925010329681) (lf 3244321)) (node (lf 6789194545579406164104) (lf 129206509478091) (lf 9076870068535266394278) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 15301910628) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 15906513101) (lf 16712016073)) (node (node (lf 663569) (lf 116558433779736) (lf 663569) (lf 663569)) (lf 12819259543) (lf 122610110881943) (lf 16040960209)) (node (node (lf 7969822186296669536392) (lf 139652607492186) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685058221) (lf 139103053766861) (lf 139104060407996)) (node (lf 55528894275619) (lf 7822338331541218279556) (lf 1013431976714698912) (lf 3260743))) (node (node (node (lf 188423) (lf 13422878792) (lf 188423) (lf 188423)) (lf 11879702695) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 29138736029715) (lf 116560312827956) (lf 29138736029715) (lf 29138736029715)) (lf 12416622761) (lf 136903762043081) (lf 2023603)) (node (node (lf 4093878293) (lf 138554169589866) (lf 4093878293) (lf 4093878293)) (lf 17114325167) (lf 69825498701911) (lf 3162371)) (node (lf 8412490009117514285188) (lf 118210990497987) (lf 195720318328868) (lf 3318163))) (node (node (node (lf 630801) (lf 10201735192) (lf 630801) (lf 630801)) (lf 11879686313) (lf 14698586323) (lf 139104127639725)) (node (node (lf 117110136348821) (lf 138550948364346) (lf 117110136348821) (lf 117110136348821)) (lf 16711622825) (lf 9150562459341049888920) (lf 25233981561)) (node (lf 10805829783) (lf 855787295642878112) (lf 122610245099679) (lf 3293453)) (node (lf 15503581351) (lf 128107668906183) (lf 196819964190790) (lf 3342701))) (node (node (node (lf 647185) (lf 15033573472) (lf 647185) (lf 647185)) (lf 11363464596172608667668) (lf 121510599237829) (lf 16040943823)) (node (node (lf 13745439023113) (lf 136353669906516) (lf 13745439023113) (lf 13745439023113)) (lf 855786745484361882) (lf 999919527894007962) (lf 1024059)) (node (lf 123705863938201) (lf 8338874188302428700867) (lf 12987084341976450695248) (lf 3457321)) (node (lf 8560118009301034123400) (lf 120410416439491) (lf 9076870067985174806694) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 15704563818) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 1712273) (lf 139648178307096) (lf 1712273) (lf 1712273)) (lf 855785096216887446) (lf 8191327264458147414166) (lf 15906709713)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 16980091037) (lf 123709890928797) (lf 140204310388927)) (node (lf 88253503491431971867082756) (lf 8412670172896167501956) (lf 15772459235) (lf 3539273))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 53331750412361) (lf 68726792478821)) (node (node (lf 29139004497941) (lf 136351522422836) (lf 29139004497941) (lf 29139004497941)) (lf 1515673) (lf 136904298930389) (lf 135255098540210)) (node (node (lf 10537361557) (lf 139654889193596) (lf 10537361557) (lf 10537361557)) (lf 17114325179) (lf 69825364418591) (lf 3227907)) (node (lf 1368103) (lf 127007486173379) (lf 130307766132963) (lf 3375461))) (node (node (node (lf 1286289) (lf 12080783412) (lf 1286289) (lf 1286289)) (lf 12550840499) (lf 14430134467) (lf 16980484301)) (node (node (lf 7822230220957885309060) (lf 119860189937736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 105016045559979) (lf 122610379350227) (lf 206716776947768)) (node (lf 12819095707) (lf 104465954111648) (lf 140202699579551) (lf 3244303)) (node (lf 10920688686960707141640) (lf 128107668971721) (lf 1612349146650951718) (lf 3252619))) (node (node (node (lf 1695889) (lf 15436226662) (lf 1695889) (lf 1695889)) (lf 103916265447573) (lf 990910679573217476) (lf 16040911023)) (node (node (lf 10330428900450345582600) (lf 123159664394326) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723570810909) (lf 68725718605909) (lf 876635)) (node (lf 11208532131) (lf 55530505183301) (lf 12987084341976316379168) (lf 3375413)) (node (lf 102815948431523) (lf 981897982156300482) (lf 128108608659625) (lf 1089553)))) (node (node (node (node (lf 172037) (lf 17046683653) (lf 172037) (lf 172037)) (lf 12684992677) (lf 14027448523) (lf 130307900334283)) (node (node (lf 10403094675) (lf 119858042454056) (lf 10403094675) (lf 10403094675)) (lf 1107989974287171734) (lf 9076798001593970114710) (lf 130857723298000)) (node (node (lf 102815008776339) (lf 136354743648356) (lf 102815008776339) (lf 102815008776339)) (lf 1564735) (lf 139103053717661) (lf 140204243271870)) (node (lf 99517413499043) (lf 47834058006599) (lf 15504007363) (lf 3391829))) (node (node (node (lf 40134926082057) (lf 15436144742) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715651750) (lf 123709085573321) (lf 15906726117)) (node (node (lf 83418980840616371454885892) (lf 116560715481146) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16711622809) (lf 136903762026649) (lf 2040055)) (node (lf 12684894365) (lf 17114325151) (lf 123710025195679) (lf 3514795)) (node (lf 96218610196643) (lf 8486466157489704943750) (lf 128108474179749) (lf 3506533))) (node (node (node (lf 1417349) (lf 13422960712) (lf 1417349) (lf 1417349)) (lf 1466531) (lf 8043744303020015894674) (lf 9298226494919463764140)) (node (node (lf 10671562903) (lf 138551887888456) (lf 10671562903) (lf 10671562903)) (lf 105015911276715) (lf 121510733373595) (lf 136905708339416)) (node (lf 14966841503) (lf 13624713411) (lf 9371950412022486253726) (lf 3211543)) (node (lf 97318121824421) (lf 8560262138234951729288) (lf 131407277777095) (lf 3449251))) (node (node (node (lf 1433759) (lf 16644186232) (lf 1433759) (lf 1433759)) (lf 846777897163571348) (lf 990910679573102740) (lf 131407411994831)) (node (node (lf 88520954929289) (lf 138552827412566) (lf 88520954929289) (lf 88520954929289)) (lf 12685107373) (lf 68725987057693) (lf 8389500989)) (node (lf 11476983971) (lf 112713432342723) (lf 123710025113761) (lf 3522869)) (node (lf 129204361715875) (lf 7315497029) (lf 136904835915977) (lf 12080685108))))) (node (node (node (node (node (lf 1335429) (lf 14630821978) (lf 1335429) (lf 1335429)) (lf 1053944579064430763) (lf 15906480331) (lf 15638241449)) (node (node (lf 139273) (lf 92369177608216) (lf 139273) (lf 139273)) (lf 12416606375) (lf 1540282755446259734) (lf 140203773452463)) (node (node (lf 119309428007061) (lf 128657491050586) (lf 119309428007061) (lf 119309428007061)) (lf 139100906021045) (lf 121510733455565) (lf 16980476092)) (node (lf 8338730055520019054755) (lf 125907840344261) (lf 1013431976714764496) (lf 3260741))) (node (node (node (lf 1351813) (lf 11275395112) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 14966972619) (lf 129207851638955)) (node (node (lf 14161240211) (lf 138549740404776) (lf 14161240211) (lf 14161240211)) (lf 66524279119897) (lf 123709622509769) (lf 129757943038128)) (node (node (lf 981871590655615122) (lf 138553901154406) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564847) (lf 1826911) (lf 70927023841377)) (node (lf 125906229469349) (lf 98530627489893313900199942) (lf 1876069) (lf 3408215))) (node (node (node (lf 7379454313395251101828) (lf 17046683655) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702697) (lf 15101206729) (lf 130307900350669)) (node (node (lf 117110136283283) (lf 126456320278586) (lf 117110136283283) (lf 117110136283283)) (lf 136901614280873) (lf 9150593986187843240136) (lf 2023655)) (node (lf 2214846487) (lf 12685090993) (lf 140202833862815) (lf 3195149)) (node (lf 15503532199) (lf 1477224663142154248) (lf 1062975421309026468) (lf 3506535))) (node (node (node (lf 918828892453732484) (lf 14630469649) (lf 918828892453732484) (lf 918828892453732484)) (lf 1387141674337476644) (lf 1531274456545656852) (lf 13503584176538449985582)) (node (node (lf 14429708439) (lf 125358553464916) (lf 14429708439) (lf 14429708439)) (lf 855787295844221082) (lf 999920078253867162) (lf 1040509)) (node (lf 10805829785) (lf 15235342531) (lf 53332689952801) (lf 3195173)) (node (lf 8560118009301034123428) (lf 120410282221763) (lf 8781695141208057757862) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 15435874309) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 14832738501) (lf 16712016041)) (node (node (lf 1187977) (lf 119856968712216) (lf 1187977) (lf 1187977)) (lf 12819161239) (lf 122609976631447) (lf 16040960177)) (node (node (lf 7969822190145161576584) (lf 125359358771296) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685058205) (lf 139103053766813) (lf 2089087)) (node (lf 55528357437477) (lf 8412634141899923931268) (lf 1013431976446263456) (lf 3375433))) (node (node (node (lf 319495) (lf 14228185172) (lf 319495) (lf 319495)) (lf 12819243183) (lf 16040845519) (lf 1062978719843958954)) (node (node (lf 46730922074131) (lf 119858847760436) (lf 46730922074131) (lf 46730922074131)) (lf 12416622745) (lf 119311441666201) (lf 1859795)) (node (node (lf 6241361941) (lf 139653681234026) (lf 6241361941) (lf 6241361941)) (lf 17114325151) (lf 69825498701903) (lf 3187075)) (node (lf 8412526037914533249156) (lf 127007083520195) (lf 195719848296484) (lf 3440993))) (node (node (node (lf 368669) (lf 11274616849) (lf 368669) (lf 368669)) (lf 1450157) (lf 14295916739) (lf 16980484325)) (node (node (lf 6641530511650192507012) (lf 139650460008506) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711622809) (lf 9150593986187843141784) (lf 206716776947768)) (node (lf 12819112095) (lf 104466222612656) (lf 140202699612367) (lf 3326221)) (node (lf 8486285992611741450374) (lf 119311039013061) (lf 196819964190758) (lf 3211631))) (node (node (node (lf 9961593105864873607174) (lf 15301640209) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915996995749) (lf 121510599237781) (lf 16040943791)) (node (node (lf 10330428900450345598996) (lf 138552693194836) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1548349) (lf 1810525) (lf 1040491)) (node (lf 15100813469) (lf 1613893) (lf 12986944728738600452128) (lf 3506473)) (node (lf 8560118009301034107016) (lf 129206509461699) (lf 15638257893) (lf 1089543)))) (node (node (node (node (lf 873787397950718084) (lf 16644087928) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218155) (lf 1695823) (lf 131407546245347)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 1107989974287270054) (lf 9076798002144061571222) (lf 15906709681)) (node (node (lf 102814874558611) (lf 138553498501216) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971885) (lf 139103322218701) (lf 140204310257855)) (node (lf 95119098552483) (lf 1630279) (lf 15369789635) (lf 3211601))) (node (node (node (lf 1368199) (lf 15301640199) (lf 1368199) (lf 1368199)) (lf 12819226791) (lf 12396576851988690042896) (lf 68726792429645)) (node (node (lf 46731190542357) (lf 138550545711156) (lf 46731190542357) (lf 46731190542357)) (lf 2039993) (lf 123709622493337) (lf 17114800375)) (node (lf 12684861595) (lf 140200551866543) (lf 123710025195735) (lf 3416479)) (node (lf 56627600613411) (lf 127008023044291) (lf 128108474425541) (lf 3391845))) (node (node (node (lf 1417361) (lf 12482723857) (lf 1417361) (lf 1417361)) (lf 12148170915) (lf 14430134419) (lf 16980484269)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 105016045559963) (lf 122610379350219) (lf 136905775456473)) (node (lf 14966579355) (lf 103366442483872) (lf 8265145767599913156766) (lf 3178773)) (node (lf 10920724715757726105608) (lf 8560262142083443769540) (lf 131407277777123) (lf 3375481))) (node (node (node (lf 1302663) (lf 15704342545) (lf 1302663) (lf 1302663)) (lf 103915996881045) (lf 990910679573217428) (lf 17114718415)) (node (node (lf 88520954929301) (lf 126458199326806) (lf 88520954929301) (lf 88520954929301)) (lf 11658617006051033448476) (lf 53332555767885) (lf 876603)) (node (lf 11476967587) (lf 55531042054213) (lf 123710025212121) (lf 3391797)) (node (lf 129204227498147) (lf 1053955576194228418) (lf 16712016103) (lf 1187973)))) (node (node (node (node (lf 303109) (lf 17046741118) (lf 303109) (lf 303109)) (lf 15906218149) (lf 14027448519) (lf 130307900334251)) (node (node (lf 14161191059) (lf 123156577386536) (lf 14161191059) (lf 14161191059)) (lf 1107989973884518550) (lf 123709622509781) (lf 130857723297968)) (node (node (lf 120407194820755) (lf 138553766936676) (lf 120407194820755) (lf 120407194820755)) (lf 1564859) (lf 8265136760400524181660) (lf 140204243140798)) (node (lf 125905692565667) (lf 56630151028807) (lf 15504007331) (lf 3473749))) (node (node (node (lf 79791760533807327459983364) (lf 15704342535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1450033) (lf 14027448521) (lf 16980484331)) (node (node (lf 99516071190675) (lf 117660227125306) (lf 99516071190675) (lf 99516071190675)) (lf 12416622761) (lf 136904298930377) (lf 17114783975)) (node (lf 14832378013) (lf 12819341489) (lf 123710025162959) (lf 3547567)) (node (lf 11342766243) (lf 1646665) (lf 130307497435301) (lf 3539301))) (node (node (node (lf 1679493) (lf 14227767313) (lf 1679493) (lf 1679493)) (lf 1466515) (lf 1744981) (lf 1957999)) (node (node (lf 118208171548823) (lf 139651399532616) (lf 118208171548823) (lf 118208171548823)) (lf 105015911276699) (lf 122610245066955) (lf 136905708339384)) (node (lf 8191210140627843104918) (lf 14161584323) (lf 1843297) (lf 3277079)) (node (lf 128104447402149) (lf 8560262142083443769480) (lf 131407277777063) (lf 3473785))) (node (node (node (lf 1695903) (lf 16912449553) (lf 1695903) (lf 1695903)) (lf 828761849185206420) (lf 1761367) (lf 131407411994799)) (node (node (lf 119307817394327) (lf 139652339056726) (lf 119307817394327) (lf 119307817394327)) (lf 12685107357) (lf 123709890978005) (lf 68726792364093)) (node (lf 12013854883) (lf 117111478853827) (lf 123709890961617) (lf 3277117)) (node (lf 129205167055019) (lf 7315628109) (lf 136904835915945) (lf 12483338298))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97400b49b7856e1b7a4dac64f0e0d26ce15b86e0934f269c3b649b187120f824d7c5f10db91e4e39e87928837191438343a5874a120420d85cc935b0b0c36f49ab8faa1e2a4cfc2ab133d26a622584a10931269e39d87df0da526963a087d70da5268e33886a493431b4c310c6210eed267e1888356933b094c35e82b10535266e188870693330bc413349978e4a1b3a4cac7ed0f81264e1bb85ae930710144c149918896128c24b498f8b8a170c208865300cd26362e285c308220e324bfc42d12fd262e1008630931319a431849818d721ad24bfc23b010525f635b871a92ef167c00b41138226244c374891712ee1c244be897f12ee044c48986ef12321ba448b86f5120221b441a880906160c24033898109ce13a435583e312f61c8a4c0c113122625f44bf86ef12320b5c390497d8226244c37a89011302046c43689770dd2245c404897d0612019c4c3c6550e0926160fd82ec9303044c48986e9122e1bbc48c880910da1bd4480897712fe20d44b5833712c21c74382830b06121aac033840709d525fe08989130dde24644bf883510da1bd4480867912d525fe4bb811312261bbc48c86e9122e1bd4480886d106a25fc4bd842909d20b5c384497f92ee044c48986e9122e1bd4480886d101225fc4be830b00ce260435584e51307101c38249818226244c377871f123125fe08989130dd2245c184897d92ee044c48986e90e12245a4bdc339066e020a4bcc461072e0dbc1b649778226244c37489170dea2404286886d1012143c03383090cae1c1a4b9c5990d69254e33b871a92871edc310c7e90fb1186e3e987c487d3250c001411387d2245c089861b0c4207e4436880912a60c2c03384050e09254e089861b0c42254c1f4c61b022607fc10081f910da20d440486e70dd6246448083f307e20fac1f480170106019c4b9812304c60ce40a282e692eb0b9c0ae84e692e7186c08981ff040221b441a88090dce1bac48c890107e625ac00b89718246139a30fc32305cd186e0898201106a202430d86af07d2240437589170c3e25b24b7c73b0f75258e1bb846092b3120c231895592c61e9230fc809106a044c100861b07d2187a30dc11303fe07e443688351012186c4aa89190dce1bc448b89010242048c08d8083129e192c03386290a1a10bc27249558c36044c0ff81f910da20d44048959122e1bac48081210246046c4b58955129e019c2728967882618a24acc95912be186c089886d101204e4170864b12cd186e30d84ed12021bac48b863f12b2186c27689010dd6254e38389168c3f2404378866b1231186e4ac811303fe08040fc895312021bac48b861f0c3625b631f86288c37186c383461f8c3e1c1a4b0c2e70d5a1c724a9c86d106a2024275896b12321b9c48b89530a1e019a4acc11303fe0804436883510120b6c4ac891912c2245c375890107d213b44b5c5510a9e020a4b0c9591232044c16a886d101225844b349698d7e166c35a49678cd61c74354862892cb11844b1c7410f35256608982db040207e4436883510121b9c378891712020c2c03389538a1a13ac1f4c45b08b2005a089c86d1012044c1f486af0d620bac4a9895912321b9c378891712020c2c18484eb12bb1434033495992a6044c1f486b105d60bb4357886d106a202419c833712aa020c3168961122e1bac480854f09d9254e08983e90d620bac176886d106a20244ac891906720cdc04183e507e225721f4c11310da20d44048953123225944aa863107d20bac174826104c6258c00b43e9906a21b44a9891912ca2554318862b022620244b083e9122e1bac48083f101060cdc4ad82ec92cb254c48c811310da20d4404833905d20bb4359826104c6005c1f4862f12c2245c37589010aa213b24b0c30b0c950fa6436880907e60fa44aec9010dd6245c185830900cd254e089886d106a202437386f1122e24044a983f312b20bac4adc26104c6005a4acc6e7122e0c2c4ad49538c5e192c185850f05d61acc275411390da20d44048113026e254c0908123129e255c4aa89190dce256c48b864b12b1255e31586310442101c0334953822604dc4368809120225743758952822721b440481130246045c48086eb122e1a063258706822721b441a8809129e044c090811b12ae005c13082e50d0218ac318864b07e2245c04186e712c1044e089812702722404375891712bf18fc385411392021bac48b86f11232202441a894f10da044c325895e92af21b441a88090242046c4a883f30c9618c448b86e712ad258e436883507e60fbc48080830de2258619b89188d0305544368835101208ec0418681085224644ac86e70de2245c480811b0c95257648086eb122e25644368809026e0c24033840512b9257e335862a92bb24043758705122d256e43688090dce1bc448b890106120fac033495990da20d4404862f0c5a16842d180170246047448086f112af24644aac6830d02020a3a9c7530e8f014c399c7330e8d254e32589168e5b1cb400149518b420fcc317494f8b42168c00b494d8006014c39687e30e89193632b80668c971934325806692970fc42a784e49293095417d82e6928f1ac4356893a928b0fb41b6494380de1cc43f2875292831d4c037493f86c20d74314493d88aa115c00b493b838e17a249cc125000a019a49bc025013a04d4092807100cd) (q (ReplayFast.packedGroup 6 0xa9c556826c95e71cec3dd85ac955f2b1c1bb89d884e303ac05581e900aa1fdc55788650d76128c3a9886101aa034413880110026027c57989d90b612bce2d38095012618cc35385f716052abe07585a7012a024c02a87f715e62abc31986a70e0a1b5c2fb846f01aa034413880110026027c581c5a50d692abe0758aae96031a243524aaf83d221e455786d70b5a1ed43a087a50f82183442e8b010bee21d2580c3a10b9a197c33088850e36149c2404aaf88fe169c04a808f00ea208c02c80550fee2abc42e84b901aa034413a80130dbe0e4c35c83bd07b52abe0f488790b5a1ed43dd87410e761f043bc8aaf0dbe1ae435b8875110a2bfe1d08afd8cc21732557c2ef01560a8413a826d10a917fe35c85fe83d307a443e8aaf059a0b0c428819110a92abe0f4887d155e2bae35e86de955f06240f4887d155e21440c888550b4e024c048805900ae0d5c1aa83110cba17dc04a809300ea01cc351832b0d112abe049808f0c1e07ba0f4c1e90e6e1f643e1818910f22afc557885105662baa57dc35306022162575c093011e07940da8ae5110a071c43a86610b9d2abe0498091032221541888aae95d30aac1ab4abf957e22020f4c1e910a22ba40c88aea86eb0dd42d54af986e20e641e24ae983d221440c8885503122ba40f488510322215457bc31115e52bd6129827e95e721e4374888095e31c643514aef86222202576c25305012bae155885495d3094c13d4ae7856209fa05bc8210fe6021405780b712992b8e2fb89a2957b095437b88588ea712b4251885d06ee2182398c09501262af22e8c7e50e6116a63a9806e83d306242d488750126023c2fd81c703d116a643c85d10c6618d42d4888115c61c12572c09301222ad2571c79d15c6142437a886895c713bc2308860956702e423245d18f6e21e42d585d10542024c0488ab306a92b863618ade8ba321e40c4836f0ba2217456e887d0126023c36987d70e821f0415981e5036a173c2e9865f0cc20e8444288650d822b7e195871c95bb024c047860f057607ba2e8c0950126023c30886a503d20f6c0f7865f036a0e5c15085d10f821d043eb86d3057621f24d1c0950126268a56dc6890d452b6633886a28e8b1d140294ad78322264a559c6ef0dee2acc4424ad58ce2173443a4ad3812602441508ad1863e0d32567c2a70da12b361928352959702e42314ac98c020aa44284ac786ee16aa562ca7b0b552b0e3ec86cc8e5f0e5c1b783da8e5b1cbc3964ac18742120255fc09301221b34369872505422ada55ccab90fc12af631986a69577024c5484ab993b6118a55bc885156b0cac1aa4ab3864a2162558c0b904d12abe36982a106ad2a6e1bb85ab13ae1182508c4531421136e35a83691536136c3824aad939a16b2555c35d08060e4a554c44d09cd281655389e30caa2812553c7090e0e147451e4a45888a2912552c1c703d9278e18a89e29547103420485c095430acc14b4a9f8a2e19643824a9d82de14642c54a9b93060fd254cc40f0719234e54c88d70952234a54cc4ad097e23d254bc40f07252a56048809510ca21b4254858e952700d401c849d10612a4602b8059012a19743534a8b950e196432d8a8a951f164c2e24a8d950e195c32a8a8b92ba019c544c3150e112a1e382870706262572542c2a3007a03d2541c45309da139424e80a10a1e04924aec50f12b92a06195871e94ff0b2c0b8810e93870c4413e476d8eda1cec4e1464d827e104c3264a7d84a20d3a53dc9430d9929e60d1824b03dd29de0df829a8f231f4c3c84a75939e1f62539c21d00cd0b2616486e094e3273c2344a6f8e8229b63d2848094d70a8436f4a6986560a62533c7410f82174a532c66b12f9298e4aa848094c31fb43d24a5f932a1ed218bc657062e1c1a52ec3a10b99296e2ca86b494b30afc4fb49f3857e27ca52bc25505f609ea501c2bf140526ce35e89b294ab1ac43154a53824613b2528c31f06a1293e1ad83ba949b048c1764a4b8ca2019a3b8c3110e111cfe39f8770945b0adc5164a4993b2264a523c021003e16ba522c6510d4d290e07a8a418ec21cf639e87e10da528fe18f82e6947b19543264a3b8d860cac4fc4a398742174a50cc31f143128de0e385e4946b096c19a82e694671af450e4a31944a1daa517c7eb0e821f5c36649e78e3a279c38f4a2d8d921b82515c23701051ce639c87ae94531fa43bb4a278c1e1b7a512c7e90f6d288e07a8a218fc2287e3d9876093231aec4c84a1d8c1a1b7250dc7370fb21b4a50cc25b0531285e2a28952942b1af412982b10531284e39d876c942315241f884ec941f0c04506c25b05cd282e32d80668bff17fc504c2cd0dbd281e338871c940b146c3824a0384a20d32500c7d90fcf1fa43f349ff85621b824fec5f70db927ee25686dc93f3094c155829893ef09441aa49bf937e1db24fac1a704f527ce128835693db11344f649f18fb21b424f7c3f309d927b627f84e693d71cfc3be49e98ce21c6a4f3c5550cf2020a4f2c64f0d4d278e189806693c3183c4de49df8fb21fa43bb826a93bb094c156829a93b71cf43d049d988ca275e3dd87d30f3d275613589d38f4227463d9877a939f1fa43ce49cd92de1de24e5c5cd139326543eb49c792861b4a4e2c25103d9270e3ef86d493831e444dfc7d30fbd26f635e89b693770ca414f49b984be) (ReplayFast.packedGroup 6 0x292436d835506ae1c6438184da96430a2458d86cb09962af44388091011e09c45908b23856a0422590c0930122040455a4b1d8022004c2d245d78d6a268c2eb8ade92ab0e841bb848112aa118258ac095011e2afc1b3836107b52afe04a808f00ea208c02c87f7077a0e4c1ed497790461fdc2ce8976851315dc58d8861136621f414484ef162a213458e8abf163f2c5c3694abf80ea01c42ae8503157d2c7604980910fb21cdc3ce846301722154155835506ae0c7c18888590dda220258dc861136621f414484ef00ea01c42ad8b15109a2c5c36987d90e6e1e7458cc463017228ec42a4b17812602441508ab4962b0244047810f02160a840558b1188c6286e50d879c8e731ce43ed4a6394c6118a564c1910b5d274e1cb83d892b30b0c42a473d857a2132144c0d710c2219429384ef0122023c14488550e7a21f424189590f4a02ac05c8741109a1f5c4e981108e7b218427785270512215406b88650e7a213405c89588e7b024404780550fee036c15e80d302210a26144873d014621f239ec0d710ca120c3d287410f361f5c230836f0e7a096400980db109a274c564885d06ee21c413f81a710a22bfe15486d295930254047807510460f841ec83bd15921b4a4e9c2a10da51cf6048808f00e2208c58a80e88513035c39e886481471af44ff409f90c2219429384ef0122023c03a807100b2015426a85230aba147c57f857713a60a2406b80a3013e0abc088873d8156256204fc091011e027c39e811095e329843eb428990c21aac57882a10122023c144884d021602ac04f846305921e7450d887c851321843598af10e0e0a2423180ab01722154140870700ae1fdc156864f03590a265788289012602441a942898f361d043d285270e321abc3558095011e01643fb8481072e0a242f68875074221741ec83df0b760d7c1c94af1812602441ab49d389aa016402a851f0aee148c03880750aba2bfc35986ab10c2149c277809301221c0c5788b11109a028c1aa871d05de01cc41189d310aa0a7c1568671039d274e05c846313a60a8413440a380e2208c05180e8962321844328091011e2c4404f810b0222035c39ec2a1057a21f4241873d0f552c464328091011e2c4458ac2af02212c46048808f01562c42578c09501262bc2588c46304ea1e6c087874101ae2c4204fc0550fee027c0694b138e822c463d2848295ff005400884d500b2015428f854108b9136e03a807300ae1adc38e871b0e0e1c1457f82d50406060c0c284db0c512bfe03a80590c5a18ac26b836b07e92af604a80930cd618fc35145b190f207a452487310b5a1ed43a087c115b61adc2d885a7012a024c04780590fee268c35288750cbe17341cb83a110ba12e426283db10c221341c9835f01720d8442a8abd0d692b6e5248095012601d403986a50d122b5635c89b6949307a443c8a49110a183456d885d0b5a1ed43a087c115fd2ade29d858c949307a4524860d10ba264c55b4a498f6a1d0430685f710ba2bcc43a45b1949218342d88a49097221840f480950126023c39885ad0f6a1eec3a0873b0f821e7c232836f07b60e5c4d186a510ea1cbe32f85cc8b63292425f886d110a14b40f48095011e1cc456a879b0f3e1d0439d87a50f76120439785b095ab12e443084bf10da11fc03a80710ab60254049808f00e6016402a846308ca13bc27c84f106de220443483db0d4a1c2434483af07ee1394274830108b60492524c85d03d2292455bc861096a21b40f48879056e2b54442852d15b616b43da87410f4a1f042408aff07422adc43a4adb812a024c03a80730c661cc42fb8ada95ab12d443682b703d221e404a80930d6e1b7c2fb887507422bcc3a087b50b5a18cc31a86a31102197c3828ad50a121f14434873b0a521ea42404af387421adc3d287c109021734293865f0e352ade35c86de95230aec14d427183d221e40558271109a2a444308ab7098a2bca55bc87903d209c44268a9110c202ac55b886d09822bce42e8a4986ee292255bc87d04e22134083809301222bcc3948ab695e721e40f48271109a2a4405586e91102218436687d90e6e1e743db84630b5a13bc5794a918dd2220408384bd096e11bc43e886d15221f6439b87b70b5a2bce3198704955b197c3514a918d9a1ca4572888484e307a42d38271155a2bcc588887d012602441ab86db15212c4604980910b5a0d5c3db82a114352a96049808f05422a92584ca7b0b592c1e4a185ac95e7169c075827115e62c1c02a87f70e1211bc06a80d10022004c04f825916122c3e36186b496131aa42d289a30ce217e438d857709a12c1e02a87f70d6e1c2423780d501a20044009809f04b21ad457185a495ff17dc57f887495e707a4556827115e62c1c384805900aa2c22583c1e901d609c45568af3015601d4038805900aa1fdc38484ef08de21840688013013e02741fb84ed0ab62c1c43e87530b622c364eb8468960f21b44428729160d2bce57988691617140c3844af3812a024403a807109a62bcc237849f0aba1632579c4d301560254048807500e22184557885d094e15742c684ef08c62bcc3cf4b0988de147a583ca7b155a2c160f485ac95ef0fdc2764aad84e218cc43c86350e0e2202138c879155a18d4440831104e221f417780ab03d2215415389a104d92ab6138887d05de02ac0f48af710aa))) (q (ReplayFast.packedGroup 6 0x29263d387a50fd21fb43ce87d708c62d743694a2d8122023c55a49cb866a0a7a4b2c7290a5a1b345ac87d706de1fb44b98a6c8abf272c1b58b5110e2157c55e85b112c9157e59b89cb0a1221845a8887106d6140c436855f10ea13bc4428b150a5a18344aa885c92cb2cdc4e5850910c22d44438836b0abe21d427786b70dba183442e837712ca2bca4e5c09f11021b9c4428b2b12f925ce04a808f072e0e8459647b984a609f23cfc63d08cd1d4e33485e28abf157c2fb8095012619a4352455f8bee157c35c86dc8bc3096c35a455f86d6157c56a45d98fba1ee22afc5f1149221c21b5cb370abe142443088650bc221f451684b1109a1aec229836b0d6a208c04f85d900e2094c42a80b90fee2da4277879f10e207a43a9479f8abe17845a8887c8ea71d4c58685ae86d7219404f85e110fa1aec59b84530bb2127451684b1109a157c284886100e201543fb807500b213bc35889cb15ee25cc068859706d621c43cf8a829397027c59b886508a6178443e86bb0bb212743fb882301ca253a4b9c4530d76127435884b1109a218403880550fee01d402c8af707ee0344541897310e21e7e3a981e90b5e1eec3e9879f08d202e442a82b1060e09f22ecc8650bc221f451684ad0abe1aec411807513960d9c2ec49cb8bc221f459b88650d76114c04f86b5139621942af85e110fa1aec51684ad104601d41b185d98bb20eea54ac62309d928b643285e1145a21f24dccae51109157e2f0887d013e26e42af8a94937321942f0887d00aa01642928977894628b22f0c8650bc22ce4593495b8dce22022f0c8650d9217822eccb3708a6027c03980570fee208c03a8059076e176435a895b16de13b41fb863f0cd218ac0c182028bc32cdc4328453013e25dc24e849716420edc4dc86b50bb317642f0873c96432ce459b8453013e208c03a8b15079a0eec1b383630d6a272e5b684ec92ef219459c80e501c22134590839712ee21d459b850310da22143948b610512272c3684977966e114c4bb83b713721ad2590c86516722c8459b8453013e039403887f71046253c5b486b496eb253c35a4b39813e2ce24b9c7f71046005c4dc897295ef004c0508af696e7189c1754b718c4e0bb25b7c07100aa2daa4dcc7f7104626e25b6c07100aa096c5b5c25f02492da63648453093a039412d825d15060fcc00b4b6784a61ad25b2c2cb06992d8e30d87a8934b0254047882300ea0f7c1f0837f07791f062e689a50f812d8604a80930cbe1984351863f10f12c5604a809300e601d439e8b150d4d27f635c89fc96bf042c4264b5d81560a8408849b1812a023c4d84b5b822221325acc6cd16af29d42304b558d82124a5a9c07500b200540bb83f50c5d2d463278b4f812a024c30186a693a3193c4cd47a18f4227441344b4d8d821c6a5a5c64f012a024c3514a1b943611825a4cae510f92d1e008801508b91d563aa806e968b0a240498091133e2154188832b06a52d0e1d08484940328043664b418bde1702144c2a705112cfe06b810893d31afc4f44b37966e21a24dbc6b90bee26da59ec3a1167712043d487d30f8a173259cc6c115012cde59b86f111090a261448854966f027c59a4aa585522a944284b358d862a02599c6c30e3d1ec63d987b0965b0f6442e455994021c02171c6b307e6254417184ec813f027c596855896630cd438e4b2f90f219ac3514b2d91021b0c195871d165719ac233c6e910f1027e233809f00ea01c428485130aad2ca612a82e688cf119c2acc559164f220458ec6e71109156604f807500e2142428985588e731ce4366472f872e1cba57dc0f101ae12623f5cb1d0d691d060c885ac88cf152c434805500b215042908abd02031bd443c409f80b2015404f81010a82152c28f41018202027c4308527110a119c4368b210c7e2c9c3a0872910fa1aec306860f0c061c1c42e885110e20bbc18888550e6e0a8415186e1096221323a0cb270c7e025404986a30cbe2bec3f587410f6a1f5c366887d0c1a183c301870710ba2144438831106ee2b2442a4afb81260244389831d0de62bea164c4b105912c9e31f8b25812a024c3534b2190f22c6e37788848e7b025404986a48e7718cc2d54523817209aa233c09f10c213bc2bb852310fa1aec37086dd13fe215430184670c1e2142233c8710322183442e837713261eec39d879f08ce02e439e47378322099c4e689928a47027c43085770e6e148c42a4b158c7e1a22291c4ef0a462c544cf884c962b02440478b1181c22ad615a810e933f02e458845238122023c15082a70a4525e62cd86288e6f0a240804523909a03840874289812602444cf4101813e016402a85250a6e148a04fc07500e2027c144855a813f016402a809f0a4a14ec291409f8d8601c403a82890aae135c43088651636027c2938101156a097443e86b10a4e13bc41187f704be005c58f87d70fb21d0439b87a50f3a25e42404ab590c20adc12e86df0d62219427788230fee180c4388a49156a19ec43a895510ba0f341e9836d04be005a55ac6b100e6015c38e863105ba080a2ebc64f0b85136e02b87f702f206aa080c09f0d6a01c403a82890aae136458d80930122208c3fb85d709b6165c2cc801715ca132c55a8107020202a2572c2b715c9136e43a886110ca0a2458d852709de024c048887112aa217458a8b2110fa) (q (ReplayFast.packedGroup 6 0x79e01d829301ae0acc35e88ed0d8623c459686c911c21b1c474882f10c2200c1288355069e053409e82fb05fa019c0f388d1156a149c296853311ca238c22281710a0213342c341e78c2207b40f380410362004407447ed93921b323d2c43307b100ee159803b144e23b208bc60b0dbd00ee159825b052e070c50c882f10c200ec47080e70106045c59688f10aa61c7a08bc03b11c21b343ef87d30f8a0acc12d8297036a071c4748a1901ce20bc43081c30106045c47885cf105e0acc12d82971432039440181bf127a071c474866116ea23aa08bc553022d00ee159825b052e070c50c882f10c200ec478871d0e3e10bc0ad80828703056c38f41178e46197c2e7403b85662cb412d8297038e23a40da86cd0fbe1f4c3e2803b1472234201dc80310c220bc12d82b314320a5c0e181bf165a2c8432f81c711d219844758251022e22b423f86cb01ae18441c0888d0ec2239426582a700751d8622386a480771f843d987610fae1fb43d287db0fba1ebc2968487072e0d540b080f30ae600ec21983de8703184412d82b314320a5c0e181bf04a2045c06d804113ce005c4a781ef01060eac58a843f07b607e41c081b0822f0bec4a4834d05ca02840a9813303f2253c041811700ce19043144b2d8e4a23bc1288301069d2c86159825b052e071c59088e8964f2c4c3eb49f58566096c17d89f49643096c14b81b50d9a1f7c3e987c50b9d045e1f283ef00ce005c17f811705cd2c5617682e5026e255a586c2fb0699292e3298a4a8fd7029c3f54af7838e0a5a579c1cb053d2b5622685090e122aa414ec4e5044204dc4c18066852b0a743568294946f1b1c51b4ab587421b345788486883f0ee420f842d0d412a4e3688a5f8c42099a28ec51d0a36019a527c5170a32019a524c6cf1392174a515c27f04f6050406849e78652037414c498d931a1e2e01485c48ecb1d943c58035006e2674414478b8d76293c57289e706762b9435d8a4f0f151d9635d8a4f15ca11fc3b2854b08a61c7c38d8a930cf21e2e19e80828ecb1e2c3b2488b806e28aa3c5c63f0cd6222c38347658d76293c57287650f160cde33c83370e391e2e524878a949f154c4a9476591b21d94383863f15ca1aec5418a5f0e3e254c1978a4e950719e419d871c94bf15542a98a4f8106292641986f510812496012802908f1236635d84ad14391d9618987650e0613bc46c888b0cf219dc1328ae5124a1554041800d0fe220b441381ab13c62814207882f127220e4504c19112f70ddc4eb49398c061722492c6bb15011d9635d8ae5111611fc38282210c9e195434586dd09621d942a584530e3e139c0aa81371271236635d88d38c1e28223bec45309cd1d9636587650cd61df448186f51235222e57286bb0e3a2d342a985551115228622584a308ed222e1968313062a0cfc04187f1147a019c38287e988161a8a3ddc3010e111e2e041897b0aaa1c7a3bec7050d161b7c15086dd0c660bbc3be83770e6e16ac3dd87d30ef209a405c82bb110d1df6382865505de19e433b866b1002234c416888b147a02e409b82690fd21df446a878309e21e8c23147658ce219dc33c87650f162284382879d124a1a2c46c86dd09461b7c150863305de28b415d889a945b06445168740924b236442188fb0106112c23b892508f525ae4218082924b01dc2508555149e1c7c0ac849c91b31adc36088fa914319e433b88e1105e1b0404188918aaa0cf438f47658cd61e2c3b288eb10061c1451e830b0dee22f23f4c96b06d3139c274836907ed1d9633586770eca1c143ce8655089a11ec0148965147a1ede09b84ea8ecb197c338866b0e0a1e7434582210c6619e43db847b08fa1abc35586b3089e11443b28925107a204436f84bd0972005c51e82a11122236418582070576204413281b31142061c0c8803d036a16b451881d68ecb2a0c25c84b50fd220044048765100d1fa625a84b9147a0c2c3f489070dee23023f4ca5f07422cec29486f512251ede32f86710cd61c143ce868b0c660bbc1b78a490f6e1fa423b86ab0dba2a0e49586f512111d463f187508fd31fa452f84b90dea24aa52fc6f511b529261b789250d6e1b7c15082bb114206442d58a2d939a099a3dbc3a10f6d25961ae83f68fd3242425c88d48f6f173452f85aa8f3b00940a08a3c8f1719ac406891b0e0a28f418586f711891d961d0852916751066012802908f5059643a81650753256c0a3c8710f6e027c2af887d166e140c436887507520dac284886108fe025404784ef16b2051c1b78377099621742fc83e087531ca44f48884828f21d41b58b370a1221842af850310da21f427786cd16b21f643ed87d706ee0dcc3f487dd0fda1e743d787a508c6051c296816592ca22120a3c0eb1042021424084830ada15c420c814702560ea43c587d50eca05924b2c09f13d11ede59b855f0a0621f443689650f4a1fb43eb86cd0e521edc4424965966e14242af836b08fe140c277809f10fa21b44b284cb10c2024404787b7110a1ca429686cd09061f6406b87e90f3a118c0558b228f6f21c443e8777962e1b4c3ec87e90f6e1ddc55e81e90b5a18cc38382ef0622099c42a49d788c2275c2d7496590c2024c048808f00e201543fb805912ca22145a2884d149228b44b983931556004c22c84ed024a0c941808352945b28b4536c0d70909) (ReplayFast.packedGroup 6 0x2ffe177870897fb17f44de4bfb8ff220045fcc4c513652fde5e4880c97eb180c4064bef8e0e1c145f7831309de1dec4ae89db000a001c00488050d760adc37084b1095a1fe43f280b917e70ddc2344bf18a1e2a225f7c7070e0a0bbc189855f04d2257405c8bed900a2ed43fc4beb8c9e20325f4c5a303ee18aa5f3c00f001600da5f0c5930c7a2f825f2c63d0b8d2f8e2c98be18bde170a56ac19115250a763848705053a139a3dbc5090e121c14110844d08322b543db86450cb2019c09b814109d611ec5efc42712c91ede28487090e0a0884226841915aa1edc0a08067130613ac04e8b868f6f08842268509083211dc23d84b908220e3c033835d0f6d2ae655c86d0976b1aec5da44f789f613dc3a349cd939a09aa4eac0b913aa2b2a5dac4b117692f7631987068f9b18ec02987cc907721cc41d85a897b7093c3514bd9889612945ebc0e1092d0fa60dc81b707d12f5621986a297a7196c3834bd194de1f5a5e7c1450a3d0af636f82bd09912f3630185c297970b3c3724bc98c0626f25e3c2b70dc92f162f785e297871ac414c4733854a1b4206cc73301b12f0635e8bb4977f1af45dec4bd17692eee2fb86de977302340448572976f18fc382486990d2003c005800d0f0d2ed616786e097671adc38f4bb1857a1b7a5d7c6f30df2243218ac7050e120c543254bad84ba073a5d5c4f706f211825d4c6f30de223025d3cba71752240429988f4975314ac29688f2974f246447f8529121907ce0f9862c974b108421583de9747080458a4ba1819a2e7e187827c973b05440b94b9b9496019c1c585c6973308d411c8186972f08043a8862a972b1d443144b938102109c318882f04052e4637686e911912e3e01c803509312e3621583bc97171bac3748906971324bc31a8920970f055c092427184e221c25c2c6350b551e2e013878a9707009c012827e9703168c12b86b496ff01ec03b855a96fb1bb437388ce96f3113c2d086b496ef056c0744b5384fa0a0c12b81ac808b023c0224af788f2050c23a4839813e141c41c4a0f81ca0a62424c6eb108b1bb446048358022096441a484380c60492420c5c7105b05dc416483d8322266241cc4d70a1620bc0334835818e20ce13f827d043a06b2418c3f306d920be31482170c6120b610981aa9057063c2d648298abe1c1200bc805002d209e401882c9037206c4154825901220a2411c817104d201e40f88248fe3205441147e590021f923f1c7fd0fc51f563fc87d48fa320443e847b3901a1eca3d5c7fb0f551e363ff878c8f0f201c3c343a78d8e0e9a3c0c31f141d020e3fb8082808f1fdc3c04033804600ca022c023008d010e01180428057008c022401b810e00ac00d40838fe2020a007c00f0105003600680828017002c04140179062005a416c82f002d20ae4228016905320d400b48279086005a412c849002d208e42080168fcb20b400b47e39052005a3eac825002d1f4641e80168f6720e400b47ab904e005a3c6c82b002d1e1e41980168f03208c00b407980f2005a03bc077002d00e601c8016806f00dc00b40338066005a03dc07b002d00d601a801680a71e0402947358fa21cd23c1c7d10f191da63e8878680071f5400147678fca1d9a3acc7e50eb11d8e3f187688e9f1e0c3b1474b8f661eaa029c74f00a51d263a480528e6b1d2c02940038e6a000a4c5c5a313152bce35d8b788c9b0244326441f8072107a3f5c0a50fd5267e153899e93cf05ec5a949898d7e281a1d3c25d15e50dee3638b7684831b1c57b4195856a279a06cc08b048102f62cd8988803b007405e401f803e0652016c02d01b106ee01781ba807f00c41d3402180420dea00dc01b007d10de0468436953300a454c4a9780522a5a1dec03907790ee601c83b8877700e41dd439180520e42023c033008d112604a8448819f009406740d1804a0342069c02501a5010e0198042808b00cc0224173812205ca4bfc03912fd03a601a80e8871b00a41c640d5804a03520d9c0270365073e01b81ce872700a41c9438f80520e3a1cac029072906c601381b0835b009c0d641af804e06ba0d5c027035503f604880fc8fdb00943f6496588062592555c02915552dee30586e296f312a43704b7784b62bda01dc31f00752dd6020810e96df0fc42724b6d87e218ba5b4c58d0b0e05c42664b618c7e1c1a211c69f08461a9a5aec3f10b3619f43144b4580820f7a59cc3f108612cb60208110964304cc1a84a558d6e1c72522c15705cd289e222858c8c9b1c1c32687088ea31904321806680df1d44037494f842e08123d6c0b505ea09a23a6c0530f5a1d3249ec5330901238627988e28b0b1614353440d8d3e103435248d182a20d523b9c16f06a517462e880028e67014c3998772915b2954172478580a60dec3a487d50f09223618087068fdb027409a80d28fbb0104084417f82fe05f417247db84260b923e9c20105c91256355849483cf152c39140fd829604cc0b9403b856603f414a81b500761af447686c311e22cb436488e10d8e23a40f388d107421f163f685d283cf00ec36388e9056603f414a81b50d7a23b436188f1165a1b2447086cd0fbe1f6c3e987dd0f8a1ebc2e7865f04a218443b088e50a5a0d540b0857308661a9207ec03b05260acc430880303ce09443038355069e07b40a6813d05fa03f40338a4502e5)))) (q (q (ReplayFast.packedGroup 6 0x45c64088030d5a1822290c1171902200c35685210c1302e43fc84b1059e1b8a290c6b10f162034011802704d606443fd82cd050f09440f741178d5a00240038005100a148414387a11006094c3f1897d0faa02e408b880d0c121b7436f84bf10020ddc23287a313d60b3464f826a8c1302e40048007000a17dc306860f0fa220043d581910eea09aa08bc007000a002412987e30a421e84401897d0faa201408b881b0d6200a401385c50c1217c430588010fa21eac3ba8ab105e22abe12d878c8eeb0e8401e80b90ef21dd43bd879114c2276c50f83c71582118c54284330a4e13bc0b0858c92fb0b3c29084c312f71ab437047a18d6612d44924287850e15de12987fc850f0a8429086ad050e1fe426186e0850f0a8c4f087fa822f148435686b30012001c002828708321c1438488030c660bbc15b86df0dc2130c25f87d51002094c3f180b90aee0a8c3fd8117155e20322bbc7a106ee2fd2143c5210d5a00240038005050e1f9425f8a1c850f14842898803100a001400480070a061e1c4bd8c91101a13bc356837708c21e6c530897d0dba15dc1438533103e0a1438f497d900a1484289880319222034277897d0a4e32524bec97b0db613bc40285210a26200c0028009000e140c3c38c91101a1ab44be89fd102125f61bb84610f3626541d089550b9a14cc32f871b103d25ee40285210a26200c0028009000e140c3c384ef0d5a1ac402f80270dc212fc2bb880112f6203461a86450dea20524bdc6ad0dbe32542998a81103d148664e88051012001400380090a42206c4bd84ef12fa200c64b86ad0d621b7c64d860d101a3254400497d92fa207c00280070012148440d8ca112f53276402897d103e001400380090a42206c4bd8c9d194314243788786850f2b042408811072e0a1a64ec803054213bc3588009000e001416787d5193a1b6c3c5880d05861f8c4ea82bb193f06443d54c9d9012200c64b86ad0d62002400380050dba326c4068bf7192b255464a4c9b8012017c01385a717d630d25fbc60d0fc92cf64aa880c92fb1ab4195871d0ce225f2143c6ad0d620a1c36d85e892fb001400380090d5a0cac38e865f100a25ec4be8809192e1acc02d805f0fa22fdc2a8851f124a12e459e880097ef25f4356832b0e3a10bc33c808292fb25f43ff8009000e00145fb86f90f0d25f6356871f12fa08ec19c8c998cee020a64bc009000e0014293852d0a52207c5fb8786990b10a4276452192f6016c02f86fb0a423214649c6e7103d32163568bf70a9e1544541808297ef1ab4359800900be25f4532871f0cf219dc1fb808302aa13b24bdc8090d66002400380050832200c642881b17ee001c002800904a61f8c27c8c930c1e1eac0c8860d12f6200264ac5f71021324e15b86ad0dbd32463588029004e180c2e247378012001c002860f0c1a1eac39b8800991f0de41b9894c990b321440f8c8d84b6322e37987fe9913109c2754c87804a008c0b380dd021132163568705065626f4641c68b0e39320635984a3124931fe065827c98fb12145b185d294e71c1c38285c3028a29ca63dc3090616147403384110e091ede3db85090e121c14184830b0822019a63cc11b09d51e8605c87a108c931de1ad83bc98eb0b9c10a82ec9187069c2e14649866a0b92323c1a70c92191c13d827f0282019a089c113118531ce436800d001620923a9c59b0ea531c61588296980b0bc427a8c0498df0b0452b4c6d815a09a2635c00d001e00d2634c1710221319e33485e488fb0094014847c98cb12d44d94c6386de11d2543c08d010e2a1a5a5c07500e61a245a54c618c9e1c1262fc3530b061a9a62ec24f06a5316e04d80ce8c4302e4567862104d1316651080ee800702cc0014c5782e2162a62ac3cb06b60e3a629c44d09fe11da4d7c2ef04cd1a0635c89ae862b0c5428c86808a87150c29f8be6953b1b2424f844b153a311c24b80e5019d3146048809506d61632505c6591415313e600819110dd31360b882b506a131262ca8645004e00a42e34c4598923112625c0250052200c289847c9893024404a809f0b21311e289844b08ed2c460b884ab16211a0618a86810626293a622c091012a163a3ccc0530f31310e22984af17ad31060db85ce987f0d7461ec403071d30ee611847a8943112c2508474987311342848476986f100c2754c358b86171c304838c95630a8c5584c33889611345d34c25984a1392618c63d0b8130be2e3882d0c5d30b622d825f0d69175e2f785930bad30ae12e8c298b461ad2613c03d078930960ab84ea984704d404e80ce97b32f644314c218c8a1c2a60fc397078e216a60ec45317ad306e31c882a983310042244c1790aa002c007800d0fc5305630689bc91c313e4470443581c21b2414c439d886a0e741e34c13801a1eaa608c00d1045303e04c848297b31b245ec4c0d81c20432543c3c910b50b4e54382d316f92ffe05984628cb718dc4a645d189de2ffa27bc7090e0e196c4ae40b180de250427b8ab908c20de41b9874501621742605c52d0905302635e8bb0950f2a1c603c6f3126915a63bd8a1f13b61de43c880b9007a0ddc4b18a850ad20f225f8c17d04052a1e5d786f30dee24bc442881f17e2192c5434c058f42118a601c885103e2a32600c0870116076a114c87d102e2a32113c2270452074a5ebc6c917ad) (q (ReplayFast.packedGroup 6 0x327440489cf003220345fc84f912c62002668c7fd102e183c150828695d70a845754ccf89063336293871e9997017c5c147fd8d9a1f5c53082a100be00940048007000a009c3fe82790fc60a943fd8a7d19930cac663c31f0dfd1ff63fe87f90542002400380050166206c661c3010ffe017c379881f0d862cd419582990a4e1482059ccc300ba016c37d831b063e1b9c40f86c30165330e0048007000a303466147fd8542017c0128009000e001401382a70ffa303413c8cc390360bec65ec6ed0ffd32a613f87fc99071fec2fd8286967f008c5888c6909822cfa624c4c118d12fde2728be5885e18a2547c2b5073f038450c40198052009c5478009000e00145e4882300322f9440d8cbd0e4a207c19586c30052009c1cf85c7190617125f2cc49102a193c38383010dee1ffa573c237039d006600c8bc9102d1fd611c81ce8fdf017c012802715cd00660148027003232a21cfc6a900be001c38e871f096219e40ad839b839e0a7a00cc009000e001465e87ab17ee00a401386cf0fbe1f8430d8a1f19862f9435486af0b2a17342e78815198e1724302880107420e6c1cf8017003202b619586ef103d00660da8007000a002466087e300be1fd43f78029004a006414b829f056a035c3ea803d01e203cc05680b907d2209c0b18479093e2022663c009000e00143278cc497cb002400380050052009c2e38be50c9e2054662c6e91035330e32f8cc317ca20543308ae1103d330e32f86a90b2a20543308adf103d330602f8025004e32fe155827e97ef017c15082a517ed2cfe40080250046201426684c7074205c459f8484997b0acc3038286997702e43ea4cb98ad21c825f2c029004e2f9265bc307050102ce38e871f0cd612c405988148ad315142b44cb589ea118a343c1ff05d91a16342868699672bc45604cb18fae29843ef879107422b041e185270866161a657c0ef02c2162a234c0b908d1328e3068ca2993b130c64e4cad8c1a1b92655c60f050d32a64088a8f8bde2a3a5eec005000e00245ee881a994f0b2c6344ca595e21212651c0290046111c25383e08eff00a401285090e6b113423d413181721fd400c899f08ca04c41fd82f985f21cd43bf4ca18e12327e2778513133e200a625c0050012001c41384b7189532562518beb8896249259ec52d005200240038005004e1c2438384ef17d61b7c35486b90b8a2cf43e84beb8a5a32545f54c9d859e31a6012802318d1326e14387fa993309241a9497b8d8225ea17bc7350efe0bda64bc55109c932462a8871e991b151c38f4c0581723012640c72b0da130d618082e4981b017c012802706220a025fbcb830ff92abe17d82e48a43035c0708520940f13bc23146878d0e020a468c1c3064e0a52142c1ff0c5502ce0048007000a02ca02fc05f0012001c00286ad11a2207c14286790cee19ac0418815065e02cc38f42858d5a0a1438e48d18012001c00286ef0dce1bcc3f8881b0eeb1e3432dc63f1119017e0048007000a017c40d86ed155d017e0038009000a017c413865b103e00a401286b3194211ea37fc2d30ffd196e19580050012001c356871d0e3e19e433b866b01062054059c5510dea1e1a02fc6ad191a207c02f832b0e3a1c7c33c86770d1e2344041405f991a207c22f805f0165045e1958a0680bf1ab402d805f0e0a1dd41958b350e3a1bfc33c851f0aa2020a059cbf70d6200a401385c7101a323440f8007000a002412987e3022e208c02e805b103602cc15287fb04a2096c195831b069d02ce0048007000a045c41187f50fde008c00c80270da61f643ef8a251452186c1338269032206340c980b301761fec12882870c2217ec0f288010fa206d41bb85d30b560e6c32d4bf7991a207c00380050012094c3f186ad05de1c1c40d82f10f1a0c9419b871d0e3e0d4433b815101052fd60c88bef9342099a583c2a514d706444e385ac942f05c41aa49fb8dde20524e6c6e710351fde33985e4850f008c01382868f17064458386ce8ef305740ab82e88eeb016c02f8953142e153c28f46ff8d5a1c7438f85778cf219dc2b4c547010514862418804896319e464c4117822e15da234c1910ad209aa08bc005000e0024290881b022e320440186ad0d621bfc3c586dd0dbe203425684b1054220043ea8377017211a43ba82cd0ff51bfe5fa811708fe2fb43bc86fe8f43149c39bcb35103d1bfe3068801022e3204401847f17da02e41bb8005000e0024290881b0d5a1fdc02d805f08d2264c0c887fb059a1b8425485ab0c661c145f7851e8c13002400380050c1e174656487aa88d31ef43df89db13d609a42e884688a43002400380050a422fdc08b8c81100629ac406837713f61e84290847f0d5a002400380050dc21cdc5f682cd01721eac30481910dfe27342d94737822e32044018a6b101a1e8439b852094d7180c29049fb8f42148408b8c81100600240038005095a12c425488010faa202405c84f90c122fd24bdc71d0aaa154c19680828c130ddc23487a313d609ac0c886088f431e84150897a92fb00940118c0c8f43148408b8009000e001425887d50ef30a8c304c60f0ff514863568a6b022e1ab44fd86b10f16203408b8c8110061ab440083770a421de43bd896f13b618243d087fb05761b8c254846909f220223d0c6b10f16203408b8c8110061dd656b88008c13) (ReplayFast.packedGroup 6 0x4c440f837b0f0e2a4c37582ef17b90dee19586c319220cac361800500be03a43fa829e83c30cac3618ccc826300644068009000e001405682b710461b343ec89cf05561f8c1c082b30f561e2c0c882b50faa02ce1c08009000e001437386f30de22a4c40d8787041e04c405940b585ea02d413640ad8012001400380ad0d8e1f4435e88230d9a1f645148a2500be2e0c3f186c9100a0e040f0881b0a420dec3fd45218032203421ec1910e8218cc4d7870686f7008c013827904a220040f283a115d5078605686c3192502b602f81e1103e0cac14c8297015a0a1e38e871f02b61a12056c0ad04f3184414341e18dce002400380051036124437f8009000e00140f086df10460e04248881f0da21f5c530837b0fc2287c3ec831f14321e041808153087a03f41a841e1815a0784306881683c3124440f83810daa1f5c530837b03c2202413c8cc700b605cc24886ff06020d4213cc491103e017c194829901ae039c13c449180be0cac59a852102b60a620f0c3810daa1f5c530837b0fc2287c3ec8019101a001c0028009181a1f8c02f843d065205a414b835106aa0bbc0f08ad50f5510f600289cf015a10f425380e91432322a21ec009000a001c3ea8c0d0fc602b41c0805f004a124421e829901ae03a462388030172281c657443d800e00140048c0d0fc60c9c041843d193e161a248ccd100be00a4011800505320a5c07484910a7e0f64041857d045a0d521bdc0ad190e1484624837a8a43017c1958b35052e1c7411c8cd486f7202402f881f198e0a6406b80e104f3302c40240b38efe209a056c381004a008c0048007000a200405688230daa1f5c530873710061ffc40282791012131c05987f9021a035c2908c0b0f4109e639b88030012001c00280ad10460e0436a87ff100a1f5c5308025004609e459f81711022042406b85210a4e0dec40d8b35103e1ff43c38cc316150dee0038005001220044118ccb06f632f418f8c4c86f71bec00c880d07021b543ec8377000e001400487e3144a017402d831b063e0dec2e842798e6e200c00c880d10020ddc0048007000a02b441183810daa1f644e7846500be009401387d5017232a2059c019101a0ddc1c086d50fb2273c0048007000a02cc40d8c0d15661f8a059c9cf0032203402f80250012001c002802709f202cc5f9827901721f8a3ffc8010e6e200c0048007000a02b4411805f19920a6407087d500be00940138ca9003220341bb83810daa1f644e78ab28e6f1cdc6648beb00120014003805f00b60a64073848d0e3e324c40d877f024e1e0437f473780be1cdc06b897c8e6f1cdc5648809190e00240038005015a208c40283810daa1f5c530805f0ffe207c195829708fa29243c34ac9896e31a2524c32b0012001c002882310021c7c293854f156a020c0e688108fff001400380090ffa1e1c3bf89cc8e6f00240038005083e29240748b77051e054c39b878110361c7c64947378ffe1bcc39b4a4980be25f2056c0ad10020e0402f8009000e00141e0823f104e32545df8cab083e20544beca1912fa0a6240ac007000a03a403e85f7039d107e02f8005052e0a6c19480e8847f202400c880d000e00140048ccb0fc60ddc65587ab032208fc3de87bf13b627ac23084ef09f2206c4d78708878300644068007000a002466587e3100232743ea8c6510060ddc05c89d9001200140038ccb0fc63194401823f803220341bb8608815b02b436f8816815b326c02f8025004e32a41c08019101a1b543ef8a130fb228940c88ac90b5a006440681911002017c319841f102a02b44088cc905320a5c0da81cd03a608fc2118355029a020a056c05f078206d40568296883f00140048007003220344008377104e017c20f87d119920a5c0da83c194920f040eb497d86561bfa20fc801001219a42cd87530bca06d40e981d7047e00f420f87f9094a25f2564c01915922032575c1b514911ff629984828f4b017c19a871d052e1c7c11c856888fb14a424143818012001c0028381104e1ff441182a119961f8c15387f9054a1fec011802715e61f4436687df0c3609440f281b50ba611f425d84a510020e84402447d8012001c0028381104e1ff44118af30fa21b343ef861b0542332c3f182a50ff6008c01382a70ff209440f281b50ba60e5c3f087b115d620240148025022225f423e8161100a13bc1d085750f4a1f92579c2a10012001c0028381104e1ff44118ccb0fc60a946414aeb896e329a3fec2a10012001c0028ccb0fc62efc57543818542002400380050ffa205c66587e307022bae3ea82a319561fea1c0caeb103e0e043d387fd102e334415086bd00be0a6406b80e1100a302c64e880895d70e043d382a10ffa205c35e805f06560a6406b8aeb01c2333c4024aeb8d7a0a8402f832b052e0a6400380050012332c3f1805b0faa0a8c3fd8aeb03c20d540a680e915e605ca1c0c007000a002415087fd102e332c3f186bd00be2cf440f832b053233643ea82a30ff60e0466b4cd98d7a0a8402f832b052e321c66b87f58e3a1a1600386850fe9335e35e82a100be0cac14b81c30e3e1c7466ac42f0105334e27c8460967b2cf4668c31f19152fee38782d2967b1c3c003800500120a843fe881719961f8c35e805f053233443d582a30ff232740708809100a0b4c3c68cd310360c0459e8bfa99a7))) (q (q (ReplayFast.packedGroup 6 0x1eda3fec00518f5150e00285428ff7001463547f9800a282a323c0050c8d1fbe0028a72853b001414e44f7800a13da3d2c00517cd1e1e0028b9a8eff00145cb4751800a2e8a03cc00500f11c460028b7e8dcb00145ca4685800a20e203bc00500ed00d6002803480f7001403d4037800a00da326c005171d00e600280388c970014326451d800a1472304c005149515de0028a4e8ad3001458a4565800a1d4229fc0051455148e0028aa68963001451e4491800a281222ec0051515107e00289e28833001454643c1800a25721cdc005131d019e0028066862b00144ab4287800a192a13cc09501222ada11fc14502720ba2113c411071d02ce25d810a815b04dc092408382760d4a02fc005008e2a343c383110e0e18fc37a87f080b704fc0b94029800a0c5200cc0230032009401440198b5a20ac00c402987d225040e982090e8d00960dc82270b9d008e0c7801983162532004c32b000f0acc14a4005804a00141598278800b001c002800900b6017c40f80ad0052208c60687e3004a1ca440480230fa2020c3d582a50da61f7c3eb861b14c2006405983970b9a1c442404019800e0014004805b00be207c0568029104630343f18019101a0a9436987d9032228a43948809004a12cc26088030a461f52014cc150049008e012802317fa205a011c05f103e00942fc80230cd227ea011c007000a002402d805f103e02b460687e30e52202401280230052111c1f084c10faa0a9c00c880d0ec21a74128863314d61eaa02fc6c3022e017c3618b3506560f0202fc6c3010611fc02f8009000e0014404823f10460a1c15a82b3166a0cac5bb871d053e19e40e7423f95c21b0c012808308fe006402f8009000e0014306866b09621b742d2833d09721ad438f855108b900960028009000e016c01288270efe1e1c4008019101a30343f1839b05420adc15a82b3104608fc3ea87ab0da61aac0c8803d0fb21f7c3eb8a29142629840eb81b5083220244d78ca08833020c056805f0e5211f440f80d706560a7a1cdc0050012001c012882700b602b41cd8c4b177e20244118729050e1b0c40f439b800e001400484190736208a20cc08308fe017c00386bd19561b7c20f8815053217dc573439b80120014003805b004a209c3bf87870d9608fc35584910de2207a11fc05b000a00240038025104e020c23f89250832144c26740259002016c041847f015a00644068009000e001422f8377047e208c1cd86c30d8e207c3e88729101230343f1853f004a1f5426682a7133e1b4c2778cb08a7f001c002800900b630343f18019101a0ad415987d500ba1eaa1cdc019101a00240038005047e208c1bb805b07360a8436987d9139e119460682b519761f8a1e0c5770e390e6e0048007000a08fc4118287003220341bb805b181a1f8c01287d5054e02e4369802794ea1192012c007000a002402d8c0d0fc6202411f8823004a008c0b88109004e1eac15289c70735009e011802704a2079414783548737006456b880c850f02b43948286847f00644068377010602b40048007000a1fbc3f1823f0ff230245e084c3101218242fb87b50f7a1f44530879307422b042b283c2850f124440f423f800e001400487ef0fc6006440680b913c21a143d5405d81721a1202dc005000e002440d80ad0032203402d881f0e4a1c9c40b880918ca0adc6558c9d1006332c3d587d50fc602e434287e5097e32b202dc23f10120cac3618005000e002440d8019101a33043f182871046016c15082b30f56064436987d9145226643c683370ad21c7a02dc23f10120cac361808308fe017c02e805b000a0a643d2831b06a231340a680e8850f020c23f805f056e32744de8cab052e205414c423f86561b0c00280070012206c056805f0e56205c15b8cab052e0a1c14c4083815a00240038005002e020c404823f10361cac3938817103e0adc19583c10962295211fc0050012001c00b8083101202b411f88230e52207c59a8555096225ea11fc007000a002460687e3002e020c64a82b7100623644de8bed1956200411f82a30f55020e6648007001200141cd87fb05660f04011802704a207940e18cab104602b4041881b0e4a207c2588cb88107001c004800507361fec159825106aa058402f86c90532035c011802703ca070c1e080830a7e32ac4118b110faa303454e87e310060a9c36980b918b10f06364805f0652039c14c439b80120014003802316221f540568019101a07441e0882305520e6c40f87250ffa206c369849f094e30343ec880310021f8c5128ad68737150419586e5073612c439047fd80120014003802316221f541548019101a02b4012872510361b4c6068c470fb21f8c4018a290322148a372c54113d10f062548ca3056e0f0437247f58c1e1b923d0c67b0e390bce1798a928e6f054c07446ff8322277c36a468586ee276456b45d187421486294848087030eec24e40b38052008c059437b87420ddc61341318fb228944c940b3888e0f62056c019101a02b41c08009000e001415b82ab056a0acc41187e30faa1eac36681910f161f6451289cf145204c400b837b0166207a1cdc6c900be001c03e80e707350dee19586c9003220340048007000a148440d86350fe219ac38e4131803220340048007000a02b415b882305561f8c1c082b30f561e2c0c882b508fe) (ReplayFast.packedGroup 6 0x220431a85888e6321e42d3805700b219743b28b1a8c2f185c30788510b960ddc4d18875012a024c39886a30c6618fc2d588810f7a16243c9886d0952130c432837b10991cc630b855f0cd61a2c442870512b5185e2e5809501261cc443285b10c2e1cf2398c5cb012a024c254886d0e62271c35086330c7e162444049c7812a024c30bc6170d4d1cc62e584a910da268c04a809300e601d4398858911021d9458049a38b3617dc43c89a316350d9e55f836707b526962d1805704ca169c0d886330e822b7442849938d5e12e4113847a8f6f0d841c945f3824613aa2e5c5cb110a256c2e5888507f3157c1fc45cb988a21b435486dd0abe1abc02c89fd0c06183443a887110ba089c23a886106ee172c44087050eca18cc34588650b561c6c3da85270751172e235858989f22a6a235c095012618cc31a8b2e844f0d841c741658126024456640ed81da22040b2887d0abe1c1431f8226873312d425f853310c221741d085ca844f03b4440816510fa157c38286a907322214113868b08d61b72113c0ed1102059443e8399110a2b8c43a8b510eca2194438855f0e0a18cc35786a9012a024c38d86a50a4e183442e83a10b12089c23a88610b970ddc24085ab144a1e9a113c361044d16260b2887d01da22041cc888508d71d944328b510b6221c20b2c0ed1102059423585930b2a2d2a235c165110a03b4440814707f31c2418086f310b105960768881012a024c0b2887508d6193c38286a706d618141fc885c88d703b444081470e0a18cc55e8871162e271c582416581da220404a809300e601c403a85cb0b26268c338887102ca17ec351870910a218cc1778b170ee228b460b40ed812a024c02b80590df61b9c44280ed0b36164c32e8ad881db21d437388850d5203b443e872b10da3114299846b109a12dc260886110ba2a0429983a1012a024c039807100ea149c29d8b3b10d2197c27a86a50d4625542da88708a6721942a08c5088d731143548093012201cc038807507f22174259886106560d5438f82ab0a76305c43484f5133d0fe658b86a907421b4c3ef861b0b9a197c56f40ed8dce26e2059c355064a0c6a011c0b310ea008c2f789df016621c436681650be61f6451283f910ba11ac4e780ed01ae0ddc23289a50156215412986e70de6264c4408859031232da1fcc0b307f221d2011c0b310ea008c1fcc59b07331bbc43c40238be621744ef80b310ea11ac06b85330da21f5c53087df0f22284c3ec89cf144a1edc43881650b12008c076c86110e201cc038807500b21bc437386f30dde21a4440885910f2113423a836f071e16ac1ae863309d618bc16d870a8047035c4108091011e02143f98377090211842328397073202ac0978c0f0216213407683c90d8e0fe42f481b5038e214401181d68f6f1edc4ad49b186de17023dbc64f0be6277c059887508d6035c29986d10fbe284c3ec8a29139e01cc03880750b82170c1b781890f6e305c4d28861136202ac239826d05de1c2a4d8c07300e201d461c8a04934b02440478465015602e45af47b78b8606242e0836f01ae14cc42e8091011e016446181a110a21edc430838d08ca0d6c055810b109a00f40eb86c7036a17a23dbc383008e1144063847718722cda299c091011e1eda235c9df0d9a01cc0388075164e14cc296858910d211ac43645eb8d5217aa49bc6c70d6917ce05988750bf202cc2f981650b1221d44ef8095011e01641ef83e1072e0d6c1c9893712e72f443684589812a0244293852d0b1221b249bc0930122023c039807100ea0a84552884d021e044404d80cb008e072c60b81ed054a21422f9c0b310ea277c04a8091011e17cc4d883df07c221841cb836f126e1e9c3a589cf0fc2119436880ab05422a945ad4937816621d44ef80950122023c24084850a4e14b406b886d0b1213bc23089cf0fb21b443dbc2a1021e2a9442640b3812a023c3db89370fae298405983a910ba12041cb860507bd0ea65308ac081670ea4059493793be1b323dbc52d10da01c403980750a6621a40488527012a1624235c50312b502ce622886d0a5a277c4388c4510da1b343eb8a610fb2273c512847f0e1e01d4038855b126e213451589a50122023c3db8ac1090625cc42e80d708d602ca4d2cc630b5e27ec2e5847f0322214453783a110ba18444d2493793be21c436687d714c21f644e7870f08fe01c403a886d0ab628ac5038a0b18c603ac36687d9144a01cc03880750b5618cc378886912b6015c02c870b155224dc1838c22945701cc038807500b22184240897306de0e4c555846106be13c42728868941711dc503c07300e201d42268a058de221a24fdc85513d3032c23b49e387be31dc1f049df8e52311443649d98126024458649af863e26bc09a8948935f0aac13e498f84a21a7a3d0c6bf0f4125f649f8c3c92f70a6c573829892bb0804317494d84fe09ec0a0894c92af095413d830586060c14033494d8442019a4a0c7230d5218aa492c6ad05ce0bb40a2821500cd20e622d854d023e139a40fc413028a019a40ac8150a3215dc258881786121c1a40ac7090e0a0c2c2584811888e12cc2c343758c6e0dd2406c2510d4d20262238590900b11346448aa890072134006800f00161f52400c3d315310bce0c982f28fff0d6424047b780e601c403a844d090214a44344005800a)) (q (ReplayFast.packedGroup 6 0x31b23cfc6231102051c442879789fa0bec0b247618cd62cc2311c5a70c4519760a388850b4e025404986a50cd62aea30ec2ef02c9172e0a389b88abf00440ba853e808f115c22a80468a830cac55043f98bf607b20a3c07500e601c42a08c170e1e157c169885910a20fe43ec8a250b4e1d0431986e71102051c2d9c3010e19157e379885912b60c04049809105662b422aec36f0b55062e155818a8a8315044ad43f987f221f402c886d0e521b322a0c5a70b950fe637383f9110109b6514826c8a670de45ac448584a631c2233c25b086f114c233437b88b61164023427986c60eea0f4c6c90bc101661bd81e911020254048858d00b214ec58e405980b22184622849f10ca01c403a809501220dec2c6855d096a21f4259885d0a4e10dc36687d714c209e221bc37b00b221840f48881012a024462284b5093e12cc43e886510ba1c944428b170da61f5c530858d0a4e09e21bdc05910c213fc59b4279958221d4361811683170c7c4ec405980b2187205bc299175a0a5202cc1e9012a024c02b8059031602dc43a86710bde1a8c32e832b0f4102de21b80b7188a130442e81e9110209e41bd443783d2220404a809109de15042c6437b81260254351863315361e7c4384279816e3114260885d0a660e84261887d012a0244047865f1676173429387c30f8e186c2c689cf0e961f7c27784850da6118c06b82a1015604220c5c533016e3114261887d0982217404a80930d4a197c33888750742173430d87df163d02de42685b303d222041bd887d0e4a221458b843708be311423f84cd00e601c403a855f0c0a1844369887110a21f642358a25139e16b42d5882b03160dcc1bc80b7196a118c43484ef04f1157e0f488810b660dec43e8725110a024c22f8c45086e11fc2668b2b0ec10dee6228437109a07a444080950126024403980750abe12fc2c6885d0a4e25641bd86a70d4a18cc3cb88750d122b0431e87a710e2289456347978126025435286690f2d256629385410d6e2b8c43a8955158221c43d38603139e1b7c56589588b6716cc4428971132621f458b86d0932716cc4dc49718b6622140f087d714c21f644e785b3110a10dc42680950122120c06b89710b1a13bc58c4971939e16cc442884d03d222042a08b1886f710dc42684bf0c06183c2fb885d10e2214443a837b074229bc3c7479797921e5a4a1c4590d6924ee15982408e63116c4b8461d910a16ce0f4895a886f0dac43281e911020254048807300e201d421b44678d921ad221bc58d0a6e10da1ccc0d1050109c61f984e483d3119c04a8091011e31142c685270e6218cc1cc887d0c3a0a84144884d0956130425b886510ba2184327863f10e207a41388377021216cc06b8b130f69187649d839910fa21c439886330da61f64512861c9277193c39847998bea24ea1ccc7310c66025404884670b1a149c622879915c621d45a8839910e120a61af86b48f33311425488650e622d4431f879795b621c2398c70508cf140c59b436786ee16e2076c27f013614fa060c0ed08ce21c41b3887d0d9a1f6451280c11102188e0a387050c66187631f8b048b97051c3b841e3853e078c14c45b98d9a16d64a185ae8b13142459b446781822204233809501262792233c36710fa164c43a80ed012a024c2da86cd0fbe186c302885d08ce172c1b5446781821c1444040c181822cdc04f86af0d52119c37488790b42011c37386ed110a216438d81231529148609182ea89fb1bb442c44898c6a16b2233c5a308cd03062c4848901821abc04a809300e601c403a86eb10d2139430e86230d450bd617a8a92891321c41b3887d01da1222060c0c11639122643c81e9077b18d458442f38d621aa4159829881830d9c43e86fb01da015c02c87310c661e5c43a80c110ba122432e85a30b42187402382f3188a0ef427e8a010a410ef63578095011e01c403a8059077a155c1ec84eb0f6e027423b42f38e621bec02c80570f2e21d4060885d091219742d085a3008e0d9c43e88710c66149c07686cd0fb21f5c51287e714c216ac290836f09fa150443288610ffe12cc179886c8913025404785970c0a16e41ed83e109122e323cbc05700b2166c2c9865c8183149c1b3887d01da162406085330e7b32cc36645898b2a119a060c0ed06ce21f443686cd0fb21f9c1df87310c661bec357805700b221c432e82270b12168c2d0852110c2011c27e847508f603042674731812a024c30bcb2b0d45172e5568a5c886f1bac434412b82561e6421b45b18f2e10da2a0c07300e201d427c84f510da14ec43444fd80e601c403a854b0a8221a4279886c85e70fec1df836710fa03b4357808500e601c43f9807509f213f4430802108f612ec0638789109a305c02982a705e514862d085a3008e03b435886af00e601c403a87010dd61bb4177886910b2048c5b984ea86cf0d9c4388603012a024c352836710e2164c2ca807300ea2b9434443678b96157c35886a900b2169c4d18367132609c42d185a1008e026c2908b250db6183c4bd452180ea01cc038836700b2157c2e585a7132609c42d185a1008e031c60b809d134621d425c885d094621941d084b510da1abc30e89a509d61ed44348a610a410d9e4d185a70b960254047805910c21edc2d8885d095a18341b345b18b96185c43c85b110ca12a443687311052) (ReplayFast.packedGroup 6 0x19b443e40238046207a492c0231249255e0118956902b008c40a4029804600a2002c02300091ff601187fc8a87008c2a147fb80461fea3fcc0230ff1191e01186468fdf008c3f7429d80460a7227bc02309ed1e1e01187868eff008c3bf475180461d42372c0230dc90036011800c8017008c005400f8046003a28ec0230a39182601186088aef008c2bb4569804615a22b2c0230ac91e76011879c8a47008c29144b1804612c2248c02309211176011845c883f008c20f4419804610621e0c02307810e6e011839a8087008c021402b804600aa3a4c02312fd019e0118066862b008c18a428780460a1a107c26704d616bc09683fd0e91064e0c985ad041e099a26dc5f90ce60ec426d49598046024c005800f001a00e426d494d8c7e18b2480c0230a16141c03348e5843a06c2470c59f0b3a208a468c023001e3042461c0230a9e15444b5488b8e3a17ac14f45c58046069c46185c508222532182c0230609221606482c116a5220601182870c5521f6011800f182521e60ae8a448a2b11dc23d84b3071d144601185110a2a019a43ac50709d521c6432845b08b221b640d86e7100d219643089350dd62432430c6e70de2242a42ec62f0c5208d4101485980460034005800f0f19215631488550c591d663ac875c90ab168c119820290a3008c3948725116200a445b47f5859a1fd2426cb63090d1096212836307e920ee072829e8337066c5cc4821802603a23a7c1530e9d0f0e1bb83c2901f18441ef47f38c222e9230bc6110c2d1f9e0b8858e8fa3184435347c7849e0d5a34fc0230d3e1a7412784450aee107c38647ad82b202a23d2c41d18311e8e011857d02de1594351479f83862a820e0c1c103d51e5e20283f68f1723140c888988eef0184292474f814204923a2c02300161fea39bc8e111ca13d4480472d955613b42728139081e1492380c1c3052d1b8e15d86d585da05f40e7464986761a0c38e462380460034007800b103518861ee83df08120e4a30ec04103dd185e02081ec8bd708e4049c0230125179e01b8035053d11a615184688b970a9c310437b84be0dea2c4c023026a019a26dc5eb0bcd0fa601783e889a30a943c544a5901e20ea1d4c42f17250dee3648a0e86e3168c4ae436b85662342183c49f188d09e612d8648831708c45f84101884a09e2060c023001a002c00787d0813f028439b40958046222a049c00d0f4902460d585c6810b1d3c3d1407589f22752011c023012a024c1b886a680e70aac19582968047021443880230c0a2172038c2610d69008e1b88023010a2d3c438405589f22d62011c87d00aa22040118371110202144388095012601cc03a86a30d4e17bc169868910b20c0420d402380460dbc58b807106e21c12038c4ef0b121b4c5ab886080b3273c2304055812a024c18386330c2e2c72011c023010a21c406083710b81008e04288710046180c43e4023810a21c42f78022808f1b0c12d8335052d008e1b8808510e2181c023886510ea0efc060807300e201d40118055110a1b0c0488c170da61f6451485c70312136c416805911021c1404f8a8080b30164436872b1332216432482ef15250246023886510ea0efc02c886d010a21c430383710046015444280c100e601c403a85c7034202444348b370a521c141d488810fae3202048c6c301820dec5b3405580b221b4394852d19661b52011c8510d962194042887100b2030403982a1054a0aa442a884d04a6062c2e388590342073c02a86c3110a008c2638c7f0c462bba02ac29706561bcc4424047810a21c406086030c0e17bc43e885106e2011c15082a50552215442682530d92038404785c702ea25ea023c055008e2152047c2530d920384157829a808f021443880c106e2171c0d080470d9203045b3405586e2021443886030bde181c02a40578d92038415a80b680ab09941b5887d0da61f8450f8851077e021443880c100e601c402b805500ea171c0d58011002a034c1dd808f08a621a44f38100811f1b24048808f094a038459144a590c201641df884d09a202e401e8afa86d711fc1b5808510e2030402b80550896171c23a847b0356129427ec011019d0dc604288710c66193c1b840ed84a614fc076801112f50dc6440830789fa0dc402c886d10fa1cac500805910da1cac2e5886109f21bb4183870089fb13f41b8887c89fb13f402c886d0e56172c43084f90dce320444287d90fce1874380465d81960b1413f430785de2b4c42c42d185a20c1a2e5c5cb0c471b0c58e45cb810a21c4039807100ea1ba437586ed10f221a442c844d04b6296a1b8c085179221c2183c6bd0dc5059635b8bbc810b172c042414782ee06b2059c3070e15021643e8147110a05944408797028e221403a807300e2305c58b805910da22043958085109a02cc165885106e227c2059c0930122015c02a80b306ad0dc651283710e8105960b2887c88d706fc14b43758022034a0b2c1470eee2212042c147110a0164436808512de1f7c0b2888105122d221b8c14708d62212144c72b0d990596042896f0fbe172c43e82890da5021631180851102051c442846b0b5902163118881028e221402c886d1042021403980710fe601d4235865d0b561e7c60b819103260634428860f0c2221f442e872b0d9a0a9c1ba83710fb228a43d686ed0e8a2164396816505de))))) (q (q (q (ReplayFast.packedGroup 6 0x81c58f8b550b6e2c8c5b783a900162e9442c4bd184221a8a5b7cb2315522dbc092878d026e1c2c5d2c6ed103521565aa88430b6e2c8c1038ba502ba0ea4007885496bf114c5af4bad8016234400788270a7601546394ba596aa210c2db820704e22156302885496df116c5b7800a972f055403b845b09cd21565c28b970719210e3828327040e2d544218b1f089a2e6c5d28013001620142178291163621525d2c20716aa210c58f8ba5089a2eb41bf8b7d10352eb661f84eb024a018c030822710b92e96193820716aa210c58f844d1296188c1038b5510862c7c193844d1296003c00587b306de2e6c38c853b16b621541e9838508ee25f45d1c60d104525f60078c7300161cac2dc86110f56064460b80cd16ed21564be8855071d2e6e22684e509ce30fc1488b1a90872aac58881f310862d3c27283a9085e1edc42ac06510a9210e5558843001e13ac1c986af172f019442e41f3847607cc42a4b958e622dcc2724b938016109c2f9c45b0be52d5e56e85391456003c0058b570c452e3e2178421067e1a8a5c6ca2b17f621625c2c40306ba0e325c1c4e516ff100c1ae8b0c96ef2f6c0334b7392ca0d7403d478b8f1622aa5b1c2ab10652d7e2a486c9001e002c32643b986b60ee2330c92d0cc2249a5adc3d108121122589c8db1626248a2f0c6bd0bc12d5618f8b5496af1c944114b558e0a2cfa5a8c25313852d3e22c845b00f5210e007800b10860e4a5a5c0ad0e152d265a486f30dde23225a4c8cf0dee24ba148c09d05212cfe5c888cd0dee24b2580c3d108120e5211bc3cb06b60e42103cb01040e08dc58f8970967b06741114b378c1a1a8c204838e9603081c11b8b1f001a2c042de8095001a08cc2cc825d030d2c7e0ae815515512c065808b1e966305bc0334b2f896a156a58fc07d046e11340088b1f07a611dc1488aa0963f01f411b801500220e3c031812515412c062d18b22846f081c00a8b01163e16642de8237001a04840ae84e912ca0fac586423784c208dc595c1fb030d2c7e580820715562c7c0ae8970964f1abc38582d709d52c7e274812112e12c7656b8b1e9603081c580860516392c965be86f311992c8e11d82330c552c761038b0107a22aac5888b1c963f2bdc49a4b1d801a08bc11d86a2960300541c8838d0b3216f4031840316022c460ae815509d12c06008800d012a049411984eb0d66061a103c31f1602081c1e9807f089a00444028477052304d4092420780fe0c7c040825d160211340088b1d0b3216f41488427085e18a41034291889a2dbc226807f0102166412e8011040f20140928061040e0a4256ecadd12662c4449a4b1d80fe0c7c580801500220e3c0318125100928e647f89291472237a393c8b10e4e22e258dc3d308ed2c162cc825d161d2c0600a8b0516020f8c586449388a61b242494027804e1b3258cc45316a92c06582860316012c5e20f870a962b26e4585c2ab04f52c0603f831f16162c142cc801500220dbc3028419071a018c032812509d214e42178abb16012c4e56088f896231cac48c4b0b960a0c7c03f801500222c2c0928063161b18141c64b05802a0e44306831f00fe004400a839300c604945824b0b8a9e13a2582c39300ca018c555836f159213a42758539085e1abc55d841916032bdc5754afb8b5e2e14459819111452bde37386ef12592b765798add12612bce3928729122d2bbe1608c7e95d724cc49a88f112321cac02a4adb95b624d2564c54f0cee2b22572c72b0b712b8e0c885b895bb1c9c48a42918d6a0a440c34adb923224cc4548921171222e439584d095b324d447e852d122d2b5e3738ad58dd224ba569c91919a623c2568c8fb0a5a2452566c1bf030d2b26272844d07260e4420483cb08612afe1e7840907192af6150829a902313fc4084abb80ce0fac3724ab782b2054c176427188b209c20b1c2a70da505260b18571029203ca515c00d14552ab61228aa7864e0d521fcc25107f12a961e083130a1e140c3c0831f02420d3c1a982b502e52a86226880512ca13aa4eac067137227520e0c19903812a7620789b895371ac413f4a9583460a0a546c5930bea1792545c5550aa6024a540c15704b60bb443c8215040929d612e807694e719e438e4a4f88f22bdc06749478c020ebc4a34a4b848a079251eca2114791e662c987989377039c4dd4a49845e1a8a522c13b02e528f60ae842f047628ae005800f100d2886217815d0476003233fc0e508ae127233ec67f0cfa1d12507c6710e41090612982ad0481005e007800b001a005a24dc253055a126a505c30f02e51fee33c86770ff5281e12982ad0e01281629f80d100c206b2078ca2101e1144625b851108ed28060d0827e93f7011408749f1866a1c8a10dc25904ae201a09fc41304360d4c1a7813f059e019c10b82e905ca03f40a582630a06049a10dc4130436019c09c823f05ce08ac130863f0409279e3168629030a080a4f2c2b51431277e65286cc93b30cdc38e86770e89271e38189c693ab032413e49c784fa0324258449b838e1b1c14d4495892a126a4dcc30f061a019a4d1c9a309cd26962268aa91347139408d83eb00cd264e37b86f5118125fe1978c8c87b3010c1ec41fd83fa00324b8c321001925ae17f82fd00cd2576185830900cd256e18f8296903f207c2d085a30f55207e314862f046a) (q (ReplayFast.packedGroup 6 0x2b44499469182a613a2052c0a51589047e29e8aa9023e052c348858c94e70fc45fb42438486088a4b2c035006e001a4a5c3f117c9029638280a483fb139c275854f12c90296052812f8aa201fc0f9871f0d56325c273840312ca19ac08f40a583e604bc22680a50a76139429d81fd0cd61c82052c12f089a02944a58b5b018a16dc3358bf30c561a8c12782490405210e09b8b20814b0314097844d154216dc36186b5014a097440d86ed0f1904be0f9812f0a762ee4097853b17060312097c1f3108604ba02ac8d1001a31cc3118055104d210e22d86ab1772153c1b788430e3a19e44688c730e56188a421c54f108629cc0064bb98d561c7a041c14101052dae5dc886a9087153c421881a967b0d3c1a982cb01f907f64b281fd0a9e1c82097c0c50b6e18145c2838d09d6018c5b58b0e804f009c0978b5894eb026c01a48ab89f224423c5c2bf04fd1c8e31482350c5d16d612f8a7485e71c8c0fe84e4851b068c13d41fd88522592062c419051a07cc1b780c50d5e1acc226845b07260e4455580650c2218a4317885d0cd61a4c336817703fa0bcc155835502ce14fa062c1f306de2fac062840f152e240458a824f05e626e4155834e818b2fac146836f018a30941f58aab187e2c541e985b50d2618941798477019a031c4dc8067167a01da2dac28d018a309461f83d307d62c545558beb06de11dc17980cd018e2fa2179c2d31196231444c878b119a22ac46782a50b69031614681f3018a2c54308806300ca100c5c684eb170e028400882f310b903165f5828d018a19bc3368b2514552cc61508294818b0a344bc83d107960f4c5f58bf1070a2e6c23b8ba507e22fcc062862b0d522f442ad880917b62cc25e8c49901361932062c477174a0fc45f98bd101892fce2d181fd0c552fc61c98aab00ca18a431685a316c6080a2dac5b5132d2fb62d181f70c5d047e08a811f17d32fa403340c580ce080c0628078974b13945d284ea92f330fc309866912f12fa65f4807697d70a345f3c66b15c12f7647e8927158223725d6c299052e00d40e48744974b055c14841df8bb6184c156830b03be0a522edc6c70d6a176c14f428d851a2d225d1c2ab07792e3661f838f081e13925bfc191116d2db62848a9696c7092435144378a9e154421b4b5580160492593c53b0b0e2c8e27f8a96851b07cc1b786c30e3e154429d854f15be19e42f58745053e1064146825d04be208c03c807705ae206a58fc60d07292c4612a8b108e2f180c38b493784b624da58cc1f90c5d2c563038611071d07ce18f81f2962309840d749a98a962c621d4c25516210b761708a96840f05643a241f3840e07cc2db89a916462c5400a82dd07520574007480188da200258ac32b03e6081c1708509158b0b4c5be88cc949313fc17042dd88b2004c1f982dc943722a445c8ab11129276e16988ce935307cc22e8b3e92fb1414033484380f22eb23a7c74f143623ba3a7c725117222a447882a51435124e5ac88ee86170ab457a42e18c0a2a6211bc253162907ce103823705c2057426b81f3061624fc217800e861708dc10382e109ae07cc0ae830b1202142423984ff0926103c1b7838f07a20574473860d0c221d3c2ad8b57051a2d8c16988c511961e2c2dc474f8e322f6a185c40f152e1edc00a83a9001d0b8611b820705c20f44185874f1085239e0fb800d0b462db2421c90117b619bc336832917191d3e103823705c20f44207866b127e210c1c942e1881e0b841ca4493846e081c2078c550926057426b854903e6003c3a286c9072626a41c74493840e103c62a874f07a6124a3a7c453081e0e5461f850b08da1d3a42ac9b904f9210e5ed8900846f081c11b8509167d0b862268c3f05c20e3a1decadd05a6232446288cd11961e2c1de474f892a1d3c27647178c1a0e3a21bc62311860b5e007800d001631cc3f887b305ab1cac31a8ac4851b097412f807a846f081c2078aab046e2c0454b87b7072a004c22c83d305aa2cfc27682d702ba0f0422c828d001e10bc5ed428d82ba140c040855b0d9210dc14684988e2b239c5ac891c89bf1ef44b789db0fbe1b3423088ec86172a5c22c8aab05c3004c16ec2d509d90b5e0ae87190a9e292400742d5827205540924207840e2d54421897d0b6e16f459182d505c20e0c58f82dd05ae2e4c43642d7934a2aa40fc82d70c560b7e349822285bb113416f87190e2e18ac16e86b485bf11344d28aa903f20b7c315871514b50b56610830906160b5403384030c5d0b864be860510aa05744218b5512fa16dc59182e1170a2e8a170c97d0b6e210c5aa88550e321c5c170862b09be0b7452d485590862d544be8b7f10a92c46182828092fb210c588844d12fa1c2c184830b05ae30dc033497d92fa2c4458f8843164e2e945c98b55040e2f741bf886c97bb2c7c61f8ba385c210bc5b78a3c92fb2c4458f8843164e2e945c9844d16aa081c1b787190a9e14ec49f82e116b60fac61f83d30e0a2e8c31187b312fa11da5d2c33110852c9e5888b1f10862d5410382710e622aa416b870b164e201c03c807b16df1b9c3114b27864a210a588c84316aa081c5558b110be621545b782e10e3228f4217800f139a2c9c31782d50e150b86314862d0d5e0b842754b6f847624fc03c485589ca13a435782e10c5d210e421885507162c5c42188550706) (ReplayFast.packedGroup 6 0x2582179c3d10806138c55582e705d211dc356826303f22f44388806702de20220c3c5bd0b6e0b740bd80a503e60bcc61083bb04c208040bf818687770eec1e884e314190f462f9886c877719ac31484e314690bce2db82dd02f600cc05281f305bf0b7c201825b05be138c17681f905fe019a16fc4eb05b618ba0bbc26102ed0b7601984e508062c5416e817b014a00cc4d181f903e60bf417288ad16220b7a170c66b12810b76052817b0066268c0fc85b70c5616f416f817b014a00cc0fec2fd134505ee0bd8b1d05c20b7401980a503e607f409082f30c2230fc564800d0cf207ec0de824704790bce17082dd025e184c1e983d105e61c14593836f086e0e3e33c8b6285e700cc0f982f30d520e3a170c033014a2e545ef85f30fe20b84052803305ba2e545ef85f300f20dbc29d8705086d0b7638285b705ba2c741c7c0a50066098458742dd806602945ca8bdf0be60b743f842e18dde201a16ec7bb19890b5e01a80371661077e2fc85fb12f104be01985ef014a17e45c68c3f184a02cc2fd83910be607cc4c4812f0d8e077a16ac5b90b5618d408541df8b3e01c2097c36f10461f8c03c87b30f56064415285af12de1f7c3678b570ffa1c32019c44d00660b843018033814a16cc019405590461f8c3d98ae30f5500ce2268033155602940f98055025e0dc4438412f83e6029401980551639042e5bf88a680ab11341c883d3072601940318b0108b61acc35586af06de2c9c38f87eb00aa13844c284368067116c35986ab03e6179c05285bd00660f4c2268abf170a114c26388bf03bd00ce2de845b089a1acc35580b306de18141c6806301a604bc16a88230066209c3f18037006a2af436987d9139e2acc3ea817102150b56052844d170a22fc1c6840908a6077e35986af07762da2097c17b08b611341b78055089a05ec3028b85014a0dc458e844d0c0a0e3420485bd0d661aac35780a503e604bc38f854f11ad05ee2d980a482ef080417640b3814a07cc12a81770166103c2398901060a1f6c1d440b382ee113405282550166077c16a83d308e21b6c36b838f04fe1ad4032817b0c1e06b216ac177089a11dc06380a50166077c12a81f30c1a30fc5c682d50d76152434842d5816602940bb844d03be27a40f984770c1a30fc06384b51429077e12a85b70b7a0e2c35a86d912ad02ce05280b302ee113412a81f306de0b541e9847105ae30fc1c78b8d0be601940ef82dd0bb6122c03c8205155d122e12a859f0916133c3c3c25505f62bba2edcc2516ba166c4b4848b0ab50b7612a861305ba06240cc88230f66206c572882485bb1e2c30941df82ee113416a83d3014a11c416b8c3f0be609540f98be5093e12d40ef42d78b7a0e2c1d442d5814a02cc0bb844d03e60dbc23b80cd018e176c16a85ef05ba30fc61285fb12f224dc2cf88e100f20b5a16ec25506de0e14182806705ca2ca40fa81f903e2048441182d7903601ec16b42d5814a05dc226836f03e602cc4f48477019a031c2ed82dd05aa100c43a80fd070a184c17d8a0285ab0954182806705ca07d40fc88230f66206c41282d50fe10b7612a85b70b7a0e2c3c3830505b9176e0bb844d08ee031c4f480a5016609540f988b1115617e461f8be9096a176a455c44d08ee22c406389e9115630fc309802b171a309429c891100f20ab45c1491184aa066400681fb037a091c172827503c922ae2268477019a09541e8838511560c1403382e511eb07e458e48b1818e033412a838b060a019c16ec2e503f207d440d86e90fe105de16e81768917114c24584e4877714e446b439989f223aa0bbc8b1014a0e440f983bb0c2217cc1c9806500c605dc1cc48d7801a22ec5cc822d0d4501564118079103601ec03b88250e5601520bbc255035a05dc55748bf824214f42744691942a0ac43488bac91772cac00648b18b7a02940f983bb0be618141c680630733095417d8c6f073122ae29d85868fd719ac55d43bb84aa100c55583050b7a0b9459483a9024616240fc81f516e5029605285f7077512d634880e8877712d405283bb089a079c455860d0e2e30fc0318065081e22c425186d709ca13ac6128b870ab600443f580810cda080c31648b1889a2e9423b44b5814a0eec25a8c5303ce2c8c226860d187e2e92455c1f3014a0eec0f3844d0d6e183438b871f187e018c43a871d0aa2153c33c8b548f83094c1588af50d6a05ec41943bb814a079c170c60d0721079e30180a4818b23a44558926814b031405281e70a120b820f3c0c50bde2b140528801081e03142db81f314920b8422683890a1624040f388bb0c0e22fc32f8679077626e43e088c30e3e1ab458747c191621cac49388fd114e23743e088b69163235c47a8911113e1f0445848bb83e6029406282e1089a16dc45d86c30e3e1ad4461825d04be01e245dc1f3014a20040628a4905c20e240f389010a1616dc36687df0c3622fc32f83bb1176231e49388fd14ba23721ddc24f06a60eec1a748bf97b61c842108b5a87770ad45ce8b3483cf1b044d481e7085a0eea45dc2151176197c3158b9091771bb445d88c714ba22fa524c0a514920312245c48b0d69029620c80a497d3114c29b84e48f830a941d087c09393272452e4be5896e27a25dcc92d1226334c4754b8381261d1414a4b2188560eea050c0a100691a460ad869095a3))) (q (q (ReplayFast.packedGroup 6 0x1cf447f41f3864232620c2c31f0529052e23385970b32052c364867f0309079e63a890083bf01943bb41858d5202cc24e40f18e4a23bc45388dd11260a9401e8163017203c20b0c4ab18ad054618f82d8829704045298038824b087417440b38b2e166401a400580aa17dc02a815103e6283c00240a588b2003c09084ec800b0014052850900aa103c0f38308814b01540a8800503e6079c05980a503be103c22c835d09da04e4009812502960c2427f837f0bf60ef44dc82de816700140a881f307261134480816109ba31d405986b1060905861c9844d02a213b40908055000a103c0f38c5509fe2b740f9890108e607f4277836f03be17e42fd8b8d002a06bc4b5824f030a003c339843108660d4c0b082d5114a24744988915125622d40c88575091217643d742d58d9a1f643f08a250f6215d448782d512250e4e0f38005081e0154184c5f907290c160fc830483cf17bc02ac15103e62ccc02a81e715560014207839308b2054418484ed0026143c1dd812500fa01fc1e083a912a2085438343a996020ea21ddc0050612205c1e0430980aa0014207840300aa079c002840f07261164009839507a62c0455581510e5a13b4282847103e60014207805503ce0e4c22c815106122aac27681210776003c33c872086130014207805503ce0e4c22c81510e5a141455584ed00260e541e98b01061211c6092814b0b1d0c26002840f00aa079c3db8aab072611640a8872d0a0a019c58c839509de07cc1b7861112d6093c1a782a105560c243a788ed114a247445a846d8322275a184c30909be2bec38a43d18d76127216cc5050b02317403341e782a2079c0f98b3283cf0b640f3835d08b205442768013000a04e4092814b081e019c0f98b49127e2544349821506a50e362c1835285b305440f98b3300aa0544002840f0c0a2e141c6845909da04e403382d900aa16dc3028b85000a103c0a8838d08b213b409c806716322c72113c92b16b223aa02ac15103e601545d9805502a2001420786030e2e004c3068227187e13fc480850b089a13b41e885e1024a01fc03e8b5b07531a245ed41fd8752095410981fc87a30154301860d187e11340a884ed000a103c1138717120207cc49f89510e4619b43498215001e052c1a943bb8cee1c8202ac1f300aa054459941f5807200d424a40b389da0eec63a826316e50156002850907a213fc480844d02a207cc02a835d06fe13b43098b1d049e254410a8b3c80ab0f4400284ff0a122b74480840f03e60dbc05280b3162a25ac12d82e705ca048c0fa8054886f06bc09743d1800a240420785bd070602941e8812e860b240431784dd060904be127812e87a3142447a890082a30014207815107a2100e3018b1e87a30544002846d13650e6610a862e848725ac174417b94ba0e84426415188320e640a8817b163a153c2a882428733054429d8b1c86c31364480830584b631d20a8c17b06c2005400284d7081e0dbc4a8894b0e460c1400781510732217403082150e0e14921ccc55109de07e41e08add15d61b9c184c493126105460bd800509ae0d84391894b001e25444808211042a05440f9835282f700140f980a5073205ec5b683c105b30c2427b417b881e05ec586839282f7103c26c89251002135448084ff077631d4131836f05b205ea1ddc26103ea0bb20bdc079086e05ea16cc25b05b10e6600281f3014a096c20784d9124a135417682d903f2240454b43918d7a1212182c5390a7a003a115c3991225033e172822b069d0016002835d08b2033c27242dd8e4a1b4c45b891f0216297a067c00506ba116400982dd019e13ac6128b4a85c3062411b42df86a20b7c2fd8ba285bf184c12882b306990b7606783010e16033e002845906ba033c29d8c250a9e090e0078b5b071d08f63eb8a6117b907f618282e483e3070c11e418583e2090a097c96b0445033e002835d06c22c74019c459184a29cc391800e800b04bc01981fd014a00cc0028bdf184a04bc16e80cf0a9e061400642d98b6e1ad20c2c6b7066d033e00281f3014a02cc019812f030a0b745ef84eb05b2046c61285f30c06183430787170722019420481b3019e10bc59b83470bc21aa40c08296819f235c3548bbd019e11dc4508b2e830b00140978033014a07cc16e826105ca06142f042dd8bee180c2d285e0800b04bc019800503fb1394201871682f71934388400583e602941e8812f0c0618341c88005025e180c052860d187e17cc40d807b00f200d401b8033184a1c5c032806303e60eea097c12f02f600cc05281f305ba07f40f980a5006605ec09782dd07a20b7c2f984eb184a01e416d862d0e0a19ac5ab42df880625aa16ec1870e1a0b7439889a31046206c0fc872505c2201a16ec18705ba17cc6128823103601e43958b570a76209216ec18709c60b9c174826303fe189403b896116ad04be09781f3014a05ec16e83d100660b7a1e8c37109c605da16fc2df0d521ac41e585f30bcd0f2e35884e316e104be0bd8033014a07cc0c3812f162a018c03284030be630943858037006a01e440d807b07770eec35486b1053d0eee3f582f38dce28aa0c3c2610fa504be0c382dd02f6029405981f306de04bc35882e505ce21e43138123103e208c3f18ae30f6504be09781870c260f2c1e982dd02f600cc05281f30e160bcc335862909c6) (ReplayFast.packedGroup 6 0x1b343ec8a250dce247c170c8dd158e23ba133c13d0b1900ee061803b094d083e1f5837082970fac0a180668077000c01d8527032607e41078527032607e413589cd05fa09ca01dc0030c22149c133803b02960c244d1414b8a4e09ac170820103fe0c240a5852507d60be2184c4530dce2b620a5c143023613b41f889cd04c6052c3d6800a85c3149c13582e10a4a0fac1b8862f0d5e0be6276812313990b8608d814504b60baa135c5a107e60b5414280a483bf046c276403b83be093413881f900ca00ea133c0050a4e000c3088267060a268c35784530d9a21c4100830884cf08240fc824d12a200ea107c5a3032e0984566403b92d600ec11182730312065c1b387e48413111424541fd8782093c55240038832000c0e9c6e71261042e229812304c6052c50882ed0a9a07fc00540518b4609843a8402f84c6052a001c10b0186184c2498003035a074c2848051005d074e061810b094d064e48089a48217000c248810a825b240422681fd019a2c6a085c4930006030c30981ad164a1bcc373881910fe229c29a88b702160a9426886cf0fb2289451485af032609ac13383fd025a0be2027c96b063e013a0dcc6c9151d06b632083eb08860e142838414809f096c05840038006106402740038832000a028c95d12bd00be16988c48033002c43e40038186129c00d8019000600bc39c8b6a805f00bc00180c30926184c59286e700a21b343ec8a25139e084c5d581b905420a9445b8535063e0bec0328187035a295a0dcc7d91452289430a81b905f614d4032864107d6110c20a837109de06b455c80ab15d906e640c88b702161d040c984968007030c2498613088e00c400182a503721b9c22380310b4a22da001c4930186184c2238031000606e629e853901dd044e2b28b7681df2c94373862312d619bc12483210f460d4a037c6e710fd000e06186cf0fbe284c249861300de000c017c6e711dd000e36787df0c3600bc3ec8a25148e111c01886e70b4a162c45b865f000502c617382e502361482037c44700620b8426f401988320062028c6f30225006600c804f8dce249a018c641000a122a00cc01900371b9c45340198d9a00c426385270186124c309801905521b9c56c8c43112500663ef861b037200bc3ec8a25148e1f8450f8a131452273c30a83bf0dce21fc56c88ef122e14bc29880b100de013c028882b031e08243a185af03b6074c1b9801b036a083c00c88b7015e1b2412982ab08c60a6c2b180d701dd06de2d0883081631f7c30d81b9005e1f645128a47139e14b42978531016206dc3aa40318d9a030c3098447098e149c24987d9144a084c018848b0dce16964dc858b0d2619b4337862302d22ba20dcc1b90cca173a2cfc3ff0b550b861708c008b17111c092864317b50496033816f024914d64dc8253063e26bc172852183f2019a245c64107d6140420a40318fbe186c01787d9144a291c5098a290a4e185426f86e7116e23bc08582a50006134401285af0cbe198c1fe848b041e14d447e402f806200bc2e944df90a60a9462744c781861064253c6e7123d06de4d581b68917111c253848b0b0e190c182421386de1cec02a41478426051a058c531016106de00081b7007e174a25ac3790c6e16aa24bc2a50c761f2c3a680bb04d5000e0c882a50d9e1f6451285af06e61f7c30d8a2909a231040c98002841f0a9403787c9032618ea001c20f000609aa249c4191639122e22384a70a6e2f6c1828586890b06442444467893e11d2061c419018510ee0638734879b069c2ca86470b8d0a2e06d8034843712741e6849681bf100c4808c3a8187037c21d84670b2a18f4242828b0b8e06a40d0885d07d60fcc033821b100e116c061428b926a181c499863d087622a445c88cf05e216542e382a503122fba061c11901862d9c054828b173d07f622680cd03f9121606f8b2488e30a94154888888cf037c59f443b8b76015210bc2fd042e0b9206fc0df0ca2182408d896b0863096c51f440392022aa21f3c54f12a50ef646e83a111f90eee33b86a2875310ec3514395866625c206fc41901bd09ce131852083fb240423d419f89ce139408d83e700cd052e091873118ea0b9c2768901060a05142028524824b0c14078c58d07aa162a06fc0050c0e181458e859505aa0a1406f8a2b125224cc46f80f10a4e14f42a68add03f903c62ca82d5050a28ac0a5859505aa0a145158121066605dc2e3882d024a06aa06fc0df163a16541428607000a067c12a85c70342073c078815d02b621e4139829487270b044ea419f8b2a0a1416a88410c5e138c5b7815d04b60bb206fcb1d0b2a0a1416a8607000a037c1bf819f029709542e381a90342052a0cfc59505aa0a141bf85c7024220b44a8819f03560ccc0bb419f843a067c175826310450dfe00588d081bf2c742ca800501be171c0d481a106fd0e06138881a86ff0954078814b8296116422d80768297048452d89a309da0fac199892481e3165414282d516dd037e58e8595050a0b54302860702962b743928851124e229c46e8623054a0484191816913da057c06b86d301e21f5c06f8a61168623f20a5cb1d0c0a181c002814b0b2a1b342e3882d061318ac32f87df0c361b9c46342858cde0a12182c50112f9052e302845302950b7e080849c85b3003c3a2838085ab0fc4336862883fb)) (q (ReplayFast.packedGroup 6 0x22e2078c2490c662e2433786a2815b14e429e8a2b0642095417d82ab019d00ee20c803a80871c341ab816b096100ee001893516fa000c0618933125205ec56e812f00861134554881109ca184c46f803b187e094447f80f1117205444b580ad088a101c0b886a3112a197c4e4816282a303c41b9815081e3048417d82bf069e1cd417083210b120f8c5154043800624d4061812f02d22e240bd8add124224cc47880431172065c308825111be2b1c4b787df0da6058c1508895063e285a021c003126a030c097816917121cc40bd8add05f6010c12882bf063e0d3a021c003018624844998613115203c40b8816f112a034415486d30fb2289402185ac82270ddc0894197924224cc58388a8825f000c49a80c302f62b74280812f060905ee001893502f62b5c0b4c73102d209c44b588070c82083a0bdc003126a030c0cf88f11202141c097cad705fa190c0fc826b04e604bc0bd8807032e2c44175419f89de000c0cf88b9126a030c49089330d9a01643ec82a5139e22a4308896311bd016649089330d9a1f6445c805911be184445484d103221bf454941d3925213fc285890112320a243ec87df144a186c10986e9125e08342b281f902f60baa0cfc2fb000624d40cf816915a9067e00189350dd224bc17d831f0a6a10c40c38413024609ac403417b89ba048c5f6880682d31cc41388807040209840c382eb02aa046c2b283fc82c30ff4515880703fe09ca077c26105d5000e001822901dd057e34a8267096104ce11982e681df000c0e940ad85fa25ac1828a268087062457640038086000c018c5090a462edc38284b10f3a04dc55087348007010c001872501862b74493891f01de184c46e80310a4e14dc29c853d11fa188c056866102f6033606b836a815b14f429c862304a219bc3d182b3155900c606680030e4a2b7402180c3123e03bc46e84ff124e00c43308133015a22dc01d88fd14ba186c3ef8163112612dc62b40ad91ba249c27f89b9088a16342c38169093e23f452e87c3144a084c21d80ad13d904ce46e84ff124e25ac17d803b088a22dc47e858d14ba05c430d88930fbe058a018c03113da25ac4dc81370636159411140cd80061c9456e80430186247c077861304a2033429c853d0c460acc193834e819b000c3928add0186010c48f80ef0c262c74392825106e6247c07784ff089a09c44f68b8d026603340a8cc230e6904ce128873102a207da077c4ff0c22204422384b3114e149c29b859111fa05c444982a90da61f643eb8a2514de084c1cb80ee8087106402140ef8af605c41ec4043963a000c0218add0a7214f401880ee8087106402141258cae0c4c3864043964a000c39288ef15ba010c39881250c2209440af81f7026611145b4858d08a62fa40b4819f080e0f8c40d86a30c4609840fd823b0bd60b940b082ef05f60d240158893116e079405c8163054e062413687d88267019c08d813306d2107427441f78e6200c413889a300ce25ac40d86b302360804175415f80061c94092825100861cc417e8b1d02a301842b281f707010496001872501862b74021861301e205bc0b48b1d00620494032856503f20ff42d2843680871064021411f801e31ca021c0430a4e13bc06180030e4a2b74493891f11de14dc29c853d0a020c142bc824f11fa188c4aa88dd0c220c9c1a9835505de26e415082dc8087106459280c300061c940218613023e0f041268aa4823f030c30984ef15ba247c46e88ef0a0209444b5837706e6224c08988b7063e047a089c163017229c43ec404383fa030c00187250e52044c56e891f125a14044b58151088e249c30888a70fce010c44982a90da61f643ef8a250c36084c4e98afc8227030c089861302be14341e085030c7e257412681f904d607dc139882482bf2b740188505060a09444b5856503f207dc13582731035044e32d861115ba111c0188505060a044c2b281f90cda19bc0978623162204841918169156e057a001c4190005082604680890ae9000e58e800303a5064e12e846a8007030c25380031649015606b81b5000d00ee27f8be9187e0822001ca2f0005009e364839e8007009c01d80030c221b9c49386cd0fb21f7c3eb8a250c362984109820d17ba0154085881b00a205dc345812107f9015602a86e700761b343eb8a610006184401389270fb2289410987df0c3608345ee87e10f620c74389865f047a064c40d873110720c845c941938b4608044c582610efe18ac1f880610c66064c2d6854d0312025445d423d922e13bc480856d0c8609345ea420d889a0fcc1c2811b0a1613aa02ac0270076030c0018611089a13fc02a82090dce08f4366420989fe1134233416d811a021c43183a1078d015602a8c3f18f21592058c96b0161009e01381d2823f094415f89b9069d00c62228030804f185406180030c221b9c40c887f123e2374477816d06ee0d9c366820d0fb2273c4b1802707fe1f3201dc03b03a501661bb8058819b13fc1048735052203342b2811e807700ec58e42e18606068c12a827a82db29ec1704133860a161c2c6816d02661df426643fd8b460b54006866f17e500ee01d8b24870b16841f9836d0e5e1b92111c44d00ca13fc4f68271023e0a4428a41f7832e07dc111437385960c260b8835685f316841f9882e8077149c06180030c2200ec31986430326) (ReplayFast.packedGroup 6 0xff6006882687f7092c0d282dc870f0e1c03343e38982111c5a243d9826a0f561ea88ca817702ec27d846287ab1bb420c8930822f1b1408b40558a060152133c01104cd0e962a68b5e873f05741d2413f827e2232187c30f073d0d2612f834887a70c5c2bb877087a326d454f841e84cf097c133415f8046057a067c321019d0e9603e8a80827f1c0c09f439f80c222121c7c15d172d0e1632b8bda87031b0c2a043698d9226ea0cdc59903350d9e226887486931b2441d431d8b461dfa185c2ab16a10c0e363879885eb095c50042e18e1e2c9216fc7191479008e110802285bb0b2c30e40258c7a009216cc6a708461122080c6dd0d762d345d983e70cf20402168c4c305a10a760d0898c83df130c5e541b18d7a26b20aac25103da07bc0ba88e503620d5c10f858482031adc22984ad05b205540ac810109d904d615b86bd047a1b7a04ec09d026a0342139c41308161a9a136c2f10e4d09ae37081090991099e072897a80ab0f04287850d0576107c125805506ae0ca40b9423d883204aa119c8b911be2824454410182020f42115ca75106508a61bb88de8437002c10d4223831202ac57a412b82562cfc532822316fa24d2111cb3f02562994592421389862f02106c175006d081e1618b8104a61f0435a897b0b4229d20e9c44d0a120a720cbc6590a1a1c120c2c1a7061505ee1fd859e82d30fc4417412f857e2152096c3eb12cd005e00b8003025a005c001812f0d8605a438f833d06fd05a6361833b0e3d04be00186c307cd00be22d802e804b165416a4017800604ac01286050a9615442a786cd0fbe186c00b8ae082572cd40014025804a000c0958b33025b0334461412b8656000a029c56505a900960b48025123610640964025800605ec20c8003004a03040b48053166a153c2a886e9019a188a029c6cd0fc21ec43eb8a610fbe186c3c887d9139e28944918877102623ac47c892d1226081c5dc820d096a118c1bb8611074a228c60d8b350a4e15c4095856c804b00c40128053025b1ba448f410384b6088a066c67915c1030e32f8ae080a700940018031089a030c29d84ff13da20442728c3f00a60c9409087210cf219dc374862280a7000c01880c10d9a1f7c374861b124e237447e805314b9030e561800302060c940618613004a00c42268a2504261ba44538b350a9e154431183370d5a079c0cb80cd0c660bec26888b6820705a40188b3e819b000c33c832d0492074c1a78353173a040c39a40c3800600c406086110d9a1f7c30d80c3124e237447e8a5d0cbe04bc59a85270a9e2ad4066862281871ba401240538cbe04bc0c24025800611340608169124623e4012853b09fe204427288db187e1b343ef861b14ba197c0978721064a0612012c169000600c449680c111f2246c22f870f0d9a1f6451282130452184c1df822b064a009417d8787129203f41a986970d261a6c1278721018604b42718414804b248c36687d9144a228c60d87d714c21f7c30d8a13102621dc4598afb054a064426882f5004a18dc3a380530f9e1e240108359074a199c2e6422b914628a4018892d1236232411588b30d862cd451d82ab15be154441a87fa84570a9441e4229800600c40b480c111f21b343ef861b1246184446d8a5d0cbe2cfc0b0c32502c1089e439816d10b5088e19a86c313b2222a10dc00d001e1eca106c91b1246244c47588db11f22c4c1d083770786158411340c18a96030410641e789b2079a103c22b1259054636189f08183114c360815104360f9c38f8679040d005e32f867901820034005800f002e29743f2420d88a6152c360815107ce1c7c33c82d90a9605640aa84ed0d82086c16f41f782de16320f2c32d02c1074e226800302a2020c39a847707a6133c309816b037b0b2c1aa41b78dda21620d6c6c30c91067e5cd8184832f0e3c1ea8474830b1134273829108f505ee29d8b34806716841f9803282d32f9c001412d825a019a0b0c6c30e3905462a58b4c825f0cbc2a88720821711640db40c3864a1c8426c894880b307e402c8951100d01660fc827280ab0f04125834e80a306f4525403b827604f413e4003883200ec0618003124224cc49a80590c22015456e86cd0fb228941098b7d12662484494893511be2b7448c86cd0fb2273c09788f10fbe186c293805111fe28e455a81b501ae0acc0c24051926a24cc56e86cd0fbe186c2a4854d14560c8456b820d0cde042c0288806825f13e44b14055800624d45be8059000600ec29c853d1456091c30889330a6e149c19080550da60a841aa834f02e20bec44a82a71171015619088df125223fc1d087df0fae186c5308a3900aa121a056caf10d990166001893516fa030c30983bf000622a449a803b0a4e24844948933103a220c0568add1232016422f812f11722b6c0c882a509a206b436786330c6e18e44b587d90fbe1f5c0028a250c3629842d7820d02a223fc3ff82f50f0905462a4854d02c104be48c89211252095417d88790512074c3ec87df144a186c109843b0942156c213842f15ae08344c5880680b300ec0618003124224a449988f109f21b343ec8a2504261ba4497812f11720a9402c412f8d9a1f7c30d825505f621e407884e10236048c2b2838507fa201a078c2fb086102b600180c30c2624d401d89330a7214f42238a2b01e222a449080ad160e)))) (q (q (ReplayFast.packedGroup 6 0xfec1c340398b2628dc18183290e9100de165804101ee07d401b8601038a0704147806704a20fe416e80390126059c08480bf00aa0ebc106403988860ec43398292806f00e401b40438d621acc1b64039862207d401c84bb09820b2c1288611083212c4021880d0816147a01bc2cb00a202ac01b82590c2203ec13e40378c220b2c02880ab008203140cc89c501ee0b2c02880ab0fba059c0fa840d008200dc1be812f012a0eac208412f81ee0144055812f13f103ee02880ab025e03dc16587dd068227e2062c0f705961f74141834b05b9014601c84af0976130426280f7059601441cb82510c2e06d451d8add018a23ec3e288f6818b2b7406288ed1262245456884f914c5031606287c511d1031636687d90fbe273c30d84630ba60312028c051017e07d416580410c2209440f682dd02ea0152028c1f501f601441658041081a18441288439096a0f6a0fac0f7059603240b587dc81f703dc02082cb02ce0424308825105ba09dc194822c80a30b2c0208051017e002c20682450c2207b42f584430699014630880410596014402ac2cb008229e403382cb00820944221861707b60df401b403981ee0b2c020810d01f60dec05f816709660f7c02881f500720dac01c83df01ee0dec0b3804105960434065860100aa0714007862086d718444f183dd081229e4033403981ee0dec02082cb021a02fc1ef816700a20dac01c41f5892a0eb40fa43df81ee0104165810d017e1844165804104a210fc0f682dd07be05d41d58036896701043f98041059603dc1bd816700a229fc15c836b096501460cc8051001912ce02082cb01ee043405f8037011d0dae1b5800e8573155c168855a851f068c125861105b907ae209851e81f70b2c064816b165903de30880f680070b4400140f781ba03ec165804101ee12fc15c87450756036c0f540f781f60b2c02080bf019203dc2638a75051e0f741d584b30e89131e00a81ea851f29d41be89b900ce092c14741c5838a09140f643b18762104621c83da869b0f6c149c4110d4103ee07f82cb0082094430882dd051e26e40cc80fb01b600d41be80410c22110c14983da851f07b4147834c897f0b2c0208b2d07be0f740b58409081b26e454a8066852704bc165804104a207b4129819501b6070c3a283ab03d700d40dfc199037e07aa097c2cb00822714097804105960a4c084412f85961ab413f81dd025e01040b381c3012610e425a83db085a103225ac4110d4d0b161618ba080ab164c2fa82c50b8a1ab402a422991e208a4490439b834a0e6a256c6c3023d127e007800b001a1fc20dec1670379125e1928988891b048424643ff8ca61a821fec59317890b461688b3487db071c54643d98b2a26c21dac39b034a019a168c5510a9e033420c81b78c460b440db40178bf2005a0e4c6c30676072412e829e85730ae402084b2848f214c627884e83e3091c0f8437b85962dd2168c6c3093d0a164e083c8800b16ec00240838b3a020c007422d82ce2d9206fc44d01bd086e35b832b056e02da109ca051065081e03e807704c604ea0aac211040904ee24b82ec820326dc015409d806e00e42f44083876a251202ec8f111be22e4454889500ba248202ac5e90bd6178a015c055005612a44d9402b80aa10ec015402f84c62932015c6cb07b20154015825505f60b0c13e831f05f625241a88171013900ae18f8055102a00ac040807d01061af415b8101143200bc074402b80aa2f2401586bd04b60adc1098a19052e027c36a402b8c1e0554168802a826b18f42ca8284821f04ec1ab410193660c7c15b857b06aa124c1168b8281830294090802f02ee01da052c07d00fe029202ac10f0d7601542a580c10201047e192871e80ab01545a4810f11b2043c02a81350a9a152435d8453056e2f244698bb5040e047c09ec249064e04f208fc3ff023e0ff400c8803182e11a410d42bb902620fc43b85a881cf202c41b886f0b51015618f805504b60adc08784350926114c2f08181039e08b411882ed01fa0d5202ac10f0d760adc50c80e7063e0dec249825b086a114c15d84ad0326024c4b283ed09da139408d80550a4a102c20982510c1e1a9a259c247038607b2038c59900e104ce09982ea87ab039c3a243a584c230a215dc6bb057612b41d286bb057612b41ea448d89da1e5c27343d58a921534246809307a90e962a4854d001a0e92256c25b06621c021f3c50f07821fe40d285c2841f038453b413d86aa0d3c09e8172821f1b2c08783e708322c74365810f04b60c7c0588641041e1af415b8299092627844de89b303de073c306807901b6132209fc13f0f7511ae1f88b4f09d50f9e35b843707ce11ac24f44a78be6201a163c60b058e1712250c5c7000a170a24fc0930e8a096c4e5449798ea0812249c6bd04b60a5a245c36f078911de301811088d71544233c3390e3d065e27b819712b90f5635e825b152102961f980a4859f168402942cd8d7a096c14c86e3053d07be2d0894283bf0fc40ef805282231654618410f87b20f52041c1ef02e20b3c2618bf90c1e0114088810f01b61d140698249064e020a0aac2cd02aa1fd221dc60d097e2f1a1ecc3d9083210ec4668b7d0a9e154421b8858887710ec16944498dda301a21dc54f0aa210dc15b832b170510de35b8a8287fb002c00783fc87ff002c007800d0fc9) (q (ReplayFast.packedGroup 6 0x1b1c6168c2b00ed04f627c8aca8233046403b412582ee28844c540dd84c2098a06dc00b12f5020e06e80db0105016e1ab834f029e016a041c08300ed03fe07f82d100622c7207fc031008b2e2c022892c816f059c49786f5121902ce2a986771699011637a890a8063124405980450062238c37c88bc81670c7c09f405f8b020bca022c2b7137a02dc3838705008a145c20f404580be26f43068045176a0494307845f056e17dc35e82670166017401880b7111a2ea205bc6550d2e107c3258356808b00c422f810f056e26cc4de860d099204f402280ff016e060c32a8697083e0d5a05bc2b7049226f4018813f06a20d5420f86971306279c0844045827a0adc35e845f006226f42fb860f008a1c14208818308162d8c05b4045936626f4306845f099212c40b589bd0d2e0adc35e845f0c1a183c022826b0f3a0d5a0c1c45f00621c1c3828411067e1fa209ec9b3137a183422f84c9006217dc15b86bd0c1e1a2c4468183027a19b40844183847608e412480ff052904f600480dd065202da092c9bd0bee183c3b28437166a2b84017821b0cee015208bc15b13b1043e03280610a3e0492059c30b04a6043c059853e806326f42fb8031005502a6054807681c704e411f82e70306081201ac0e3006904264c988c90df2241a02fc6030c9e042402f86a90dbe0d1c383405f8c9e180c02f401980321c12084c64f0c061a9c084864f0c061a9c35486dd0e0a1c1c2bf8273028a0b6403383cf043a24e2084caa30fdd015e03e813c805f033413b401b8542225c15388870212227c00d844b0e52038436488a9069a2cd45418a8a8037042444b82a7110e0a8400d889905a60cac017889b019a045c02b402f8d860cac23f843d1669006e00d889d04b60c7c0178c350dd6229a017c109113e0c7c1508897054e221c12d84351136006c44e802f0d8e279406b80ad08f900be00d889d030e00bc1008456805f006c150802e830f07fc22b402f913a073c02384648037225c153888705420b44169889904b60c7c00d801101b600bc14a82990462126200dc2d105a6226418f81fd003610c408d82d7030e228c16886ef11510b5e2588565114e1ba4451401b85a222a416988990602006a0fec2d111520b4c44c81fd0035085e2098023042d061e0c3803305ad0c6e3618b35032a0866206871c8213225c15382a1110e05c4084821905e7116c2bb4219910e05c410c835106560c7c17088a88433229c443810904320cac1794219914e221c0b8835504320c14375889c85e71b9c454410982e20924179847900120ca406e835106aa0a5410c8495098212dc022810902820c6c06989e50022126636381ce892b05c440489fa88f305c4220858d0a72151443242f382e2092417980090882163429c8545113a119637888a888b70c4c3e344578dea228a22acb8f0e190bce0b8832905e6145c4c3424984922a9a13bc6c3166a25fc13b444b913e1ca44548b3506561b0c21ec0cd15c219c433b8055016d10e60b882c1062227cc1ab830f049e12c42bb829c884b05c42608590853b0c4438641eb8e1207ac38342778a8a0022068c0150b320a72059c27701a1002e06d80b3001601da087c3110962195c34b810f16a510463828bcf0e0d09662c98b4084af095c12c8076880f1514203440d885e0ae2163c6a90d5a0b1a204c5950c7a2f321bec983081e0df2203c5470011098e131807687f70a9c4f08932803b03cc07a809900390fe6336866f00110f7e4da8301119e11745d742bd8be20af434043d58d722eea1dbc32900110ec622b845500ed0ebe1598a18875b0cc434343ab8aaa00221ccc50b0055085e17382170272019a0b9c2710e6201da01dc03b02e50dce22c89ee81df080407742bf8b36101c2128398825f019c28f824b06e501e622d845900ef01dc03c407b857e2e844dc812e80f301ec03c8008873318642f1438784522b4a08ac11509d50e0636381c70bf60b2a1bfc5f70d722ec21bdc6750ce60022179c41f06a10b2e2cd8c668593166c37241b7855e10d204ec6c507da02740e383030e92056414d83b70b69024e16589f680bf1c142e08019881e1fba006c2b104f9002e41485c080130024006800f0016006440d805f0ee900260048a2b0dde127a02fc00905910066179800985ba0dfc00c86d300121f6200cc74501260dea004c2d110d200243758622801328a4512800f001a002c0db87b305ba0dfc004801900be305c152843c80bf003c006800b00bd0df63228595185d0dee150834c836f06dc1688869001e0034005864f0e0e0c0437c878c80130024515800f001a002c4b2831f0de61e321b5c447101d00263a2809300110d7639286cc869b0cac14a43498d7217dc3a943418972287216ec745001e0034049800b0d7a0adc50c82950f1a0cac164c6f314550a4e47884f912690a3e12985c483371aec164409d86060edc0e385f50d8a164c3fb83ed0692027412e83a703360f52146c72b0ab21b32122c023028a1684207835d0732019a116c033094d088e1688be7120d084e43382d1110508362268980813720cc04d821281a303440a1870c83eb17dc0f6c6b9135907060e1838082cf1bbc3788906825f0a3403340fb88961aec23c8a4f0136004c4c88b21093103de2e8890c818b1cdc485891709e223ba04ac22308c901560ad82b880a3) (ReplayFast.packedGroup 6 0xc14480810112660a3456e80050b81002e16880a31172036415086a90b26002c4998b7b005612f41fd8894801716642cb85930d621abc35482d1014622e406c82a10d960a9c0018895001602a414d811901b6172405a8051000a2a6427f8adc81b70b4405188b901b206940ee827300cd036600688a9054a24ca051c2a105a203b417a80f7034e003445489330552028c06c80df112a008c137840f0b821aa42c980da81ef2a6c1418023094103b615082d101da24cc006860b058e1b7a076c14305a21b2c07681a10352069c03388a90826103c15480a3112a01742e040ed82860a84076827b0d62182425040ed8d96008c250859300062a742e440df9372036615087b8800b103c00282d1054a22a406c88f10712240427f824b0ca60b6206cc36f09de2d6205ac2d11805028e2f780028137048430f40978bf6000a04ac2570d6901d6190872307d602c202ec597017d00ee03c8145028204541f980a8801b2f24006803b097228ca01dc921115200ec45c8191001a028c48c88f1006224d45fc8895054601d201dc00d00761ae42fe89ac8077003446c800d17f20b0c00686bd04a600ec1c88a15068200f62af809a80770b0c194803d104200ea01ec2530d7a0b0c14d897b0abe12e44ff400d81da08cc02e88b905862f240fa86bd001a1e3c4ca8a39036a26741c88263065200ee074822a801b017445c88a911be028c0768233179222540fa892904a624641618095058a23fc1d0803d078e0f14219836f13660eac07f81530652159433682bd00760034033846f07ca105204ac92111be23fc478822901ee02543d3405d8466225405180ed04ca025c02e88f111fe237c48c83df126a04f43cd8a6104ce03da04bc0ff071e025c45488df0466225401e80ed11fe02d43c98349091611da05ac77b012e16544548233112a0a8c132863d081211dc0c4882d07060e2c4cc825d079611342f04097915208cc44a82a311be00f4441881d124206440188935012e1ef43b7877b03b6075c05a8741044a18dc31c80d8812f237c07688ff1152028c119889500620d2449a82a304ca00f448c8a1f0f261d2c1e383c506de025c31981490a4e30cc5d385670dda03d407980df04ba02ac06b81f9043a254435e8c2b061105264db88df01da23fc5608928812f237c4548233112a00f4051891901da23fc3c9892100620d241e38a1f126a0a8c13280970ad603cc06b86bd056e286412e826d1459025e3a588df01da23fc0518349012e2e9c240409791be22a41198895007a03b447f80a3123224843c98af9073a1ec450f83490546220c40e844d06fe24a43a089db0f6a1af40b98c2b0bc2265427785a10ba6052404b83e886ff1ae42cd86b504b6276a1a4c39707420d2449442b1845a2c64480423381da028c5df88ff11be24640188bc9126a0e1c3cd8a6106fe03de494802b01ed03b65da803112ee03b45e4822881db0adc4bb80a3029e23c448c88df112a22a45e4892108d223c435d88b907aa0f8407640fb894627f41a680fa8147319415889fd056223c40188935087600ac48684f5014608cc4908603178d08ce11988f08147028c158c8f1006224d421d88df115212a426188ff112a26dc494802b121a1af427a83cf117206c4158860301da248411483e18312275a1e7c031126a0e8427a82b70d7a0a8c6028acb04ba1e6c50c8a6114d90f2e315862f08520fd21ddc2e5076f0ccc198800887630404432438f806224d204aca25139e02542d741738d7a096c0f7844d0d7a17846158173024607f4275880500120e3c1e543ad8cd218aa19ec33d0266139c275842700110cf60908974841b0834080400d84a60032048c0650cb20242103c40708ce00220e1c20703850cee0538b0283cb1c6c0f2840682cf059c19d833d0012101c35b89528437223c05c88e282cf059c07f40578bee0adc02b821b166a2b842178054875723fc4948391142a06d406b8c7c87530c945d9435b808206fc22384c107c60f841ad80bf051604321a6c6bb094627fa166c15705990d1e2a983aa867f094422387d0861b11040a942dd88820eea059c6b7086e02cc44882dc8613048c05442f3866e101c38d42e3865606dc0a642d78a9a152400442d38df60672164c2510d410af64dc833f0751067658e82d10089054e19383b680771af40fa825300ca0c34127823715d2067401d897b18ca026a050c0a102a60042050c0a102a6049a149c6a917850a362fa800284d70ad4184409382e2024a133c6b9057904fe2cd813e84c70ac41298297133a0564410425d8062097212fc171056a0d52084c25f021109764668ac505a221220bdc17b0a65070e1d8808f04ba070c2a1414d84a20cac51d826314b20534505426386560acc1a74039807224ea12fc2d1169109762558bd6845b0b44116405985a20162041c0790105092627c828c8457095c115420f85a22d5a103c25d041d047608e8206847f19a4164421d85c603720fec25b075906de12981b6835b251c06340d3889e06b2063c25d01a501de0638076823b047403b40e581ca01da05fc0bf00ed048e0918076814f029c03b41ad88a201da069c25f00ed025e04b80768027004c06941278026049a008c011024d03a600880e8830f06b413b41839216245c29488fc82d7037452d41678d6e2ecc38e8683080d053e1498918827f))) (q (q (ReplayFast.packedGroup 6 0x1c15d808b010e12243df896f0e7e1f7c60081d5054206d4363829706560d7444140ed800e012c026806900d601b402480df01ce01640c480bb009601b4026806b009201a415d8c0101da1daa07bc8670a56220a076ca25091202f206fc0df136e21ea06fc0ed0d8e037a076c0590312035206fc5ef00b2164c15282a910a6212c0d4819507260dec55186510d39026e1528191090a28c46004059800e016443f804b00da0134035804900d2026a02cc05910a626dc43d80db854a012c036804d00d6012403485d701ce064406ac9a7180102f6018887e81770a841ea405980b207d443d405980960134034806b00da0124003805910fe026e37482ba812b1b44511884a80b332fc05580870112005c188827b0582290c425401785420c4413d40078d8e005c43f8007013601640fa887b0b36021c04680950176220c36687df0fae1e445308753072e0f1c42d82530766218c49e88670d6a01e433481cb0bc9025643586cd0fc21ec45b582090a4e13bc27984f910ce217c22682710129013e02786ce80b321fc0f6887b0e561c9402c409b813602f45f0886e817b02f4429801710fe07442d380db0d721afc43d8883054a03544df824681b7005c43f8007059606d405a86ed10ae096c50987df0b36125c18f84311106035443d820d056e286406cc843014102f605e8215000e1b1c165818b01b21d8444140d9802e01ba06ac2a5132d02f6334801710fe166c05e80d50dda215c17f8314817b001c00b887f0d5a1d4c05e836301ba1bb442b40d5800e19a400b887f0b361bb442b82eb017a18ac2b280d502361afc43240d58aca046c15f40b58322022c04381d48137166c0e8882d013606cc10f83ac813707444168007022216fc05a404f937e300200bc0070b3619a431f86290d3a100420f8b60800f026c06a804f05421b1c2f7859b03a20aa4152884b10a60c44185830f04a609ec1438195028e001c00b85dd1101035602786c70bde035404d82a9054a212c4298253032a21fc435872b0d9a1f843d88b6b0412149c27784f309f2219c42f8787033d035643f80bb018f1b9c441404f809e026e2fb887a809f1b1c04580870da61f7c509879103b206d4027407591061c9443f4059910602ec435404f8b36021c04686690bf2307c2f640178b3617b433e829a800f166c2ef81cb039a02fc00483ef0c51000e37d8b7d15ae2194001804f00b2001c06e807506e2035400b830480b31bec5be8ad700061594027c8650a0a046c17f80ef10e2031a00bc2fd00b1001e2d083f300662c64182400381b223c437d844910ca2b5c5be8005126624640a78007009e000c3668b590fb21f7c1b78229139e186c00b84630156096c432807506e208fc06a887112521494221869d0cbe0fe42e68323024203040ad8397021602a203ac3eb01b625ac03380750136239c02c40038006009409a803301aa28ac06e83eb064602c2027c6fb15ae2df44328063009d001e0028933103a211c44186330c7a1594490812916122d64124837904160bdc0c6800681b31bec4328ad716fa113406c85650a16046c17f80c681b303642d085a30246036c06a8367120225ac02c40db8b42168c09186b10c4e0fac4b582ea81b3036403a80db07d60fc44b5809b0011036e1b882b081b3037413083f3056103561b8822c80f7113413884e504ae0fac03d40c789d60cf41f980dc81771afc33d81e4816b166c1d640a393821b3204ec52d10c5020e36980519382089a01cc7df0f222a1a006c2a5054e213c42582510656097a005c253011e2b9c21a40078d9a1f644e78bff16b202ec64740039792000a002c9e10019000e00283050072000c329824d08461a9c15981530b060d52002c039016a0b444998003000a13bc48c800b00a2001c2ca8b1c80a30b4449a8c810fb2273c16888f105a224d456b83d908c100e605a82d1126624d400284ef00722b7436887d9139e2df456b825b0b2a04d40128a2b0666048406081770a4e135426b836105ae015447888ff15a62ae44b9836f01560e5c1b680a8801702d400540398a0a182416884ff11e20c1400180b5126a00e4467805111720bc4127842302a622a4499824f04be225450d8a290fb22bfa028c501060a06a411b4039860a000c127831f05fa317a001c5ef05a2000c06f800c80170b4431e8b1c800f2404285839a800b028c002814305a222e406c82a10016036c0288303085a071c181809d0bea054c01c8193000e06b462d80f90772071404140518016036c0518005028603dc150811506ea1fb406382df190a054a005c00502860b4405188b901b21aa435e86c712660a3408a800b01aa004c2e080511531036e002814305a2028c45c80d905420fb408a8375018e054c05182d1117203641f68115054200140a18375018e03dc07680da822b0b4405188b901b2037c0028143120211cc0d286090b91031e06a80130516031c14c40f7889a0dd403c40ed85a2028c45c80d901be00140a184210c120b2206fc60b0005036e002807f063e0a4416880a3117203641f6814309da08f4202841d00ce092c1ff400585a2028c45c80d9000a036c49986090bfe0e6206dc00505a2028c45c82a7112a002c35786b10b2e166414580a902321822005c2d1014622e406c86cb051a18f41f38b1c800b0b4405188b901b2002c25081a50782) (ReplayFast.packedGroup 6 0x1cac005884b159e1f843768a1f0f62215c079857304120c7c06b84f30532084c364809c80171cac0068089011a010436888830fc21ec42b98209009e13e442f4001800e213c036806b00d20134024804b055a094c000803710b6002c073807310be31fc3c3831110ae1bb443f400b810e001c42782ad0002002c435803710b6005c3ef8791011a0f241b7825313ea0f340844017801a001c42786d10e5600e443f4001800e213c00680870112212c013886b000221bc0c280ab01ea287c3f08c8113a221fa000c84b04ca0034043806901120124000885b005601cc23f86d30fc2287c07a80f3003a02643ac802c8003212c1298007109e0ab4006808700da01ac034804d0112012402583bf007a005c25286d300021f643ef87e110c6289430d8a1f01ea03cc04c801e802f001c42781c70d8e090424d815909b6005a000c265001a001c043806b009a022402486d30fb21f7c3f08a250c36287c07a801d01561d5c3ad827f0ec61da40c485af004200041d181bb0ba500f6013886b109600340438089007a1f643ef87e1144a186c50f87b101ea03cc057801f10c600fc294852d042500fe044808d0ae615bc39484f10425007e034806b009601b4024804d000e213c06b849b094a099423f86c9005a27743ae875f036a1d9c3c185d3007e00041ac801f0b5d00f6013886b000e213c156800d190200f443f4073801a021c0468377050a1b4a015c84b001a001c4278087011200ac24d80d7148203ca015c00d0105005e003884f0012054c503400d801a21ac003884f04a200ac42982a71096005c3948883166a1b0c1958a830e3a06f4028c3470819005e006886b0056214c153884b00a221fc02e8089011a005a02ec06d00d601a40268049011a012c2938b3511061ca4296852b009e218c433885f0d9203842298c1d08ba127425780e7072e216c05183c280a30104063404f8a4e14b45ec40418e1e1bac10940398622192c4f9402b80560034003884f05c6094c0a6832b063500ae4418007109e0a84006802b007a21fc43587290112023401c84ef09e613e4433885f05121f8437487b110ee15cc293807a8073003401c886a807b0944185831114fa0d5c1948a448057220c006886b0e5200ac02c40398e720822015c007109e00dc42d806d00d601a40268049009627d43c380e70056217a006c00d10960a9c4298027800e213c017888300de0944039831103462ba42bb816f09620a72006c2a10016214c003884f0126003418f80591105002e0058171000e213c4f9802f062201d2005c007109e002c12980270d5e013c01e80390982184402081bf017e0d7c1b283dc8073001c427803910de0144147404f8cba06640694027800e213c0058253004e00f4027803910de0144068805d051d0146003884f0bea0144366404f800e213c308800706b6213a01ec007109e002c431806d00d601a402680490096061407380390982010408680d7000e213c4ef839706d500e642f885b00571b341bb8038804f032c32e81a30a21002e36481c2800f001c431802b10f600f4044808d001621ac394852d002f1ce42b9400b805621ec02782a9109605c415288530542002c17d8a508017016401e4007805621ec02782a910960a9442980c9054200f4387800703a2023c005802702ea215c00b8448810b096c4ad404f807a01bc0278853010a0f4c4354085807a00ac43d87290eda013c4298311010e00ac43d82531802062401e8729011209ec14082af01560252039c25306222c2a027c1d104ca013c3ef87e114261ec4123803d005621ec039886b0e522fec42b819710ce14ac5b54073807a205402cc6f310ad013e01586d310f500f601e887f005621ec02782a101920a94154885310961dc418889c70e0d013e01e887f1106124442f8213009e21ac278802b10f6022404686d30fc21ec40f0856e807b00ac43d803d0e5621ac027c02f110500f6015887b0d9a220c015887b0fae298401e8853009e0aa44258a3b01c22cd406b88630a4e120a027c03d10a61f7c50988830116021c0ec81b50d86094c039403d8fbe284c441802b10f6022c04382a50dda076442b81b5066a096c361829f022e047a015c0bd000e022401e8853182a216c0278a87044e0dbc5da80fb1096217c01580b910ce2a140428cb4809f01a4035804b00da0124026803d10a61e54376873f10ae0adc5e4831f0926039c0da80b4807b1bec034806b009601b4024804d000e12944de860d10b600f418f832b11060164431816d009e0e843c781b514c2267449e80d710ce121c293812a80b30d3401586eb10cd00f6034806b009601b4024804d000e12945e489bd0c1a216c12982c303a20e4450a81b5009e06dc1a6803c809f218c0b683a114ce1e3a003c0d510a60164025806d009a01ac0248069000e0aec0e889b710f6013c073809b10fe036c0bc81ae809f016435986b1009e193c43f86ed126e215a027c5ef01aa26dc43d80bb00b21ab435881d117c606240bc81ab009e019406f87ef10fd037e395872510d6220c33881e481ab094c02c40bb80b2032405d887a81930a94129885280b3037c076887b00b2214c15289a7189d016607c887f01be03b443d80590312035420c831105420aa44e1884b0196032421c81ea81f3012c026806900d601b402480df01ce03b443d80590312)) (q (ReplayFast.packedGroup 6 0x24d4562886500720fe4035800907e2262c03d846b007a23f44988381124e009448f825b15e62b6401d86cd072e0ef43ec87d7087e28945308b390906035c04382d50d0a18cc2ae8020810f2b1435483ae80f7046c1678122807b01e416b8a1103be1684091403b806224c449a8af311fa2b640568480807300c41c0892704b624c403e8333007a048406082e702ee31d4293853d02b60b5c03c8af3007200ec47e8c250aca019c207840b004225cc24082a10f520a54149861b036a18a432f85d4804300c403c8097072e0ef4085802107b602a408284ca80d707fc19881f0806300c412e86cb0df21bcc00382d10009017622683b708d60fc4283890109da25ac0fc807105d61ac40b440318d7a096c018805d089a03fc5bc813f00d501a60be805902fd01764db825b0d7a234c02e80fe806300c408080690dd6001a022c25d119500160028932800300042d84007810e0c7c022890b00f6021c003810f060207ac3dd8b610c9607cc0714087975224344c98222805700ac630407b808a01ea041c31116c101ee248890a80e704dc008406382ae018a036c67102a1016e12d83bb00b3016c176400780b2001c036868d0d1e1954258841f0a3205bc1a9858d00e308ec02fc15d085e0022003c06d000e242404188af00be235419f889d054a111c038870d084a0bbc447849111c62684558407189de144c2bb88e30626093c04188af000e24244cf826b111d017e04188af000e2424039890300e2242c043805f113a0644044851300f6238a044c083115e01cc481805f113a064400380711216021c484870d05de2fba02fc07300e2242c043890301122414003890900b2197c04188af00be1c34177808b0126223c0b187d90fbe28a430d826914ba02ac10d830711e5017e04188af000e2424277851300be238c089888e811700bc18f8ba91219021e04188af000e242415282a7113a223c049817100be054c22a8086811301643348671016d021e5138b1680e701c41e8890a80b30164036c0711215016602c83d11205016602c8073011201b4043857d0d320d4a036c08900b2001c4848083115e01b43868633096205bc1a8835305420944535889c8113001c4848083115e0bbc20f84450caa1a8c128889d054a2fd2039c073083e145c22286550b1a0d2c351407380e6021c25886990ee5021e222869f162e1a6c1c6407380da1c340fb84b080bf144c28c85770a2e0c4c097405980e6017c02c830d0d4618fc05b405f80b20c94197832d080e2304004805f08820b74352806d02be1c2202fc6ed1215016602c822f08821a6c34c80090d3e0c8c422890a80b308bc02f8407063e016202fc3450686163c2c6805f00e701cc485408380e20f4c485407b82621b4a03ac31f14f901ce18f8844808b1bec02286fb0c2a088c43240718df62e2c0c3886480df1b0c10c8b3480db0e142bb406b84b600f422686bd074a0fe40b98b79073201ac480405d8d7a0adc18f805d05320a5c17f80a102ee07f40e7406980d20ec40348935136e1af407f82e110c2096c0b9803d089a07bc1cc890107f230ac035c56503f2048c31681fd07e20022034c9bd0c1a26f40b380b311fa0b440c185f7124e0ef40618b3a80c701f419c813a80b704dc0504059975e2ea44674057854a1bfa003c0070446015c45789e1113a018c44782a31792240c0c880311216001c24287bf13d6266412e805b092e0162031cbc912062fe446a800702ca238c1bb8167006203144f0889d00ae11b445740578062242c00381671792240c0fa89050362183446a8057111e05940cd88e3018a23cc4aa82d30a4e299202bc0070362059c4f080eb00ae02cc003405d8d7a0adc50c831f01b210c2003c6cb000e219202dc3a904b9016619a8a55085e10dc081815b0599010e02180dc809f020403e82b8809b050c18c827c809712c4386851d049e016a024c5a30c5d010621086a0807b010401e844d014a0fcc2d08c25120207e458c82210ef1010601e8015024201f412d8333027500fe0fc8242807b048401e840301ba0c8c63a403d807a0374226815d02b6079c01c8c24807b113406e807f091a05740f38c2507ee018c09082ed023a05f443c844d02422a8423d815b02ba00f413a8294807b11340908aa108ea11ec0ad815d09fa041c14a403982420b9c63a83eb02ee00ec033403780e205ac08e402d80f2048c275402b8a36147420f8bd2800300043a3402787f21b92010c61107ad007e59a80cd068d007631f870700620c0446584190df2001a00bc611131d001e01889088003000443d800713c2213a006c2f3066e19dc103400b86021ab43dd82170e0d0006036806b00d20134024804b0002096c42b86ed10fe002c43580290dee0aea005c00104b6215c00686d30dda21fc00b86f90425000600686d3003a220c005886b00020c7c02c40018fc2287c037800110a60034003884f010e0224049884b01ea02e4248885e803b002c4358007109e070413b400b801a1b4c0068087011202343eb87e114c2287c3d8800b01ae03cc42580e110c611f410987290a5a15ca005c00b10fe001c42782b3002e220c3618a68802f1f8439487b10112023400b884b00ba15ca00bc7b1143e0004429800d010e022404680f50ae602e4293885f166a074c07b400b800e213c159800110a600340438089011a) (ReplayFast.packedGroup 6 0x80030052001c37880030dea00ba001c00304a60aac00280370ee2266c0268413004900161888aef1742012a001c0030056000c005864f003200240038013000a0cac63089b50042107c207809100462c12005c003003e002400280068013004c20d8bb706fa107a002c6f10019000e00980030012007c005800506020c7c3c0825b007206e400380fd001e07cc1a9824f040a05fc1b48011002a16cc31986d30fb2289400b86f11171005e37889210e8222a2006c6f5125d002e32d80058012007c0028006801300240068301063e1e0412d8039001600b415a809f01fa0a7c0f9835302fa0552006c10900132f9c003865b000b1bc40194003803a00340138005003e2cd400486c306561c74217847f0036015437b815700060112009c013005200ec0844013802e001c01d810904a20074248808317ce004c47888b912320fe42788329037a00d200bc03b00620422009c0290c7e00ec12886a3002e1e944b6894d0d521ac42d18b6100260c4c101403b85660c0403a4027803a009a019c6f9119d00c631f8032805b0c040184007805a195c2588007151100e618f8c34801f11c400740378ee20c5c00340198bde164c00c8258806b267c44a402f805e24ba019c6f10059008636186b10b2e166400f801b019a073c01a829e800f001c0104031863e0b9404280cf069e05fc0aa40218042019a016c7070e0a008420f40278dde003200ac06100290096269851e8023134c008402389a62d1a003c50f000d0086286800680071b0c19283af04b60a7c176817d0462073c3d0800280370cac0374015828a038a009c3270f3d003e00d803111490036018892a801300c447d400380120cd412d86c305a2000c03e800d053e072411881cd05ca0bb419d8137024d003600182d101020cd402d823515c1000e0018161095a056c20380508007004c361825b066a0a7c00186b50302125c0e740038d86096c19a829f05a200340e7817d00060bb40ab84ac801b096c19a82d1074e04ec053800f040a0b9409b800c801f0cd41d3825b05a20184006c12700c601b2004c00f04b60cd4361829f001a05fc13c8231129e081403280610422096c19a86c3053e00540f183b50d5e165c01b80090cee01040a8400d84b60cd4361800f053e00340be823105b604ea006c00f0026007c361800d04b60cd414f8021002a08e4027815080431b0c12d833505da0b4400181570e3d005636181cf0ce20ff42f7815108560e7c4ac40138d860eba007c33504b60b44007805905c9003e007833504b61b0c1688013046a0544179804f01ca123c2cb81e8802704ec10280610141003e19a825b05a2004c0fd800e80272adc001400f895a096c168833500d2011c0ad8347056a03a2001c2e500e60bb2000c19d00022194335800115c22192000c2d1158a000400180dd024608042d1800f0c6215a41f88394801f0b4456280210001000e1688ac50002048400183f905f1000e22c83f30b420b4456280010242046c033800309ca0fe4096400385a22b14000811b09b21594019400185a22b14000800306e60fcc007400380620b4400080150dce11641f984eb060a2b74001400180620b4456280dd0046004c17382eb01de07e403c833d060a2b7401280270001009603c815d02b213b40a580a880270b44562802300261b9c01882d112d6000c1f58add13161404016401380460b44562896b07d6262c009402385a22b1406e802307e218941db82ec80470b44562802509da13a403c82010092008c077402580620b4456280dd004a10bc0928079005a13bc182890115ba01c417681ff05ae0154054803d004f1b9c001402583f231d4175823b044218bc357805f09d9003e17c842f0b4207e458c822105d21de411d800e804304841fc400185a22b1400a80dd00020c74091801280032b140a28139026603bc0008008802b0b4456285a107e6008400a80128043046c090802680270b445628013004a00fc010402580f211ac27583b707d60fcc06e80b0804323bc1688ac50042009400083b6804b00c41688ac501ba010c498894905ce22dc17785cb0516224a010c2d1158a16841f9837300ae056c1db8025001d004e1688ac50076014c01f8021028600e40098255008500fe480805d0a0e00fa029c03b00f20b4456280dd008602a401c890100ba31d201cc4ef00a5008603c82d1158a00e41688ac504b60082012c1ff0e46104c121402185a22b1401d8057076e0dcc021802105da07fc16b4021806200ec03c88fd05a22b1449880a90b420fcc1b9852700ae0edc1738949048a00941b6874b072e1f84010897280af0b44000405385a200f2021c03105a22b1456e830500020edc63a403d806223bc49880ab08c6273c3ec8ac5157203c4010c031126222dc3998021003500ee03c82d1158a13ac1f583f301ba25ac19e403981ba02a2012c0790a4e135c24083970216010c05440018062219403c8ac5126a2bdc498881900fe020420b866d004a0fc401e846b0072247c27688fd09de229c2938539041e245c36687d90fae1f8451289cf14c21ec4241856d01ae00ec02982d50d0a04a431988ef16122b1c0bd818f000100ee01889310d62168405480ab08c6015c4778077116d00e649a8af700432194562893500720fe4035800907e2262c03c807b004214e427640218062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h52 h58 h59 h61 h91 h96 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3916,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1048,(R u70 Z1935 70),Z2683⟩,⟨⟨(R u71 Z313 71),Z4012,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1320 u122 122),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2846⟩,⟨⟨Z563,Z4132,Z563,Z563⟩,(R u96 Z1511 96),Z2357,(R Z3184 u58 58)⟩,⟨(R u65 Z834 65),Z1722,Z2474,Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3940,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1103 70),(R u71 Z1993 71),Z2736⟩,⟨⟨(R u65 Z405 65),Z4042,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1375,Z2251,(R u120 Z2908 120)⟩,⟨⟨Z622,Z4152,Z622,Z622⟩,(R u96 Z1562 96),Z2379,(R (R Z3261 u125 125) u128 128)⟩,⟨Z880,Z1754,(R u121 Z2531 121),Z3713⟩⟩,⟨⟨⟨Z187,Z3970,Z187,Z187⟩,(R (R Z1187 u32 32) u56 56),(R u120 Z2045 120),(R u120 Z2782 120)⟩,⟨⟨Z451,Z4081,Z451,Z451⟩,(R u96 Z1413 96),Z2267,(R u121 Z3037 121)⟩,⟨(R u70 Z676 70),(R u96 Z1616 96),Z2414,Z3341⟩,⟨Z928,Z1803,(R Z2588 u122 122),Z3784⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3994,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1260 121),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2817⟩,⟨⟨(R u91 Z510 91),Z4113,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1468,Z2315,(R (R Z3101 u122 122) u128 128)⟩,⟨Z739,(R u65 Z1676 65),Z2437,Z3437⟩,⟨Z984,Z1851,Z2632,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3924,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1073 6),(R u70 Z1944 70),Z2687⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4016,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u91 Z1353 91),Z2201,Z2858⟩,⟨⟨Z574,Z4137,Z574,Z574⟩,Z1516,Z2361,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z845,Z1733,Z2483,Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3948,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1129 7),(R u71 Z2000 71),(R Z2747 u125 125)⟩,⟨⟨Z417,Z4047,Z417,Z417⟩,Z1395,Z2255,(R u121 Z2936 121)⟩,⟨⟨Z633,Z4157,Z633,Z633⟩,(R u96 (R u91 Z1566 91) 96),Z2383,Z3270⟩,⟨Z889,Z1769,Z2560,Z3721⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3978,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u120 (R u96 Z1198 96) 120),Z2059,Z2786⟩,⟨⟨Z459,Z4085,Z459,Z459⟩,Z1417,Z2271,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u7 Z704 7),(R u96 Z1625 96),Z2419,Z3375⟩,⟨(R u91 Z935 91),(R (R Z1825 u44 44) u52 52),(R Z2593 u122 122),Z3810⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3998,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1292 u25 25) u58 58),(R (R Z2143 u44 44) u58 58),(R u120 Z2833 120)⟩,⟨⟨Z522,Z4117,Z522,Z522⟩,(R Z1478 u125 125),(R Z2326 u125 125),(R u61 (R u57 Z3110 57) 61)⟩,⟨(R u96 Z775 96),(R u65 Z1684 65),Z2450,Z3498⟩,⟨Z1000,Z1884,Z2644,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3928,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),(R u70 Z1950 70),(R u120 Z2692 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4026,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u91 Z1366 91),Z2214,(R u120 Z2891 120)⟩,⟨⟨Z579,Z4141,Z579,Z579⟩,(R u96 Z1520 96),Z2366,Z3219⟩,⟨Z860,Z1743,(R Z2487 u128 128),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3960,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1148 71),Z2005,(R Z2752 u125 125)⟩,⟨⟨Z428,Z4055,Z428,Z428⟩,(R u91 Z1405 91),Z2259,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z653 6),Z4165,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1571 91),Z2392,Z3319⟩,⟨Z896,Z1778,(R (R Z2566 u49 49) u58 58),Z3762⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3982,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u120 (R u96 Z1207 96) 120),(R u121 Z2100 121),(R u120 Z2791 120)⟩,⟨⟨Z469,Z4102,Z469,Z469⟩,Z1421,Z2275,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨(R u71 Z721 71),(R (R u96 Z1636 96) u128 128),Z2424,Z3382⟩,⟨Z951,Z1837,(R (R Z2617 u49 49) u52 52),Z3823⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4002,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1301,Z2158,(R u120 Z2837 120)⟩,⟨⟨(R Z551 u44 44),Z4122,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1488,Z2330,(R u61 (R u57 Z3117 57) 61)⟩,⟨(R u96 Z784 96),Z1696,(R Z2458 u44 44),Z3515⟩,⟨Z1032,Z1892,Z2675,Z3898⟩⟩⟩,⟨⟨⟨⟨Z35,Z3935,Z35,Z35⟩,(R u70 Z1097 70),(R u7 Z1965 7),Z2729⟩,⟨⟨(R u1 Z370 1),Z4034,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u91 Z1371 91),Z2220,(R u120 Z2901 120)⟩,⟨⟨Z613,Z4146,Z613,Z613⟩,Z1526,Z2371,Z3257⟩,⟨Z873,Z1748,(R u121 Z2523 121),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3966,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1155 71),Z2038,Z2771⟩,⟨⟨Z437,Z4062,Z437,Z437⟩,(R u91 Z1409 91),Z2263,(R u121 Z3027 121)⟩,⟨(R u70 Z668 70),Z1576,Z2410,Z3333⟩,⟨Z905,Z1794,Z2573,Z3778⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3988,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1252 121),(R u121 Z2107 121),Z2796⟩,⟨⟨(R Z500 u27 27),Z4107,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1460,Z2306,Z3087⟩,⟨(R u71 Z729 71),(R u1 Z1644 1),Z2432,Z3413⟩,⟨(R Z976 u52 52),Z1847,Z2623,Z3859⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4006,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1316,(R Z2167 u122 122),(R u120 Z2841 120)⟩,⟨⟨Z555,Z4127,Z555,Z555⟩,(R Z1505 u32 32),Z2341,(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u65 Z826 65),Z1710,Z2465,Z3568⟩,⟨Z1039,(R u6 Z1920 6),(R u120 Z2679 120),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3918,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1051 u69 69),(R u70 Z1938 70),(R u120 Z2684 120)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4013,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1321 u122 122),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2847⟩,⟨⟨Z565,Z4133,Z565,Z565⟩,Z1512,Z2358,Z3204⟩,⟨(R u65 Z835 65),Z1727,Z2476,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3942,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1105,(R u71 Z1994 71),Z2738⟩,⟨⟨(R u65 Z409 65),Z4043,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1389,Z2252,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z625,Z4153,Z625,Z625⟩,(R u96 Z1563 96),Z2380,(R Z3263 u125 125)⟩,⟨Z882,Z1760,(R u121 Z2532 121),Z3715⟩⟩,⟨⟨⟨Z188,Z3974,Z188,Z188⟩,(R u96 Z1191 96),(R u120 Z2049 120),(R u120 Z2783 120)⟩,⟨⟨Z453,Z4082,Z453,Z453⟩,(R u96 Z1414 96),Z2268,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u70 Z677 70),(R u96 Z1618 96),Z2415,Z3351⟩,⟨(R u91 Z929 91),(R (R Z1820 u44 44) u52 52),(R Z2589 u122 122),Z3786⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3995,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1261 121),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2823⟩,⟨⟨(R u91 Z512 91),Z4114,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1471,Z2317,(R Z3102 u122 122)⟩,⟨Z746,(R u65 Z1679 65),Z2439,Z3439⟩,⟨Z986,Z1880,Z2641,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1074 6),(R u70 Z1946 70),Z2688⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4020,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u91 Z1358 91),Z2202,(R u120 Z2886 120)⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,Z1517,Z2362,(R (R Z3209 u122 122) u125 125)⟩,⟨Z849,Z1736,(R Z2484 u128 128),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1139 71),(R u71 Z2002 71),(R Z2748 u125 125)⟩,⟨⟨Z421,Z4049,Z421,Z421⟩,(R u96 (R u91 Z1402 91) 96),Z2256,(R u121 Z2937 121)⟩,⟨⟨(R u6 Z644 6),Z4159,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 (R u91 Z1567 91) 96),Z2385,Z3276⟩,⟨Z892,Z1773,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3722⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3979,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u96 Z1200 96),(R u121 Z2093 121),Z2787⟩,⟨⟨Z463,Z4087,Z463,Z463⟩,(R u96 Z1418 96),Z2272,Z3052⟩,⟨(R u71 Z714 71),(R u96 Z1627 96),Z2420,Z3376⟩,⟨(R u91 Z939 91),Z1828,Z2594,Z3816⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3999,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1293 u25 25) u58 58),Z2152,(R u120 Z2834 120)⟩,⟨⟨Z527,Z4118,Z527,Z527⟩,(R Z1479 u125 125),(R Z2327 u125 125),(R u61 (R u57 Z3111 57) 61)⟩,⟨(R u96 Z777 96),(R u65 Z1685 65),Z2455,Z3509⟩,⟨Z1001,Z1886,Z2645,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3929,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),(R u70 Z1951 70),Z2697⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4030,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u91 Z1368 91),Z2217,(R u120 Z2892 120)⟩,⟨⟨Z609,Z4142,Z609,Z609⟩,(R u96 Z1522 96),Z2367,(R Z3236 u59 59)⟩,⟨Z863,Z1744,(R u121 Z2516 121),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3962,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1150 71),Z2011,Z2753⟩,⟨⟨Z431,Z4058,Z431,Z431⟩,(R u96 (R u91 Z1406 91) 96),Z2260,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z661 70),Z4166,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1572 91),Z2394,Z3320⟩,⟨Z897,Z1780,(R (R Z2567 u52 52) u58 58),Z3763⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3983,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 (R u91 Z1246 91) 121),(R u121 Z2102 121),(R u120 Z2792 120)⟩,⟨⟨Z472,Z4103,Z472,Z472⟩,Z1428,Z2276,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u71 Z723 71),(R (R u96 Z1637 96) u128 128),Z2425,Z3384⟩,⟨(R Z973 u52 52),Z1839,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3830⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4003,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1306,Z2161,(R u120 Z2838 120)⟩,⟨⟨(R Z552 u44 44),Z4123,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1499,Z2332,(R u61 (R u57 Z3118 57) 61)⟩,⟨Z787,Z1701,(R Z2460 u44 44),Z3546⟩,⟨Z1034,Z1895,Z2676,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3936,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1099 70),(R u7 Z1978 7),Z2730⟩,⟨⟨(R u65 Z396 65),Z4038,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u91 Z1372 91),Z2221,(R u120 Z2904 120)⟩,⟨⟨Z616,Z4148,Z616,Z616⟩,Z1532,Z2372,(R (R Z3258 u125 125) u128 128)⟩,⟨Z875,Z1749,(R u121 Z2525 121),Z3707⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,(R u71 Z1156 71),(R u120 Z2040 120),(R Z2777 u56 56)⟩,⟨⟨Z440,Z4078,Z440,Z440⟩,(R u91 Z1410 91),Z2264,(R u121 Z3028 121)⟩,⟨(R u70 Z670 70),(R u91 Z1578 91),Z2411,Z3335⟩,⟨(R Z919 u27 27),Z1795,Z2579,Z3780⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3991,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 (R u91 Z1255 91) 121),(R u121 Z2109 121),Z2797⟩,⟨⟨(R u91 Z503 91),Z4108,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1462,Z2307,Z3098⟩,⟨(R u71 Z730 71),(R u65 Z1670 65),Z2433,Z3417⟩,⟨(R Z977 u52 52),Z1848,Z2624,Z3860⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4009,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1317 u122 122),(R Z2168 u122 122),Z2843⟩,⟨⟨Z557,Z4129,Z557,Z557⟩,(R u96 Z1508 96),Z2342,Z3158⟩,⟨(R u65 Z828 65),Z1715,Z2468,Z3569⟩,⟨Z1041,(R u6 Z1923 6),(R u120 Z2680 120),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3920,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1053 u69 69),(R u70 Z1940 70),(R u120 Z2685 120)⟩,⟨⟨Z315,Z4014,Z315,Z315⟩,(R u91 Z1349 91),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2849⟩,⟨⟨Z568,Z4134,Z568,Z568⟩,Z1513,Z2359,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z837 65),Z1730,Z2479,Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3944,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1116 7),(R u71 Z1997 71),Z2742⟩,⟨⟨(R u65 Z411 65),Z4045,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1390,Z2253,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z627 u69 69),Z4155,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1564 96),Z2381,Z3265⟩,⟨Z884,Z1763,Z2537,Z3716⟩⟩,⟨⟨⟨Z189,Z3976,Z189,Z189⟩,(R u96 Z1194 96),(R u120 Z2051 120),Z2784⟩,⟨⟨Z454,Z4083,Z454,Z454⟩,Z1415,Z2269,(R u121 Z3039 121)⟩,⟨(R u70 Z679 70),(R u96 Z1621 96),Z2416,Z3372⟩,⟨Z931,(R (R Z1823 u44 44) u52 52),(R Z2591 u122 122),Z3789⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3996,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2824⟩,⟨⟨(R u91 Z516 91),Z4115,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1476 u125 125),(R Z2323 u125 125),(R (R Z3104 u122 122) u128 128)⟩,⟨(R Z760 u32 32),(R u65 Z1681 65),Z2443,Z3471⟩,⟨Z998,Z1881,Z2642,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3926,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1076 6),(R u70 Z1947 70),(R u120 Z2690 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4021,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u91 Z1360 91),Z2203,(R u120 Z2888 120)⟩,⟨⟨Z577,Z4139,Z577,Z577⟩,(R u96 Z1518 96),Z2363,(R (R Z3210 u122 122) u128 128)⟩,⟨Z854,Z1741,(R Z2485 u128 128),Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3956,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1142 71),(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨Z424,Z4052,Z424,Z424⟩,(R u91 Z1403 91),Z2257,(R u121 Z2938 121)⟩,⟨⟨(R u6 Z650 6),Z4160,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1569 96),Z2388,Z3317⟩,⟨Z894,Z1774,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3756⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3980,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u120 Z1202 120),(R u121 Z2096 121),Z2788⟩,⟨⟨Z466,Z4088,Z466,Z466⟩,(R u96 Z1419 96),Z2273,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u71 Z717 71),(R u96 Z1634 96),Z2421,Z3378⟩,⟨(R u91 Z942 91),Z1833,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3817⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4000,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1295 u58 58),Z2154,(R u120 Z2835 120)⟩,⟨⟨Z529,Z4120,Z529,Z529⟩,(R Z1480 u125 125),(R Z2328 u125 125),(R u61 (R u57 Z3112 57) 61)⟩,⟨Z778,Z1687,(R Z2456 u44 44),Z3512⟩,⟨Z1002,Z1889,Z2646,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3930,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),Z1952,Z2700⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4031,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u91 Z1369 91),Z2218,(R u120 Z2897 120)⟩,⟨⟨Z610,Z4144,Z610,Z610⟩,(R u96 Z1523 96),Z2368,Z3255⟩,⟨Z866,Z1745,(R u121 Z2519 121),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3964,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1152 71),Z2016,Z2758⟩,⟨⟨Z433,Z4060,Z433,Z433⟩,(R u96 (R u91 Z1407 91) 96),Z2261,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4167,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1573 91),Z2401,Z3321⟩,⟨Z898,Z1784,Z2568,Z3775⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3984,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1249 121),(R u121 Z2104 121),(R u120 Z2793 120)⟩,⟨⟨Z473,Z4104,Z473,Z473⟩,Z1456,Z2303,(R (R (R Z3078 u44 44) u52 52) u58 58)⟩,⟨(R u71 Z726 71),(R (R u96 Z1638 96) u128 128),Z2427,Z3385⟩,⟨(R Z974 u52 52),Z1842,(R (R Z2620 u49 49) u59 59),Z3854⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4004,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1307,(R Z2164 u122 122),(R u120 Z2839 120)⟩,⟨⟨(R Z553 u44 44),Z4124,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1500,Z2335,(R u61 (R u57 Z3122 57) 61)⟩,⟨(R u65 Z821 65),Z1705,(R Z2461 u44 44),Z3563⟩,⟨Z1035,(R Z1900 u69 69),Z2677,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3937,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1100 70),(R u71 Z1988 71),Z2732⟩,⟨⟨(R u65 Z399 65),Z4039,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1373 91),Z2222,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,Z1534,Z2374,(R (R Z3259 u125 125) u128 128)⟩,⟨Z876,Z1751,(R u121 Z2528 121),Z3708⟩⟩,⟨⟨⟨Z161,Z3968,Z161,Z161⟩,Z1158,Z2042,(R u120 Z2780 120)⟩,⟨⟨Z446,Z4079,Z446,Z446⟩,(R u91 Z1411 91),Z2265,(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u70 Z673 70),(R u91 Z1579 91),Z2412,Z3337⟩,⟨Z925,Z1798,Z2583,Z3782⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3992,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 (R u91 Z1257 91) 121),Z2112,Z2804⟩,⟨⟨(R u91 Z506 91),Z4111,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1465,Z2311,(R (R Z3099 u122 122) u128 128)⟩,⟨(R u71 Z732 71),(R u65 Z1673 65),Z2434,Z3424⟩,⟨Z978,Z1849,Z2626,Z3861⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4010,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1318 u122 122),(R Z2169 u122 122),Z2844⟩,⟨⟨Z558,Z4130,Z558,Z558⟩,(R u96 Z1509 96),Z2345,(R u61 Z3167 61)⟩,⟨(R u65 Z830 65),Z1720,Z2470,Z3570⟩,⟨Z1043,(R u6 Z1924 6),Z2681,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1054 u69 69),(R u70 Z1941 70),(R u120 Z2686 120)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4015,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u91 Z1350 91),(R (R Z2195 u44 44) u59 59),Z2850⟩,⟨⟨Z569,Z4135,Z569,Z569⟩,Z1514,Z2360,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z840,Z1731,(R Z2482 u128 128),Z3637⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3946,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),(R u71 Z1999 71),Z2745⟩,⟨⟨(R u65 Z412 65),Z4046,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1391,Z2254,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z628 u69 69),Z4156,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 (R u91 Z1565 91) 96),Z2382,Z3267⟩,⟨Z886,Z1768,Z2541,Z3718⟩⟩,⟨⟨⟨Z190,Z3977,Z190,Z190⟩,(R u120 Z1196 120),(R u120 Z2054 120),Z2785⟩,⟨⟨Z457,Z4084,Z457,Z457⟩,Z1416,Z2270,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u7 Z691 7),(R u96 Z1624 96),Z2418,Z3373⟩,⟨(R u91 Z933 91),(R (R Z1824 u44 44) u52 52),(R Z2592 u122 122),Z3791⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3997,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2142 u41 41) u58 58),(R Z2830 u56 56)⟩,⟨⟨(R u91 Z519 91),Z4116,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1477 u125 125),(R Z2325 u125 125),(R u61 (R u57 Z3106 57) 61)⟩,⟨(R u96 Z771 96),(R u65 Z1682 65),Z2444,Z3489⟩,⟨Z999,Z1883,Z2643,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3927,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1077 6),(R u70 Z1949 70),(R u120 Z2691 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4023,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u91 Z1365 91),Z2209,(R u120 Z2889 120)⟩,⟨⟨Z578,Z4140,Z578,Z578⟩,(R u96 Z1519 96),Z2365,Z3211⟩,⟨Z858,Z1742,(R Z2486 u128 128),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3958,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1144 71),(R u71 Z2004 71),(R Z2751 u125 125)⟩,⟨⟨Z425,Z4054,Z425,Z425⟩,(R u91 Z1404 91),Z2258,(R u121 Z2942 121)⟩,⟨⟨(R u6 Z651 6),Z4161,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1570 96),Z2390,Z3318⟩,⟨Z895,Z1775,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3760⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3981,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u120 (R u96 Z1204 96) 120),(R u121 Z2098 121),(R u120 Z2790 120)⟩,⟨⟨Z468,Z4089,Z468,Z468⟩,(R u96 Z1420 96),Z2274,(R (R (R Z3074 u52 52) u58 58) u59 59)⟩,⟨(R u71 Z720 71),(R (R u96 Z1635 96) u128 128),Z2422,Z3380⟩,⟨Z947,Z1836,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3820⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4001,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1300,Z2156,(R u120 Z2836 120)⟩,⟨⟨(R Z550 u44 44),Z4121,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1481,Z2329,(R u61 (R u57 Z3116 57) 61)⟩,⟨(R u96 Z781 96),Z1693,(R Z2457 u44 44),Z3514⟩,⟨Z1003,Z1890,(R u120 Z2674 120),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3934,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1093 70),Z1958,Z2727⟩,⟨⟨Z368,Z4032,Z368,Z368⟩,(R u91 Z1370 91),Z2219,(R u120 Z2898 120)⟩,⟨⟨Z612,Z4145,Z612,Z612⟩,Z1525,Z2369,Z3256⟩,⟨Z872,Z1746,(R u121 Z2522 121),Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3965,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1153 71),(R Z2034 u56 56),Z2770⟩,⟨⟨Z434,Z4061,Z434,Z434⟩,(R u96 (R u91 Z1408 91) 96),Z2262,(R u121 Z3026 121)⟩,⟨(R u70 Z667 70),Z1575,Z2409,Z3331⟩,⟨Z902,Z1786,Z2570,Z3776⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3987,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1251 121),(R u121 Z2106 121),(R u120 Z2794 120)⟩,⟨⟨Z474,Z4105,Z474,Z474⟩,Z1457,Z2304,Z3086⟩,⟨(R u71 Z727 71),(R (R u96 Z1639 96) u128 128),Z2430,Z3412⟩,⟨(R Z975 u52 52),Z1846,Z2621,Z3858⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4005,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1312,(R Z2166 u122 122),(R u120 Z2840 120)⟩,⟨⟨Z554,Z4126,Z554,Z554⟩,(R Z1502 u32 32),Z2340,(R u61 (R u57 Z3123 57) 61)⟩,⟨(R u65 Z824 65),Z1707,Z2462,Z3564⟩,⟨Z1037,(R Z1901 u69 69),(R u120 Z2678 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3938,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1102 70),(R u71 Z1991 71),Z2733⟩,⟨⟨(R u65 Z403 65),Z4040,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u91 Z1374 91),Z2250,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z619,Z4151,Z619,Z619⟩,(R u96 (R u91 Z1561 91) 96),Z2377,(R (R Z3260 u125 125) u128 128)⟩,⟨Z878,Z1752,(R u121 Z2529 121),Z3712⟩⟩,⟨⟨⟨Z163,Z3969,Z163,Z163⟩,Z1163,(R u120 Z2043 120),(R u120 Z2781 120)⟩,⟨⟨Z450,Z4080,Z450,Z450⟩,(R u96 Z1412 96),Z2266,(R u121 Z3036 121)⟩,⟨(R u70 Z674 70),(R u96 Z1615 96),Z2413,Z3339⟩,⟨(R u91 Z926 91),Z1799,Z2586,Z3783⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3993,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 (R u91 Z1258 91) 121),Z2117,Z2806⟩,⟨⟨Z507,Z4112,Z507,Z507⟩,Z1466,Z2313,(R (R Z3100 u122 122) u128 128)⟩,⟨Z735,(R u65 Z1675 65),Z2435,Z3427⟩,⟨Z981,Z1850,Z2627,Z3862⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4011,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1319 u122 122),Z2170,Z2845⟩,⟨⟨Z560,Z4131,Z560,Z560⟩,(R u96 Z1510 96),Z2356,Z3178⟩,⟨(R u65 Z832 65),Z1721,Z2472,Z3602⟩,⟨Z1045,(R u6 Z1925 6),Z2682,Z3912⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
